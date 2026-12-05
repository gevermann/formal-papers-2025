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

public import Papers.arxiv_2505_00682.CommaCubesAndKleisli

/-!
# Split Colax Coalgebras, Generalized Distributive Laws, and Eilenberg-Moore Liftings

This module formalizes Section 2 (lines 1811–1992 of `TACCO2.tex`) of Igor Baković, *"Comma
2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"* (`arXiv:2505.00682`), together with
concrete adjunction realizations and co-Kleisli lifting counterexamples:

1. Split colax $\mathscr{D}$-coalgebras (`ColaxCoalgebra.IsSplit`), vertical edge factorizations
   (`ColaxCoalgebra.split_rho_fact`, `ColaxCoalgebra.split_chi_fact`,
   `ColaxCoalgebra.split_rho_fact_cube`), and the three-layer factorization
   (`ColaxCoalgebra.xprop_three_layer_comm`).
2. Generalized distributive laws (`GenDistLaw`), Street's bijective correspondence with
   Eilenberg-Moore liftings (`genDistLawEquivEMLift`), the induced distributive law
   (`ColaxCoalgebra.splitKappa`), and the explicit Eilenberg-Moore lifting
   (`ColaxCoalgebra.emLiftK`).
3. A canonical realization `colaxCoalgebraOfAdjunction` of any adjunction $K \dashv G$ as a split
   colax $\mathscr{D}$-coalgebra, witnessing non-vacuity of `IsSplit` and furnishing a finite-set
   counterexample refuting the printed `fromCokleisli` ($U_C, U_Q$) squares in both co-Kleisli
   lifting propositions (`exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli`,
   `exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli`).

## Main declarations

- `Papers.arxiv_2505_00682.ColaxCoalgebra.IsSplit`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.split_rho_fact`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.split_chi_fact`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.split_rho_fact_cube`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.xprop_three_layer_comm`.
- `Papers.arxiv_2505_00682.GenDistLaw`,
  `Papers.arxiv_2505_00682.genDistLawEquivEMLift`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.splitKappa`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.emLiftK`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.emLiftK_base_coassoc`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.emLiftK_forget`.
- `Papers.arxiv_2505_00682.colaxCoalgebraOfAdjunction`,
  `Papers.arxiv_2505_00682.colaxCoalgebraOfAdjunction_isSplit`,
  `Papers.arxiv_2505_00682.exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli`,
  `Papers.arxiv_2505_00682.exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli`.

## Source correspondence

- Section 2 (`TACCO2.tex`, lines 1730–1992):
  - `\label{splitcolagebra}`, `\label{splitzeta}`: `ColaxCoalgebra.IsSplit`
  - `\label{splitrhofactor}`, `\label{3x3}`:
    `ColaxCoalgebra.split_rho_fact`, `ColaxCoalgebra.split_chi_fact`,
    `ColaxCoalgebra.split_rho_fact_cube`, `ColaxCoalgebra.xprop_three_layer_comm`
  - `\label{gendist}`, `\label{gendist2}`: `GenDistLaw`,
    `genDistLawEquivEMLift`
  - `\label{kappadist}`, `\label{kappacomp}`: `ColaxCoalgebra.splitKappa`
  - `\label{EMKlifing}`, `\label{EMKlifingdef}`: `ColaxCoalgebra.emLiftK`,
    `ColaxCoalgebra.emLiftK_base_coassoc`, `ColaxCoalgebra.emLiftK_forget`
  - `\label{KKleisliliftingprop}`, `\label{HKleisliliftingprop}` (errata counterexamples):
    `exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli`,
    `exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli`

## Formalization Notes

1. `\label{KKleislilifting}` (lines 1732–1737) draws the lifting square with $U_C, U_Q$
   (`fromCokleisli`), claiming $U_Q \circ \widetilde{K} = K \circ U_C$. On objects these evaluate
   to $Q(K(X))$ and $K(C(X))$, which need not be isomorphic
   (`exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli`). The sharp commuting square uses
   $F_C, F_Q$ (`toCokleisli`): `ColaxCoalgebra.kleisliLiftK_toCokleisli`.
2. Symmetrically, `\label{Hlifting}` (lines 1775–1780) draws $U_C \circ \widetilde{H} =
   H \circ U_Q$, refuted by `exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli`; the sharp
   commuting square is `ColaxCoalgebra.kleisliLiftH_toCokleisli`.

All proofs in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_00682

open CategoryTheory CategoryTheory.Bicategory CatColaxSq

universe v₁ v₂ u₁ u₂ u

namespace ColaxCoalgebra

variable (c : ColaxCoalgebra.{u})

/-! ### Split colax coalgebras and vertical edge factorizations -/

/-- A colax $\mathscr{D}$-coalgebra is *split* when $K(\theta^{100}_X) = \theta^{110}_{C(X)}$ and
$\zeta^0_{K(X)} \circ \varepsilon_{K(X)} \circ K(\varrho_X) = K(\zeta^1_X)$ for every object
$X$ of $\mathscr{X}$. -/
structure IsSplit (c : ColaxCoalgebra.{u}) : Prop where
  /-- Split condition $K(\theta^{100}_X) = \theta^{110}_{C(X)}$ on comultiplication components. -/
  split_rho (X : c.obj.cod) :
    c.kleisliRight.map (c.theta100.app X) = c.theta110.app (c.codEndo.obj X)
  /-- Split counit compatibility
  $\zeta^0_{K(X)} \circ \varepsilon_{K(X)} \circ K(\varrho_X) = K(\zeta^1_X)$. -/
  split_zeta (X : c.obj.cod) :
    c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X) ≫
        c.domCounit.app (c.kleisliRight.obj X) =
      c.kleisliRight.map (c.codCounit.app X)

/-- Vertical edge factorization $G(\zeta^0_{K(X)}) \circ \chi_{K(X)} \circ \theta^{101}_X =
\varrho_X$. Holds for every colax $\mathscr{D}$-coalgebra. -/
@[reassoc]
theorem split_rho_fact (X : c.obj.cod) :
    c.theta101.app X ≫ c.domUnit.app (c.kleisliRight.obj X) ≫
        c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj X)) =
      c.codUnit.app X := by
  rw [c.theta1eq2_assoc X, ← Functor.map_comp, c.rightuniteqX2 X, Functor.map_id,
    Category.comp_id]

/-- Vertical edge factorization $G(\zeta^0_{Q(A)}) \circ \chi_{Q(A)} \circ \theta^{001}_A =
\chi_A$. Holds for every colax $\mathscr{D}$-coalgebra. -/
@[reassoc]
theorem split_chi_fact (A : c.obj.dom) :
    c.theta001.app A ≫ c.domUnit.app (c.domComonadEndo.obj A) ≫
        c.obj.functor.map (c.domCounit.app (c.domComonadEndo.obj A)) =
      c.domUnit.app A := by
  rw [c.theta0eq2_assoc A, ← Functor.map_comp, c.rightuniteqA2 A, Functor.map_id,
    Category.comp_id]

/-- Six-cube pasting identity in the comma category $(\mathscr{X}, G)$ for a split colax
$\mathscr{D}$-coalgebra. -/
theorem split_rho_fact_cube (hs : c.IsSplit) (X : c.obj.cod) :
    let target : Comma (𝟭 c.obj.cod) c.obj.functor :=
      { left := c.obj.functor.obj (c.kleisliRight.obj X)
        right := c.kleisliRight.obj X
        hom := 𝟙 (c.obj.functor.obj (c.kleisliRight.obj X)) }
    let topBack : c.coact.bottom.obj (c.codEndo.obj X) ⟶ c.coact.bottom.obj X :=
      c.coact.bottom.map (c.codCounit.app X)
    let rightBack : c.coact.bottom.obj X ⟶ target :=
      { left := c.codUnit.app X
        right := 𝟙 (c.kleisliRight.obj X)
        w := by
          change c.codUnit.app X ≫ 𝟙 _ = c.codUnit.app X ≫ c.obj.functor.map (𝟙 _)
          simp }
    let frontRight : c.coact.top.obj (c.kleisliRight.obj X) ⟶ target :=
      { left := c.domUnit.app (c.kleisliRight.obj X) ≫
          c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj X))
        right := c.domCounit.app (c.kleisliRight.obj X)
        w := by
          change (c.domUnit.app (c.kleisliRight.obj X) ≫
              c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj X))) ≫ 𝟙 _ =
            c.domUnit.app (c.kleisliRight.obj X) ≫
              c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj X))
          exact Category.comp_id _ }
    (c.theta1Left X ≫ topBack) ≫ rightBack = c.theta1Right X ≫ frontRight := by
  intro target topBack rightBack frontRight
  refine CommaMorphism.ext ?_ ?_
  · change (c.theta100.app X ≫ c.codEndo.map (c.codCounit.app X)) ≫ c.codUnit.app X =
      c.theta101.app X ≫ c.domUnit.app (c.kleisliRight.obj X) ≫
        c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj X))
    rw [c.leftuniteqX1 X, Category.id_comp, c.split_rho_fact X]
  · change (c.theta110.app X ≫ c.kleisliRight.map (c.codCounit.app X)) ≫ 𝟙 _ =
      c.theta111.app X ≫ c.domCounit.app (c.kleisliRight.obj X)
    rw [Category.comp_id, ← hs.split_zeta X, c.theta1eq4_assoc X]

/-- Three-layer vertical naturality factorization of $\mathbf{F}_1(f)$ along $\theta^{101}$,
$\chi$, and $G(\zeta^0)$. -/
theorem xprop_three_layer_comm {Y Z : c.obj.cod} (f : Y ⟶ Z) :
    (c.codEndo.map f ≫ c.theta101.app Z =
        c.theta101.app Y ≫ c.domEndo.map (c.kleisliRight.map f)) ∧
      (c.domEndo.map (c.kleisliRight.map f) ≫ c.domUnit.app (c.kleisliRight.obj Z) =
        c.domUnit.app (c.kleisliRight.obj Y) ≫
          c.obj.functor.map (c.domComonadEndo.map (c.kleisliRight.map f))) ∧
      (c.obj.functor.map (c.domComonadEndo.map (c.kleisliRight.map f)) ≫
          c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj Z)) =
        c.obj.functor.map (c.domCounit.app (c.kleisliRight.obj Y)) ≫
          c.obj.functor.map (c.kleisliRight.map f)) := by
  refine ⟨c.theta101.naturality f, c.domUnit.naturality (c.kleisliRight.map f), ?_⟩
  rw [← Functor.map_comp, ← Functor.map_comp]
  have h := c.domCounit.naturality (c.kleisliRight.map f)
  dsimp only [Functor.id_obj, Functor.id_map] at h
  exact congrArg c.obj.functor.map h

end ColaxCoalgebra

/-! ### Generalized distributive laws and Street's bijective correspondence -/

/-- A generalized distributive law from a comonad `C` on `X` to a comonad `Q` on `A` over a
functor `K : X ⥤ A`. -/
@[ext]
structure GenDistLaw {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
    (C : Comonad X) (Q : Comonad A) (K : X ⥤ A) where
  /-- Natural transformation $\kappa : K C \Rightarrow Q K$. -/
  app : C.toFunctor ⋙ K ⟶ K ⋙ Q.toFunctor
  /-- Counit compatibility $\zeta^0 K \circ \kappa = K \zeta^1$. -/
  counit_compat (x : X) :
    app.app x ≫ Q.ε.app (K.obj x) = K.map (C.ε.app x)
  /-- Comultiplication compatibility $\delta^Q K \circ \kappa = Q\kappa \circ \kappa C \circ
  K\delta^C$. -/
  comul_compat (x : X) :
    app.app x ≫ Q.δ.app (K.obj x) =
      K.map (C.δ.app x) ≫ app.app (C.obj x) ≫ Q.map (app.app x)

attribute [reassoc] GenDistLaw.counit_compat GenDistLaw.comul_compat

namespace GenDistLaw

variable {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
  {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}

/-- Eilenberg-Moore lifting $\widetilde{K} : \mathscr{X}^C \to \mathscr{A}^Q$ induced by a
generalized distributive law $\kappa : K C \Rightarrow Q K$. -/
@[expose] def liftEM (κ : GenDistLaw C Q K) : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q where
  obj Y :=
    { A := K.obj Y.A
      a := K.map Y.a ≫ κ.app.app Y.A
      counit := by
        rw [Category.assoc, κ.counit_compat Y.A, ← Functor.map_comp, Y.counit, Functor.map_id]
      coassoc := by
        have hnat := κ.app.naturality Y.a
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        rw [Category.assoc, κ.comul_compat Y.A, ← Functor.map_comp_assoc, Y.coassoc,
          Functor.map_comp_assoc, Functor.map_comp, ← Category.assoc (K.map (C.map Y.a)),
          hnat, Category.assoc, Category.assoc] }
  map {Y Z} f :=
    { f := K.map f.f
      h := by
        dsimp only
        have hnat := κ.app.naturality f.f
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        rw [Category.assoc, ← hnat, ← Functor.map_comp_assoc, f.h, Functor.map_comp_assoc] }

@[simp] lemma liftEM_obj_A (κ : GenDistLaw C Q K) (Y : Comonad.Coalgebra C) :
    (κ.liftEM.obj Y).A = K.obj Y.A := rfl

@[simp] lemma liftEM_obj_a (κ : GenDistLaw C Q K) (Y : Comonad.Coalgebra C) :
    (κ.liftEM.obj Y).a = K.map Y.a ≫ κ.app.app Y.A := rfl

@[simp] lemma liftEM_map_f (κ : GenDistLaw C Q K) {Y Z : Comonad.Coalgebra C} (f : Y ⟶ Z) :
    (κ.liftEM.map f).f = K.map f.f := rfl

/-- Strict commutation with the forgetful functors: $U^Q \circ \widetilde{K} = K \circ U^C$. -/
theorem liftEM_forget (κ : GenDistLaw C Q K) :
    κ.liftEM ⋙ Comonad.forget Q = Comonad.forget C ⋙ K := rfl

end GenDistLaw

private lemma coalgebra_eq_of_eq {A : Type u₂} [Category.{v₂} A] {Q : Comonad A}
    {Y Z : Comonad.Coalgebra Q} (hA : Y.A = Z.A)
    (ha : Y.a ≫ Q.map (eqToHom hA) = eqToHom hA ≫ Z.a) : Y = Z := by
  cases Y; cases Z; dsimp only at hA ha; subst hA
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id, Category.id_comp] at ha
  subst ha; rfl

private lemma coalgebra_eqToHom_f {A : Type u₂} [Category.{v₂} A] {Q : Comonad A}
    {Y Z : Comonad.Coalgebra Q} (h : Y = Z) :
    (eqToHom h).f = eqToHom (congrArg Comonad.Coalgebra.A h) := by
  cases h; rfl

private lemma liftEM_obj_A_eq {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
    {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    {L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q}
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K) (Y : Comonad.Coalgebra C) :
    (L.obj Y).A = K.obj Y.A :=
  congrArg (fun F : Comonad.Coalgebra C ⥤ A ↦ F.obj Y) hL

private lemma liftEM_map_f_eq {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
    {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    {L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q}
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K)
    {Y Z : Comonad.Coalgebra C} (f : Y ⟶ Z) :
    (L.map f).f =
      eqToHom (liftEM_obj_A_eq hL Y) ≫ K.map f.f ≫ eqToHom (liftEM_obj_A_eq hL Z).symm := by
  simpa only [Functor.comp_map, Comonad.forget_map, Category.assoc] using Functor.congr_hom hL f

private def liftEMStruct {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
    {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    (L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q)
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K) (Y : Comonad.Coalgebra C) :
    K.obj Y.A ⟶ Q.obj (K.obj Y.A) :=
  eqToHom (liftEM_obj_A_eq hL Y).symm ≫ (L.obj Y).a ≫ Q.map (eqToHom (liftEM_obj_A_eq hL Y))

private lemma liftEMStruct_naturality {X : Type u₁} [Category.{v₁} X]
    {A : Type u₂} [Category.{v₂} A] {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    (L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q)
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K)
    {Y Z : Comonad.Coalgebra C} (f : Y ⟶ Z) :
    liftEMStruct L hL Y ≫ Q.map (K.map f.f) = K.map f.f ≫ liftEMStruct L hL Z := by
  unfold liftEMStruct
  have hf := liftEM_map_f_eq hL f
  have hcompat : (L.obj Y).a ≫ Q.map (L.map f).f = (L.map f).f ≫ (L.obj Z).a := (L.map f).h
  calc
    (eqToHom (liftEM_obj_A_eq hL Y).symm ≫ (L.obj Y).a ≫
        Q.map (eqToHom (liftEM_obj_A_eq hL Y))) ≫ Q.map (K.map f.f)
      = eqToHom (liftEM_obj_A_eq hL Y).symm ≫ (L.obj Y).a ≫
          Q.map (eqToHom (liftEM_obj_A_eq hL Y) ≫ K.map f.f ≫
            eqToHom (liftEM_obj_A_eq hL Z).symm) ≫
          Q.map (eqToHom (liftEM_obj_A_eq hL Z)) := by simp [Category.assoc]
    _ = eqToHom (liftEM_obj_A_eq hL Y).symm ≫ ((L.obj Y).a ≫ Q.map (L.map f).f) ≫
          Q.map (eqToHom (liftEM_obj_A_eq hL Z)) := by rw [← hf, Category.assoc]
    _ = eqToHom (liftEM_obj_A_eq hL Y).symm ≫ ((L.map f).f ≫ (L.obj Z).a) ≫
          Q.map (eqToHom (liftEM_obj_A_eq hL Z)) := by rw [hcompat]
    _ = K.map f.f ≫ eqToHom (liftEM_obj_A_eq hL Z).symm ≫ (L.obj Z).a ≫
          Q.map (eqToHom (liftEM_obj_A_eq hL Z)) := by rw [hf]; simp [Category.assoc]

private lemma liftEMStruct_counit {X : Type u₁} [Category.{v₁} X]
    {A : Type u₂} [Category.{v₂} A] {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    (L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q)
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K) (Y : Comonad.Coalgebra C) :
    liftEMStruct L hL Y ≫ Q.ε.app (K.obj Y.A) = 𝟙 (K.obj Y.A) := by
  unfold liftEMStruct
  have hε := Q.ε.naturality (eqToHom (liftEM_obj_A_eq hL Y))
  dsimp only [Functor.id_obj, Functor.id_map] at hε
  rw [Category.assoc, Category.assoc, hε, (L.obj Y).counit_assoc]
  simp

private lemma liftEMStruct_coassoc {X : Type u₁} [Category.{v₁} X]
    {A : Type u₂} [Category.{v₂} A] {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    (L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q)
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K) (Y : Comonad.Coalgebra C) :
    liftEMStruct L hL Y ≫ Q.δ.app (K.obj Y.A) =
      liftEMStruct L hL Y ≫ Q.map (liftEMStruct L hL Y) := by
  unfold liftEMStruct
  have hδ := Q.δ.naturality (eqToHom (liftEM_obj_A_eq hL Y))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hδ
  rw [Category.assoc, Category.assoc, hδ, (L.obj Y).coassoc_assoc]
  simp [Category.assoc]

/-- Extract a generalized distributive law $\kappa : K C \Rightarrow Q K$ from an Eilenberg-Moore
lifting $L : \mathscr{X}^C \to \mathscr{A}^Q$ over $K$. -/
def genDistLawOfEMLift {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
    {C : Comonad X} {Q : Comonad A} {K : X ⥤ A}
    (L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q)
    (hL : L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K) : GenDistLaw C Q K where
  app :=
    { app := fun x ↦ liftEMStruct L hL (C.cofree.obj x) ≫ Q.map (K.map (C.ε.app x))
      naturality := fun x y g ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        have hnat := liftEMStruct_naturality L hL (C.cofree.map g)
        have hε := C.ε.naturality g
        dsimp only [Comonad.cofree_obj_A, Comonad.cofree_map_f, Functor.id_obj,
          Functor.id_map] at hnat hε
        rw [← Category.assoc, ← hnat, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hε,
          Functor.map_comp, Functor.map_comp, ← Category.assoc] }
  counit_compat x := by
    dsimp only [Functor.comp_obj]
    have hε := Q.ε.naturality (K.map (C.ε.app x))
    have hc := liftEMStruct_counit L hL (C.cofree.obj x)
    dsimp only [Functor.id_obj, Functor.id_map, Comonad.cofree_obj_A] at hε hc
    rw [Category.assoc, hε, ← Category.assoc, hc, Category.id_comp]
  comul_compat x := by
    dsimp only [Functor.comp_obj]
    let dHom : C.cofree.obj x ⟶ C.cofree.obj (C.obj x) := { f := C.δ.app x, h := C.coassoc x }
    have hd := liftEMStruct_naturality L hL dHom
    dsimp only [dHom, Comonad.cofree_obj_A] at hd
    have hα :
        liftEMStruct L hL (C.cofree.obj x) =
          K.map (C.δ.app x) ≫ liftEMStruct L hL (C.cofree.obj (C.obj x)) ≫
            Q.map (K.map (C.ε.app (C.obj x))) := by
      have hd' := hd =≫ Q.map (K.map (C.ε.app (C.obj x)))
      simp only [Category.assoc, ← Functor.map_comp, C.left_counit x, Functor.map_id,
        Category.comp_id] at hd'
      exact hd'
    have hδ := Q.δ.naturality (K.map (C.ε.app x))
    have hco := liftEMStruct_coassoc L hL (C.cofree.obj x)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Comonad.cofree_obj_A] at hδ hco
    calc
      (liftEMStruct L hL (C.cofree.obj x) ≫ Q.map (K.map (C.ε.app x))) ≫ Q.δ.app (K.obj x)
        = (liftEMStruct L hL (C.cofree.obj x) ≫ Q.δ.app (K.obj (C.obj x))) ≫
            Q.map (Q.map (K.map (C.ε.app x))) := by rw [Category.assoc, hδ, Category.assoc]
      _ = liftEMStruct L hL (C.cofree.obj x) ≫
            Q.map (liftEMStruct L hL (C.cofree.obj x) ≫ Q.map (K.map (C.ε.app x))) := by
          rw [hco, Category.assoc, ← Functor.map_comp]
      _ = K.map (C.δ.app x) ≫
            (liftEMStruct L hL (C.cofree.obj (C.obj x)) ≫ Q.map (K.map (C.ε.app (C.obj x)))) ≫
            Q.map (liftEMStruct L hL (C.cofree.obj x) ≫ Q.map (K.map (C.ε.app x))) := by
          conv_lhs => arg 1; rw [hα]
          simp only [Category.assoc]

/-- Street's bijective correspondence between generalized distributive laws
$\kappa : K C \Rightarrow Q K$ and Eilenberg-Moore liftings over $K$. -/
def genDistLawEquivEMLift {X : Type u₁} [Category.{v₁} X] {A : Type u₂} [Category.{v₂} A]
    (C : Comonad X) (Q : Comonad A) (K : X ⥤ A) :
    GenDistLaw C Q K ≃
      { L : Comonad.Coalgebra C ⥤ Comonad.Coalgebra Q //
          L ⋙ Comonad.forget Q = Comonad.forget C ⋙ K } where
  toFun κ := ⟨κ.liftEM, κ.liftEM_forget⟩
  invFun L := genDistLawOfEMLift L.1 L.2
  left_inv κ := by
    apply GenDistLaw.ext; ext x
    have hnat := κ.app.naturality (C.ε.app x)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    change (eqToHom rfl ≫ (K.map (C.δ.app x) ≫ κ.app.app (C.obj x)) ≫ Q.map (eqToHom rfl)) ≫
        Q.map (K.map (C.ε.app x)) = κ.app.app x
    simp [← hnat, ← Functor.map_comp_assoc]
  right_inv L := by
    rcases L with ⟨L, hL⟩
    apply Subtype.ext
    have hobj : ∀ Y : Comonad.Coalgebra C,
        (genDistLawOfEMLift L hL).liftEM.obj Y = L.obj Y := fun Y ↦ by
      refine coalgebra_eq_of_eq (liftEM_obj_A_eq hL Y).symm ?_
      let aHom : Y ⟶ C.cofree.obj Y.A := { f := Y.a, h := Y.coassoc.symm }
      have ha := liftEMStruct_naturality L hL aHom
      dsimp only [aHom, Comonad.cofree_obj_A] at ha
      have hβ : liftEMStruct L hL Y =
          K.map Y.a ≫ liftEMStruct L hL (C.cofree.obj Y.A) ≫ Q.map (K.map (C.ε.app Y.A)) := by
        have ha' := ha =≫ Q.map (K.map (C.ε.app Y.A))
        simp only [Category.assoc, ← Functor.map_comp, Y.counit, Functor.map_id,
          Category.comp_id] at ha'
        exact ha'
      dsimp only [GenDistLaw.liftEM_obj_a, genDistLawOfEMLift]
      rw [← hβ]
      unfold liftEMStruct
      simp [Category.assoc]
    refine Functor.ext hobj (fun Y Z f ↦ ?_)
    apply Comonad.Coalgebra.Hom.ext
    simp only [Comonad.Coalgebra.comp_f, GenDistLaw.liftEM_map_f, coalgebra_eqToHom_f]
    rw [liftEM_map_f_eq hL f]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    erw [eqToHom_refl, eqToHom_refl]
    simp

/-! ### Induced distributive law and Eilenberg-Moore lifting for split colax coalgebras -/

namespace ColaxCoalgebra

variable (c : ColaxCoalgebra.{u})

/-- Generalized distributive law $\kappa : K C \Rightarrow Q K$ with components
$\kappa_X = \varepsilon_{K(X)} \circ K(\varrho_X)$ induced by a split colax $\mathscr{D}$-coalgebra.
-/
@[expose] noncomputable def splitKappa (hs : c.IsSplit) :
    GenDistLaw c.codComonad c.domComonad c.kleisliRight where
  app :=
    { app := fun X ↦
        c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X)
      naturality := fun X Y f ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, codComonad_toFunctor, domComonad_toFunctor]
        have hnat1 := c.codUnit.naturality f
        have hnat2 := c.epsilon.naturality (c.kleisliRight.map f)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2
        rw [← Functor.map_comp_assoc, hnat1, Functor.map_comp_assoc, hnat2, Category.assoc] }
  counit_compat X := by
    change (c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X)) ≫
        c.domCounit.app (c.kleisliRight.obj X) = c.kleisliRight.map (c.codCounit.app X)
    rw [Category.assoc]
    exact hs.split_zeta X
  comul_compat X := by
    change (c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X)) ≫
        c.theta011.app (c.kleisliRight.obj X) =
      c.kleisliRight.map (c.theta100.app X) ≫
        (c.kleisliRight.map (c.codUnit.app (c.codEndo.obj X)) ≫
          c.epsilon.app (c.kleisliRight.obj (c.codEndo.obj X))) ≫
        c.domComonadEndo.map
          (c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X))
    have hnat1 := c.theta110.naturality (c.codUnit.app X)
    have hnat2 := c.codUnit.naturality (c.codUnit.app X)
    have hnat3 := c.epsilon.naturality (c.kleisliRight.map (c.codUnit.app X))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2 hnat3
    calc
      (c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X)) ≫
          c.theta011.app (c.kleisliRight.obj X)
        = c.kleisliRight.map (c.codUnit.app X) ≫
            c.theta111.app (c.obj.functor.obj (c.kleisliRight.obj X)) ≫
            c.domComonadEndo.map (c.epsilon.app (c.kleisliRight.obj X)) := by
          rw [Category.assoc, ← c.thetaAcompeq4 (c.kleisliRight.obj X)]
      _ = (c.kleisliRight.map (c.codUnit.app X) ≫
            c.theta110.app (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
            c.kleisliRight.map (c.codUnit.app (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
            c.epsilon.app (c.kleisliRight.obj (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
            c.domComonadEndo.map (c.epsilon.app (c.kleisliRight.obj X)) := by
          rw [← c.theta1eq4 (c.obj.functor.obj (c.kleisliRight.obj X))]
          simp only [Category.assoc]
      _ = c.kleisliRight.map (c.theta100.app X) ≫
            c.kleisliRight.map
              (c.codEndo.map (c.codUnit.app X) ≫
                c.codUnit.app (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
            c.epsilon.app (c.kleisliRight.obj (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
            c.domComonadEndo.map (c.epsilon.app (c.kleisliRight.obj X)) := by
          rw [hnat1, ← hs.split_rho X, Functor.map_comp_assoc]
          simp only [Category.assoc]
      _ = c.kleisliRight.map (c.theta100.app X) ≫
            (c.kleisliRight.map (c.codUnit.app (c.codEndo.obj X)) ≫
              c.epsilon.app (c.kleisliRight.obj (c.codEndo.obj X))) ≫
            c.domComonadEndo.map
              (c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X)) := by
          rw [hnat2, Functor.map_comp_assoc, Category.assoc,
            ← Category.assoc (c.kleisliRight.map (c.obj.functor.map _)), hnat3, Functor.map_comp]
          simp only [Category.assoc]

@[simp] lemma splitKappa_app (hs : c.IsSplit) (X : c.obj.cod) :
    (c.splitKappa hs).app.app X =
      c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X) := rfl

/-- The $3 \times 3$ base diagram in $\mathscr{A}$ establishing coassociativity of the lifted
coalgebra structure $\varepsilon_{K(X)} \circ K(\varrho_X) \circ K(x)$. -/
theorem emLiftK_base_coassoc (hs : c.IsSplit) (Y : Comonad.Coalgebra c.codComonad) :
    let x : Y.A ⟶ c.codEndo.obj Y.A := Y.a
    let kstr :=
      c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
        c.epsilon.app (c.kleisliRight.obj Y.A)
    kstr ≫ c.theta011.app (c.kleisliRight.obj Y.A) = kstr ≫ c.domComonadEndo.map kstr := by
  intro x kstr
  have hx : x ≫ c.theta100.app Y.A = x ≫ c.codEndo.map x := Y.coassoc
  have hnat1 := c.theta110.naturality (c.codUnit.app Y.A)
  have hnat2 := c.codUnit.naturality (c.codUnit.app Y.A)
  have hnat3 := c.codUnit.naturality x
  have hnat4 := c.epsilon.naturality (c.epsilon.app (c.kleisliRight.obj Y.A))
  have hnat5 := c.epsilon.naturality (c.kleisliRight.map (c.codUnit.app Y.A))
  have hnat6 := c.epsilon.naturality (c.kleisliRight.map x)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2 hnat3 hnat4 hnat5 hnat6
  dsimp only [kstr]
  calc
    (c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
        c.epsilon.app (c.kleisliRight.obj Y.A)) ≫ c.theta011.app (c.kleisliRight.obj Y.A)
      = c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
          (c.epsilon.app (c.kleisliRight.obj Y.A) ≫ c.theta010.app (c.kleisliRight.obj Y.A)) ≫
          c.kleisliRight.map (c.domUnit.app (c.kleisliRight.obj Y.A)) ≫
          c.epsilon.app (c.domComonadEndo.obj (c.kleisliRight.obj Y.A)) := by
        rw [← c.theta0eq4 (c.kleisliRight.obj Y.A)]
        simp only [Category.assoc]
    _ = c.kleisliRight.map x ≫
          (c.kleisliRight.map (c.codUnit.app Y.A) ≫
            c.theta110.app (c.obj.functor.obj (c.kleisliRight.obj Y.A))) ≫
          c.kleisliRight.map
            (c.omega.app (c.kleisliRight.obj Y.A) ≫ c.domUnit.app (c.kleisliRight.obj Y.A)) ≫
          c.epsilon.app (c.domComonadEndo.obj (c.kleisliRight.obj Y.A)) := by
        rw [← c.thetaAcompeq2 (c.kleisliRight.obj Y.A), Functor.map_comp]
        simp only [Category.assoc]
    _ = c.kleisliRight.map (x ≫ c.theta100.app Y.A) ≫
          c.kleisliRight.map
            (c.codEndo.map (c.codUnit.app Y.A) ≫
              c.codUnit.app (c.obj.functor.obj (c.kleisliRight.obj Y.A))) ≫
          c.kleisliRight.map (c.obj.functor.map (c.epsilon.app (c.kleisliRight.obj Y.A))) ≫
          c.epsilon.app (c.domComonadEndo.obj (c.kleisliRight.obj Y.A)) := by
        rw [hnat1, ← hs.split_rho Y.A, ← c.eta_eps_eq_omega_chi (c.kleisliRight.obj Y.A)]
        simp only [Functor.map_comp, Category.assoc]
    _ = c.kleisliRight.map x ≫
          c.kleisliRight.map (c.codEndo.map x ≫ c.codUnit.app (c.codEndo.obj Y.A)) ≫
          (c.kleisliRight.map (c.obj.functor.map (c.kleisliRight.map (c.codUnit.app Y.A))) ≫
            c.epsilon.app (c.kleisliRight.obj (c.obj.functor.obj (c.kleisliRight.obj Y.A)))) ≫
          c.domComonadEndo.map (c.epsilon.app (c.kleisliRight.obj Y.A)) := by
        simp only [hx, hnat2, Functor.map_comp, Category.assoc]
        rw [hnat4]
    _ = (c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
          c.epsilon.app (c.kleisliRight.obj Y.A)) ≫
        c.domComonadEndo.map
          (c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
            c.epsilon.app (c.kleisliRight.obj Y.A)) := by
        simp only [hnat3, hnat5, Functor.map_comp, Category.assoc]
        rw [← Category.assoc (c.kleisliRight.map (c.obj.functor.map (c.kleisliRight.map x))),
          hnat6]
        simp only [Category.assoc]

/-- Explicit Eilenberg-Moore lifting $\widetilde{K}^G : \mathscr{X}^C \to \mathscr{A}^Q$ for a
split colax $\mathscr{D}$-coalgebra. -/
@[expose] noncomputable def emLiftK (hs : c.IsSplit) :
    Comonad.Coalgebra c.codComonad ⥤ Comonad.Coalgebra c.domComonad where
  obj Y :=
    { A := c.kleisliRight.obj Y.A
      a := c.kleisliRight.map Y.a ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
        c.epsilon.app (c.kleisliRight.obj Y.A)
      counit := by
        let x : Y.A ⟶ c.codEndo.obj Y.A := Y.a
        have hxc : x ≫ c.codCounit.app Y.A = 𝟙 Y.A := Y.counit
        change (c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
            c.epsilon.app (c.kleisliRight.obj Y.A)) ≫
            c.domCounit.app (c.kleisliRight.obj Y.A) = 𝟙 (c.kleisliRight.obj Y.A)
        rw [Category.assoc, Category.assoc, hs.split_zeta Y.A, ← Functor.map_comp, hxc,
          Functor.map_id]
      coassoc := c.emLiftK_base_coassoc hs Y }
  map {Y Z} f :=
    { f := c.kleisliRight.map f.f
      h := by
        let x : Y.A ⟶ c.codEndo.obj Y.A := Y.a
        let z : Z.A ⟶ c.codEndo.obj Z.A := Z.a
        have hfh : x ≫ c.codEndo.map f.f = f.f ≫ z := f.h
        have hnat1 := c.codUnit.naturality f.f
        have hnat2 := c.epsilon.naturality (c.kleisliRight.map f.f)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2
        change (c.kleisliRight.map x ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
            c.epsilon.app (c.kleisliRight.obj Y.A)) ≫
            c.domComonadEndo.map (c.kleisliRight.map f.f) =
          c.kleisliRight.map f.f ≫ c.kleisliRight.map z ≫ c.kleisliRight.map (c.codUnit.app Z.A) ≫
            c.epsilon.app (c.kleisliRight.obj Z.A)
        rw [Category.assoc, Category.assoc, ← hnat2,
          ← Functor.map_comp_assoc (c.kleisliRight) (c.codUnit.app Y.A), ← hnat1,
          Functor.map_comp_assoc, ← Functor.map_comp_assoc, hfh, Functor.map_comp_assoc] }

@[simp] lemma emLiftK_obj_A (hs : c.IsSplit) (Y : Comonad.Coalgebra c.codComonad) :
    ((c.emLiftK hs).obj Y).A = c.kleisliRight.obj Y.A := rfl

@[simp] lemma emLiftK_obj_a (hs : c.IsSplit) (Y : Comonad.Coalgebra c.codComonad) :
    ((c.emLiftK hs).obj Y).a =
      c.kleisliRight.map Y.a ≫ c.kleisliRight.map (c.codUnit.app Y.A) ≫
        c.epsilon.app (c.kleisliRight.obj Y.A) := rfl

@[simp] lemma emLiftK_map_f (hs : c.IsSplit) {Y Z : Comonad.Coalgebra c.codComonad} (f : Y ⟶ Z) :
    ((c.emLiftK hs).map f).f = c.kleisliRight.map f.f := rfl

/-- Strict commutation of `emLiftK hs` with the Eilenberg-Moore forgetful functors. -/
theorem emLiftK_forget (hs : c.IsSplit) :
    c.emLiftK hs ⋙ Comonad.forget c.domComonad =
      Comonad.forget c.codComonad ⋙ c.kleisliRight := rfl

/-- The explicit Eilenberg-Moore lifting `emLiftK hs` agrees with `(c.splitKappa hs).liftEM`. -/
theorem emLiftK_eq_splitKappa_liftEM (hs : c.IsSplit) :
    c.emLiftK hs = (c.splitKappa hs).liftEM := rfl

end ColaxCoalgebra

/-! ### Colax coalgebras from adjunctions, non-vacuity of `IsSplit`, and errata counterexamples -/

private lemma hom2_eq3 {G U : CatColaxSq.{u}} {f g h k : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {h₁ : g = h} {h₂ : f = k}
    (hbot : ∀ X : G.cod,
      α.bottom.app X ≫ eqToHom (congrArg (fun m ↦ m.bottom.obj X) h₁) ≫ β.bottom.app X =
        eqToHom (congrArg (fun m ↦ m.bottom.obj X) h₂))
    (htop : ∀ A : G.dom,
      α.top.app A ≫ eqToHom (congrArg (fun m ↦ m.top.obj A) h₁) ≫ β.top.app A =
        eqToHom (congrArg (fun m ↦ m.top.obj A) h₂)) :
    α ≫ eqToHom h₁ ≫ β = eqToHom h₂ := by
  cases h₁
  cases h₂
  refine Hom₂.ext_app (fun X ↦ ?_) (fun A ↦ ?_)
  · simpa using hbot X
  · simpa using htop A

private lemma hom2_eq5 {G U : CatColaxSq.{u}} {f g h k p q r s : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {γ₁ : p ⟶ q} {γ₂ : r ⟶ s}
    {h₁ : g = h} {h₂ : f = p} {h₃ : q = r} {h₄ : s = k}
    (hbot : ∀ X : G.cod,
      α.bottom.app X ≫ eqToHom (congrArg (fun m ↦ m.bottom.obj X) h₁) ≫ β.bottom.app X =
        eqToHom (congrArg (fun m ↦ m.bottom.obj X) h₂) ≫ γ₁.bottom.app X ≫
          eqToHom (congrArg (fun m ↦ m.bottom.obj X) h₃) ≫ γ₂.bottom.app X ≫
          eqToHom (congrArg (fun m ↦ m.bottom.obj X) h₄))
    (htop : ∀ A : G.dom,
      α.top.app A ≫ eqToHom (congrArg (fun m ↦ m.top.obj A) h₁) ≫ β.top.app A =
        eqToHom (congrArg (fun m ↦ m.top.obj A) h₂) ≫ γ₁.top.app A ≫
          eqToHom (congrArg (fun m ↦ m.top.obj A) h₃) ≫ γ₂.top.app A ≫
          eqToHom (congrArg (fun m ↦ m.top.obj A) h₄)) :
    α ≫ eqToHom h₁ ≫ β =
      eqToHom h₂ ≫ γ₁ ≫ eqToHom h₃ ≫ γ₂ ≫ eqToHom h₄ := by
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  refine Hom₂.ext_app (fun X ↦ ?_) (fun A ↦ ?_)
  · simpa using hbot X
  · simpa using htop A

private lemma catComma_eq3 {A B T : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} T]
    {L : A ⥤ T} {R : B ⥤ T} {x y z w : Cat.of (Comma L R)}
    {a : x ⟶ y} {b : z ⟶ w} {h₁ : y = z} {h₂ : x = w}
    (hl : catCommaLeft a ≫ eqToHom (congrArg Comma.left h₁) ≫ catCommaLeft b =
      eqToHom (congrArg Comma.left h₂))
    (hr : catCommaRight a ≫ eqToHom (congrArg Comma.right h₁) ≫ catCommaRight b =
      eqToHom (congrArg Comma.right h₂)) :
    a ≫ eqToHom h₁ ≫ b = eqToHom h₂ := by
  cases h₁
  cases h₂
  refine catCommaHom_ext ?_ ?_
  · simpa using hl
  · simpa using hr

private lemma catComma_eq5 {A B T : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} T]
    {L : A ⥤ T} {R : B ⥤ T} {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : Cat.of (Comma L R)}
    {a : x₁ ⟶ y₁} {b : y₂ ⟶ w₂} {c₁ : x₂ ⟶ z₁} {c₂ : z₂ ⟶ w₁}
    {h₁ : y₁ = y₂} {h₂ : x₁ = x₂} {h₃ : z₁ = z₂} {h₄ : w₁ = w₂}
    (hl : catCommaLeft a ≫ eqToHom (congrArg Comma.left h₁) ≫ catCommaLeft b =
      eqToHom (congrArg Comma.left h₂) ≫ catCommaLeft c₁ ≫
        eqToHom (congrArg Comma.left h₃) ≫ catCommaLeft c₂ ≫
        eqToHom (congrArg Comma.left h₄))
    (hr : catCommaRight a ≫ eqToHom (congrArg Comma.right h₁) ≫ catCommaRight b =
      eqToHom (congrArg Comma.right h₂) ≫ catCommaRight c₁ ≫
        eqToHom (congrArg Comma.right h₃) ≫ catCommaRight c₂ ≫
        eqToHom (congrArg Comma.right h₄)) :
    a ≫ eqToHom h₁ ≫ b = eqToHom h₂ ≫ c₁ ≫ eqToHom h₃ ≫ c₂ ≫ eqToHom h₄ := by
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  refine catCommaHom_ext ?_ ?_
  · simpa using hl
  · simpa using hr

private lemma eq3_of_defeq {C : Type*} [Category* C] {x y : C}
    {a : x ⟶ y} {b : y ⟶ x} {h₁ : y = y} {h₂ : x = x}
    (h : a ≫ b = 𝟙 x) : a ≫ eqToHom h₁ ≫ b = eqToHom h₂ := by
  simpa using h

private lemma eq5_of_defeq {C : Type*} [Category* C] {x y z w : C}
    {a : x ⟶ y} {b : y ⟶ w} {c₁ : x ⟶ z} {c₂ : z ⟶ w}
    {h₁ : y = y} {h₂ : x = x} {h₃ : z = z} {h₄ : w = w}
    (h : a ≫ b = c₁ ≫ c₂) :
    a ≫ eqToHom h₁ ≫ b = eqToHom h₂ ≫ c₁ ≫ eqToHom h₃ ≫ c₂ ≫ eqToHom h₄ := by
  simpa using h

/-- Any adjunction $K \dashv G$ between small categories induces a canonical split colax
$\mathscr{D}$-coalgebra on $G : \mathscr{A} \to \mathscr{X}$ with $C = \mathbf{1}_{\mathscr{X}}$,
$H = G$, $Q = K G$, $\varrho = \eta$, $\chi = \eta G$, $\omega = \mathbf{1}_G$,
$\varepsilon = \mathbf{1}_{K G}$, $\zeta^1 = \mathbf{1}$, and
$\zeta^0 = \varepsilon_{\mathrm{adj}}$. -/
@[expose] noncomputable def colaxCoalgebraOfAdjunction {A X : Cat.{u, u}} {K : X ⥤ A} {G : A ⥤ X}
    (adj : K ⊣ G) : ColaxCoalgebra.{u} :=
  let obj : CatColaxSq.{u} := { dom := A, cod := X, functor := G }
  let bot : X ⥤ Comma (𝟭 X) G :=
    { obj := fun x ↦ { left := x, right := K.obj x, hom := adj.unit.app x }
      map := fun {x y} f ↦ { left := f, right := K.map f, w := adj.unit.naturality f }
      map_id := fun _ ↦ CommaMorphism.ext rfl (K.map_id _)
      map_comp := fun _ _ ↦ CommaMorphism.ext rfl (K.map_comp _ _) }
  let coact : obj ⟶ commaComonadTwoFunctor.obj obj :=
    { top := G ⋙ bot, bottom := bot, natTrans := 𝟙 (G ⋙ bot) }
  let counitCell : coact ≫ counitTrans.app obj ⟶ 𝟙 obj :=
    { bottom := 𝟙 (𝟭 X)
      top := adj.counit
      w := fun a ↦ by
        change (𝟙 (G.obj a) ≫ adj.unit.app (G.obj a)) ≫ G.map (adj.counit.app a) =
          𝟙 (G.obj a) ≫ 𝟙 (G.obj a)
        simp [adj.right_triangle_components a] }
  let comulBotApp (x : X) :
      (coact ≫ comulTrans.app obj).bottom.obj x ⟶
        (coact ≫ commaComonadTwoFunctor.map coact).bottom.obj x :=
    { left := 𝟙 (bot.obj x)
      right :=
        { left := adj.unit.app x
          right := K.map (adj.unit.app x)
          w := adj.unit.naturality (adj.unit.app x) }
      w := by
        refine catCommaHom_ext ?_ ?_
        · change 𝟙 x ≫ adj.unit.app x ≫ 𝟙 (G.obj (K.obj x)) = 𝟙 x ≫ adj.unit.app x; simp
        · change 𝟙 (K.obj x) ≫ K.map (adj.unit.app x) ≫ 𝟙 (K.obj (G.obj (K.obj x))) =
            𝟙 (K.obj x) ≫ K.map (adj.unit.app x)
          simp }
  let comulBot :
      (coact ≫ comulTrans.app obj).bottom ⟶
        (coact ≫ commaComonadTwoFunctor.map coact).bottom :=
    { app := comulBotApp
      naturality := fun x y f ↦ by
        refine catCommaHom_ext (catCommaHom_ext ?_ ?_) (catCommaHom_ext ?_ ?_)
        · change f ≫ 𝟙 y = 𝟙 x ≫ f; simp
        · change K.map f ≫ 𝟙 (K.obj y) = 𝟙 (K.obj x) ≫ K.map f; simp
        · change f ≫ adj.unit.app y = adj.unit.app x ≫ G.map (K.map f)
          exact adj.unit.naturality f
        · change K.map f ≫ K.map (adj.unit.app y) =
            K.map (adj.unit.app x) ≫ K.map (G.map (K.map f))
          rw [← K.map_comp, ← K.map_comp]
          exact congrArg K.map (adj.unit.naturality f) }
  let comulCell : coact ≫ comulTrans.app obj ⟶ coact ≫ commaComonadTwoFunctor.map coact :=
    { bottom := comulBot
      top := Functor.whiskerLeft G comulBot
      w := fun a ↦ by
        simp only [comp_natTrans_app, comulTrans_app, NatTrans.id_app, Functor.id_map]
        change ((unitTrans.app _).toFunctor.map (𝟙 _) ≫ 𝟙 _) ≫ comulBot.app (G.obj a) =
          comulBot.app (G.obj a) ≫ ((commaMap coact).toCatHom.toFunctor.map (𝟙 _) ≫ 𝟙 _)
        simp }
  { obj := obj
    coact := coact
    counitCell := counitCell
    comulCell := comulCell
    left_identity := by
      refine hom2_eq3 (fun x ↦ ?_) (fun a ↦ ?_)
      · refine catComma_eq3 (eq3_of_defeq ?_) (eq3_of_defeq ?_)
        · let x' : X := x
          change 𝟙 x' ≫ 𝟙 x' = 𝟙 x'; simp
        · let x' : X := x
          change 𝟙 (K.obj x') ≫ K.map (𝟙 x') = 𝟙 (K.obj x'); simp
      · refine catComma_eq3 (eq3_of_defeq ?_) (eq3_of_defeq ?_)
        · let a' : A := a
          change adj.unit.app (G.obj a') ≫ G.map (adj.counit.app a') = 𝟙 (G.obj a')
          exact adj.right_triangle_components a'
        · let a' : A := a
          change K.map (adj.unit.app (G.obj a')) ≫ K.map (G.map (adj.counit.app a')) =
            𝟙 (K.obj (G.obj a'))
          rw [← K.map_comp, adj.right_triangle_components a']
          exact K.map_id (G.obj a')
    right_identity := by
      refine hom2_eq3 (fun x ↦ ?_) (fun a ↦ ?_)
      · refine catComma_eq3 (eq3_of_defeq ?_) (eq3_of_defeq ?_)
        · let x' : X := x
          change 𝟙 x' ≫ 𝟙 x' = 𝟙 x'; simp
        · let x' : X := x
          change K.map (adj.unit.app x') ≫ adj.counit.app (K.obj x') = 𝟙 (K.obj x')
          exact adj.left_triangle_components x'
      · refine catComma_eq3 (eq3_of_defeq ?_) (eq3_of_defeq ?_)
        · let a' : A := a
          change 𝟙 (G.obj a') ≫ 𝟙 (G.obj a') = 𝟙 (G.obj a'); simp
        · let a' : A := a
          change K.map (adj.unit.app (G.obj a')) ≫ adj.counit.app (K.obj (G.obj a')) =
            𝟙 (K.obj (G.obj a'))
          exact adj.left_triangle_components (G.obj a')
    coassoc := by
      refine hom2_eq5 (fun x ↦ ?_) (fun a ↦ ?_)
      · let x' : X := x
        refine catComma_eq5
          (catComma_eq5 (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_))
            (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_)))
          (catComma_eq5 (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_))
            (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_)))
        · change 𝟙 x' ≫ 𝟙 x' = 𝟙 x' ≫ 𝟙 x'; rfl
        · change 𝟙 (K.obj x') ≫ 𝟙 (K.obj x') = 𝟙 (K.obj x') ≫ K.map (𝟙 x'); simp
        · change 𝟙 x' ≫ adj.unit.app x' = adj.unit.app x' ≫ G.map (𝟙 (K.obj x')); simp
        · change 𝟙 (K.obj x') ≫ K.map (adj.unit.app x') =
            K.map (adj.unit.app x') ≫ K.map (G.map (𝟙 (K.obj x')))
          simp
        · change adj.unit.app x' ≫ 𝟙 (G.obj (K.obj x')) = 𝟙 x' ≫ adj.unit.app x'; simp
        · change K.map (adj.unit.app x') ≫ 𝟙 (K.obj (G.obj (K.obj x'))) =
            𝟙 (K.obj x') ≫ K.map (adj.unit.app x')
          simp
        · change adj.unit.app x' ≫ adj.unit.app (G.obj (K.obj x')) =
            adj.unit.app x' ≫ G.map (K.map (adj.unit.app x'))
          exact adj.unit.naturality (adj.unit.app x')
        · change K.map (adj.unit.app x') ≫ K.map (adj.unit.app (G.obj (K.obj x'))) =
            K.map (adj.unit.app x') ≫ K.map (G.map (K.map (adj.unit.app x')))
          rw [← K.map_comp, ← K.map_comp]
          exact congrArg K.map (adj.unit.naturality (adj.unit.app x'))
      · let x' : X := G.obj a
        refine catComma_eq5
          (catComma_eq5 (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_))
            (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_)))
          (catComma_eq5 (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_))
            (catComma_eq5 (eq5_of_defeq ?_) (eq5_of_defeq ?_)))
        · change 𝟙 x' ≫ 𝟙 x' = 𝟙 x' ≫ 𝟙 x'; rfl
        · change 𝟙 (K.obj x') ≫ 𝟙 (K.obj x') = 𝟙 (K.obj x') ≫ K.map (𝟙 x'); simp
        · change 𝟙 x' ≫ adj.unit.app x' = adj.unit.app x' ≫ G.map (𝟙 (K.obj x')); simp
        · change 𝟙 (K.obj x') ≫ K.map (adj.unit.app x') =
            K.map (adj.unit.app x') ≫ K.map (G.map (𝟙 (K.obj x')))
          simp
        · change adj.unit.app x' ≫ 𝟙 (G.obj (K.obj x')) = 𝟙 x' ≫ adj.unit.app x'; simp
        · change K.map (adj.unit.app x') ≫ 𝟙 (K.obj (G.obj (K.obj x'))) =
            𝟙 (K.obj x') ≫ K.map (adj.unit.app x')
          simp
        · change adj.unit.app x' ≫ adj.unit.app (G.obj (K.obj x')) =
            adj.unit.app x' ≫ G.map (K.map (adj.unit.app x'))
          exact adj.unit.naturality (adj.unit.app x')
        · change K.map (adj.unit.app x') ≫ K.map (adj.unit.app (G.obj (K.obj x'))) =
            K.map (adj.unit.app x') ≫ K.map (G.map (K.map (adj.unit.app x')))
          rw [← K.map_comp, ← K.map_comp]
          exact congrArg K.map (adj.unit.naturality (adj.unit.app x')) }

@[simp] lemma colaxCoalgebraOfAdjunction_cod {A X : Cat.{u, u}} {K : X ⥤ A} {G : A ⥤ X}
    (adj : K ⊣ G) : (colaxCoalgebraOfAdjunction adj).obj.cod = X := rfl

@[simp] lemma colaxCoalgebraOfAdjunction_dom {A X : Cat.{u, u}} {K : X ⥤ A} {G : A ⥤ X}
    (adj : K ⊣ G) : (colaxCoalgebraOfAdjunction adj).obj.dom = A := rfl

@[simp] lemma colaxCoalgebraOfAdjunction_codEndo_obj {A X : Cat.{u, u}} {K : X ⥤ A} {G : A ⥤ X}
    (adj : K ⊣ G) (x : X) : (colaxCoalgebraOfAdjunction adj).codEndo.obj x = x := rfl

@[simp] lemma colaxCoalgebraOfAdjunction_kleisliRight_obj {A X : Cat.{u, u}} {K : X ⥤ A}
    {G : A ⥤ X} (adj : K ⊣ G) (x : X) :
    (colaxCoalgebraOfAdjunction adj).kleisliRight.obj x = K.obj x := rfl

@[simp] lemma colaxCoalgebraOfAdjunction_domEndo_obj {A X : Cat.{u, u}} {K : X ⥤ A} {G : A ⥤ X}
    (adj : K ⊣ G) (a : A) : (colaxCoalgebraOfAdjunction adj).domEndo.obj a = G.obj a := rfl

@[simp] lemma colaxCoalgebraOfAdjunction_domComonadEndo_obj {A X : Cat.{u, u}} {K : X ⥤ A}
    {G : A ⥤ X} (adj : K ⊣ G) (a : A) :
    (colaxCoalgebraOfAdjunction adj).domComonadEndo.obj a = K.obj (G.obj a) := rfl

/-- Every colax $\mathscr{D}$-coalgebra arising from an adjunction $K \dashv G$ is split,
witnessing non-vacuity of `ColaxCoalgebra.IsSplit` on genuinely nontrivial coalgebras. -/
theorem colaxCoalgebraOfAdjunction_isSplit {A X : Cat.{u, u}} {K : X ⥤ A} {G : A ⥤ X}
    (adj : K ⊣ G) : (colaxCoalgebraOfAdjunction adj).IsSplit where
  split_rho x := by
    let x' : X := x
    change K.map (𝟙 x') = 𝟙 (K.obj x')
    exact K.map_id x'
  split_zeta x := by
    let x' : X := x
    change K.map (adj.unit.app x') ≫ 𝟙 ((G ⋙ K).obj (K.obj x')) ≫ adj.counit.app (K.obj x') =
      K.map (𝟙 x')
    simp [adj.left_triangle_components x']

/-! #### Concrete finite-set adjunction counterexample for `KKleisliliftingprop` and
`HKleisliliftingprop` -/

private structure SmallFin : Type 0 where
  n : ℕ

private instance instSmallCategorySmallFin : SmallCategory SmallFin where
  Hom a b := Fin a.n → Fin b.n
  id _ := id
  comp f g := g ∘ f

private def finSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨n + i.1, by omega⟩
  invFun j := if h : j.1 < n then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - n, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr i => by
      have h : ¬ n + i.1 < n := by omega
      simp [h]
  right_inv j := by
    by_cases h : j.1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

private def finProdEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) where
  toFun p :=
    ⟨p.1.1 * n + p.2.1, by
      have h1 : p.1.1 + 1 ≤ n := p.1.2
      have h2 : p.1.1 * n + n = (p.1.1 + 1) * n := by rw [Nat.succ_mul]
      have h3 : (p.1.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
      have h4 : p.1.1 * n + p.2.1 < p.1.1 * n + n := Nat.add_lt_add_left p.2.2 _
      omega⟩
  invFun k :=
    if hn : 0 < n then (⟨k.1 / n, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % n, Nat.mod_lt _ hn⟩)
    else Fin.elim0 (by
      have h0 : n = 0 := by omega
      subst h0
      simpa using k)
  left_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.2
    simp only [hn, ↓reduceDIte]
    ext <;> dsimp only
    · rw [Nat.mul_comm p.1.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    · rw [Nat.mul_comm p.1.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by
    have hn : 0 < n := by
      by_contra h
      have h0 : n = 0 := by omega
      subst h0
      exact Nat.not_lt_zero _ k.2
    simp only [hn, ↓reduceDIte]; apply Fin.ext
    simpa [Nat.mul_comm] using Nat.div_add_mod k.1 n

private noncomputable def smallFinDouble : SmallFin ⥤ SmallFin where
  obj a := ⟨a.n + a.n⟩
  map f := finSumEquiv _ ∘ Sum.map f f ∘ (finSumEquiv _).symm
  map_id a := by
    funext i
    change finSumEquiv a.n (Sum.map id id ((finSumEquiv a.n).symm i)) = i
    cases h : (finSumEquiv a.n).symm i <;> simpa [h] using (finSumEquiv a.n).apply_symm_apply i
  map_comp {a b c} f g := by
    funext i
    change finSumEquiv c.n (Sum.map (g ∘ f) (g ∘ f) ((finSumEquiv a.n).symm i)) =
      finSumEquiv c.n (Sum.map g g ((finSumEquiv b.n).symm
        (finSumEquiv b.n (Sum.map f f ((finSumEquiv a.n).symm i)))))
    rw [(finSumEquiv b.n).symm_apply_apply]; cases (finSumEquiv a.n).symm i <;> rfl

private noncomputable def smallFinSquare : SmallFin ⥤ SmallFin where
  obj a := ⟨a.n * a.n⟩
  map f := finProdEquiv _ ∘ Prod.map f f ∘ (finProdEquiv _).symm
  map_id a := by
    funext i
    change finProdEquiv a.n (Prod.map id id ((finProdEquiv a.n).symm i)) = i
    exact (finProdEquiv a.n).apply_symm_apply i
  map_comp {a b c} f g := by
    funext i
    change finProdEquiv c.n (Prod.map (g ∘ f) (g ∘ f) ((finProdEquiv a.n).symm i)) =
      finProdEquiv c.n (Prod.map g g ((finProdEquiv b.n).symm
        (finProdEquiv b.n (Prod.map f f ((finProdEquiv a.n).symm i)))))
    rw [(finProdEquiv b.n).symm_apply_apply]; rfl

private noncomputable def smallFinAdj :
    (smallFinDouble : (Cat.of SmallFin : Type 0) ⥤ (Cat.of SmallFin : Type 0)) ⊣
      smallFinSquare where
  unit :=
    { app := fun a i ↦ finProdEquiv (a.n + a.n)
        (finSumEquiv a.n (Sum.inl i), finSumEquiv a.n (Sum.inr i))
      naturality := fun a b f ↦ by
        funext i
        change finProdEquiv (b.n + b.n)
            (finSumEquiv b.n (Sum.inl (f i)), finSumEquiv b.n (Sum.inr (f i))) =
          finProdEquiv (b.n + b.n) (Prod.map
            (finSumEquiv b.n ∘ Sum.map f f ∘ (finSumEquiv a.n).symm)
            (finSumEquiv b.n ∘ Sum.map f f ∘ (finSumEquiv a.n).symm)
            ((finProdEquiv (a.n + a.n)).symm (finProdEquiv (a.n + a.n)
              (finSumEquiv a.n (Sum.inl i), finSumEquiv a.n (Sum.inr i)))))
        simp [Function.comp_def] }
  counit :=
    { app := fun a j ↦
        Sum.elim (fun p ↦ ((finProdEquiv a.n).symm p).1)
          (fun p ↦ ((finProdEquiv a.n).symm p).2) ((finSumEquiv (a.n * a.n)).symm j)
      naturality := fun a b f ↦ by
        funext j
        change Sum.elim (fun p ↦ ((finProdEquiv b.n).symm p).1)
            (fun p ↦ ((finProdEquiv b.n).symm p).2)
            ((finSumEquiv (b.n * b.n)).symm (finSumEquiv (b.n * b.n)
              (Sum.map (finProdEquiv b.n ∘ Prod.map f f ∘ (finProdEquiv a.n).symm)
                (finProdEquiv b.n ∘ Prod.map f f ∘ (finProdEquiv a.n).symm)
                ((finSumEquiv (a.n * a.n)).symm j)))) =
          f (Sum.elim (fun p ↦ ((finProdEquiv a.n).symm p).1)
            (fun p ↦ ((finProdEquiv a.n).symm p).2) ((finSumEquiv (a.n * a.n)).symm j))
        rw [(finSumEquiv (b.n * b.n)).symm_apply_apply]
        cases (finSumEquiv (a.n * a.n)).symm j <;> simp [Function.comp_def] }
  left_triangle_components a := by
    funext j
    change Sum.elim (fun p ↦ ((finProdEquiv (a.n + a.n)).symm p).1)
        (fun p ↦ ((finProdEquiv (a.n + a.n)).symm p).2)
        ((finSumEquiv ((a.n + a.n) * (a.n + a.n))).symm
          (finSumEquiv ((a.n + a.n) * (a.n + a.n))
            (Sum.map
              (fun i ↦ finProdEquiv (a.n + a.n)
                (finSumEquiv a.n (Sum.inl i), finSumEquiv a.n (Sum.inr i)))
              (fun i ↦ finProdEquiv (a.n + a.n)
                (finSumEquiv a.n (Sum.inl i), finSumEquiv a.n (Sum.inr i)))
              ((finSumEquiv a.n).symm j)))) = j
    rw [(finSumEquiv ((a.n + a.n) * (a.n + a.n))).symm_apply_apply]
    cases h : (finSumEquiv a.n).symm j with
    | inl i =>
      have hj := (finSumEquiv a.n).apply_symm_apply j; rw [h] at hj; simpa using hj
    | inr i =>
      have hj := (finSumEquiv a.n).apply_symm_apply j; rw [h] at hj; simpa using hj
  right_triangle_components a := by
    funext k
    change finProdEquiv a.n (Prod.map
      (fun j ↦ Sum.elim (fun p ↦ ((finProdEquiv a.n).symm p).1)
        (fun p ↦ ((finProdEquiv a.n).symm p).2) ((finSumEquiv (a.n * a.n)).symm j))
      (fun j ↦ Sum.elim (fun p ↦ ((finProdEquiv a.n).symm p).1)
        (fun p ↦ ((finProdEquiv a.n).symm p).2) ((finSumEquiv (a.n * a.n)).symm j))
      ((finProdEquiv (a.n * a.n + a.n * a.n)).symm (finProdEquiv (a.n * a.n + a.n * a.n)
        (finSumEquiv (a.n * a.n) (Sum.inl k), finSumEquiv (a.n * a.n) (Sum.inr k))))) = k
    dsimp only [Prod.map]
    rw [(finProdEquiv (a.n * a.n + a.n * a.n)).symm_apply_apply,
      (finSumEquiv (a.n * a.n)).symm_apply_apply,
      (finSumEquiv (a.n * a.n)).symm_apply_apply]
    exact (finProdEquiv a.n).apply_symm_apply k

private noncomputable def smallFinColaxCoalgebra : ColaxCoalgebra.{0} :=
  colaxCoalgebraOfAdjunction (A := Cat.of SmallFin) (X := Cat.of SmallFin) smallFinAdj

private lemma not_fin8_iso_fin2 (e : (⟨8⟩ : SmallFin) ≅ (⟨2⟩ : SmallFin)) : False := by
  have hinj : Function.Injective e.hom := fun x y hxy ↦ by
    have hx : e.inv (e.hom x) = x := congrFun e.hom_inv_id x
    have hy : e.inv (e.hom y) = y := congrFun e.hom_inv_id y
    rw [← hx, ← hy, hxy]
  have h0 : (e.hom 0).1 < 2 := (e.hom 0).2
  have h1 : (e.hom 1).1 < 2 := (e.hom 1).2
  have h2 : (e.hom 2).1 < 2 := (e.hom 2).2
  have hv01 : (e.hom 0).1 ≠ (e.hom 1).1 := fun h ↦ absurd (hinj (Fin.ext h)) (by decide)
  have hv02 : (e.hom 0).1 ≠ (e.hom 2).1 := fun h ↦ absurd (hinj (Fin.ext h)) (by decide)
  have hv12 : (e.hom 1).1 ≠ (e.hom 2).1 := fun h ↦ absurd (hinj (Fin.ext h)) (by decide)
  omega

private lemma not_fin1_iso_fin4 (e : (⟨1⟩ : SmallFin) ≅ (⟨4⟩ : SmallFin)) : False := by
  have h0 : (e.inv 0).1 < 1 := (e.inv 0).2
  have h1 : (e.inv 1).1 < 1 := (e.inv 1).2
  have h := congrArg e.hom (Fin.ext (by omega) : e.inv 0 = e.inv 1)
  have hl : e.hom (e.inv 0) = 0 := congrFun e.inv_hom_id 0
  have hr : e.hom (e.inv 1) = 1 := congrFun e.inv_hom_id 1
  rw [hl, hr] at h; exact absurd h (by decide)

/-- Counterexample to the co-Kleisli lifting square with forgetful functors $U_C, U_Q$: there
exists a split colax $\mathscr{D}$-coalgebra `c` for which $\widetilde{K} \ggg U_Q$ is not
naturally isomorphic to $U_C \ggg K$ (at $X = 1$, $Q(K(1))$ has cardinality $8$ while $K(C(1))$
has cardinality $2$). -/
theorem exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli :
    ∃ c : ColaxCoalgebra.{0}, c.IsSplit ∧
      IsEmpty
        (c.kleisliLiftK ⋙ Cokleisli.Adjunction.fromCokleisli c.domComonad ≅
          Cokleisli.Adjunction.fromCokleisli c.codComonad ⋙ c.kleisliRight) := by
  refine ⟨smallFinColaxCoalgebra,
    colaxCoalgebraOfAdjunction_isSplit (A := Cat.of SmallFin) (X := Cat.of SmallFin) smallFinAdj,
    ⟨fun α ↦ ?_⟩⟩
  exact not_fin8_iso_fin2 (α.app (Cokleisli.mk smallFinColaxCoalgebra.codComonad ⟨1⟩))

/-- Direct corollary of `exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli`: the strict functor
equality $U_Q \circ \widetilde{K} = K \circ U_C$ fails for a split colax $\mathscr{D}$-coalgebra.
-/
theorem exists_colaxCoalgebra_kleisliLiftK_fromCokleisli_ne :
    ∃ c : ColaxCoalgebra.{0}, c.IsSplit ∧
      c.kleisliLiftK ⋙ Cokleisli.Adjunction.fromCokleisli c.domComonad ≠
        Cokleisli.Adjunction.fromCokleisli c.codComonad ⋙ c.kleisliRight := by
  rcases exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli with ⟨c, hs, hempty⟩
  exact ⟨c, hs, fun h ↦ hempty.false (eqToIso h)⟩

/-- Counterexample to the co-Kleisli lifting square for $H$ with forgetful functors $U_Q, U_C$:
there exists a split colax $\mathscr{D}$-coalgebra `c` for which $\widetilde{H} \ggg U_C$ is not
naturally isomorphic to $U_Q \ggg H$ (at $A = 1$, $C(H(1))$ has cardinality $1$ while $H(Q(1))$
has cardinality $4$). -/
theorem exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli :
    ∃ c : ColaxCoalgebra.{0}, c.IsSplit ∧
      IsEmpty
        (c.kleisliLiftH ⋙ Cokleisli.Adjunction.fromCokleisli c.codComonad ≅
          Cokleisli.Adjunction.fromCokleisli c.domComonad ⋙ c.domEndo) := by
  refine ⟨smallFinColaxCoalgebra,
    colaxCoalgebraOfAdjunction_isSplit (A := Cat.of SmallFin) (X := Cat.of SmallFin) smallFinAdj,
    ⟨fun α ↦ ?_⟩⟩
  exact not_fin1_iso_fin4 (α.app (Cokleisli.mk smallFinColaxCoalgebra.domComonad ⟨1⟩))

/-- Direct corollary of `exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli`: the strict functor
equality $U_C \circ \widetilde{H} = H \circ U_Q$ fails for a split colax $\mathscr{D}$-coalgebra.
-/
theorem exists_colaxCoalgebra_kleisliLiftH_fromCokleisli_ne :
    ∃ c : ColaxCoalgebra.{0}, c.IsSplit ∧
      c.kleisliLiftH ⋙ Cokleisli.Adjunction.fromCokleisli c.codComonad ≠
        Cokleisli.Adjunction.fromCokleisli c.domComonad ⋙ c.domEndo := by
  rcases exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli with ⟨c, hs, hempty⟩
  exact ⟨c, hs, fun h ↦ hempty.false (eqToIso h)⟩

end Papers.arxiv_2505_00682
