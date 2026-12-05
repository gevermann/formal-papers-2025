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

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Category.Preorder
public import Papers.arxiv_2505_00682.CoalgebraComponents

/-!
# Strictly Normal Colax D-Coalgebras and Morita Analysis

This module formalizes the first part of Section 3 (*Normal colax coalgebras*) of Igor Baković,
*"Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"* (`arXiv:2505.00682`,
`TACCO2.tex`, lines 2066–2267):

1. Strictly normal colax $\mathscr{D}$-coalgebras (`ColaxCoalgebra.IsStrictlyNormal`) and all
   derived component identities (`\label{normalcoh}`–`\label{normalthetaA010}`), including the
   adjunction $K \dashv G$ (`StrictNormalData.leftAdj`), invertibility of its counit
   (`StrictNormalData.counit_isIso`), and $\omega : G \cong H$ (`StrictNormalData.funIso`).
2. Characterization theorems (`strictnormalcolaxcoalgebra_iff`,
   `strictnormalcolaxcoalgebra_iff_leftAdj_isIso_counit`,
   `strictnormalcolaxcoalgebra_iff_fullyFaithfulRightAdj`): $G : \mathscr{A} \to \mathscr{X}$
   admits a strictly normal colax $\mathscr{D}$-coalgebra structure iff it admits
   `StrictNormalData G`, equivalently iff $G$ is a fully faithful right adjoint.
3. Counterexamples and sharp repair for the Morita / ambiadjunction examples
   (`moritaCounterexample_not_leftAdj`, `frobeniusCounterexample_no_strictlyNormal`,
   `StrictNormalData.ambiadjunction_of_isIso_unit`, `StrictNormalData.frobenius_of_isIso_unit`).

## Main declarations

- `Papers.arxiv_2505_00682.ColaxCoalgebra.IsStrictlyNormal`: strictly normal coalgebras.
- `Papers.arxiv_2505_00682.StrictNormalData`: reduced prism data characterizing strict normality.
- `Papers.arxiv_2505_00682.strictnormalcolaxcoalgebra_iff`,
  `Papers.arxiv_2505_00682.strictnormalcolaxcoalgebra_iff_leftAdj_isIso_counit`,
  `Papers.arxiv_2505_00682.strictnormalcolaxcoalgebra_iff_fullyFaithfulRightAdj`.
- `Papers.arxiv_2505_00682.moritaCounterexample_not_leftAdj`,
  `Papers.arxiv_2505_00682.frobeniusCounterexample_no_strictlyNormal`,
  `Papers.arxiv_2505_00682.StrictNormalData.ambiadjunction_of_isIso_unit`,
  `Papers.arxiv_2505_00682.StrictNormalData.frobenius_of_isIso_unit`.

## Source correspondence

- Section 3 (`TACCO2.tex`, lines 2066–2267):
  - `\label{normalcoh}`–`\label{normalthetaA010}`: `StrictNormalData`,
    `ColaxCoalgebra.toStrictNormalData`
  - `\label{strictnormalcolaxcoalgebra}`: `strictnormalcolaxcoalgebra_iff`,
    `strictnormalcolaxcoalgebra_iff_leftAdj_isIso_counit`,
    `strictnormalcolaxcoalgebra_iff_fullyFaithfulRightAdj`,
    `StrictNormalData.prism1_top`, `StrictNormalData.prism2_top`
  - `\label{Morita}`, `\label{Morita2}`: `moritaCounterexample_not_leftAdj`,
    `frobeniusCounterexample_no_strictlyNormal`, `StrictNormalData.ambiadjunction_of_isIso_unit`,
    `StrictNormalData.frobenius_of_isIso_unit`

## Formalization Notes

Examples `\label{Morita}` and `\label{Morita2}` (`TACCO2.tex`, lines 2258–2267) claim that taking
$G = H$, $\omega = \chi = \mathbf{1}_G$ (or mutually inverse $\omega, \chi$) in a strictly
normal colax $\mathscr{D}$-coalgebra produces an adjoint triple $G \dashv K \dashv G$ (or
$H \dashv K \dashv G$). Strict normality actually characterizes fully faithful right adjoints
($K \dashv G$ with invertible counit $\varepsilon$); `moritaCounterexample` ($\mathbf{1} \to
\mathbf{2}$, $\star \mapsto \mathrm{true}$) refutes $G \dashv K$, while
`frobeniusCounterexample` shows a Frobenius functor need not admit any strictly normal colax
$\mathscr{D}$-coalgebra structure. Assuming `IsIso d.ϱ` repairs both examples
(`StrictNormalData.ambiadjunction_of_isIso_unit`, `StrictNormalData.frobenius_of_isIso_unit`).

All proofs in this module use only standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_00682

open CategoryTheory CategoryTheory.Bicategory CatColaxSq

universe u

/-! ### Part A: Strictly normal colax D-coalgebras -/

namespace ColaxCoalgebra

/-- A colax $\mathscr{D}$-coalgebra is strictly normal when its counit 2-cell
$\bm{\zeta} : \delta_G \mathbf{F}_G \Rightarrow \iota_G$ is the identity 2-cell (up to
`eqToHom`). -/
def IsStrictlyNormal (c : ColaxCoalgebra.{u}) : Prop :=
  ∃ h : c.coact ≫ counitTrans.app c.obj = 𝟙 c.obj, c.counitCell = eqToHom h

lemma isStrictlyNormal_iff (c : ColaxCoalgebra.{u}) :
    c.IsStrictlyNormal ↔
      ∃ h : c.coact ≫ counitTrans.app c.obj = 𝟙 c.obj, c.counitCell = eqToHom h :=
  Iff.rfl

/-- Every strict colax $\mathscr{D}$-coalgebra is strictly normal. -/
lemma IsStrict.isStrictlyNormal {c : ColaxCoalgebra.{u}} (h : c.IsStrict) :
    c.IsStrictlyNormal :=
  let ⟨hc, _, hcc, _⟩ := h
  ⟨hc, hcc⟩

/-- In a strictly normal colax $\mathscr{D}$-coalgebra, $C = \mathbf{1}_{\mathscr{X}}$. -/
lemma codEndo_eq_id {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) :
    c.codEndo = 𝟭 c.obj.cod := by
  rcases hc with ⟨h, _⟩; exact congrArg Hom.bottom h

/-- In a strictly normal colax $\mathscr{D}$-coalgebra, $Q = \mathbf{1}_{\mathscr{A}}$. -/
lemma domComonadEndo_eq_id {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) :
    c.domComonadEndo = 𝟭 c.obj.dom := by
  rcases hc with ⟨h, _⟩; exact congrArg Hom.top h

/-- In a strictly normal colax $\mathscr{D}$-coalgebra, $\zeta^1 = \mathrm{eqToHom}$. -/
lemma codCounit_eq {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) :
    c.codCounit = eqToHom (c.codEndo_eq_id hc) := by
  rcases hc with ⟨h, hcc⟩
  ext X
  have hb := congrArg (fun η : c.coact ≫ counitTrans.app c.obj ⟶ 𝟙 c.obj ↦ η.bottom.app X) hcc
  rw [c.codCounit_app X, hb, Hom₂.eqToHom_bottom]
  simp only [eqToHom_app]; rfl

/-- In a strictly normal colax $\mathscr{D}$-coalgebra, $\zeta^0 = \mathrm{eqToHom}$. -/
lemma domCounit_eq {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) :
    c.domCounit = eqToHom (c.domComonadEndo_eq_id hc) := by
  rcases hc with ⟨h, hcc⟩
  ext A
  have ht := congrArg (fun η : c.coact ≫ counitTrans.app c.obj ⟶ 𝟙 c.obj ↦ η.top.app A) hcc
  rw [c.domCounit_app A, ht, Hom₂.eqToHom_top]
  simp only [eqToHom_app]; rfl

/-- Identity: $\theta^{100}$ is the identity (up to `eqToHom`). -/
lemma normalleftuniteqX1 {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) (X : c.obj.cod) :
    c.theta100.app X =
      eqToHom (congrArg (fun F : c.obj.cod ⥤ c.obj.cod ↦ F.obj X) (c.codEndo_eq_id hc)) ≫
        eqToHom (congrArg (fun F : c.obj.cod ⥤ c.obj.cod ↦ (F ⋙ F).obj X)
          (c.codEndo_eq_id hc).symm) := by
  have h := c.rightuniteqX1 X
  rw [c.codCounit_eq hc, eqToHom_app] at h
  have h' := h =≫ eqToHom (congrArg (fun F : c.obj.cod ⥤ c.obj.cod ↦ F.obj (c.codEndo.obj X))
    (c.codEndo_eq_id hc).symm)
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp] at h'
  rw [h']; simp only [Functor.comp_obj, eqToHom_trans]

/-- Identity: $\theta^{110}$ is the identity (up to `eqToHom`). -/
lemma normalleftuniteqX2 {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) (X : c.obj.cod) :
    c.theta110.app X =
      eqToHom (congrArg (fun F : c.obj.cod ⥤ c.obj.cod ↦ c.kleisliRight.obj (F.obj X))
        (c.codEndo_eq_id hc).symm) := by
  have h := c.leftuniteqX2 X
  rw [c.codCounit_eq hc, eqToHom_app, eqToHom_map] at h
  simpa [Category.assoc] using h =≫ eqToHom (congrArg
    (fun F : c.obj.cod ⥤ c.obj.cod ↦ c.kleisliRight.obj (F.obj X)) (c.codEndo_eq_id hc).symm)

/-- Identity: $\theta^{001}$ is the identity (up to `eqToHom`). -/
lemma normalleftuniteqA1 {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) (A : c.obj.dom) :
    c.theta001.app A =
      eqToHom (congrArg (fun F : c.obj.dom ⥤ c.obj.dom ↦ c.domEndo.obj (F.obj A))
        (c.domComonadEndo_eq_id hc).symm) := by
  have h := c.leftuniteqA1 A
  rw [c.domCounit_eq hc, eqToHom_app, eqToHom_map] at h
  simpa [Category.assoc] using h =≫ eqToHom (congrArg
    (fun F : c.obj.dom ⥤ c.obj.dom ↦ c.domEndo.obj (F.obj A)) (c.domComonadEndo_eq_id hc).symm)

/-- Identity: $\theta^{011}$ is the identity (up to `eqToHom`). -/
lemma normalleftuniteqA2 {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) (A : c.obj.dom) :
    c.theta011.app A =
      eqToHom (congrArg (fun F : c.obj.dom ⥤ c.obj.dom ↦ F.obj A)
        (c.domComonadEndo_eq_id hc)) ≫
        eqToHom (congrArg (fun F : c.obj.dom ⥤ c.obj.dom ↦ (F ⋙ F).obj A)
          (c.domComonadEndo_eq_id hc).symm) := by
  have h := c.rightuniteqA2 A
  rw [c.domCounit_eq hc, eqToHom_app] at h
  have h' := h =≫ eqToHom (congrArg (fun F : c.obj.dom ⥤ c.obj.dom ↦
    F.obj (c.domComonadEndo.obj A)) (c.domComonadEndo_eq_id hc).symm)
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp] at h'
  rw [h']; simp only [Functor.comp_obj, eqToHom_trans]

/-- Identity: $\theta^{111}$ is the identity (up to `eqToHom`). -/
lemma normalrightuniteqX2 {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) (X : c.obj.cod) :
    c.theta111.app X =
      eqToHom (congrArg (fun F : c.obj.dom ⥤ c.obj.dom ↦ F.obj (c.kleisliRight.obj X))
        (c.domComonadEndo_eq_id hc).symm) := by
  have h := c.rightuniteqX2 X
  rw [c.domCounit_eq hc, eqToHom_app] at h
  simpa [Category.assoc] using h =≫ eqToHom (congrArg
    (fun F : c.obj.dom ⥤ c.obj.dom ↦ F.obj (c.kleisliRight.obj X)) (c.domComonadEndo_eq_id hc).symm)

/-- Identity: $\theta^{000}$ is the identity (up to `eqToHom`). -/
lemma normalrightuniteqA1 {c : ColaxCoalgebra.{u}} (hc : c.IsStrictlyNormal) (A : c.obj.dom) :
    c.theta000.app A =
      eqToHom (congrArg (fun F : c.obj.cod ⥤ c.obj.cod ↦ F.obj (c.domEndo.obj A))
        (c.codEndo_eq_id hc).symm) := by
  have h := c.rightuniteqA1 A
  rw [c.codCounit_eq hc, eqToHom_app] at h
  simpa [Category.assoc] using h =≫ eqToHom (congrArg
    (fun F : c.obj.cod ⥤ c.obj.cod ↦ F.obj (c.domEndo.obj A)) (c.codEndo_eq_id hc).symm)

end ColaxCoalgebra

/-! ### Reduced data `StrictNormalData` and Theorem `strictnormalcolaxcoalgebra` -/

/-- Reduced component data and equations (`\label{normalcoh}`–`\label{normalthetaA010}`) of a
strictly normal colax $\mathscr{D}$-coalgebra on $G : \mathscr{A} \to \mathscr{X}$, with
$C = \mathbf{1}_{\mathscr{X}}$ and $Q = \mathbf{1}_{\mathscr{A}}$ definitionally. -/
structure StrictNormalData (G : CatColaxSq.{u}) where
  /-- Left adjoint functor $K : \mathscr{X} \to \mathscr{A}$. -/
  K : G.cod ⥤ G.dom
  /-- Functor $H : \mathscr{A} \to \mathscr{X}$ isomorphic to $G$. -/
  H : G.dom ⥤ G.cod
  /-- Unit natural transformation $\varrho : \mathbf{1}_{\mathscr{X}} \Rightarrow G K$. -/
  ϱ : 𝟭 G.cod ⟶ K ⋙ G.functor
  /-- Natural transformation $\chi : H \Rightarrow G$. -/
  χ : H ⟶ G.functor
  /-- Natural transformation $\omega : G \Rightarrow H$. -/
  ω : G.functor ⟶ H
  /-- Counit natural transformation $\varepsilon : K G \Rightarrow \mathbf{1}_{\mathscr{A}}$. -/
  ε : G.functor ⋙ K ⟶ 𝟭 G.dom
  /-- Component $\theta^{101} : \mathbf{1}_{\mathscr{X}} \Rightarrow H K$. -/
  θ101 : 𝟭 G.cod ⟶ K ⋙ H
  /-- Component $\theta^{010} : \mathbf{1}_{\mathscr{A}} \Rightarrow K H$. -/
  θ010 : 𝟭 G.dom ⟶ H ⋙ K
  /-- Equation: $G(\varepsilon_A) \circ \varrho_{G(A)} = 1_{G(A)}$. -/
  normalcoh (A : G.dom) :
    ϱ.app (G.functor.obj A) ≫ G.functor.map (ε.app A) = 𝟙 (G.functor.obj A)
  /-- Equation: $\chi_A \circ \omega_A = 1_{G(A)}$. -/
  normalcoh2 (A : G.dom) : ω.app A ≫ χ.app A = 𝟙 (G.functor.obj A)
  /-- Equation: $\chi_{K(X)} \circ \theta^{101}_X = \varrho_X$. -/
  normalthetaeq1X (X : G.cod) : θ101.app X ≫ χ.app (K.obj X) = ϱ.app X
  /-- Equation: $\omega_{K(X)} \circ \varrho_X = \theta^{101}_X$. -/
  normalthetaeq2X (X : G.cod) : ϱ.app X ≫ ω.app (K.obj X) = θ101.app X
  /-- Equation: $\varepsilon_{K(X)} \circ K(\varrho_X) = 1_{K(X)}$. -/
  normalthetaeq3X (X : G.cod) : K.map (ϱ.app X) ≫ ε.app (K.obj X) = 𝟙 (K.obj X)
  /-- Equation: $G(\theta^{010}_A) \circ \chi_A = \varrho_{H(A)}$. -/
  normalthetaeq1A (A : G.dom) : χ.app A ≫ G.functor.map (θ010.app A) = ϱ.app (H.obj A)
  /-- Equation: $\omega_A \circ \chi_A = 1_{H(A)}$. -/
  normalthetaeq2A (A : G.dom) : χ.app A ≫ ω.app A = 𝟙 (H.obj A)
  /-- Equation:
  $\varepsilon_A \circ K(\chi_A) \circ \theta^{010}_A = 1_A$. -/
  normalthetaeq4A (A : G.dom) : θ010.app A ≫ K.map (χ.app A) ≫ ε.app A = 𝟙 A
  /-- Equation:
  $\theta^{010}_A \circ \varepsilon_A = K(\omega_A)$. -/
  normalthetacompeq1 (A : G.dom) : ε.app A ≫ θ010.app A = K.map (ω.app A)
  /-- Equation:
  $H(\varepsilon_A) \circ \theta^{101}_{G(A)} = \omega_A$. -/
  normalthetacompeq2 (A : G.dom) : θ101.app (G.functor.obj A) ≫ H.map (ε.app A) = ω.app A
  /-- Equation: $K(\theta^{101}_X) = \theta^{010}_{K(X)}$. -/
  normalthetaX111 (X : G.cod) : K.map (θ101.app X) = θ010.app (K.obj X)
  /-- Equation: $H(\theta^{010}_A) = \theta^{101}_{H(A)}$. -/
  normalthetaA010 (A : G.dom) : H.map (θ010.app A) = θ101.app (H.obj A)

attribute [reassoc (attr := simp)] StrictNormalData.normalcoh StrictNormalData.normalcoh2
  StrictNormalData.normalthetaeq1X StrictNormalData.normalthetaeq2X
  StrictNormalData.normalthetaeq3X StrictNormalData.normalthetaeq1A
  StrictNormalData.normalthetaeq2A StrictNormalData.normalthetaeq4A
  StrictNormalData.normalthetacompeq1 StrictNormalData.normalthetacompeq2

namespace StrictNormalData

/-- The left adjunction $K \dashv G$ induced by strictly normal coalgebra data. -/
def leftAdj {G : CatColaxSq.{u}} (d : StrictNormalData G) : d.K ⊣ G.functor where
  unit := d.ϱ
  counit := d.ε
  left_triangle_components := d.normalthetaeq3X
  right_triangle_components := d.normalcoh

@[simp] lemma leftAdj_unit {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    d.leftAdj.unit = d.ϱ := rfl

@[simp] lemma leftAdj_counit {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    d.leftAdj.counit = d.ε := rfl

/-- Natural isomorphism $\omega : G \cong H$ with inverse $\chi$. -/
def funIso {G : CatColaxSq.{u}} (d : StrictNormalData G) : G.functor ≅ d.H where
  hom := d.ω
  inv := d.χ
  hom_inv_id := NatTrans.ext (funext d.normalcoh2)
  inv_hom_id := NatTrans.ext (funext d.normalthetaeq2A)

@[simp] lemma funIso_hom {G : CatColaxSq.{u}} (d : StrictNormalData G) : d.funIso.hom = d.ω := rfl
@[simp] lemma funIso_inv {G : CatColaxSq.{u}} (d : StrictNormalData G) : d.funIso.inv = d.χ := rfl

/-- Every component $\varepsilon_A$ of the counit of $K \dashv G$ is an isomorphism. -/
lemma counit_app_isIso {G : CatColaxSq.{u}} (d : StrictNormalData G) (A : G.dom) :
    IsIso (d.ε.app A) :=
  ⟨⟨d.θ010.app A ≫ d.K.map (d.χ.app A),
    by
      change d.ε.app A ≫ d.θ010.app A ≫ d.K.map (d.χ.app A) = 𝟙 (d.K.obj (G.functor.obj A))
      rw [← Category.assoc, d.normalthetacompeq1 A, ← Functor.map_comp, d.normalcoh2 A,
        Functor.map_id],
    by
      change (d.θ010.app A ≫ d.K.map (d.χ.app A)) ≫ d.ε.app A = 𝟙 A
      rw [Category.assoc, d.normalthetaeq4A A]⟩⟩

/-- The counit $\varepsilon : K G \Rightarrow \mathbf{1}_{\mathscr{A}}$ is an isomorphism. -/
lemma counit_isIso {G : CatColaxSq.{u}} (d : StrictNormalData G) : IsIso d.ε := by
  have : ∀ A, IsIso (d.ε.app A) := d.counit_app_isIso
  exact NatIso.isIso_of_isIso_app d.ε

/-- Consequently, $G : \mathscr{A} \to \mathscr{X}$ is a fully faithful right adjoint. -/
noncomputable def functor_fullyFaithful {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    G.functor.FullyFaithful := by
  have : IsIso d.leftAdj.counit := d.counit_isIso
  exact d.leftAdj.fullyFaithfulROfIsIsoCounit

/-- Top-face identity of the first prism diagram characterizing strictly normal colax
$\mathscr{D}$-coalgebras: $H(\varepsilon_{K(X)}) \circ \theta^{101}_{G(K(X))} \circ \varrho_X =
\theta^{101}_X$. -/
lemma prism1_top {G : CatColaxSq.{u}} (d : StrictNormalData G) (X : G.cod) :
    d.ϱ.app X ≫ d.θ101.app (G.functor.obj (d.K.obj X)) ≫ d.H.map (d.ε.app (d.K.obj X)) =
      d.θ101.app X := by
  rw [d.normalthetacompeq2, d.normalthetaeq2X]

/-- Top-face identity of the second prism diagram characterizing strictly normal colax
$\mathscr{D}$-coalgebras: $H(\varepsilon_A) \circ \theta^{101}_{G(A)} \circ \chi_A = 1_{H(A)}$. -/
lemma prism2_top {G : CatColaxSq.{u}} (d : StrictNormalData G) (A : G.dom) :
    d.χ.app A ≫ d.θ101.app (G.functor.obj A) ≫ d.H.map (d.ε.app A) = 𝟙 (d.H.obj A) := by
  rw [d.normalthetacompeq2, d.normalthetaeq2A]

/-- Construct `StrictNormalData G` from a left adjoint $K \dashv G$ with invertible counit
together with an arbitrary natural isomorphism $e : G \cong H$. -/
noncomputable def ofAdjIso {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) : StrictNormalData G where
  K := K
  H := H
  ϱ := adj.unit
  χ := e.inv
  ω := e.hom
  ε := adj.counit
  θ101 :=
    { app := fun X ↦ adj.unit.app X ≫ e.hom.app (K.obj X)
      naturality := fun _ _ f ↦ by
        have hu := adj.unit.naturality f
        dsimp at hu ⊢
        rw [← Category.assoc, hu, Category.assoc, e.hom.naturality (K.map f), Category.assoc] }
  θ010 :=
    { app := fun _ ↦ inv (adj.counit.app _) ≫ K.map (e.hom.app _)
      naturality := fun A B u ↦ by
        dsimp
        have hnat := adj.counit.naturality u
        dsimp at hnat
        have hinv : u ≫ inv (adj.counit.app B) =
            inv (adj.counit.app A) ≫ K.map (G.functor.map u) := by
          rw [IsIso.comp_inv_eq, Category.assoc, hnat, IsIso.inv_hom_id_assoc]
        rw [← Category.assoc, hinv, Category.assoc, ← Functor.map_comp, e.hom.naturality u,
          Functor.map_comp, Category.assoc] }
  normalcoh := adj.right_triangle_components
  normalcoh2 A := congrArg (fun α : G.functor ⟶ G.functor ↦ α.app A) e.hom_inv_id
  normalthetaeq1X X := by
    dsimp
    have he : e.hom.app (K.obj X) ≫ e.inv.app (K.obj X) = 𝟙 (G.functor.obj (K.obj X)) :=
      congrArg (fun α : G.functor ⟶ G.functor ↦ α.app (K.obj X)) e.hom_inv_id
    rw [Category.assoc, he, Category.comp_id]
  normalthetaeq2X _ := rfl
  normalthetaeq3X := adj.left_triangle_components
  normalthetaeq1A A := by
    dsimp
    have hGinv : G.functor.map (inv (adj.counit.app A)) = adj.unit.app (G.functor.obj A) := by
      rw [Functor.map_inv]; exact adj.inv_counit_map
    have hnat := adj.unit.naturality (e.hom.app A)
    have he : e.inv.app A ≫ e.hom.app A = 𝟙 (H.obj A) :=
      congrArg (fun α : H ⟶ H ↦ α.app A) e.inv_hom_id
    dsimp at hnat
    rw [Functor.map_comp, ← Category.assoc, hGinv, Category.assoc, ← hnat, ← Category.assoc, he,
      Category.id_comp]
  normalthetaeq2A A := congrArg (fun α : H ⟶ H ↦ α.app A) e.inv_hom_id
  normalthetaeq4A A := by
    dsimp
    have he : e.hom.app A ≫ e.inv.app A = 𝟙 (G.functor.obj A) :=
      congrArg (fun α : G.functor ⟶ G.functor ↦ α.app A) e.hom_inv_id
    rw [Category.assoc, ← Functor.map_comp_assoc, he, Functor.map_id, Category.id_comp,
      IsIso.inv_hom_id]
  normalthetacompeq1 A := by dsimp; rw [IsIso.hom_inv_id_assoc]
  normalthetacompeq2 A := by
    dsimp
    have he := e.hom.naturality (adj.counit.app A)
    dsimp at he
    rw [Category.assoc, ← he, ← Category.assoc, adj.right_triangle_components A, Category.id_comp]
  normalthetaX111 X := by
    dsimp
    rw [Functor.map_comp, (IsIso.inv_eq_of_inv_hom_id (adj.left_triangle_components X)).symm]
  normalthetaA010 A := by
    dsimp
    have hGinv : G.functor.map (inv (adj.counit.app A)) = adj.unit.app (G.functor.obj A) := by
      rw [Functor.map_inv]; exact adj.inv_counit_map
    have hnat := e.hom.naturality (inv (adj.counit.app A) ≫ K.map (e.hom.app A))
    have he : e.inv.app A ≫ e.hom.app A = 𝟙 (H.obj A) :=
      congrArg (fun α : H ⟶ H ↦ α.app A) e.inv_hom_id
    have hu := adj.unit.naturality (e.hom.app A)
    dsimp at hnat hu
    have h1 : e.inv.app A ≫ G.functor.map (inv (adj.counit.app A) ≫ K.map (e.hom.app A)) =
        adj.unit.app (H.obj A) := by
      rw [Functor.map_comp, ← Category.assoc, hGinv, Category.assoc, ← hu, ← Category.assoc, he,
        Category.id_comp]
    calc
      H.map (inv (adj.counit.app A) ≫ K.map (e.hom.app A))
          = (e.inv.app A ≫ e.hom.app A) ≫
              H.map (inv (adj.counit.app A) ≫ K.map (e.hom.app A)) := by rw [he, Category.id_comp]
      _ = e.inv.app A ≫ G.functor.map (inv (adj.counit.app A) ≫ K.map (e.hom.app A)) ≫
            e.hom.app (K.obj (H.obj A)) := by rw [Category.assoc, hnat]
      _ = adj.unit.app (H.obj A) ≫ e.hom.app (K.obj (H.obj A)) := by rw [← Category.assoc, h1]

@[simp] lemma ofAdjIso_K {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) :
    (ofAdjIso K adj H e).K = K := rfl

@[simp] lemma ofAdjIso_H {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) :
    (ofAdjIso K adj H e).H = H := rfl

@[simp] lemma ofAdjIso_ϱ {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) :
    (ofAdjIso K adj H e).ϱ = adj.unit := rfl

@[simp] lemma ofAdjIso_ε {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) :
    (ofAdjIso K adj H e).ε = adj.counit := rfl

@[simp] lemma ofAdjIso_ω {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) :
    (ofAdjIso K adj H e).ω = e.hom := rfl

@[simp] lemma ofAdjIso_χ {G : CatColaxSq.{u}} (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor)
    [IsIso adj.counit] (H : G.dom ⥤ G.cod) (e : G.functor ≅ H) :
    (ofAdjIso K adj H e).χ = e.inv := rfl

end StrictNormalData

/-- Transport helper deriving `StrictNormalData G` from component equations along
$C = \mathbf{1}_{\mathscr{X}}$ and $Q = \mathbf{1}_{\mathscr{A}}$. -/
def mkStrictNormalDataAux {G : CatColaxSq.{u}}
    (C : G.cod ⥤ G.cod) (K : G.cod ⥤ G.dom) (H : G.dom ⥤ G.cod) (Q : G.dom ⥤ G.dom)
    (hC : C = 𝟭 G.cod) (hQ : Q = 𝟭 G.dom)
    (codUnit : C ⟶ K ⋙ G.functor) (domUnit : H ⟶ Q ⋙ G.functor)
    (omega : G.functor ⋙ C ⟶ H) (epsilon : G.functor ⋙ K ⟶ Q)
    (codCounit : C ⟶ 𝟭 G.cod) (domCounit : Q ⟶ 𝟭 G.dom)
    (hcodCounit : codCounit = eqToHom hC) (hdomCounit : domCounit = eqToHom hQ)
    (theta100 : C ⟶ C ⋙ C) (theta110 : K ⟶ C ⋙ K) (theta101 : C ⟶ K ⋙ H)
    (theta111 : K ⟶ K ⋙ Q) (theta000 : H ⟶ H ⋙ C) (theta010 : Q ⟶ H ⋙ K)
    (theta001 : H ⟶ Q ⋙ H) (theta011 : Q ⟶ Q ⋙ Q)
    (heta : ∀ A, codUnit.app (G.functor.obj A) ≫ G.functor.map (epsilon.app A) =
      omega.app A ≫ domUnit.app A)
    (hzeta : ∀ A, omega.app A ≫ domUnit.app A ≫ G.functor.map (domCounit.app A) =
      codCounit.app (G.functor.obj A))
    (ht12 : ∀ X, theta101.app X ≫ domUnit.app (K.obj X) =
      codUnit.app X ≫ G.functor.map (theta111.app X))
    (ht13 : ∀ X, theta100.app X ≫ C.map (codUnit.app X) ≫ omega.app (K.obj X) = theta101.app X)
    (ht14 : ∀ X, theta110.app X ≫ K.map (codUnit.app X) ≫ epsilon.app (K.obj X) = theta111.app X)
    (ht01 : ∀ A, theta000.app A ≫ codUnit.app (H.obj A) =
      domUnit.app A ≫ G.functor.map (theta010.app A))
    (ht03 : ∀ A, theta000.app A ≫ C.map (domUnit.app A) ≫ omega.app (Q.obj A) = theta001.app A)
    (ht04 : ∀ A, theta010.app A ≫ K.map (domUnit.app A) ≫ epsilon.app (Q.obj A) = theta011.app A)
    (hac2 : ∀ A, theta110.app (G.functor.obj A) ≫ K.map (omega.app A) =
      epsilon.app A ≫ theta010.app A)
    (hac3 : ∀ A, theta101.app (G.functor.obj A) ≫ H.map (epsilon.app A) =
      omega.app A ≫ theta001.app A)
    (hlX1 : ∀ X, theta100.app X ≫ C.map (codCounit.app X) = 𝟙 (C.obj X))
    (hlX2 : ∀ X, theta110.app X ≫ K.map (codCounit.app X) = 𝟙 (K.obj X))
    (hlA1 : ∀ A, theta001.app A ≫ H.map (domCounit.app A) = 𝟙 (H.obj A))
    (hlA2 : ∀ A, theta011.app A ≫ Q.map (domCounit.app A) = 𝟙 (Q.obj A))
    (hrX2 : ∀ X, theta111.app X ≫ domCounit.app (K.obj X) = 𝟙 (K.obj X))
    (hrA1 : ∀ A, theta000.app A ≫ codCounit.app (H.obj A) = 𝟙 (H.obj A))
    (htX111 : ∀ X, theta110.app X ≫ K.map (theta101.app X) =
      theta111.app X ≫ theta010.app (K.obj X))
    (htA010 : ∀ A, theta001.app A ≫ H.map (theta010.app A) =
      theta000.app A ≫ theta101.app (H.obj A)) :
    StrictNormalData G :=
  { K := K
    H := H
    ϱ := eqToHom hC.symm ≫ codUnit
    χ := domUnit ≫ eqToHom (congrArg (· ⋙ G.functor) hQ)
    ω := eqToHom (congrArg (G.functor ⋙ ·) hC.symm) ≫ omega
    ε := epsilon ≫ eqToHom hQ
    θ101 := eqToHom hC.symm ≫ theta101
    θ010 := eqToHom hQ.symm ≫ theta010
    normalcoh := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa using (heta A).trans (by simpa using hzeta A)
    normalcoh2 := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa using hzeta A
    normalthetaeq1X := fun X ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa [by simpa using hrX2 X] using ht12 X
    normalthetaeq2X := fun X ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa [by simpa using hlX1 X] using ht13 X
    normalthetaeq3X := fun X ↦ by
      subst hC hQ hcodCounit hdomCounit
      simpa [by simpa using hlX2 X, by simpa using hrX2 X] using ht14 X
    normalthetaeq1A := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa [by simpa using hrA1 A] using (ht01 A).symm
    normalthetaeq2A := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit
      simpa [by simpa using hrA1 A, by simpa using hlA1 A] using ht03 A
    normalthetaeq4A := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa [by simpa using hlA2 A] using ht04 A
    normalthetacompeq1 := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit
      simpa [by simpa using hlX2 (G.functor.obj A)] using (hac2 A).symm
    normalthetacompeq2 := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit; simpa [by simpa using hlA1 A] using hac3 A
    normalthetaX111 := fun X ↦ by
      subst hC hQ hcodCounit hdomCounit
      simpa [by simpa using hlX2 X, by simpa using hrX2 X] using htX111 X
    normalthetaA010 := fun A ↦ by
      subst hC hQ hcodCounit hdomCounit
      simpa [by simpa using hlA1 A, by simpa using hrA1 A] using htA010 A }

/-- Extract the reduced `StrictNormalData c.obj` from any strictly normal colax
$\mathscr{D}$-coalgebra `c`. -/
noncomputable def ColaxCoalgebra.toStrictNormalData (c : ColaxCoalgebra.{u})
    (hc : c.IsStrictlyNormal) : StrictNormalData c.obj :=
  mkStrictNormalDataAux c.codEndo c.kleisliRight c.domEndo c.domComonadEndo
    (c.codEndo_eq_id hc) (c.domComonadEndo_eq_id hc)
    c.codUnit c.domUnit c.omega c.epsilon c.codCounit c.domCounit
    (c.codCounit_eq hc) (c.domCounit_eq hc)
    c.theta100 c.theta110 c.theta101 c.theta111
    c.theta000 c.theta010 c.theta001 c.theta011
    c.eta_eps_eq_omega_chi c.omega_chi_zeta0_eq_zeta1
    c.theta1eq2 c.theta1eq3 c.theta1eq4 c.theta0eq1 c.theta0eq3 c.theta0eq4
    c.thetaAcompeq2 c.thetaAcompeq3
    c.leftuniteqX1 c.leftuniteqX2 c.leftuniteqA1 c.leftuniteqA2
    c.rightuniteqX2 c.rightuniteqA1 c.thetaX111 c.thetaA010

@[simp] lemma ColaxCoalgebra.toStrictNormalData_K (c : ColaxCoalgebra.{u})
    (hc : c.IsStrictlyNormal) : (c.toStrictNormalData hc).K = c.kleisliRight := rfl

@[simp] lemma ColaxCoalgebra.toStrictNormalData_H (c : ColaxCoalgebra.{u})
    (hc : c.IsStrictlyNormal) : (c.toStrictNormalData hc).H = c.domEndo := rfl

/-- The left adjunction $K \dashv G$ directly extracted from a strictly normal colax
$\mathscr{D}$-coalgebra `c`. -/
noncomputable def ColaxCoalgebra.normalLeftAdj (c : ColaxCoalgebra.{u})
    (hc : c.IsStrictlyNormal) : c.kleisliRight ⊣ c.obj.functor :=
  (c.toStrictNormalData hc).leftAdj

/-- The natural isomorphism $G \cong H$ directly extracted from a strictly normal colax
$\mathscr{D}$-coalgebra `c`. -/
noncomputable def ColaxCoalgebra.normalFunIso (c : ColaxCoalgebra.{u})
    (hc : c.IsStrictlyNormal) : c.obj.functor ≅ c.domEndo :=
  (c.toStrictNormalData hc).funIso

/-- Every strictly normal colax $\mathscr{D}$-coalgebra induces an adjunction $K \dashv G$ whose
counit is an isomorphism. -/
lemma ColaxCoalgebra.normalLeftAdj_counit_isIso (c : ColaxCoalgebra.{u})
    (hc : c.IsStrictlyNormal) : IsIso (c.normalLeftAdj hc).counit :=
  (c.toStrictNormalData hc).counit_isIso

/-! #### Reconstructing a strictly normal colax D-coalgebra from `StrictNormalData` -/

/-- Bottom functor of the coaction reconstructed from `StrictNormalData G`. -/
def StrictNormalData.coactBottom {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    G.cod ⥤ Comma (𝟭 G.cod) G.functor where
  obj X := { left := X, right := d.K.obj X, hom := d.ϱ.app X }
  map f := { left := f, right := d.K.map f, w := d.ϱ.naturality f }
  map_id _ := CommaMorphism.ext rfl (d.K.map_id _)
  map_comp f g := CommaMorphism.ext rfl (d.K.map_comp f g)

/-- Top functor of the coaction reconstructed from `StrictNormalData G`. -/
def StrictNormalData.coactTop {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    G.dom ⥤ Comma (𝟭 G.cod) G.functor where
  obj A := { left := d.H.obj A, right := A, hom := d.χ.app A }
  map u := { left := d.H.map u, right := u, w := d.χ.naturality u }
  map_id _ := CommaMorphism.ext (d.H.map_id _) rfl
  map_comp u v := CommaMorphism.ext (d.H.map_comp u v) rfl

/-- Coaction 1-cell reconstructed from `StrictNormalData G`. -/
noncomputable def StrictNormalData.coactHom {G : CatColaxSq.{u}}
    (d : StrictNormalData G) : G ⟶ commaComonadTwoFunctor.obj G where
  top := d.coactTop
  bottom := d.coactBottom
  natTrans :=
    { app := fun A ↦
        { left := d.ω.app A
          right := d.ε.app A
          w := by
            change d.ω.app A ≫ d.χ.app A =
              d.ϱ.app (G.functor.obj A) ≫ G.functor.map (d.ε.app A)
            rw [d.normalcoh2 A, d.normalcoh A] }
      naturality := fun _ _ u ↦ CommaMorphism.ext (d.ω.naturality u) (d.ε.naturality u) }

lemma StrictNormalData.coactHom_counit {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    d.coactHom ≫ counitTrans.app G = 𝟙 G := by
  have htop : (d.coactHom ≫ counitTrans.app G).top = (𝟙 G : G ⟶ G).top :=
    Functor.ext (fun _ ↦ rfl) (fun _ _ m ↦ by change m = eqToHom rfl ≫ m ≫ eqToHom rfl; simp)
  have hbot : (d.coactHom ≫ counitTrans.app G).bottom = (𝟙 G : G ⟶ G).bottom :=
    Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by change f = eqToHom rfl ≫ f ≫ eqToHom rfl; simp)
  refine Hom.ext_heq_of_defeq htop hbot (fun A _ _ ↦ ?_)
  change eqToHom rfl ≫ (d.ω.app A ≫ d.χ.app A) = 𝟙 (G.functor.obj A) ≫ eqToHom rfl
  simp [d.normalcoh2 A]

/-- Comultiplication 2-cell reconstructed from `StrictNormalData G`. -/
noncomputable def StrictNormalData.comulCellHom {G : CatColaxSq.{u}}
    (d : StrictNormalData G) :
    d.coactHom ≫ comulTrans.app G ⟶ d.coactHom ≫ commaComonadTwoFunctor.map d.coactHom where
  bottom :=
    { app := fun X ↦
        { left :=
            { left := 𝟙 X, right := 𝟙 (d.K.obj X)
              w := by change 𝟙 X ≫ d.ϱ.app X = d.ϱ.app X ≫ G.functor.map (𝟙 _); simp }
          right :=
            { left := d.θ101.app X, right := 𝟙 (d.K.obj X)
              w := by
                change d.θ101.app X ≫ d.χ.app (d.K.obj X) = d.ϱ.app X ≫ G.functor.map (𝟙 _)
                simp [d.normalthetaeq1X X] }
          w := CommaMorphism.ext
            (by change 𝟙 X ≫ (d.ϱ.app X ≫ d.ω.app (d.K.obj X)) = 𝟙 X ≫ d.θ101.app X
                simp [d.normalthetaeq2X X])
            (by change 𝟙 _ ≫ (d.K.map (d.ϱ.app X) ≫ d.ε.app (d.K.obj X)) = 𝟙 _ ≫ 𝟙 _
                simp [d.normalthetaeq3X X]) }
      naturality := fun _ _ f ↦
        CommaMorphism.ext
          (CommaMorphism.ext (by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)
            (by change d.K.map f ≫ 𝟙 _ = 𝟙 _ ≫ d.K.map f; simp))
          (CommaMorphism.ext (d.θ101.naturality f)
            (by change d.K.map f ≫ 𝟙 _ = 𝟙 _ ≫ d.K.map f; simp)) }
  top :=
    { app := fun A ↦
        { left :=
            { left := 𝟙 (d.H.obj A), right := d.θ010.app A
              w := by
                change 𝟙 (d.H.obj A) ≫ d.ϱ.app (d.H.obj A) =
                  d.χ.app A ≫ G.functor.map (d.θ010.app A)
                simp [d.normalthetaeq1A A] }
          right :=
            { left := 𝟙 (d.H.obj A), right := 𝟙 A
              w := by change 𝟙 (d.H.obj A) ≫ d.χ.app A = d.χ.app A ≫ G.functor.map (𝟙 A); simp }
          w := CommaMorphism.ext
            (by change 𝟙 _ ≫ (d.χ.app A ≫ d.ω.app A) = 𝟙 _ ≫ 𝟙 _; simp [d.normalthetaeq2A A])
            (by change d.θ010.app A ≫ (d.K.map (d.χ.app A) ≫ d.ε.app A) = 𝟙 A ≫ 𝟙 A
                simp [d.normalthetaeq4A A]) }
      naturality := fun _ _ u ↦
        CommaMorphism.ext
          (CommaMorphism.ext (by change d.H.map u ≫ 𝟙 _ = 𝟙 _ ≫ d.H.map u; simp)
            (d.θ010.naturality u))
          (CommaMorphism.ext (by change d.H.map u ≫ 𝟙 _ = 𝟙 _ ≫ d.H.map u; simp)
            (by change u ≫ 𝟙 _ = 𝟙 _ ≫ u; simp)) }
  w := fun A ↦
    CommaMorphism.ext
      (CommaMorphism.ext (by change (d.ω.app A ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (d.ω.app A ≫ 𝟙 _); simp)
        (by change (d.ε.app A ≫ 𝟙 _) ≫ d.θ010.app A = 𝟙 _ ≫ (d.K.map (d.ω.app A) ≫ 𝟙 _)
            simp [d.normalthetacompeq1 A]))
      (CommaMorphism.ext
        (by change (d.ω.app A ≫ 𝟙 _) ≫ 𝟙 _ =
              d.θ101.app (G.functor.obj A) ≫ (d.H.map (d.ε.app A) ≫ 𝟙 _)
            simp [d.normalthetacompeq2 A])
        (by change (d.ε.app A ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (d.ε.app A ≫ 𝟙 _); simp))

private lemma coactHom_counit_bottom_app {G : CatColaxSq.{u}} (d : StrictNormalData G)
    (X : G.cod) :
    ((eqToHom d.coactHom_counit).bottom.app X : X ⟶ X) = 𝟙 X := by
  rw [Hom₂.eqToHom_bottom, eqToHom_app]
  exact eqToHom_of_defeq _

private lemma coactHom_counit_top_app {G : CatColaxSq.{u}} (d : StrictNormalData G)
    (A : G.dom) :
    ((eqToHom d.coactHom_counit).top.app A : A ⟶ A) = 𝟙 A := by
  rw [Hom₂.eqToHom_top, eqToHom_app]
  exact eqToHom_of_defeq _

private lemma comma_map_ext {A B T : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} T]
    {L : A ⥤ T} {R : B ⥤ T} {x y : Cat.of (Comma L R)} {f g : x ⟶ y}
    (hl : (Comma.fst L R).map f = (Comma.fst L R).map g)
    (hr : (Comma.snd L R).map f = (Comma.snd L R).map g) :
    f = g :=
  CommaMorphism.ext hl hr

private lemma eqToHom_comp_id {D : Type u} [Category.{u} D] {x y : D}
    {f : x ⟶ y} {g : y ⟶ x} (h₁ : y = y) (h₂ : x = x)
    (H : f ≫ g = 𝟙 x) : f ≫ eqToHom h₁ ≫ g = eqToHom h₂ := by
  simpa using H

private lemma eqToHom_comp_coassoc {D : Type u} [Category.{u} D] {x y z w : D}
    {a : x ⟶ y} {b : y ⟶ w} {c₁ : x ⟶ z} {c₂ : z ⟶ w}
    (h₁ : y = y) (h₂ : x = x) (h₃ : z = z) (h₄ : w = w)
    (H : a ≫ b = c₁ ≫ c₂) :
    a ≫ eqToHom h₁ ≫ b = eqToHom h₂ ≫ c₁ ≫ eqToHom h₃ ≫ c₂ ≫ eqToHom h₄ := by
  simpa using H

private lemma hom2BotMap3 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.cod ⥤ D) {f g h k : G ⟶ U} {α : f ⟶ g} {β : h ⟶ k} (h₁ : g = h) (h₂ : f = k)
    (X : G.cod)
    (he : P.map (α.bottom.app X) ≫
        eqToHom congr(P.obj (($h₁).bottom.obj X)) ≫ P.map (β.bottom.app X) =
      eqToHom congr(P.obj (($h₂).bottom.obj X))) :
    P.map ((α ≫ eqToHom h₁ ≫ β).bottom.app X) = P.map ((eqToHom h₂).bottom.app X) := by
  cases h₁; cases h₂; simpa using he

private lemma hom2TopMap3 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.dom ⥤ D) {f g h k : G ⟶ U} {α : f ⟶ g} {β : h ⟶ k} (h₁ : g = h) (h₂ : f = k)
    (A : G.dom)
    (he : P.map (α.top.app A) ≫
        eqToHom congr(P.obj (($h₁).top.obj A)) ≫ P.map (β.top.app A) =
      eqToHom congr(P.obj (($h₂).top.obj A))) :
    P.map ((α ≫ eqToHom h₁ ≫ β).top.app A) = P.map ((eqToHom h₂).top.app A) := by
  cases h₁; cases h₂; simpa using he

private lemma hom2BotMap5 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.cod ⥤ D) {f g h k p q r s : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {γ₁ : p ⟶ q} {γ₂ : r ⟶ s}
    (h₁ : g = h) (h₂ : f = p) (h₃ : q = r) (h₄ : s = k) (X : G.cod)
    (he : P.map (α.bottom.app X) ≫
        eqToHom congr(P.obj (($h₁).bottom.obj X)) ≫ P.map (β.bottom.app X) =
      eqToHom congr(P.obj (($h₂).bottom.obj X)) ≫ P.map (γ₁.bottom.app X) ≫
        eqToHom congr(P.obj (($h₃).bottom.obj X)) ≫ P.map (γ₂.bottom.app X) ≫
        eqToHom congr(P.obj (($h₄).bottom.obj X))) :
    P.map ((α ≫ eqToHom h₁ ≫ β).bottom.app X) =
      P.map ((eqToHom h₂ ≫ γ₁ ≫ eqToHom h₃ ≫ γ₂ ≫ eqToHom h₄).bottom.app X) := by
  cases h₁; cases h₂; cases h₃; cases h₄; simpa using he

private lemma hom2TopMap5 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.dom ⥤ D) {f g h k p q r s : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {γ₁ : p ⟶ q} {γ₂ : r ⟶ s}
    (h₁ : g = h) (h₂ : f = p) (h₃ : q = r) (h₄ : s = k) (A : G.dom)
    (he : P.map (α.top.app A) ≫
        eqToHom congr(P.obj (($h₁).top.obj A)) ≫ P.map (β.top.app A) =
      eqToHom congr(P.obj (($h₂).top.obj A)) ≫ P.map (γ₁.top.app A) ≫
        eqToHom congr(P.obj (($h₃).top.obj A)) ≫ P.map (γ₂.top.app A) ≫
        eqToHom congr(P.obj (($h₄).top.obj A))) :
    P.map ((α ≫ eqToHom h₁ ≫ β).top.app A) =
      P.map ((eqToHom h₂ ≫ γ₁ ≫ eqToHom h₃ ≫ γ₂ ≫ eqToHom h₄).top.app A) := by
  cases h₁; cases h₂; cases h₃; cases h₄; simpa using he

private noncomputable def snProjFst1 (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj G).cod ⥤ G.cod :=
  Comma.fst (𝟭 G.cod) G.functor

private noncomputable def snProjSnd1 (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj G).cod ⥤ G.dom :=
  Comma.snd (𝟭 G.cod) G.functor

private noncomputable def snProjFst1Dom (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj G).dom ⥤ G.cod :=
  snProjFst1 G

private noncomputable def snProjSnd1Dom (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj G).dom ⥤ G.dom :=
  snProjSnd1 G

private noncomputable def snProjFst2 (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod ⥤
      (commaComonadTwoFunctor.obj G).cod :=
  Comma.fst (𝟭 (commaComonadTwoFunctor.obj G).cod) (commaComonadTwoFunctor.obj G).functor

private noncomputable def snProjSnd2 (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod ⥤
      (commaComonadTwoFunctor.obj G).cod :=
  Comma.snd (𝟭 (commaComonadTwoFunctor.obj G).cod) (commaComonadTwoFunctor.obj G).functor

private noncomputable def snProjFst3 (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G))).cod ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod :=
  Comma.fst (𝟭 (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod)
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).functor

private noncomputable def snProjSnd3 (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G))).cod ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod :=
  Comma.snd (𝟭 (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod)
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).functor

private noncomputable def snProjFst3Dom (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G))).dom ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod :=
  snProjFst3 G

private noncomputable def snProjSnd3Dom (G : CatColaxSq.{u}) :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G))).dom ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj G)).cod :=
  snProjSnd3 G

private lemma coact_left_id {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    (d.comulCellHom ▷ counitTrans.app (commaComonadTwoFunctor.obj G)) ≫
        eqToHom (by rw [Category.assoc, counit_naturality_eq, ← Category.assoc]) ≫
        (eqToHom d.coactHom_counit ▷ d.coactHom) =
      eqToHom (by
        rw [Category.assoc, comul_counit_left_eq, Category.comp_id,
          Category.id_comp]) := by
  apply Hom₂.ext
  · ext X
    refine comma_map_ext ?_ ?_
    · refine hom2BotMap3 (snProjFst1 G) _ _ X (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans (coactHom_counit_bottom_app d X)
    · refine hom2BotMap3 (snProjSnd1 G) _ _ X (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans
        ((congrArg (fun f : X ⟶ X ↦ d.K.map f) (coactHom_counit_bottom_app d X)).trans
          (d.K.map_id X))
  · ext A
    refine comma_map_ext ?_ ?_
    · refine hom2TopMap3 (snProjFst1Dom G) _ _ A (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans
        ((congrArg (fun f : A ⟶ A ↦ d.H.map f) (coactHom_counit_top_app d A)).trans
          (d.H.map_id A))
    · refine hom2TopMap3 (snProjSnd1Dom G) _ _ A (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans (coactHom_counit_top_app d A)

private lemma coact_right_id {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    (d.comulCellHom ▷ commaComonadTwoFunctor.map (counitTrans.app G)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) ≫
        (d.coactHom ◁ commaComonadTwoFunctor.map₂ (eqToHom d.coactHom_counit)) =
      eqToHom (by
        rw [Category.assoc, comul_counit_right_eq, commaComonadTwoFunctor.map_id]) := by
  apply Hom₂.ext
  · ext X
    refine comma_map_ext ?_ ?_
    · refine hom2BotMap3 (snProjFst1 G) _ _ X (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans (coactHom_counit_bottom_app d X)
    · refine hom2BotMap3 (snProjSnd1 G) _ _ X (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans (coactHom_counit_top_app d (d.K.obj X))
  · ext A
    refine comma_map_ext ?_ ?_
    · refine hom2TopMap3 (snProjFst1Dom G) _ _ A (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans (coactHom_counit_bottom_app d (d.H.obj A))
    · refine hom2TopMap3 (snProjSnd1Dom G) _ _ A (eqToHom_comp_id _ _ ?_)
      exact (Category.id_comp _).trans (coactHom_counit_top_app d A)

private lemma coact_coassoc {G : CatColaxSq.{u}} (d : StrictNormalData G) :
    (d.comulCellHom ▷ commaComonadTwoFunctor.map (comulTrans.app G)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) ≫
        (d.coactHom ◁ commaComonadTwoFunctor.map₂ d.comulCellHom) =
      eqToHom (by rw [Category.assoc, comul_coassoc_eq, ← Category.assoc]) ≫
        (d.comulCellHom ▷ comulTrans.app (commaComonadTwoFunctor.obj G)) ≫
        eqToHom (by rw [Category.assoc, comul_naturality_eq, ← Category.assoc]) ≫
        (d.comulCellHom ▷ commaComonadTwoFunctor.map (commaComonadTwoFunctor.map d.coactHom)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) := by
  apply Hom₂.ext
  · ext X
    refine comma_map_ext
      (comma_map_ext (comma_map_ext ?_ ?_) (comma_map_ext ?_ ?_))
      (comma_map_ext (comma_map_ext ?_ ?_) (comma_map_ext ?_ ?_))
    · refine hom2BotMap5 (snProjFst3 G ⋙ snProjFst2 G ⋙ snProjFst1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
      rfl
    · refine hom2BotMap5 (snProjFst3 G ⋙ snProjFst2 G ⋙ snProjSnd1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.K.obj X) ≫ 𝟙 (d.K.obj X) = 𝟙 (d.K.obj X) ≫ d.K.map (𝟙 X)
      simp
    · refine hom2BotMap5 (snProjFst3 G ⋙ snProjSnd2 G ⋙ snProjFst1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 X ≫ d.θ101.app X = d.θ101.app X ≫ d.H.map (𝟙 (d.K.obj X))
      simp
    · refine hom2BotMap5 (snProjFst3 G ⋙ snProjSnd2 G ⋙ snProjSnd1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.K.obj X) ≫ 𝟙 (d.K.obj X) = 𝟙 (d.K.obj X) ≫ 𝟙 (d.K.obj X)
      rfl
    · refine hom2BotMap5 (snProjSnd3 G ⋙ snProjFst2 G ⋙ snProjFst1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change d.θ101.app X ≫ 𝟙 (d.H.obj (d.K.obj X)) = 𝟙 X ≫ d.θ101.app X
      simp
    · refine hom2BotMap5 (snProjSnd3 G ⋙ snProjFst2 G ⋙ snProjSnd1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.K.obj X) ≫ d.θ010.app (d.K.obj X) = 𝟙 (d.K.obj X) ≫ d.K.map (d.θ101.app X)
      rw [d.normalthetaX111 X]
    · refine hom2BotMap5 (snProjSnd3 G ⋙ snProjSnd2 G ⋙ snProjFst1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change d.θ101.app X ≫ 𝟙 (d.H.obj (d.K.obj X)) = d.θ101.app X ≫ d.H.map (𝟙 (d.K.obj X))
      simp
    · refine hom2BotMap5 (snProjSnd3 G ⋙ snProjSnd2 G ⋙ snProjSnd1 G) _ _ _ _ X
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.K.obj X) ≫ 𝟙 (d.K.obj X) = 𝟙 (d.K.obj X) ≫ 𝟙 (d.K.obj X)
      rfl
  · ext A
    refine comma_map_ext
      (comma_map_ext (comma_map_ext ?_ ?_) (comma_map_ext ?_ ?_))
      (comma_map_ext (comma_map_ext ?_ ?_) (comma_map_ext ?_ ?_))
    · refine hom2TopMap5 (snProjFst3Dom G ⋙ snProjFst2 G ⋙ snProjFst1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.H.obj A) ≫ 𝟙 (d.H.obj A) = 𝟙 (d.H.obj A) ≫ 𝟙 (d.H.obj A)
      rfl
    · refine hom2TopMap5 (snProjFst3Dom G ⋙ snProjFst2 G ⋙ snProjSnd1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change d.θ010.app A ≫ 𝟙 (d.K.obj (d.H.obj A)) = d.θ010.app A ≫ d.K.map (𝟙 (d.H.obj A))
      simp
    · refine hom2TopMap5 (snProjFst3Dom G ⋙ snProjSnd2 G ⋙ snProjFst1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.H.obj A) ≫ d.θ101.app (d.H.obj A) = 𝟙 (d.H.obj A) ≫ d.H.map (d.θ010.app A)
      rw [d.normalthetaA010 A]
    · refine hom2TopMap5 (snProjFst3Dom G ⋙ snProjSnd2 G ⋙ snProjSnd1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change d.θ010.app A ≫ 𝟙 (d.K.obj (d.H.obj A)) = 𝟙 A ≫ d.θ010.app A
      simp
    · refine hom2TopMap5 (snProjSnd3Dom G ⋙ snProjFst2 G ⋙ snProjFst1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.H.obj A) ≫ 𝟙 (d.H.obj A) = 𝟙 (d.H.obj A) ≫ 𝟙 (d.H.obj A)
      rfl
    · refine hom2TopMap5 (snProjSnd3Dom G ⋙ snProjFst2 G ⋙ snProjSnd1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 A ≫ d.θ010.app A = d.θ010.app A ≫ d.K.map (𝟙 (d.H.obj A))
      simp
    · refine hom2TopMap5 (snProjSnd3Dom G ⋙ snProjSnd2 G ⋙ snProjFst1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 (d.H.obj A) ≫ 𝟙 (d.H.obj A) = 𝟙 (d.H.obj A) ≫ d.H.map (𝟙 A)
      simp
    · refine hom2TopMap5 (snProjSnd3Dom G ⋙ snProjSnd2 G ⋙ snProjSnd1 G) _ _ _ _ A
        (eqToHom_comp_coassoc _ _ _ _ ?_)
      change 𝟙 A ≫ 𝟙 A = 𝟙 A ≫ 𝟙 A
      rfl

/-- Construct a strictly normal colax $\mathscr{D}$-coalgebra from `StrictNormalData G`. -/
noncomputable def StrictNormalData.toColaxCoalgebra {G : CatColaxSq.{u}}
    (d : StrictNormalData G) : ColaxCoalgebra.{u} where
  obj := G
  coact := d.coactHom
  counitCell := eqToHom d.coactHom_counit
  comulCell := d.comulCellHom
  left_identity := by exact coact_left_id d
  right_identity := by exact coact_right_id d
  coassoc := by exact coact_coassoc d

@[simp] lemma StrictNormalData.toColaxCoalgebra_obj {G : CatColaxSq.{u}}
    (d : StrictNormalData G) : d.toColaxCoalgebra.obj = G := rfl

lemma StrictNormalData.toColaxCoalgebra_isStrictlyNormal {G : CatColaxSq.{u}}
    (d : StrictNormalData G) : d.toColaxCoalgebra.IsStrictlyNormal :=
  ⟨d.coactHom_counit, rfl⟩

@[simp] lemma StrictNormalData.toColaxCoalgebra_kleisliRight {G : CatColaxSq.{u}}
    (d : StrictNormalData G) : d.toColaxCoalgebra.kleisliRight = d.K :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ m ↦ by
    rw [ColaxCoalgebra.kleisliRight_map]
    change d.K.map m = eqToHom rfl ≫ d.K.map m ≫ eqToHom rfl; simp)

@[simp] lemma StrictNormalData.toColaxCoalgebra_domEndo {G : CatColaxSq.{u}}
    (d : StrictNormalData G) : d.toColaxCoalgebra.domEndo = d.H :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ m ↦ by
    rw [ColaxCoalgebra.domEndo_map]
    change d.H.map m = eqToHom rfl ≫ d.H.map m ≫ eqToHom rfl; simp)

/-- Characterization of strictly normal colax $\mathscr{D}$-coalgebras: a functor
$G : \mathscr{A} \to \mathscr{X}$ admits a strictly normal colax $\mathscr{D}$-coalgebra structure
if and only if it admits reduced normal prism data `StrictNormalData G`. -/
theorem strictnormalcolaxcoalgebra_iff (G : CatColaxSq.{u}) :
    (∃ c : ColaxCoalgebra.{u}, c.obj = G ∧ c.IsStrictlyNormal) ↔
      Nonempty (StrictNormalData G) :=
  ⟨fun ⟨c, hG, hc⟩ ↦ hG ▸ ⟨c.toStrictNormalData hc⟩,
    fun ⟨d⟩ ↦ ⟨d.toColaxCoalgebra, rfl, d.toColaxCoalgebra_isStrictlyNormal⟩⟩

/-- Sharp characterization: $G$ admits a strictly normal colax $\mathscr{D}$-coalgebra structure
if and only if $G$ admits a left adjoint whose counit is an isomorphism. -/
theorem strictnormalcolaxcoalgebra_iff_leftAdj_isIso_counit (G : CatColaxSq.{u}) :
    (∃ c : ColaxCoalgebra.{u}, c.obj = G ∧ c.IsStrictlyNormal) ↔
      ∃ (K : G.cod ⥤ G.dom) (adj : K ⊣ G.functor), IsIso adj.counit := by
  rw [strictnormalcolaxcoalgebra_iff]
  exact ⟨fun ⟨d⟩ ↦ ⟨d.K, d.leftAdj, d.counit_isIso⟩,
    fun ⟨K, adj, _⟩ ↦ ⟨StrictNormalData.ofAdjIso K adj G.functor (Iso.refl G.functor)⟩⟩

/-- Equivalently, $G : \mathscr{A} \to \mathscr{X}$ admits a strictly normal colax
$\mathscr{D}$-coalgebra structure if and only if $G$ is a fully faithful right adjoint. -/
theorem strictnormalcolaxcoalgebra_iff_fullyFaithfulRightAdj (G : CatColaxSq.{u}) :
    (∃ c : ColaxCoalgebra.{u}, c.obj = G ∧ c.IsStrictlyNormal) ↔
      ∃ (K : G.cod ⥤ G.dom), Nonempty (K ⊣ G.functor) ∧ G.functor.Full ∧ G.functor.Faithful := by
  rw [strictnormalcolaxcoalgebra_iff_leftAdj_isIso_counit]
  exact ⟨fun ⟨K, adj, _⟩ ↦
      ⟨K, ⟨adj⟩, adj.fullyFaithfulROfIsIsoCounit.full, adj.fullyFaithfulROfIsIsoCounit.faithful⟩,
    fun ⟨K, ⟨adj⟩, _, _⟩ ↦ ⟨K, adj, inferInstance⟩⟩

/-! ### Examples `Morita` / `Morita2`: Counterexamples and Sharp Repair -/

/-- Counterexample object for the Morita / ambiadjunction examples: the terminal-object
inclusion $G : \mathbf{1} \to \mathbf{2}$ sending $\star \mapsto \mathrm{true}$. -/
abbrev moritaCounterexampleObj : CatColaxSq.{0} where
  dom := Cat.of (Discrete PUnit)
  cod := Cat.of Bool
  functor := (Functor.const (Discrete PUnit)).obj true

/-- Unique constant functor $K : \mathbf{2} \to \mathbf{1}$, left adjoint to
`moritaCounterexampleObj.functor`. -/
abbrev moritaCounterexampleK : moritaCounterexampleObj.cod ⥤ moritaCounterexampleObj.dom :=
  (Functor.const Bool).obj ⟨PUnit.unit⟩

/-- Adjunction $K \dashv G$ for `moritaCounterexampleObj` with identity counit. -/
def moritaCounterexampleAdj : moritaCounterexampleK ⊣ moritaCounterexampleObj.functor where
  unit :=
    { app := fun b ↦ @homOfLE Bool _ b true (Bool.le_true b)
      naturality := fun _ _ _ ↦ rfl }
  counit :=
    { app := fun x ↦ 𝟙 x
      naturality := fun _ _ _ ↦ rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

lemma moritaCounterexampleAdj_counit_isIso : IsIso moritaCounterexampleAdj.counit := by
  have : ∀ x, IsIso (moritaCounterexampleAdj.counit.app x) := fun x ↦ by
    change IsIso (𝟙 x); infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Strictly normal data on `moritaCounterexampleObj` with $H = G$ and
$\omega = \chi = \mathbf{1}_G$. -/
noncomputable def moritaCounterexampleData : StrictNormalData moritaCounterexampleObj :=
  have : IsIso moritaCounterexampleAdj.counit := moritaCounterexampleAdj_counit_isIso
  StrictNormalData.ofAdjIso moritaCounterexampleK moritaCounterexampleAdj
    moritaCounterexampleObj.functor (Iso.refl moritaCounterexampleObj.functor)

/-- Strictly normal colax $\mathscr{D}$-coalgebra with $H = G$ and $\omega = \chi = \mathbf{1}_G$
whose functor $G$ is not left adjoint to $K$. -/
noncomputable def moritaCounterexample : ColaxCoalgebra.{0} :=
  moritaCounterexampleData.toColaxCoalgebra

lemma moritaCounterexample_isStrictlyNormal : moritaCounterexample.IsStrictlyNormal :=
  moritaCounterexampleData.toColaxCoalgebra_isStrictlyNormal

lemma moritaCounterexample_domEndo_eq :
    moritaCounterexample.domEndo = moritaCounterexample.obj.functor :=
  moritaCounterexampleData.toColaxCoalgebra_domEndo

/-- Refutation of the Morita / ambiadjunction claim: `moritaCounterexample` is a strictly normal
colax $\mathscr{D}$-coalgebra with $H = G$ and $\omega = \chi = \mathbf{1}_G$, yet no adjunction
$G \dashv K$ exists. -/
theorem moritaCounterexample_not_leftAdj :
    IsEmpty (moritaCounterexample.obj.functor ⊣ moritaCounterexample.kleisliRight) := by
  refine ⟨fun adj ↦ ?_⟩
  have adj' : moritaCounterexampleObj.functor ⊣ moritaCounterexampleK :=
    adj.ofNatIsoRight (eqToIso moritaCounterexampleData.toColaxCoalgebra_kleisliRight)
  have hmor : (true : Bool) ⟶ (false : Bool) :=
    (adj'.homEquiv (⟨PUnit.unit⟩ : Discrete PUnit) false).symm (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit))
  exact absurd (leOfHom hmor) (by decide)

/-- Two-object category with a zero object (`zero`) and a non-identity endomorphism on `one`
(`End one = Bool` under `&&`), witnessing a Frobenius functor $G \dashv K \dashv G$ admitting no
strictly normal colax $\mathscr{D}$-coalgebra structure. -/
inductive ZeroTwo : Type
  /-- Zero object of `ZeroTwo`. -/
  | zero
  /-- Non-zero object of `ZeroTwo` with two endomorphisms. -/
  | one
  deriving DecidableEq

/-- Morphisms in `ZeroTwo`. -/
def ZeroTwoHom : ZeroTwo → ZeroTwo → Type
  | .one, .one => Bool
  | _, _ => PUnit

/-- Category structure on `ZeroTwo`. -/
instance instCategoryZeroTwo : Category.{0} ZeroTwo where
  Hom := ZeroTwoHom
  id | .zero => PUnit.unit | .one => true
  comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | .one, .one, .one, a, b => a && b
    | .one, .zero, .one, _, _ => false
    | .zero, _, _, _, _ => PUnit.unit
    | .one, _, .zero, _, _ => PUnit.unit
  id_comp {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_id {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

/-- Terminal functor $G : \mathrm{ZeroTwo} \to \mathbf{1}$. -/
abbrev frobeniusCounterexampleObj : CatColaxSq.{0} where
  dom := Cat.of ZeroTwo
  cod := Cat.of (Discrete PUnit)
  functor := (Functor.const ZeroTwo).obj ⟨PUnit.unit⟩

/-- Zero-object functor $K : \mathbf{1} \to \mathrm{ZeroTwo}$ sending $\star \mapsto
\mathrm{zero}$. -/
abbrev frobeniusCounterexampleK :
    frobeniusCounterexampleObj.cod ⥤ frobeniusCounterexampleObj.dom :=
  (Functor.const (Discrete PUnit)).obj ZeroTwo.zero

/-- Left adjunction $K \dashv G$ for `frobeniusCounterexampleObj`. -/
def frobeniusCounterexample_leftAdj :
    frobeniusCounterexampleK ⊣ frobeniusCounterexampleObj.functor where
  unit := { app := fun x ↦ 𝟙 x }
  counit :=
    { app := fun X ↦ match X with | .zero => PUnit.unit | .one => PUnit.unit
      naturality := fun _ Y _ ↦ by cases Y <;> rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

/-- Right adjunction $G \dashv K$ for `frobeniusCounterexampleObj`, making $G$ a genuine
Frobenius functor $G \dashv K \dashv G$. -/
def frobeniusCounterexample_rightAdj :
    frobeniusCounterexampleObj.functor ⊣ frobeniusCounterexampleK where
  unit :=
    { app := fun X ↦ match X with | .zero => PUnit.unit | .one => PUnit.unit
      naturality := fun X _ _ ↦ by cases X <;> rfl }
  counit := { app := fun x ↦ 𝟙 x }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

/-- Converse obstruction to the Frobenius example: the Frobenius functor
$G : \mathrm{ZeroTwo} \to \mathbf{1}$ ($G \dashv K \dashv G$) admits no strictly normal colax
$\mathscr{D}$-coalgebra structure because $G$ is not faithful. -/
theorem frobeniusCounterexample_no_strictlyNormal :
    ¬ ∃ c : ColaxCoalgebra.{0}, c.obj = frobeniusCounterexampleObj ∧ c.IsStrictlyNormal := by
  rw [strictnormalcolaxcoalgebra_iff_fullyFaithfulRightAdj]
  rintro ⟨_, _, _, hfaith⟩
  let f₀ : (ZeroTwo.one : frobeniusCounterexampleObj.dom) ⟶ ZeroTwo.one := false
  let f₁ : (ZeroTwo.one : frobeniusCounterexampleObj.dom) ⟶ ZeroTwo.one := true
  have hmap : frobeniusCounterexampleObj.functor.map f₀ =
      frobeniusCounterexampleObj.functor.map f₁ := rfl
  exact Bool.false_ne_true
    (@Functor.Faithful.map_injective _ _ _ _ frobeniusCounterexampleObj.functor hfaith
      ZeroTwo.one ZeroTwo.one f₀ f₁ hmap)

/-- Sharp repair for the ambiadjunction example: if in addition the unit $\varrho$ of a strictly
normal colax $\mathscr{D}$-coalgebra is an isomorphism, then $H \dashv K \dashv G$ is an
ambiadjunction. -/
noncomputable def StrictNormalData.ambiadjunction_of_isIso_unit {G : CatColaxSq.{u}}
    (d : StrictNormalData G) [IsIso d.ϱ] : d.H ⊣ d.K := by
  have : IsIso d.leftAdj.unit := ‹IsIso d.ϱ›
  have : IsIso d.leftAdj.counit := d.counit_isIso
  exact d.leftAdj.toEquivalence.symm.toAdjunction.ofNatIsoLeft d.funIso

/-- Sharp repair for the Frobenius example: when the unit $\varrho$ is also an isomorphism,
$G \dashv K \dashv G$ is a Frobenius functor. -/
noncomputable def StrictNormalData.frobenius_of_isIso_unit {G : CatColaxSq.{u}}
    (d : StrictNormalData G) [IsIso d.ϱ] : G.functor ⊣ d.K := by
  have : IsIso d.leftAdj.unit := ‹IsIso d.ϱ›
  have : IsIso d.leftAdj.counit := d.counit_isIso
  exact d.leftAdj.toEquivalence.symm.toAdjunction

end Papers.arxiv_2505_00682
