module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, Jonas Hofer, Christian
   Sattler, "A Note About Models of Synthetic Algebraic Geometry", arXiv:2512.06025,
   https://arxiv.org/abs/2512.06025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CubeCategory.Kan
public import Mathlib.ModelTheory.Syntax

/-!
# Term Models of Equational Theories in Cubical Sets

This module formalizes the general cubical term-model criterion for algebraic first-order
equational theories under standard Lean axioms. Given an algebraic equational theory `T`, we
define the proof-relevant derivation family `EqDer T t u` on closed terms, the set-theoretic
initial term model `SetInitialModel T = E / ~`, cubical homotopy-set models `CubicalEqModel T A`,
homotopy-commuting homomorphisms `CubicalEqHom T A B`, and normal-form data `NormalFormData T`.

## Main declarations

- `AlgEqTheory`, `FinEquation`, `ClosedTerm`, `EqDer`, `DerEquiv`, `derSetoid`,
  `SetInitialModel`, `mkSetModel`, `setInitialModelFun`: algebraic equational theories,
  proof-relevant equational derivations, and the set-theoretic initial term model `E / ~`.
- `realizeTerm`, `realizeClosedTerm`, `CubicalEqModel`, `evalClosedTerm`, `evalClosedTermHom`,
  `eqDer_to_path`, `CubicalEqHom`: cubical (h)set models of `T` and evaluation of closed terms
  and derivations into `1`-cube paths.
- `NormalFormData`, `NormalForms`, `normalFormsEquivSetInitialModel`: idempotent normal-form
  functions equipped with a derivation section `∀ t, EqDer T t (nf t)`.
- `initialCubicalEqHom`, `lemma_2_2_initial_hset_model`, `initial_hset_model_of_equiv`:
  initiality of the constant cubical set `Δ(E / ~)` among cubical (h)set models of `T`,
  including existence of a cubical `T`-homomorphism factoring evaluation up to homotopy,
  uniqueness up to homotopy, `IsHSet` `2`-cell filling for parallel paths, and transport along
  equivalences of set models.

## Source correspondence

From `note.tex` (`arXiv:2512.06025`):

- Section 2.2 (`note.tex`, lines 253–285): `AlgEqTheory`, `EqDer`, `DerEquiv`,
  `SetInitialModel`, `CubicalEqModel`, `NormalFormData`.
- Lemma 2.2 (`\label{norm}`, `note.tex`, lines 264–278): `normalFormsEquivSetInitialModel`,
  `initialCubicalEqHom`, `lemma_2_2_initial_hset_model`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

universe u

/-! ### 1. Algebraic Equational Theories and Proof-Relevant Derivations -/

/-- A finitary equation `(n, lhs, rhs)` in a first-order language `L`, consisting of a pair of
`L`-terms in `n` free variables `Fin n`. -/
abbrev FinEquation (L : FirstOrder.Language.{u, 0}) : Type u :=
  (n : ℕ) × L.Term (Fin n) × L.Term (Fin n)

/-- A first-order algebraic equational theory: a language `L` with no relation symbols together
with a set of finitary equational axioms. -/
structure AlgEqTheory : Type (u + 1) where
  /-- The underlying algebraic first-order language. -/
  L : FirstOrder.Language.{u, 0}
  /-- The language has no relation symbols. -/
  isEmpty_relations : ∀ n, IsEmpty (L.Relations n)
  /-- The set of finitary equational axioms. -/
  axioms : Set (FinEquation L)

/-- Closed terms of a first-order language `L` (terms with empty variable set). -/
abbrev ClosedTerm (L : FirstOrder.Language.{u, 0}) : Type u :=
  L.Term Empty

/-- Proof-relevant (`Type u`-valued) equational derivation `Der(t, u)` between closed terms
`t` and `u` of an algebraic equational theory `T`. -/
inductive EqDer (T : AlgEqTheory.{u}) : ClosedTerm T.L → ClosedTerm T.L → Type u where
  /-- Instantiation of an equational axiom `⟨n, (lhs, rhs)⟩ ∈ T.axioms` by a closed
  substitution `σ : Fin n → ClosedTerm T.L`. -/
  | of_axiom {n : ℕ} (e : T.L.Term (Fin n) × T.L.Term (Fin n)) (he : ⟨n, e⟩ ∈ T.axioms)
      (σ : Fin n → ClosedTerm T.L) : EqDer T (e.1.subst σ) (e.2.subst σ)
  /-- Reflexivity of equational derivation. -/
  | refl (t : ClosedTerm T.L) : EqDer T t t
  /-- Symmetry of equational derivation. -/
  | symm {t u : ClosedTerm T.L} : EqDer T t u → EqDer T u t
  /-- Transitivity of equational derivation. -/
  | trans {t u v : ClosedTerm T.L} : EqDer T t u → EqDer T u v → EqDer T t v
  /-- Congruence for an `n`-ary function symbol `f : T.L.Functions n`. -/
  | func {n : ℕ} (f : T.L.Functions n) (ts us : Fin n → ClosedTerm T.L) :
      (∀ i, EqDer T (ts i) (us i)) →
      EqDer T (FirstOrder.Language.Term.func f ts) (FirstOrder.Language.Term.func f us)

/-- Equivalence relation `t ~ u` on closed terms defined by inhabitation of `EqDer T t u`. -/
@[expose]
def DerEquiv (T : AlgEqTheory.{u}) (t u : ClosedTerm T.L) : Prop :=
  Nonempty (EqDer T t u)

theorem derEquiv_def (T : AlgEqTheory.{u}) :
    DerEquiv T = fun t u ↦ Nonempty (EqDer T t u) := rfl

@[simp]
theorem derEquiv_iff (T : AlgEqTheory.{u}) (t u : ClosedTerm T.L) :
    DerEquiv T t u ↔ Nonempty (EqDer T t u) := Iff.rfl

theorem DerEquiv.refl (T : AlgEqTheory.{u}) (t : ClosedTerm T.L) : DerEquiv T t t :=
  ⟨EqDer.refl t⟩

theorem DerEquiv.symm {T : AlgEqTheory.{u}} {t u : ClosedTerm T.L} (h : DerEquiv T t u) :
    DerEquiv T u t :=
  h.elim fun d ↦ ⟨EqDer.symm d⟩

theorem DerEquiv.trans {T : AlgEqTheory.{u}} {t u v : ClosedTerm T.L}
    (h₁ : DerEquiv T t u) (h₂ : DerEquiv T u v) : DerEquiv T t v :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨EqDer.trans d₁ d₂⟩

/-- The derivation equivalence setoid on `ClosedTerm T.L`. -/
@[expose]
def derSetoid (T : AlgEqTheory.{u}) : Setoid (ClosedTerm T.L) where
  r := DerEquiv T
  iseqv := ⟨DerEquiv.refl T, DerEquiv.symm, DerEquiv.trans⟩

theorem derSetoid_def (T : AlgEqTheory.{u}) :
    derSetoid T = ⟨DerEquiv T, ⟨DerEquiv.refl T, DerEquiv.symm, DerEquiv.trans⟩⟩ := rfl

@[simp]
theorem derSetoid_r (T : AlgEqTheory.{u}) (t u : ClosedTerm T.L) :
    (derSetoid T).r t u ↔ DerEquiv T t u := Iff.rfl

/-- The set-theoretic initial term model `E / ~` of an algebraic equational theory `T`. -/
@[expose]
def SetInitialModel (T : AlgEqTheory.{u}) : Type u :=
  Quotient (derSetoid T)

theorem setInitialModel_def (T : AlgEqTheory.{u}) :
    SetInitialModel T = Quotient (derSetoid T) := rfl

/-- Canonical quotient map `ClosedTerm T.L → SetInitialModel T`. -/
@[expose]
def mkSetModel (T : AlgEqTheory.{u}) (t : ClosedTerm T.L) : SetInitialModel T :=
  Quotient.mk (derSetoid T) t

theorem mkSetModel_def (T : AlgEqTheory.{u}) :
    mkSetModel T = Quotient.mk (derSetoid T) := by rfl

@[simp]
theorem mkSetModel_eq_iff (T : AlgEqTheory.{u}) (t u : ClosedTerm T.L) :
    mkSetModel T t = mkSetModel T u ↔ DerEquiv T t u :=
  Quotient.eq

/-- Surjectivity of `mkSetModel T`. -/
theorem mkSetModel_surjective (T : AlgEqTheory.{u}) : Function.Surjective (mkSetModel T) :=
  Quotient.mk_surjective

/-- Induction principle for `SetInitialModel T`. -/
theorem setInitialModel_ind {T : AlgEqTheory.{u}} {motive : SetInitialModel T → Prop}
    (h : ∀ t : ClosedTerm T.L, motive (mkSetModel T t)) (q : SetInitialModel T) : motive q :=
  Quotient.ind h q

/-- Descent of a function `f : ClosedTerm T.L → β` respecting `DerEquiv T` to
`SetInitialModel T`. -/
def setInitialModelLift {T : AlgEqTheory.{u}} {β : Type*} (f : ClosedTerm T.L → β)
    (hf : ∀ t u, DerEquiv T t u → f t = f u) : SetInitialModel T → β :=
  Quotient.lift f hf

theorem setInitialModelLift_def {T : AlgEqTheory.{u}} {β : Type*} (f : ClosedTerm T.L → β)
    (hf : ∀ t u, DerEquiv T t u → f t = f u) :
    setInitialModelLift f hf = Quotient.lift f hf := by rfl

@[simp]
theorem setInitialModelLift_mk {T : AlgEqTheory.{u}} {β : Type*} (f : ClosedTerm T.L → β)
    (hf : ∀ t u, DerEquiv T t u → f t = f u) (t : ClosedTerm T.L) :
    setInitialModelLift f hf (mkSetModel T t) = f t := by rfl

/-- Interpretation of an `n`-ary function symbol `f : T.L.Functions n` on `SetInitialModel T`. -/
noncomputable def setInitialModelFun (T : AlgEqTheory.{u}) {n : ℕ} (f : T.L.Functions n)
    (xs : Fin n → SetInitialModel T) : SetInitialModel T :=
  mkSetModel T (FirstOrder.Language.Term.func f fun i ↦ Quotient.out (xs i))

theorem setInitialModelFun_def (T : AlgEqTheory.{u}) {n : ℕ} (f : T.L.Functions n) :
    setInitialModelFun T f =
      fun xs ↦ mkSetModel T (FirstOrder.Language.Term.func f fun i ↦ Quotient.out (xs i)) := by
  rfl

@[simp]
theorem setInitialModelFun_mk (T : AlgEqTheory.{u}) {n : ℕ} (f : T.L.Functions n)
    (ts : Fin n → ClosedTerm T.L) :
    setInitialModelFun T f (fun i ↦ mkSetModel T (ts i)) =
      mkSetModel T (FirstOrder.Language.Term.func f ts) := by
  rw [setInitialModelFun_def, mkSetModel_eq_iff]
  have h : ∀ i, DerEquiv T (Quotient.out (mkSetModel T (ts i))) (ts i) := fun i ↦
    (mkSetModel_eq_iff T _ _).mp (Quotient.out_eq (mkSetModel T (ts i)))
  exact ⟨EqDer.func f _ ts fun i ↦ Classical.choice (h i)⟩

/-! ### 2. Constant Cubical Morphisms, Powers, and Paths -/

/-- Lift a `0`-cube function `f₀ : E → A₀` to a morphism `CubeSet.const.obj E ⟶ A` from a
constant cubical set. -/
def constHom {E : Type u} {A : CubeSet.{u}} (f₀ : E → A.obj (op (Cube.mk 0))) :
    CubeSet.const.obj E ⟶ A where
  app m := TypeCat.ofHom fun x ↦ A.map (op (Cube.proj m.unop.dim)) (f₀ x)
  naturality m₁ m₂ φ := by
    refine ConcreteCategory.hom_ext _ _ fun (x : E) ↦ ?_
    change A.map (op (Cube.proj m₂.unop.dim)) (f₀ x) =
      A.map φ (A.map (op (Cube.proj m₁.unop.dim)) (f₀ x))
    have hcomp := ConcreteCategory.congr_hom (A.map_comp (op (Cube.proj m₁.unop.dim)) φ) (f₀ x)
    have hproj : op (Cube.proj m₁.unop.dim) ≫ φ = op (Cube.proj m₂.unop.dim) :=
      Quiver.Hom.unop_inj (Cube.eq_proj _)
    rw [hproj] at hcomp
    exact hcomp

theorem constHom_def {E : Type u} {A : CubeSet.{u}} (f₀ : E → A.obj (op (Cube.mk 0)))
    (m : Cubeᵒᵖ) (x : E) :
    (constHom f₀).app m x = A.map (op (Cube.proj m.unop.dim)) (f₀ x) := by rfl

theorem constHom_app_zero {E : Type u} {A : CubeSet.{u}} (f₀ : E → A.obj (op (Cube.mk 0)))
    (x : E) :
    (constHom f₀).app (op (Cube.mk 0)) x = f₀ x := by
  rw [constHom_def]
  have hproj : op (Cube.proj 0) = 𝟙 (op (Cube.mk 0)) := by
    rw [← op_id]
    exact congrArg op (Cube.eq_proj (𝟙 (Cube.mk 0))).symm
  rw [hproj, A.map_id]
  rfl

/-- Any morphism out of a constant cubical set is determined by its `0`-cube component. -/
theorem constHom_eq_of_app_zero {E : Type u} {A : CubeSet.{u}} (f : CubeSet.const.obj E ⟶ A) :
    f = constHom (fun x : E ↦ f.app (op (Cube.mk 0)) x) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun (x : E) ↦ ?_)
  rcases m with ⟨⟨d⟩⟩
  rw [constHom_def]
  have hnat := ConcreteCategory.congr_hom (f.naturality (op (Cube.proj d))) x
  simpa using hnat

/-- Extensionality for morphisms out of a constant cubical set at `0`-cubes. -/
theorem constHom_ext {E : Type u} {A : CubeSet.{u}} {f g : CubeSet.const.obj E ⟶ A}
    (h : ∀ x : E, f.app (op (Cube.mk 0)) x = g.app (op (Cube.mk 0)) x) : f = g := by
  rw [constHom_eq_of_app_zero f, constHom_eq_of_app_zero g]
  congr 1
  funext x
  exact h x

/-- Construct a cubical homotopy between two morphisms `f, g : CubeSet.const.obj E ⟶ A` from
a pointwise family of `1`-cube paths at `0`-cubes. -/
def constHomotopyOfPath {E : Type u} {A : CubeSet.{u}} {f g : CubeSet.const.obj E ⟶ A}
    (p : ∀ x : E, CubeSet.Path A (f.app (op (Cube.mk 0)) x) (g.app (op (Cube.mk 0)) x)) :
    CubeSet.Homotopy f g where
  hom := constHom (A := CubeSet.pathSpace.obj A) fun x ↦ (p x).val
  hom_d₀ := constHom_ext fun x ↦ by
    change (CubeSet.d₀ A).app (op (Cube.mk 0))
      ((constHom (A := CubeSet.pathSpace.obj A) fun y ↦ (p y).val).app (op (Cube.mk 0)) x) = _
    rw [constHom_app_zero]
    exact (p x).src
  hom_d₁ := constHom_ext fun x ↦ by
    change (CubeSet.d₁ A).app (op (Cube.mk 0))
      ((constHom (A := CubeSet.pathSpace.obj A) fun y ↦ (p y).val).app (op (Cube.mk 0)) x) = _
    rw [constHom_app_zero]
    exact (p x).tgt

/-- Induced morphism `X.power n ⟶ Y.power n` on finite powers of cubical sets. -/
def cubePowerMap {X Y : CubeSet.{u}} (φ : X ⟶ Y) (n : ℕ) : X.power n ⟶ Y.power n :=
  CubeSet.powerLift fun i ↦ CubeSet.powerProj X n i ≫ φ

theorem cubePowerMap_def {X Y : CubeSet.{u}} (φ : X ⟶ Y) (n : ℕ) :
    cubePowerMap φ n = CubeSet.powerLift fun i ↦ CubeSet.powerProj X n i ≫ φ := by rfl

@[simp]
theorem cubePowerMap_proj {X Y : CubeSet.{u}} (φ : X ⟶ Y) (n : ℕ) (i : Fin n) :
    cubePowerMap φ n ≫ CubeSet.powerProj Y n i = CubeSet.powerProj X n i ≫ φ := by
  rw [cubePowerMap_def, CubeSet.powerLift_proj]

@[simp]
theorem cubePowerMap_app {X Y : CubeSet.{u}} (φ : X ⟶ Y) (n : ℕ) (m : Cubeᵒᵖ)
    (xs : Fin n → X.obj m) (i : Fin n) :
    (cubePowerMap φ n).app m xs i = φ.app m (xs i) := by rfl

@[simp]
theorem cubePowerMap_id (X : CubeSet.{u}) (n : ℕ) : cubePowerMap (𝟙 X) n = 𝟙 (X.power n) := by
  apply CubeSet.power_hom_ext
  intro i
  simp [cubePowerMap_proj]

theorem cubePowerMap_comp {X Y Z : CubeSet.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℕ) :
    cubePowerMap (φ ≫ ψ) n = cubePowerMap φ n ≫ cubePowerMap ψ n := by
  ext m xs i
  rfl

/-- Canonical isomorphism `(CubeSet.const.obj E).power n ≅ CubeSet.const.obj (Fin n → E)`. -/
def constPowerIso (E : Type u) (n : ℕ) :
    (CubeSet.const.obj E).power n ≅ CubeSet.const.obj (Fin n → E) where
  hom := { app := fun _ ↦ TypeCat.ofHom id }
  inv := { app := fun _ ↦ TypeCat.ofHom id }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem constPowerIso_hom_app (E : Type u) (n : ℕ) (m : Cubeᵒᵖ) (xs : Fin n → E) :
    (constPowerIso E n).hom.app m xs = xs := by rfl

theorem constPowerIso_inv_app (E : Type u) (n : ℕ) (m : Cubeᵒᵖ) (xs : Fin n → E) :
    (constPowerIso E n).inv.app m xs = xs := by rfl

/-- Construct a cubical homotopy between morphisms `(CubeSet.const.obj E).power n ⟶ A` from a
pointwise family of `1`-cube paths at `0`-cubes. -/
def constPowerHomotopyOfPath {E : Type u} {A : CubeSet.{u}} {n : ℕ}
    {f g : (CubeSet.const.obj E).power n ⟶ A}
    (p : ∀ xs : Fin n → E,
      CubeSet.Path A (f.app (op (Cube.mk 0)) xs) (g.app (op (Cube.mk 0)) xs)) :
    CubeSet.Homotopy f g := by
  have H := constHomotopyOfPath (E := Fin n → E) (A := A)
    (f := (constPowerIso E n).inv ≫ f) (g := (constPowerIso E n).inv ≫ g) p
  have H' := H.whiskerLeft (constPowerIso E n).hom
  simpa [Iso.hom_inv_id_assoc] using H'

/-- Evaluate a cubical homotopy `H : Homotopy f g` at a `0`-cube `x` to obtain a `1`-cube
path from `f₀ x` to `g₀ x`. -/
def homotopyToPath {X Y : CubeSet.{u}} {f g : X ⟶ Y} (H : CubeSet.Homotopy f g)
    (x : X.obj (op (Cube.mk 0))) :
    CubeSet.Path Y (f.app (op (Cube.mk 0)) x) (g.app (op (Cube.mk 0)) x) where
  val := H.hom.app (op (Cube.mk 0)) x
  src := ConcreteCategory.congr_hom (congrArg (fun α : X ⟶ Y ↦ α.app (op (Cube.mk 0))) H.hom_d₀) x
  tgt := ConcreteCategory.congr_hom (congrArg (fun α : X ⟶ Y ↦ α.app (op (Cube.mk 0))) H.hom_d₁) x

/-- Assemble an `n`-tuple of `1`-cube paths in `A` into a `1`-cube path in `A.power n`. -/
def pathPower {A : CubeSet.{u}} {n : ℕ} {xs ys : Fin n → A.obj (op (Cube.mk 0))}
    (ps : ∀ i : Fin n, CubeSet.Path A (xs i) (ys i)) :
    CubeSet.Path (A.power n) xs ys where
  val := fun i ↦ (ps i).val
  src := funext fun i ↦ (ps i).src
  tgt := funext fun i ↦ (ps i).tgt

/-- The `2`-cube boundary (`Boundary 1 A`) formed by two parallel `1`-cube paths `p, q` from
`x` to `y` on the `0`-direction faces and constant reflexive paths on the `1`-direction faces. -/
def parallelPathsBoundary {A : CubeSet.{u}} {x y : A.obj (op (Cube.mk 0))}
    (p q : CubeSet.Path A x y) : CubeSet.Boundary 1 A where
  face i ε :=
    match i.val, ε with
    | 0, false => p.val
    | 0, true => q.val
    | _, false => (CubeSet.Path.refl A x).val
    | _, true => (CubeSet.Path.refl A y).val
  compat {m} hn k₁ k₂ _ ε₁ ε₂ := by
    have hm : m = 0 := by omega
    subst hm
    have hk₁ : k₁ = 0 := Fin.eq_zero k₁
    have hk₂ : k₂ = 0 := Fin.eq_zero k₂
    subst hk₁ hk₂
    rw [CubeSet.faceCast_rfl, CubeSet.faceCast_rfl]
    cases ε₁ <;> cases ε₂
    · exact ((CubeSet.Path.refl A x).src).trans p.src.symm
    · exact ((CubeSet.Path.refl A y).src).trans p.tgt.symm
    · exact ((CubeSet.Path.refl A x).tgt).trans q.src.symm
    · exact ((CubeSet.Path.refl A y).tgt).trans q.tgt.symm

/-- In a homotopy-set cubical set `A` (`IsHSet A`), any two parallel paths `p, q` between `x`
and `y` bound a filled `2`-cube witnessing path uniqueness. -/
theorem hset_path_filler {A : CubeSet.{u}} [CubeSet.IsHSet A] {x y : A.obj (op (Cube.mk 0))}
    (p q : CubeSet.Path A x y) :
    ∃ c : A.obj (op (Cube.mk 2)), ∀ i ε,
      A.map (op (Cube.face 1 i ε)) c = (parallelPathsBoundary p q).face i ε :=
  CubeSet.IsHSet.fillBoundary (parallelPathsBoundary p q)

/-! ### 3. Cubical Models of Algebraic Equational Theories -/

/-- Interpretation of an `L`-term in `n` variables as a cubical set morphism `A.power n ⟶ A`
given interpretations `funMap` of all function symbols. -/
def realizeTerm {L : FirstOrder.Language.{u, 0}} (A : CubeSet.{u})
    (funMap : ∀ {k : ℕ}, L.Functions k → (A.power k ⟶ A)) {n : ℕ} :
    L.Term (Fin n) → (A.power n ⟶ A)
  | .var i => CubeSet.powerProj A n i
  | .func f ts => CubeSet.powerLift (fun i ↦ realizeTerm A funMap (ts i)) ≫ funMap f

@[simp]
theorem realizeTerm_var {L : FirstOrder.Language.{u, 0}} (A : CubeSet.{u})
    (funMap : ∀ {k : ℕ}, L.Functions k → (A.power k ⟶ A)) {n : ℕ} (i : Fin n) :
    realizeTerm A funMap (.var i) = CubeSet.powerProj A n i := by rfl

@[simp]
theorem realizeTerm_func {L : FirstOrder.Language.{u, 0}} (A : CubeSet.{u})
    (funMap : ∀ {k : ℕ}, L.Functions k → (A.power k ⟶ A)) {n k : ℕ} (f : L.Functions k)
    (ts : Fin k → L.Term (Fin n)) :
    realizeTerm A funMap (.func f ts) =
      CubeSet.powerLift (fun i ↦ realizeTerm A funMap (ts i)) ≫ funMap f := by rfl

/-- Interpretation of a closed `L`-term as a global point `CubeSet.pt ⟶ A`. -/
def realizeClosedTerm {L : FirstOrder.Language.{u, 0}} (A : CubeSet.{u})
    (funMap : ∀ {k : ℕ}, L.Functions k → (A.power k ⟶ A)) :
    ClosedTerm L → (CubeSet.pt ⟶ A)
  | .var e => e.elim
  | .func f ts => CubeSet.powerLift (fun i ↦ realizeClosedTerm A funMap (ts i)) ≫ funMap f

@[simp]
theorem realizeClosedTerm_func {L : FirstOrder.Language.{u, 0}} (A : CubeSet.{u})
    (funMap : ∀ {k : ℕ}, L.Functions k → (A.power k ⟶ A)) {k : ℕ} (f : L.Functions k)
    (ts : Fin k → ClosedTerm L) :
    realizeClosedTerm A funMap (.func f ts) =
      CubeSet.powerLift (fun i ↦ realizeClosedTerm A funMap (ts i)) ≫ funMap f := by rfl

private lemma comp_powerLift {W X Y : CubeSet.{u}} {n : ℕ} (h : W ⟶ Y) (f : Fin n → (Y ⟶ X)) :
    h ≫ CubeSet.powerLift f = CubeSet.powerLift fun i ↦ h ≫ f i := by
  apply CubeSet.power_hom_ext
  intro i
  rw [Category.assoc, CubeSet.powerLift_proj, CubeSet.powerLift_proj]

/-- Substitution of closed terms into an open term commutes strictly with cubical term
realization. -/
theorem realizeTerm_subst_closed {L : FirstOrder.Language.{u, 0}} (A : CubeSet.{u})
    (funMap : ∀ {k : ℕ}, L.Functions k → (A.power k ⟶ A)) {n : ℕ}
    (t : L.Term (Fin n)) (σ : Fin n → ClosedTerm L) :
    CubeSet.powerLift (fun i ↦ realizeClosedTerm A funMap (σ i)) ≫ realizeTerm A funMap t =
      realizeClosedTerm A funMap (t.subst σ) := by
  induction t with
  | var i =>
    simp [realizeTerm_var, FirstOrder.Language.Term.subst]
  | func f ts ih =>
    simp only [realizeTerm_func, FirstOrder.Language.Term.subst, realizeClosedTerm_func]
    rw [← Category.assoc, comp_powerLift]
    congr 2
    funext i
    exact ih i

/-- A cubical homotopy-set model of an algebraic equational theory `T` on a cubical set `A`:
`A` is a Kan homotopy set equipped with cubical operations `funMap` satisfying every axiom
of `T` up to cubical homotopy. -/
class CubicalEqModel (T : AlgEqTheory.{u}) (A : CubeSet.{u}) : Type u where
  /-- Kan fibrancy of `A`. -/
  isKan : CubeSet.IsKan A
  /-- Homotopy-set (`0`-truncation) property of `A`. -/
  isHSet : CubeSet.IsHSet A
  /-- Interpretation of each `n`-ary function symbol as a cubical morphism `A.power n ⟶ A`. -/
  funMap {n : ℕ} (f : T.L.Functions n) : A.power n ⟶ A
  /-- Every equational axiom of `T` holds up to cubical homotopy in `A`. -/
  axiom_homotopy : ∀ e ∈ T.axioms,
    CubeSet.Homotopy (realizeTerm A funMap e.2.1) (realizeTerm A funMap e.2.2)

/-- Evaluation of a closed term `t : ClosedTerm T.L` to a `0`-cube of a cubical `T`-model `A`. -/
def evalClosedTerm (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A]
    (t : ClosedTerm T.L) : A.obj (op (Cube.mk 0)) :=
  (realizeClosedTerm A (CubicalEqModel.funMap (T := T)) t).app (op (Cube.mk 0)) PUnit.unit

theorem evalClosedTerm_def (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A] :
    evalClosedTerm T A = fun t ↦
      (realizeClosedTerm A (CubicalEqModel.funMap (T := T)) t).app (op (Cube.mk 0)) PUnit.unit := by
  rfl

@[simp]
theorem evalClosedTerm_func (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A]
    {k : ℕ} (f : T.L.Functions k) (ts : Fin k → ClosedTerm T.L) :
    evalClosedTerm T A (.func f ts) =
      (CubicalEqModel.funMap (T := T) (A := A) f).app (op (Cube.mk 0))
        (fun i ↦ evalClosedTerm T A (ts i)) := by rfl

/-- The evaluation morphism `ev : Δ(ClosedTerm T.L) ⟶ A` associated to a cubical `T`-model `A`. -/
def evalClosedTermHom (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A] :
    CubeSet.const.obj (ClosedTerm T.L) ⟶ A :=
  constHom (evalClosedTerm T A)

theorem evalClosedTermHom_def (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A] :
    evalClosedTermHom T A = constHom (evalClosedTerm T A) := by rfl

theorem evalClosedTermHom_app_zero (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A]
    (t : ClosedTerm T.L) :
    (evalClosedTermHom T A).app (op (Cube.mk 0)) t = evalClosedTerm T A t :=
  constHom_app_zero (evalClosedTerm T A) t

/-- Soundness of proof-relevant equational derivations in any cubical `T`-model: every
derivation `d : EqDer T t u` yields an explicit `1`-cube path between `evalClosedTerm T A t`
and `evalClosedTerm T A u`. -/
noncomputable def eqDer_to_path (T : AlgEqTheory.{u}) (A : CubeSet.{u}) [CubicalEqModel T A] :
    ∀ {t u : ClosedTerm T.L}, EqDer T t u →
      CubeSet.Path A (evalClosedTerm T A t) (evalClosedTerm T A u)
  | _, _, .of_axiom e he σ => by
    let g := CubeSet.powerLift fun i ↦
      realizeClosedTerm A (CubicalEqModel.funMap (T := T)) (σ i)
    have H := (CubicalEqModel.axiom_homotopy (T := T) (A := A) ⟨_, e⟩ he).whiskerLeft g
    rw [realizeTerm_subst_closed, realizeTerm_subst_closed] at H
    exact homotopyToPath H PUnit.unit
  | _, _, .refl t => CubeSet.Path.refl A (evalClosedTerm T A t)
  | _, _, .symm d =>
    have := CubicalEqModel.isKan (T := T) (A := A)
    (eqDer_to_path T A d).symm
  | _, _, .trans d₁ d₂ =>
    have := CubicalEqModel.isKan (T := T) (A := A)
    (eqDer_to_path T A d₁).trans (eqDer_to_path T A d₂)
  | _, _, .func f _ _ ds =>
    (pathPower fun i ↦ eqDer_to_path T A (ds i)).map (CubicalEqModel.funMap (T := T) f)

/-- A cubical homomorphism of `T`-models from `A` to `B`: a morphism of cubical sets commuting
with all operations of `T` up to cubical homotopy. -/
structure CubicalEqHom (T : AlgEqTheory.{u}) (A B : CubeSet.{u})
    [CubicalEqModel T A] [CubicalEqModel T B] : Type u where
  /-- Underlying morphism of cubical sets. -/
  toHom : A ⟶ B
  /-- Commutation with every `n`-ary operation up to cubical homotopy. -/
  map_fun : ∀ {n : ℕ} (f : T.L.Functions n),
    CubeSet.Homotopy (CubicalEqModel.funMap (T := T) f ≫ toHom)
      (cubePowerMap toHom n ≫ CubicalEqModel.funMap (T := T) f)

/-- Precompose a cubical `T`-homomorphism with a strictly operation-preserving cubical
morphism. -/
def CubicalEqHom.precompStrict {T : AlgEqTheory.{u}} {A B C : CubeSet.{u}}
    [CubicalEqModel T A] [CubicalEqModel T B] [CubicalEqModel T C]
    (e : A ⟶ B)
    (he : ∀ {n : ℕ} (f : T.L.Functions n),
      CubicalEqModel.funMap (T := T) (A := A) f ≫ e =
        cubePowerMap e n ≫ CubicalEqModel.funMap (T := T) (A := B) f)
    (φ : CubicalEqHom T B C) : CubicalEqHom T A C where
  toHom := e ≫ φ.toHom
  map_fun {n} f := by
    have h1 : CubicalEqModel.funMap (T := T) (A := A) f ≫ (e ≫ φ.toHom) =
        cubePowerMap e n ≫ (CubicalEqModel.funMap (T := T) (A := B) f ≫ φ.toHom) := by
      rw [← Category.assoc, he f, Category.assoc]
    have h2 : cubePowerMap (e ≫ φ.toHom) n ≫ CubicalEqModel.funMap (T := T) (A := C) f =
        cubePowerMap e n ≫
          (cubePowerMap φ.toHom n ≫ CubicalEqModel.funMap (T := T) (A := C) f) := by
      rw [cubePowerMap_comp, Category.assoc]
    rw [h1, h2]
    exact (φ.map_fun f).whiskerLeft (cubePowerMap e n)

/-- Cubical operation morphism on `CubeSet.const.obj (SetInitialModel T)` induced by
`setInitialModelFun T f`. -/
noncomputable def setInitialFunMap (T : AlgEqTheory.{u}) {n : ℕ} (f : T.L.Functions n) :
    (CubeSet.const.obj (SetInitialModel T)).power n ⟶ CubeSet.const.obj (SetInitialModel T) where
  app _ := TypeCat.ofHom (setInitialModelFun T f)

theorem setInitialFunMap_app (T : AlgEqTheory.{u}) {n : ℕ} (f : T.L.Functions n)
    (m : Cubeᵒᵖ) (xs : Fin n → SetInitialModel T) :
    (setInitialFunMap T f).app m xs = setInitialModelFun T f xs := by rfl

/-- Realizing an open term `t` in `CubeSet.const.obj (SetInitialModel T)` on quotient classes
agrees with substituting closed representatives. -/
theorem realizeTerm_setInitial (T : AlgEqTheory.{u}) {n : ℕ} (t : T.L.Term (Fin n))
    (m : Cubeᵒᵖ) (σ : Fin n → ClosedTerm T.L) :
    (realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) t).app m
      (fun i ↦ mkSetModel T (σ i)) = mkSetModel T (t.subst σ) := by
  induction t with
  | var i =>
    rw [realizeTerm_var]
    rfl
  | func f ts ih =>
    rw [realizeTerm_func]
    have hstep :
        ((CubeSet.powerLift fun i ↦
            realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) (ts i)) ≫
          setInitialFunMap T f).app m (fun j ↦ mkSetModel T (σ j)) =
        setInitialModelFun T f (fun i ↦
          (realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) (ts i)).app m
            (fun j ↦ mkSetModel T (σ j))) := rfl
    rw [hstep]
    have hfun : (fun i ↦
      (realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) (ts i)).app m
        (fun j ↦ mkSetModel T (σ j))) = fun i ↦ mkSetModel T ((ts i).subst σ) :=
      funext ih
    rw [hfun, setInitialModelFun_mk]
    rfl

/-- Canonical `CubicalEqModel T` structure on the constant cubical set
`CubeSet.const.obj (SetInitialModel T)`. -/
noncomputable instance instCubicalEqModelSetInitial (T : AlgEqTheory.{u}) :
    CubicalEqModel T (CubeSet.const.obj (SetInitialModel T)) where
  isKan := CubeSet.instIsKanConst (SetInitialModel T)
  isHSet := CubeSet.instIsHSetConst (SetInitialModel T)
  funMap f := setInitialFunMap T f
  axiom_homotopy e he := by
    rcases e with ⟨n, s, t⟩
    apply CubeSet.Homotopy.ofEq
    ext m xs
    change (realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) s).app m xs =
      (realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) t).app m xs
    have hxs : xs = fun i ↦ mkSetModel T (Quotient.out (xs i)) :=
      funext fun i ↦ (Quotient.out_eq (xs i)).symm
    rw [hxs, realizeTerm_setInitial, realizeTerm_setInitial, mkSetModel_eq_iff]
    exact ⟨EqDer.of_axiom (s, t) he (fun i ↦ Quotient.out (xs i))⟩

theorem setInitialModel_funMap_app (T : AlgEqTheory.{u}) {n : ℕ} (f : T.L.Functions n)
    (m : Cubeᵒᵖ) (xs : Fin n → SetInitialModel T) :
    (CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f).app m xs =
      setInitialModelFun T f xs := by rfl

/-! ### 4. Normal Form Data and Initiality of Constant Term Models -/

/-- Normal form data for an algebraic equational theory `T`: an idempotent normal form
function `nf : ClosedTerm T.L → ClosedTerm T.L` characterizing `DerEquiv T` together with a
derivation section `∀ t, EqDer T t (nf t)`. -/
structure NormalFormData (T : AlgEqTheory.{u}) : Type u where
  /-- Normal form function on closed terms. -/
  nf : ClosedTerm T.L → ClosedTerm T.L
  /-- Idempotence of the normal form function. -/
  idem : ∀ t, nf (nf t) = nf t
  /-- Equivalence of closed terms is characterized by equality of normal forms. -/
  equiv_iff : ∀ t u, DerEquiv T t u ↔ nf t = nf u
  /-- Derivation section witnessing `EqDer T t (nf t)` for every closed term `t`. -/
  section_der : ∀ t, EqDer T t (nf t)

/-- The subtype of closed terms in normal form with respect to `d : NormalFormData T`. -/
@[expose]
def NormalForms {T : AlgEqTheory.{u}} (d : NormalFormData T) : Type u :=
  { t : ClosedTerm T.L // d.nf t = t }

theorem normalForms_def {T : AlgEqTheory.{u}} (d : NormalFormData T) :
    NormalForms d = { t : ClosedTerm T.L // d.nf t = t } := rfl

/-- Canonical bijection between the subtype `NormalForms d` of terms in normal form and the
set-theoretic quotient `SetInitialModel T`. -/
def normalFormsEquivSetInitialModel {T : AlgEqTheory.{u}} (d : NormalFormData T) :
    NormalForms d ≃ SetInitialModel T where
  toFun x := mkSetModel T x.1
  invFun := setInitialModelLift (fun t ↦ ⟨d.nf t, d.idem t⟩) fun t u h ↦
    Subtype.ext ((d.equiv_iff t u).mp h)
  left_inv x := Subtype.ext x.2
  right_inv := setInitialModel_ind fun t ↦
    (mkSetModel_eq_iff T _ _).mpr ⟨EqDer.symm (d.section_der t)⟩

@[simp]
theorem normalFormsEquivSetInitialModel_apply {T : AlgEqTheory.{u}} (d : NormalFormData T)
    (x : NormalForms d) :
    normalFormsEquivSetInitialModel d x = mkSetModel T x.1 := by rfl

@[simp]
theorem normalFormsEquivSetInitialModel_symm_mk {T : AlgEqTheory.{u}} (d : NormalFormData T)
    (t : ClosedTerm T.L) :
    ((normalFormsEquivSetInitialModel d).symm (mkSetModel T t)).1 = d.nf t := by rfl

/-- The canonical initial cubical `T`-homomorphism `Δ(E / ~) ⟶ A` induced by normal form data
`d : NormalFormData T`. -/
noncomputable def initialCubicalEqHom {T : AlgEqTheory.{u}} (d : NormalFormData T)
    (A : CubeSet.{u}) [CubicalEqModel T A] :
    CubicalEqHom T (CubeSet.const.obj (SetInitialModel T)) A where
  toHom := constHom fun q ↦
    evalClosedTerm T A ((normalFormsEquivSetInitialModel d).symm q).1
  map_fun {n} f := by
    apply constPowerHomotopyOfPath
    intro xs
    let ts : Fin n → ClosedTerm T.L :=
      fun k ↦ ((normalFormsEquivSetInitialModel d).symm (xs k)).1
    have hxs : xs = fun k ↦ mkSetModel T (ts k) :=
      funext fun k ↦ ((normalFormsEquivSetInitialModel d).apply_symm_apply (xs k)).symm
    have hlhs :
        (CubicalEqModel.funMap (T := T) f ≫ constHom fun q ↦
            evalClosedTerm T A ((normalFormsEquivSetInitialModel d).symm q).1).app
          (op (Cube.mk 0)) xs = evalClosedTerm T A (d.nf (.func f ts)) := by
      change (constHom fun q ↦
        evalClosedTerm T A ((normalFormsEquivSetInitialModel d).symm q).1).app (op (Cube.mk 0))
        ((CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f).app
          (op (Cube.mk 0)) xs) = _
      rw [setInitialModel_funMap_app, constHom_app_zero, hxs, setInitialModelFun_mk,
        normalFormsEquivSetInitialModel_symm_mk]
    have hrhs :
        (cubePowerMap (constHom fun q ↦
            evalClosedTerm T A ((normalFormsEquivSetInitialModel d).symm q).1) n ≫
          CubicalEqModel.funMap (T := T) (A := A) f).app (op (Cube.mk 0)) xs =
          evalClosedTerm T A (.func f ts) := by
      change (CubicalEqModel.funMap (T := T) (A := A) f).app (op (Cube.mk 0))
        (fun k ↦ (constHom fun q ↦
          evalClosedTerm T A ((normalFormsEquivSetInitialModel d).symm q).1).app
            (op (Cube.mk 0)) (xs k)) = _
      simp only [constHom_app_zero, evalClosedTerm_func]
      rfl
    rw [hlhs, hrhs]
    exact eqDer_to_path T A (EqDer.symm (d.section_der (.func f ts)))

theorem initialCubicalEqHom_app_zero_mk {T : AlgEqTheory.{u}} (d : NormalFormData T)
    (A : CubeSet.{u}) [CubicalEqModel T A] (t : ClosedTerm T.L) :
    (initialCubicalEqHom d A).toHom.app (op (Cube.mk 0)) (mkSetModel T t) =
      evalClosedTerm T A (d.nf t) := by
  change (constHom fun q ↦
    evalClosedTerm T A ((normalFormsEquivSetInitialModel d).symm q).1).app (op (Cube.mk 0))
    (mkSetModel T t) = _
  rw [constHom_app_zero, normalFormsEquivSetInitialModel_symm_mk]

/-- Every cubical `T`-homomorphism `i : Δ(E / ~) ⟶ A` agrees with term evaluation up to a
`1`-cube path on every closed term `t`. -/
noncomputable def cubicalEqHom_eval_path {T : AlgEqTheory.{u}} {A : CubeSet.{u}}
    [CubicalEqModel T A]
    (i : CubicalEqHom T (CubeSet.const.obj (SetInitialModel T)) A) :
    ∀ t : ClosedTerm T.L,
      CubeSet.Path A (i.toHom.app (op (Cube.mk 0)) (mkSetModel T t)) (evalClosedTerm T A t)
  | .var e => e.elim
  | .func f ts => by
    have := CubicalEqModel.isKan (T := T) (A := A)
    have p1 := homotopyToPath (i.map_fun f) (fun k ↦ mkSetModel T (ts k))
    have hsrc :
        (CubicalEqModel.funMap (T := T) f ≫ i.toHom).app (op (Cube.mk 0))
          (fun k ↦ mkSetModel T (ts k)) =
          i.toHom.app (op (Cube.mk 0)) (mkSetModel T (.func f ts)) := by
      change i.toHom.app (op (Cube.mk 0))
        ((CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f).app
          (op (Cube.mk 0)) (fun k ↦ mkSetModel T (ts k))) = _
      rw [setInitialModel_funMap_app, setInitialModelFun_mk]
    have htgt :
        (cubePowerMap i.toHom _ ≫ CubicalEqModel.funMap (T := T) (A := A) f).app (op (Cube.mk 0))
          (fun k ↦ mkSetModel T (ts k)) =
          (CubicalEqModel.funMap (T := T) (A := A) f).app (op (Cube.mk 0))
            (fun k ↦ i.toHom.app (op (Cube.mk 0)) (mkSetModel T (ts k))) := rfl
    rw [hsrc, htgt] at p1
    have p2 := (pathPower fun k ↦ cubicalEqHom_eval_path i (ts k)).map
      (CubicalEqModel.funMap (T := T) (A := A) f)
    exact p1.trans p2

/-- Any two cubical `T`-homomorphisms out of `CubeSet.const.obj (SetInitialModel T)` into a
cubical `T`-model `A` are homotopic. -/
noncomputable def cubicalEqHom_homotopy_unique {T : AlgEqTheory.{u}} {A : CubeSet.{u}}
    [CubicalEqModel T A]
    (i₁ i₂ : CubicalEqHom T (CubeSet.const.obj (SetInitialModel T)) A) :
    CubeSet.Homotopy i₁.toHom i₂.toHom := by
  have := CubicalEqModel.isKan (T := T) (A := A)
  apply constHomotopyOfPath
  intro q
  have hq : mkSetModel T (Quotient.out q) = q := Quotient.out_eq q
  have p₁ := cubicalEqHom_eval_path i₁ (Quotient.out q)
  have p₂ := cubicalEqHom_eval_path i₂ (Quotient.out q)
  rw [hq] at p₁ p₂
  exact p₁.trans p₂.symm

/-- Given normal form data `d : NormalFormData T` (an idempotent normal form function `nf`
with derivation section `∀ t, EqDer T t (nf t)`), the constant cubical set
`CubeSet.const.obj (SetInitialModel T)` is the initial cubical homotopy-set model of `T`:
1. `NormalForms d ≃ SetInitialModel T`;
2. for every cubical `T`-model `A`, there is a cubical `T`-homomorphism `i : Δ(E / ~) ⟶ A`
   such that `Δ(mk ∘ nf) ≫ i` is homotopic to `evalClosedTermHom T A`;
3. any two cubical `T`-homomorphisms `i₁, i₂ : Δ(E / ~) ⟶ A` are homotopic; and
4. any two parallel paths in `A` admit a filled `2`-cube boundary via `IsHSet.fillBoundary`. -/
theorem lemma_2_2_initial_hset_model {T : AlgEqTheory.{u}} (d : NormalFormData T)
    (A : CubeSet.{u}) [CubicalEqModel T A] :
    Nonempty (NormalForms d ≃ SetInitialModel T) ∧
      (∃ i : CubicalEqHom T (CubeSet.const.obj (SetInitialModel T)) A,
        Nonempty (CubeSet.Homotopy
          (CubeSet.const.map (TypeCat.ofHom fun t ↦ mkSetModel T (d.nf t)) ≫ i.toHom)
          (evalClosedTermHom T A))) ∧
      (∀ i₁ i₂ : CubicalEqHom T (CubeSet.const.obj (SetInitialModel T)) A,
        Nonempty (CubeSet.Homotopy i₁.toHom i₂.toHom)) ∧
      (∀ {x y : A.obj (op (Cube.mk 0))} (p q : CubeSet.Path A x y),
        ∃ c : A.obj (op (Cube.mk 2)), ∀ i ε,
          A.map (op (Cube.face 1 i ε)) c = (parallelPathsBoundary p q).face i ε) := by
  refine ⟨⟨normalFormsEquivSetInitialModel d⟩, ?_, ?_, ?_⟩
  · refine ⟨initialCubicalEqHom d A, ⟨constHomotopyOfPath fun t ↦ ?_⟩⟩
    have hlhs :
        (CubeSet.const.map (TypeCat.ofHom fun s ↦ mkSetModel T (d.nf s)) ≫
          (initialCubicalEqHom d A).toHom).app (op (Cube.mk 0)) t =
          evalClosedTerm T A (d.nf t) := by
      change (initialCubicalEqHom d A).toHom.app (op (Cube.mk 0)) (mkSetModel T (d.nf t)) = _
      rw [initialCubicalEqHom_app_zero_mk, d.idem]
    rw [hlhs, evalClosedTermHom_app_zero]
    exact eqDer_to_path T A (EqDer.symm (d.section_der t))
  · intro i₁ i₂
    exact ⟨cubicalEqHom_homotopy_unique i₁ i₂⟩
  · intro x y p q
    have := CubicalEqModel.isHSet (T := T) (A := A)
    exact hset_path_filler p q

/-- Transport initiality of `CubeSet.const.obj (SetInitialModel T)` along an equivalence
`e : SetInitialModel T ≃ Q` whose cubical model structure on `CubeSet.const.obj Q` agrees
strictly with `setInitialModelFun T`. -/
theorem initial_hset_model_of_equiv {T : AlgEqTheory.{u}} {Q : Type u}
    (d : NormalFormData T) [CubicalEqModel T (CubeSet.const.obj Q)]
    (e : SetInitialModel T ≃ Q)
    (he : ∀ {n : ℕ} (f : T.L.Functions n) (xs : Fin n → SetInitialModel T),
      e (setInitialModelFun T f xs) =
        (CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f).app (op (Cube.mk 0))
          (fun k ↦ e (xs k)))
    (A : CubeSet.{u}) [CubicalEqModel T A] :
    (∃ i : CubicalEqHom T (CubeSet.const.obj Q) A,
      Nonempty (CubeSet.Homotopy
        (CubeSet.const.map (TypeCat.ofHom fun t ↦ e (mkSetModel T (d.nf t))) ≫ i.toHom)
        (evalClosedTermHom T A))) ∧
      (∀ i₁ i₂ : CubicalEqHom T (CubeSet.const.obj Q) A,
        Nonempty (CubeSet.Homotopy i₁.toHom i₂.toHom)) ∧
      (∀ {x y : A.obj (op (Cube.mk 0))} (p q : CubeSet.Path A x y),
        ∃ c : A.obj (op (Cube.mk 2)), ∀ i ε,
          A.map (op (Cube.face 1 i ε)) c = (parallelPathsBoundary p q).face i ε) := by
  have he_hom : ∀ {n : ℕ} (f : T.L.Functions n),
      CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f ≫
        CubeSet.const.map (TypeCat.ofHom e) =
        cubePowerMap (CubeSet.const.map (TypeCat.ofHom e)) n ≫
          CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f := by
    intro n f
    refine NatTrans.ext (funext fun m ↦
      ConcreteCategory.hom_ext _ _ fun (xs : Fin n → SetInitialModel T) ↦ ?_)
    rcases m with ⟨⟨d⟩⟩
    have hnat := ConcreteCategory.congr_hom
      ((CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f).naturality
        (op (Cube.proj d))) (fun k ↦ e (xs k))
    have hlhs :
        (CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f ≫
          CubeSet.const.map (TypeCat.ofHom e)).app (op (Cube.mk d)) xs =
        e (setInitialModelFun T f xs) := rfl
    have hrhs' :
        (cubePowerMap (CubeSet.const.map (TypeCat.ofHom e)) n ≫
          CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f).app (op (Cube.mk d)) xs =
        (CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f).app (op (Cube.mk d))
          (fun k ↦ e (xs k)) := rfl
    rw [hlhs, hrhs', he f xs]
    simpa using hnat.symm
  have he_symm : ∀ {n : ℕ} (f : T.L.Functions n),
      CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f ≫
        CubeSet.const.map (TypeCat.ofHom e.symm) =
        cubePowerMap (CubeSet.const.map (TypeCat.ofHom e.symm)) n ≫
          CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f := by
    intro n f
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun (ys : Fin n → Q) ↦ ?_)
    rcases m with ⟨⟨d⟩⟩
    have hnat := ConcreteCategory.congr_hom
      ((CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f).naturality
        (op (Cube.proj d))) ys
    have hrhs :
        (cubePowerMap (CubeSet.const.map (TypeCat.ofHom e.symm)) n ≫
          CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj (SetInitialModel T)) f).app
          (op (Cube.mk d)) ys =
        setInitialModelFun T f (fun k ↦ e.symm (ys k)) := rfl
    rw [hrhs]
    apply e.injective
    have hlhs :
        ((CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f ≫
          CubeSet.const.map (TypeCat.ofHom e.symm)).app (op (Cube.mk d)) ys : SetInitialModel T) =
        e.symm ((CubicalEqModel.funMap (T := T) (A := CubeSet.const.obj Q) f).app
          (op (Cube.mk d)) ys) := rfl
    rw [hlhs, e.apply_symm_apply, he f (fun k ↦ e.symm (ys k))]
    have hys : (fun k ↦ e (e.symm (ys k))) = ys := funext fun k ↦ e.apply_symm_apply (ys k)
    rw [hys]
    simpa using hnat
  obtain ⟨_, ⟨i₀, ⟨H₀⟩⟩, huniq, hfill⟩ := lemma_2_2_initial_hset_model d A
  refine ⟨?_, ?_, hfill⟩
  · refine ⟨i₀.precompStrict (CubeSet.const.map (TypeCat.ofHom e.symm)) he_symm, ⟨?_⟩⟩
    have hcomp :
        CubeSet.const.map (TypeCat.ofHom fun t ↦ e (mkSetModel T (d.nf t))) ≫
          (i₀.precompStrict (CubeSet.const.map (TypeCat.ofHom e.symm)) he_symm).toHom =
          CubeSet.const.map (TypeCat.ofHom fun t ↦ mkSetModel T (d.nf t)) ≫ i₀.toHom := by
      refine NatTrans.ext (funext fun m ↦
        ConcreteCategory.hom_ext _ _ fun (t : ClosedTerm T.L) ↦ ?_)
      change i₀.toHom.app m (e.symm (e (mkSetModel T (d.nf t)))) =
        i₀.toHom.app m (mkSetModel T (d.nf t))
      rw [e.symm_apply_apply]
    rw [hcomp]
    exact H₀
  · intro i₁ i₂
    obtain ⟨H⟩ := huniq (i₁.precompStrict (CubeSet.const.map (TypeCat.ofHom e)) he_hom)
      (i₂.precompStrict (CubeSet.const.map (TypeCat.ofHom e)) he_hom)
    have H' := H.whiskerLeft (CubeSet.const.map (TypeCat.ofHom e.symm))
    have h1 : CubeSet.const.map (TypeCat.ofHom e.symm) ≫
        (i₁.precompStrict (CubeSet.const.map (TypeCat.ofHom e)) he_hom).toHom = i₁.toHom := by
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun (y : Q) ↦ ?_)
      change i₁.toHom.app m (e (e.symm y)) = i₁.toHom.app m y
      rw [e.apply_symm_apply]
    have h2 : CubeSet.const.map (TypeCat.ofHom e.symm) ≫
        (i₂.precompStrict (CubeSet.const.map (TypeCat.ofHom e)) he_hom).toHom = i₂.toHom := by
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun (y : Q) ↦ ?_)
      change i₂.toHom.app m (e (e.symm y)) = i₂.toHom.app m y
      rw [e.apply_symm_apply]
    rw [h1, h2] at H'
    exact ⟨H'⟩

end Papers.arxiv_2512_06025
