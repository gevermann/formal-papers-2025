module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barreto Joaquim Reizi, "A 2-Categorical
   Bridge Between Henkin Constructions and Lawvere's Fixed-Point Theorem: Unifying Completeness
   and Compactness", arXiv:2504.03797 (v1), https://arxiv.org/abs/2504.03797. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.LawvereFixedPoint
public import PaperLib.Logic.NeighborhoodModal.CanonicalModel
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Satisfiability

/-!
# Categorical Preliminaries, Theories, Models, and Lawvere Refutation (`arXiv:2504.03797v1`)

This module formalizes the foundational definitions and Section 2 / Appendix statements of
`arXiv:2504.03797v1` on canonical `Mathlib` and `PaperLib` carriers, together with the
refutations of the paper's unguarded Lawvere fixed-point formulation and cross-theory functor
typing on `Mod`.

## Main declarations
* `Papers.arxiv_2504_03797.categoryLawsVerified`,
  `Papers.arxiv_2504_03797.cartesianCurry`,
  `Papers.arxiv_2504_03797.existsUnique_cartesianClosed_triangle`,
  `Papers.arxiv_2504_03797.cartesianClosedTriangle_types`: formalization of Definitions 2.1–2.2
  and the `\xymatrix` currying triangle on `CategoryTheory.Category`,
  `CartesianMonoidalCategory`, and `MonoidalClosed`.
* `Papers.arxiv_2504_03797.TheoryObj`,
  `Papers.arxiv_2504_03797.ConsistentTheory`,
  `Papers.arxiv_2504_03797.TheoryHom`: formalization of Definitions 2.3 and 2.5 (`Th`), with
  `Category` instances.
* `Papers.arxiv_2504_03797.SameTheoryModel`,
  `Papers.arxiv_2504_03797.SameTheoryModelHom`,
  `Papers.arxiv_2504_03797.def2_6_no_crossTheory_functor`: formalization of Definition 2.6
  (`Mod`) as same-theory model homomorphisms and proof that no cross-theory functor `Th ⥤ Mod`
  can exist over changing theories/signatures.
* `Papers.arxiv_2504_03797.FiberedModel`,
  `Papers.arxiv_2504_03797.FiberedModelHom`,
  `Papers.arxiv_2504_03797.no_modelAssignment_with_hom`,
  `Papers.arxiv_2504_03797.no_functor_to_fiberedModel`,
  `Papers.arxiv_2504_03797.consistentTheory_and_sameTheoryModel_nonempty`: even if `Mod` is
  repaired into the fibered category of models over theory translations, no model-selecting
  functor `Th ⥤ FiberedModel` exists; paired with non-vacuity witnesses for `Th` and `Mod`.
* `Papers.arxiv_2504_03797.lawvere_fixedPoint_of_isPointSurjective`,
  `Papers.arxiv_2504_03797.lawvere_without_pointSurjective_false`: sound Lawvere fixed-point
  theorem and refutation of Section 2.3's point-surjectivity-free statement via `Bool.not`.
* `Papers.arxiv_2504_03797.quasicategory_weakKan_hornFilling`,
  `Papers.arxiv_2504_03797.kripke_canonical_truth_equivalence`,
  `Papers.arxiv_2504_03797.kripke_canonical_logic_equivalence`,
  `Papers.arxiv_2504_03797.kripke_model_truth_equivalence_of_valid`,
  `Papers.arxiv_2504_03797.kripke_mcs_equiv_not_model_invariant`: formalization of
  the Appendix remark on quasi-categories and the rectified Appendix Kripke modal logic example
  (`ex:kripke-modal`, `main.tex:1503-1510`, separating valid `Λ`-equivalence from
  world-level MCS equivalence).

## Source correspondence
* `main.tex`:
  - Definition 2.1 (`L317-332`): `categoryLawsVerified`.
  - Definition 2.2 (`L334-354`, diagram `L346-350`): `cartesianCurry`,
    `existsUnique_cartesianClosed_triangle`, `cartesianClosedTriangle_types`.
  - Definition 2.3 (`L356-362`): `TheoryObj`.
  - Definition 2.4 (`L364-376`): `Theory.ModelType` via `SameTheoryModel`.
  - Definition 2.5 (`L383-389`, `L1257`): `TheoryHom`, `ConsistentTheory`,
    `instCategoryTheoryObj`, `instCategoryConsistentTheory`.
  - Definition 2.6 (`L391-412`, `L1258`): `SameTheoryModel`, `SameTheoryModelHom`,
    `def2_6_no_crossTheory_functor`, `FiberedModel`, `no_modelAssignment_with_hom`,
    `no_functor_to_fiberedModel`.
  - Section 2.3 Lawvere (`L436-456`, `L111-115`): `lawvere_fixedPoint_of_isPointSurjective`,
    `lawvere_without_pointSurjective_false`.
  - Appendix remark on quasi-categories (`L1527-1530`): `quasicategory_weakKan_hornFilling`.
  - Appendix Kripke modal logic example (`L1503-1510`): rectified modal formulation via
    `kripke_canonical_truth_equivalence`, `kripke_canonical_logic_equivalence`,
    `kripke_model_truth_equivalence_of_valid`, and `kripke_mcs_equiv_not_model_invariant`.
-/

public section

namespace Papers.arxiv_2504_03797

open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped FirstOrder CartesianClosed Simplicial

universe u v w

/-! ### 1. Categories and Cartesian Closed Categories (Definitions 2.1–2.2) -/

section CategoriesAndCCC

/-- Verification of Definition 2.1 (`main.tex:317-332`) on `CategoryTheory.Category`: left
identity, right identity, and associativity of morphism composition. -/
theorem categoryLawsVerified {C : Type u} [Category.{v} C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    𝟙 W ≫ f = f ∧ f ≫ 𝟙 X = f ∧ (f ≫ g) ≫ h = f ≫ g ≫ h :=
  ⟨Category.id_comp f, Category.comp_id f, Category.assoc f g h⟩

/-- The curried transpose `Λf : Z ⟶ (A ⟹ B)` associated to `f : Z ⊗ A ⟶ B` matching the
`Z × A` domain order of Definition 2.2 (`main.tex:346-350`). -/
noncomputable def cartesianCurry {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {Z A B : C} (f : Z ⊗ A ⟶ B) : Z ⟶ (A ⟹ B) :=
  MonoidalClosed.curry (lift (snd A Z) (fst A Z) ≫ f)

private lemma swap_comp_swap {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (X Y : C) : lift (snd X Y) (fst X Y) ≫ lift (snd Y X) (fst Y X) = 𝟙 (X ⊗ Y) := by
  ext <;> simp

private lemma swap_whiskerLeft {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {Z X A : C} (g : Z ⟶ X) :
    lift (snd Z A) (fst Z A) ≫ (A ◁ g) = (g ▷ A) ≫ lift (snd X A) (fst X A) := by
  ext <;> simp

/-- Universal currying property and commutative triangle `\xymatrix` of Definition 2.2
(`main.tex:334-354`, `L346-350`): for every `f : Z ⊗ A ⟶ B`, `Λf := cartesianCurry f` is the unique
morphism `Z ⟶ (A ⟹ B)` factoring `f` through `(Λf ▷ A)` and swapped evaluation. -/
theorem existsUnique_cartesianClosed_triangle {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {Z A B : C} (f : Z ⊗ A ⟶ B) :
    ∃! g : Z ⟶ (A ⟹ B),
      (g ▷ A) ≫ lift (snd (A ⟹ B) A) (fst (A ⟹ B) A) ≫ (ihom.ev A).app B = f := by
  refine ⟨cartesianCurry f, ?_, fun g hg ↦ ?_⟩
  · have hleft :
        (cartesianCurry f ▷ A) ≫ lift (snd (A ⟹ B) A) (fst (A ⟹ B) A) ≫ (ihom.ev A).app B =
          lift (snd Z A) (fst Z A) ≫ (A ◁ cartesianCurry f) ≫ (ihom.ev A).app B := by
      rw [← Category.assoc, ← swap_whiskerLeft, Category.assoc]
    dsimp only
    rw [hleft, ← uncurry_eq, cartesianCurry, uncurry_curry, ← Category.assoc, swap_comp_swap,
      Category.id_comp]
  · have hg' : lift (snd Z A) (fst Z A) ≫ uncurry g = f := by
      rw [uncurry_eq, ← Category.assoc, swap_whiskerLeft, Category.assoc]
      exact hg
    have hg'' := congrArg (fun k : Z ⊗ A ⟶ B ↦ lift (snd A Z) (fst A Z) ≫ k) hg'
    rw [← Category.assoc, swap_comp_swap, Category.id_comp] at hg''
    rw [cartesianCurry, ← hg'', curry_uncurry]

/-- Instantiation of Definition 2.2 on the canonical cartesian closed category `Type 0`. -/
theorem cartesianClosedTriangle_types (Z A B : Type 0) (f : Z ⊗ A ⟶ B) :
    ∃! g : Z ⟶ (A ⟹ B),
      (g ▷ A) ≫ lift (snd (A ⟹ B) A) (fst (A ⟹ B) A) ≫ (ihom.ev A).app B = f :=
  existsUnique_cartesianClosed_triangle f

end CategoriesAndCCC

/-! ### 2. Categories of Theories `Th` and Models `Mod` (Definitions 2.3–2.6) -/

section TheoriesAndModels

/-- A first-order theory `(Σ, T)` as in Definition 2.3 (`main.tex:356-362`), pairing a language
`FirstOrder.Language` with a set of sentences `lang.Theory`. -/
@[ext]
structure TheoryObj : Type (max u v + 1) where
  /-- The underlying first-order signature (constants, functions, relations). -/
  lang : FirstOrder.Language.{u, v}
  /-- The set of first-order sentences (axioms). -/
  theory : lang.Theory

/-- A theory translation (morphism in `Th`) as in Definition 2.5 (`main.tex:383-389`): a
language homomorphism `toLHom : T₁.lang →ᴸ T₂.lang` preserving syntactic derivability
`Theory.Provable`. -/
@[ext]
structure TheoryHom (T₁ T₂ : TheoryObj.{u, v}) : Type (max u v) where
  /-- Underlying symbol translation between signatures. -/
  toLHom : T₁.lang →ᴸ T₂.lang
  /-- Preservation of provable sentences (`T₁ ⊢ σ → T₂ ⊢ φ(σ)`). -/
  map_provable : ∀ σ : T₁.lang.Sentence,
    Theory.Provable T₁.theory σ → Theory.Provable T₂.theory (toLHom.onSentence σ)

namespace TheoryHom

/-- Identity theory translation on `T`. -/
@[expose] def id (T : TheoryObj.{u, v}) : TheoryHom T T where
  toLHom := LHom.id T.lang
  map_provable σ h := by
    have hEq : (LHom.id T.lang).onSentence σ = σ := by
      change (LHom.id T.lang).onBoundedFormula σ = σ
      rw [LHom.id_onBoundedFormula]; rfl
    rwa [hEq]

/-- Composition of theory translations. -/
@[expose] def comp {T₁ T₂ T₃ : TheoryObj.{u, v}} (ψ : TheoryHom T₂ T₃) (φ : TheoryHom T₁ T₂) :
    TheoryHom T₁ T₃ where
  toLHom := ψ.toLHom.comp φ.toLHom
  map_provable σ h := by
    have hEq :
        (ψ.toLHom.comp φ.toLHom).onSentence σ =
          ψ.toLHom.onSentence (φ.toLHom.onSentence σ) := by
      change (ψ.toLHom.comp φ.toLHom).onBoundedFormula σ = _
      rw [LHom.comp_onBoundedFormula]; rfl
    rw [hEq]
    exact ψ.map_provable _ (φ.map_provable _ h)

/-- Any language homomorphism sending axioms `T₁.theory` into `T₂.theory` preserves derivability
of sentences and therefore induces a `TheoryHom T₁ T₂`. -/
@[expose] noncomputable def ofSubset {T₁ T₂ : TheoryObj.{u, v}} (φ : T₁.lang →ᴸ T₂.lang)
    (hsub : φ.onTheory T₁.theory ⊆ T₂.theory) : TheoryHom T₁ T₂ where
  toLHom := φ
  map_provable σ hprov := by
    rw [Theory.provable_iff_models] at hprov ⊢
    rw [Theory.models_sentence_iff]
    intro M
    let _ : T₁.lang.Structure M := φ.reduct M
    have _ : M ⊨ T₁.theory :=
      (LHom.onTheory_model φ T₁.theory).mp (Theory.Model.mono M.is_model hsub)
    exact (LHom.realize_onSentence (M := (M : Type _)) φ σ).mpr (hprov.realize_sentence M)

@[simp]
lemma ofSubset_toLHom {T₁ T₂ : TheoryObj.{u, v}} (φ : T₁.lang →ᴸ T₂.lang)
    (hsub : φ.onTheory T₁.theory ⊆ T₂.theory) :
    (ofSubset φ hsub).toLHom = φ := rfl

end TheoryHom

instance instCategoryTheoryObj : Category TheoryObj.{u, v} where
  Hom T₁ T₂ := TheoryHom T₁ T₂
  id := TheoryHom.id
  comp φ ψ := TheoryHom.comp ψ φ
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Syntactically consistent first-order theories (`¬ Provable T ⊥`), matching the standing object
convention for `Th` (`main.tex:788, 1257`). -/
@[ext]
structure ConsistentTheory : Type (max u v + 1) where
  /-- The underlying `(Σ, T)` theory pair. -/
  toTheoryObj : TheoryObj.{u, v}
  /-- Syntactic consistency `¬ (T ⊢ ⊥)`. -/
  consistent : ¬ Theory.Provable toTheoryObj.theory (⊥ : toTheoryObj.lang.Sentence)

instance instCategoryConsistentTheory : Category ConsistentTheory.{u, v} where
  Hom T₁ T₂ := TheoryHom T₁.toTheoryObj T₂.toTheoryObj
  id T := TheoryHom.id T.toTheoryObj
  comp φ ψ := TheoryHom.comp ψ φ
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Literal category `Mod` of Definition 2.6 (`main.tex:391-412`): objects are bundled models
`Theory.ModelType` paired with their theory, and morphisms exist only between models of the
**same** theory `T`. -/
structure SameTheoryModel : Type (max u v w + 1) where
  /-- The theory modeled by `model`. -/
  theoryObj : TheoryObj.{u, v}
  /-- The nonempty `theoryObj.lang`-structure modeling `theoryObj.theory`. -/
  model : theoryObj.theory.ModelType.{u, v, w}

/-- Same-theory model homomorphism in `SameTheoryModel`, matching Definition 2.6(2)
(`main.tex:399-410`). -/
structure SameTheoryModelHom (M N : SameTheoryModel.{u, v, w}) : Type (max u v w) where
  /-- Proof that `M` and `N` are models of the same theory. -/
  theory_eq : M.theoryObj = N.theoryObj
  /-- Underlying function between model domains. -/
  toFun : M.model → N.model
  /-- Preservation of function symbol interpretations. -/
  map_fun' : ∀ {n} (f : M.theoryObj.lang.Functions n) (x : Fin n → M.model),
    toFun (Structure.funMap f x) =
      Structure.funMap (theory_eq ▸ f : N.theoryObj.lang.Functions n) (toFun ∘ x) := by
    intros; trivial
  /-- Preservation of relation symbol interpretations. -/
  map_rel' : ∀ {n} (R : M.theoryObj.lang.Relations n) (x : Fin n → M.model),
    Structure.RelMap R x →
      Structure.RelMap (theory_eq ▸ R : N.theoryObj.lang.Relations n) (toFun ∘ x) := by
    intros; trivial

@[ext]
lemma SameTheoryModelHom.ext {M N : SameTheoryModel.{u, v, w}} {f g : SameTheoryModelHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  rcases f with ⟨hf, ff, hf1, hf2⟩
  rcases g with ⟨hg, gf, hg1, hg2⟩
  have hfl : hf = hg := Subsingleton.elim _ _
  subst hfl
  have hfun : ff = gf := funext h
  subst hfun
  rfl

/-- Identity morphism on `SameTheoryModel`. -/
@[expose] def SameTheoryModelHom.id (M : SameTheoryModel.{u, v, w}) : SameTheoryModelHom M M where
  theory_eq := rfl
  toFun x := x
  map_fun' _ _ := rfl
  map_rel' _ _ h := h

@[simp]
lemma SameTheoryModelHom.toFun_id (M : SameTheoryModel.{u, v, w}) (x : M.model) :
    (SameTheoryModelHom.id M).toFun x = x := rfl

/-- Composition of morphisms in `SameTheoryModel`. -/
@[expose] def SameTheoryModelHom.comp {M N P : SameTheoryModel.{u, v, w}}
    (g : SameTheoryModelHom N P) (f : SameTheoryModelHom M N) : SameTheoryModelHom M P where
  theory_eq := f.theory_eq.trans g.theory_eq
  toFun := g.toFun ∘ f.toFun
  map_fun' fn x := by
    have hcomp :
        ∀ (T₁ T₂ T₃ : TheoryObj.{u, v}) (h12 : T₁ = T₂) (h23 : T₂ = T₃)
          (M₁ : T₁.theory.ModelType.{u, v, w}) (M₂ : T₂.theory.ModelType.{u, v, w})
          (M₃ : T₃.theory.ModelType.{u, v, w})
          (ff : M₁ → M₂) (gf : M₂ → M₃)
          (hf1 : ∀ {n} (fn' : T₁.lang.Functions n) (x' : Fin n → M₁),
            ff (Structure.funMap fn' x') = Structure.funMap (h12 ▸ fn') (ff ∘ x'))
          (hg1 : ∀ {n} (fn' : T₂.lang.Functions n) (x' : Fin n → M₂),
            gf (Structure.funMap fn' x') = Structure.funMap (h23 ▸ fn') (gf ∘ x'))
          {n} (fn0 : T₁.lang.Functions n) (x0 : Fin n → M₁),
          gf (ff (Structure.funMap fn0 x0)) =
            Structure.funMap ((h12.trans h23) ▸ fn0) ((gf ∘ ff) ∘ x0) := by
      rintro T₁ T₂ T₃ rfl rfl M₁ M₂ M₃ ff gf hf1 hg1 n fn0 x0
      dsimp [Function.comp]
      rw [hf1 fn0 x0, hg1 fn0 (ff ∘ x0)]
      rfl
    exact hcomp M.theoryObj N.theoryObj P.theoryObj f.theory_eq g.theory_eq
      M.model N.model P.model f.toFun g.toFun f.map_fun' g.map_fun' fn x
  map_rel' R x hx := by
    have hcomp :
        ∀ (T₁ T₂ T₃ : TheoryObj.{u, v}) (h12 : T₁ = T₂) (h23 : T₂ = T₃)
          (M₁ : T₁.theory.ModelType.{u, v, w}) (M₂ : T₂.theory.ModelType.{u, v, w})
          (M₃ : T₃.theory.ModelType.{u, v, w})
          (ff : M₁ → M₂) (gf : M₂ → M₃)
          (hf2 : ∀ {n} (R' : T₁.lang.Relations n) (x' : Fin n → M₁),
            Structure.RelMap R' x' → Structure.RelMap (h12 ▸ R') (ff ∘ x'))
          (hg2 : ∀ {n} (R' : T₂.lang.Relations n) (x' : Fin n → M₂),
            Structure.RelMap R' x' → Structure.RelMap (h23 ▸ R') (gf ∘ x'))
          {n} (R0 : T₁.lang.Relations n) (x0 : Fin n → M₁),
          Structure.RelMap R0 x0 →
            Structure.RelMap ((h12.trans h23) ▸ R0) ((gf ∘ ff) ∘ x0) := by
      rintro T₁ T₂ T₃ rfl rfl M₁ M₂ M₃ ff gf hf2 hg2 n R0 x0 hx0
      exact hg2 R0 (ff ∘ x0) (hf2 R0 x0 hx0)
    exact hcomp M.theoryObj N.theoryObj P.theoryObj f.theory_eq g.theory_eq
      M.model N.model P.model f.toFun g.toFun f.map_rel' g.map_rel' R x hx

@[simp]
lemma SameTheoryModelHom.toFun_comp {M N P : SameTheoryModel.{u, v, w}}
    (g : SameTheoryModelHom N P) (f : SameTheoryModelHom M N) (x : M.model) :
    (SameTheoryModelHom.comp g f).toFun x = g.toFun (f.toFun x) := rfl

instance instCategorySameTheoryModel : Category SameTheoryModel.{u, v, w} where
  Hom M N := SameTheoryModelHom M N
  id := SameTheoryModelHom.id
  comp f g := SameTheoryModelHom.comp g f
  id_comp _ := SameTheoryModelHom.ext fun _ ↦ by simp
  comp_id _ := SameTheoryModelHom.ext fun _ ↦ by simp
  assoc _ _ _ := SameTheoryModelHom.ext fun _ ↦ by simp

/-- Repaired cross-theory (fibered) model category: objects are pairs `(T, M ⊨ T)` and morphisms
`(M, T₁) → (N, T₂)` bundle a theory translation `φ : T₁ ⟶ T₂` with a function preserving
translated function and relation symbols. -/
structure FiberedModel : Type (max u v w + 1) where
  /-- The base theory. -/
  theoryObj : TheoryObj.{u, v}
  /-- The nonempty model of `theoryObj`. -/
  model : theoryObj.theory.ModelType.{u, v, w}

/-- Cross-theory model morphism over a `TheoryHom`. -/
structure FiberedModelHom (M N : FiberedModel.{u, v, w}) : Type (max u v w) where
  /-- The underlying theory translation. -/
  toTheoryHom : TheoryHom M.theoryObj N.theoryObj
  /-- Underlying function between model domains. -/
  toFun : M.model → N.model
  /-- Preservation of function symbol interpretations along `toTheoryHom.toLHom`. -/
  map_fun' : ∀ {n} (f : M.theoryObj.lang.Functions n) (x : Fin n → M.model),
    toFun (Structure.funMap f x) =
      Structure.funMap (toTheoryHom.toLHom.onFunction f) (toFun ∘ x) := by
    intros; trivial
  /-- Preservation of relation symbol interpretations along `toTheoryHom.toLHom`. -/
  map_rel' : ∀ {n} (R : M.theoryObj.lang.Relations n) (x : Fin n → M.model),
    Structure.RelMap R x →
      Structure.RelMap (toTheoryHom.toLHom.onRelation R) (toFun ∘ x) := by
    intros; trivial

lemma FiberedModelHom.map_constants {M N : FiberedModel.{u, v, w}} (f : FiberedModelHom M N)
    (c : M.theoryObj.lang.Constants) :
    f.toFun (c : M.model) =
      ((f.toTheoryHom.toLHom.onFunction c : N.theoryObj.lang.Constants) : N.model) := by
  have h := f.map_fun' c default
  have hdef : f.toFun ∘ (default : Fin 0 → M.model) = default := funext fun i ↦ i.elim0
  rw [hdef] at h
  exact h

/-- Identity morphism in `FiberedModel`. -/
@[expose] def FiberedModelHom.id (M : FiberedModel.{u, v, w}) : FiberedModelHom M M where
  toTheoryHom := TheoryHom.id M.theoryObj
  toFun x := x
  map_fun' _ _ := rfl
  map_rel' _ _ h := h

/-- Composition of cross-theory morphisms in `FiberedModel`. -/
@[expose] def FiberedModelHom.comp {M N P : FiberedModel.{u, v, w}}
    (g : FiberedModelHom N P) (f : FiberedModelHom M N) : FiberedModelHom M P where
  toTheoryHom := TheoryHom.comp g.toTheoryHom f.toTheoryHom
  toFun := g.toFun ∘ f.toFun
  map_fun' := fun fn xs ↦ by
    dsimp [Function.comp]
    rw [f.map_fun' fn xs, g.map_fun' (f.toTheoryHom.toLHom.onFunction fn) (f.toFun ∘ xs)]
    rfl
  map_rel' := fun r xs hx ↦
    g.map_rel' (f.toTheoryHom.toLHom.onRelation r) (f.toFun ∘ xs) (f.map_rel' r xs hx)

@[ext]
lemma FiberedModelHom.ext {M N : FiberedModel.{u, v, w}} {f g : FiberedModelHom M N}
    (ht : f.toTheoryHom = g.toTheoryHom) (hh : ∀ x, f.toFun x = g.toFun x) : f = g := by
  rcases f with ⟨ft, ff, hf1, hf2⟩
  rcases g with ⟨gt, gf, hg1, hg2⟩
  dsimp at ht hh
  subst ht
  have hfun : ff = gf := funext hh
  subst hfun
  rfl

instance instCategoryFiberedModel : Category FiberedModel.{u, v, w} where
  Hom M N := FiberedModelHom M N
  id := FiberedModelHom.id
  comp f g := FiberedModelHom.comp g f
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-! ### 3. Counterexample Theories and Impossibility of `Th ⥤ Mod` -/

/-- Three-constant signature `{0, 1, 2}` (`a, b, c`) used across theory-translation refutations. -/
abbrev threeConstLang : FirstOrder.Language.{0, 0} :=
  Language.constantsOn (Fin 3)

/-- Constant symbol `0, 1, 2` viewed in `threeConstLang.Constants`. -/
@[expose] def threeConstSymb (i : Fin 3) : threeConstLang.Constants := i

/-- Constant symbol term `0, 1, 2 : threeConstLang.Term Empty`. -/
@[expose] def threeConstTerm (i : Fin 3) : threeConstLang.Term Empty :=
  Constants.term (L := threeConstLang) (threeConstSymb i)

@[simp]
lemma threeConstTerm_realize {M : Type w} [threeConstLang.Structure M] (v : Empty → M)
    (i : Fin 3) :
    (threeConstTerm i).realize v = ((threeConstSymb i : threeConstLang.Constants) : M) :=
  Term.realize_constants

/-- The sentence `a = b ∨ b = c` (`0 = 1 ∨ 1 = 2`) in `threeConstLang`. -/
@[expose] def disjEqSentence : threeConstLang.Sentence :=
  (threeConstTerm 0).equal (threeConstTerm 1) ⊔ (threeConstTerm 1).equal (threeConstTerm 2)

/-- The sentence `a ≠ b` (`0 ≠ 1`) in `threeConstLang`. -/
@[expose] def neABSentence : threeConstLang.Sentence :=
  ((threeConstTerm 0).equal (threeConstTerm 1)).not

/-- The sentence `b ≠ c` (`1 ≠ 2`) in `threeConstLang`. -/
@[expose] def neBCSentence : threeConstLang.Sentence :=
  ((threeConstTerm 1).equal (threeConstTerm 2)).not

/-- Sentence set `{a = b ∨ b = c}` over `threeConstLang`. -/
@[expose] def threeConstDisjSet : threeConstLang.Theory :=
  {disjEqSentence}

/-- Sentence set `{a = b ∨ b = c, a ≠ b}` over `threeConstLang`. -/
@[expose] def threeConstNeABSet : threeConstLang.Theory :=
  {disjEqSentence, neABSentence}

/-- Sentence set `{a = b ∨ b = c, b ≠ c}` over `threeConstLang`. -/
@[expose] def threeConstNeBCSet : threeConstLang.Theory :=
  {disjEqSentence, neBCSentence}

/-- Realization of `disjEqSentence` (`a = b ∨ b = c`) in a `threeConstLang`-structure. -/
@[simp]
theorem realize_disjEqSentence {M : Type w} [threeConstLang.Structure M] :
    M ⊨ disjEqSentence ↔
      ((threeConstSymb 0 : threeConstLang.Constants) : M) =
        (threeConstSymb 1 : threeConstLang.Constants) ∨
      ((threeConstSymb 1 : threeConstLang.Constants) : M) =
        (threeConstSymb 2 : threeConstLang.Constants) := by
  rw [Sentence.Realize, disjEqSentence, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_equal, threeConstTerm_realize, threeConstTerm_realize,
    threeConstTerm_realize]

/-- Realization of `neABSentence` (`a ≠ b`) in a `threeConstLang`-structure. -/
@[simp]
theorem realize_neABSentence {M : Type w} [threeConstLang.Structure M] :
    M ⊨ neABSentence ↔
      ((threeConstSymb 0 : threeConstLang.Constants) : M) ≠
        (threeConstSymb 1 : threeConstLang.Constants) := by
  rw [Sentence.Realize, neABSentence, Formula.realize_not, Formula.realize_equal,
    threeConstTerm_realize, threeConstTerm_realize]

/-- Realization of `neBCSentence` (`b ≠ c`) in a `threeConstLang`-structure. -/
@[simp]
theorem realize_neBCSentence {M : Type w} [threeConstLang.Structure M] :
    M ⊨ neBCSentence ↔
      ((threeConstSymb 1 : threeConstLang.Constants) : M) ≠
        (threeConstSymb 2 : threeConstLang.Constants) := by
  rw [Sentence.Realize, neBCSentence, Formula.realize_not, Formula.realize_equal,
    threeConstTerm_realize, threeConstTerm_realize]

/-- Membership characterization for `threeConstDisjSet`. -/
@[simp]
theorem mem_threeConstDisjSet_iff (σ : threeConstLang.Sentence) :
    σ ∈ threeConstDisjSet ↔ σ = disjEqSentence :=
  Iff.rfl

/-- Membership characterization for `threeConstNeABSet`. -/
@[simp]
theorem mem_threeConstNeABSet_iff (σ : threeConstLang.Sentence) :
    σ ∈ threeConstNeABSet ↔ σ = disjEqSentence ∨ σ = neABSentence :=
  Iff.rfl

/-- Membership characterization for `threeConstNeBCSet`. -/
@[simp]
theorem mem_threeConstNeBCSet_iff (σ : threeConstLang.Sentence) :
    σ ∈ threeConstNeBCSet ↔ σ = disjEqSentence ∨ σ = neBCSentence :=
  Iff.rfl

/-- Empty theory over `Language.empty`. -/
@[expose] def emptyTheoryObj : TheoryObj.{0, 0} :=
  ⟨Language.empty, ∅⟩

/-- Empty consistent theory in `ConsistentTheory`. -/
@[expose] def emptyConsistentTheory : ConsistentTheory.{0, 0} where
  toTheoryObj := emptyTheoryObj
  consistent := not_provable_bot_empty Language.empty

/-- Theory `T = {a = b ∨ b = c}`. -/
@[expose] def threeConstDisjTheoryObj : TheoryObj.{0, 0} :=
  ⟨threeConstLang, threeConstDisjSet⟩

/-- Theory `T₁ = {a = b ∨ b = c, a ≠ b}`. -/
@[expose] def threeConstNeABTheoryObj : TheoryObj.{0, 0} :=
  ⟨threeConstLang, threeConstNeABSet⟩

/-- Theory `T₂ = {a = b ∨ b = c, b ≠ c}`. -/
@[expose] def threeConstNeBCTheoryObj : TheoryObj.{0, 0} :=
  ⟨threeConstLang, threeConstNeBCSet⟩

/-- Explicit `threeConstLang`-structure on `Fin 2` sending `(a, b, c) ↦ (0, 1, 1)`. -/
@[expose, instance_reducible]
def fin2ModelNeABStruct : threeConstLang.Structure (Fin 2) :=
  constantsOn.structure ![0, 1, 1]

/-- Explicit `threeConstLang`-structure on `Fin 2` sending `(a, b, c) ↦ (0, 0, 1)`. -/
@[expose, instance_reducible]
def fin2ModelNeBCStruct : threeConstLang.Structure (Fin 2) :=
  constantsOn.structure ![0, 0, 1]

/-- `Fin 2` equipped with `fin2ModelNeABStruct` models `threeConstNeABSet`. -/
theorem fin2ModelNeAB_models :
    @Theory.Model threeConstLang (Fin 2) fin2ModelNeABStruct threeConstNeABSet := by
  let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
  rw [Theory.model_iff]
  rintro σ (rfl | rfl)
  · rw [realize_disjEqSentence]
    right
    rfl
  · rw [realize_neABSentence]
    change (![0, 1, 1] : Fin 3 → Fin 2) 0 ≠ (![0, 1, 1] : Fin 3 → Fin 2) 1
    decide

/-- `Fin 2` equipped with `fin2ModelNeBCStruct` models `threeConstNeBCSet`. -/
theorem fin2ModelNeBC_models :
    @Theory.Model threeConstLang (Fin 2) fin2ModelNeBCStruct threeConstNeBCSet := by
  let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeBCStruct
  rw [Theory.model_iff]
  rintro σ (rfl | rfl)
  · rw [realize_disjEqSentence]
    left
    rfl
  · rw [realize_neBCSentence]
    change (![0, 0, 1] : Fin 3 → Fin 2) 1 ≠ (![0, 0, 1] : Fin 3 → Fin 2) 2
    decide

/-- Consistent theory `{a = b ∨ b = c}`. -/
@[expose] def threeConstDisjConsistent : ConsistentTheory.{0, 0} where
  toTheoryObj := threeConstDisjTheoryObj
  consistent hbot := by
    let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
    have hM : (Fin 2) ⊨ threeConstNeABSet := fin2ModelNeAB_models
    have hsub : threeConstDisjSet ⊆ threeConstNeABSet := by
      intro x hx; simp_all [threeConstDisjSet, threeConstNeABSet]
    exact @Theory.Provable.models threeConstLang threeConstNeABSet _ _
      (Theory.Provable.mono hsub hbot) (Theory.Model.bundled hM) Empty.elim default

/-- Consistent theory `{a = b ∨ b = c, a ≠ b}`. -/
@[expose] def threeConstNeABConsistent : ConsistentTheory.{0, 0} where
  toTheoryObj := threeConstNeABTheoryObj
  consistent hbot := by
    let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
    exact @Theory.Provable.models threeConstLang threeConstNeABSet _ _
      hbot (Theory.Model.bundled fin2ModelNeAB_models) Empty.elim default

/-- Consistent theory `{a = b ∨ b = c, b ≠ c}`. -/
@[expose] def threeConstNeBCConsistent : ConsistentTheory.{0, 0} where
  toTheoryObj := threeConstNeBCTheoryObj
  consistent hbot := by
    let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeBCStruct
    exact @Theory.Provable.models threeConstLang threeConstNeBCSet _ _
      hbot (Theory.Model.bundled fin2ModelNeBC_models) Empty.elim default

/-- Inclusion translation from `emptyConsistentTheory` to `threeConstDisjConsistent`. -/
@[expose] noncomputable def emptyToDisjHom : emptyConsistentTheory ⟶ threeConstDisjConsistent :=
  TheoryHom.ofSubset (LHom.ofIsEmpty Language.empty threeConstLang) (by
    change (LHom.ofIsEmpty Language.empty threeConstLang).onTheory ∅ ⊆ threeConstDisjSet
    rw [LHom.onTheory, Set.image_empty]
    exact Set.empty_subset _)

/-- Inclusion translation `T → T₁` (`{a = b ∨ b = c} → {a = b ∨ b = c, a ≠ b}`). -/
@[expose] noncomputable def disjToNeABHom :
    threeConstDisjConsistent ⟶ threeConstNeABConsistent :=
  TheoryHom.ofSubset (LHom.id threeConstLang) (by
    change (LHom.id threeConstLang).onTheory threeConstDisjSet ⊆ threeConstNeABSet
    intro x hx
    simp only [LHom.mem_onTheory, threeConstDisjSet, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, rfl, rfl⟩
    change ((LHom.id threeConstLang).onBoundedFormula disjEqSentence) ∈ threeConstNeABSet
    rw [LHom.id_onBoundedFormula]
    simp [threeConstNeABSet])

@[simp]
lemma disjToNeABHom_toLHom : disjToNeABHom.toLHom = LHom.id threeConstLang := rfl

/-- Inclusion translation `T → T₂` (`{a = b ∨ b = c} → {a = b ∨ b = c, b ≠ c}`). -/
@[expose] noncomputable def disjToNeBCHom :
    threeConstDisjConsistent ⟶ threeConstNeBCConsistent :=
  TheoryHom.ofSubset (LHom.id threeConstLang) (by
    change (LHom.id threeConstLang).onTheory threeConstDisjSet ⊆ threeConstNeBCSet
    intro x hx
    simp only [LHom.mem_onTheory, threeConstDisjSet, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, rfl, rfl⟩
    change ((LHom.id threeConstLang).onBoundedFormula disjEqSentence) ∈ threeConstNeBCSet
    rw [LHom.id_onBoundedFormula]
    simp [threeConstNeBCSet])

@[simp]
lemma disjToNeBCHom_toLHom : disjToNeBCHom.toLHom = LHom.id threeConstLang := rfl

/-- **Disproof of cross-theory functoriality into Definition 2.6's `Mod`** (`main.tex:391-412`):
since `SameTheoryModel` only has morphisms between models of the same theory, no functor
`ConsistentTheory ⥤ SameTheoryModel` can track underlying theories (`(Φ.obj T).theoryObj = T`). -/
theorem def2_6_no_crossTheory_functor :
    ¬ ∃ Φ : ConsistentTheory.{0, 0} ⥤ SameTheoryModel.{0, 0, w},
      ∀ T : ConsistentTheory.{0, 0}, (Φ.obj T).theoryObj = T.toTheoryObj := by
  rintro ⟨Φ, hobj⟩
  have heq : emptyTheoryObj = threeConstDisjTheoryObj :=
    (hobj emptyConsistentTheory).symm.trans
      ((Φ.map emptyToDisjHom :
          SameTheoryModelHom (Φ.obj emptyConsistentTheory) (Φ.obj threeConstDisjConsistent)
        ).theory_eq.trans (hobj threeConstDisjConsistent))
  have hcard := congrArg (fun T : TheoryObj.{0, 0} ↦ Nonempty (T.lang.Functions 0)) heq
  dsimp [emptyTheoryObj, threeConstDisjTheoryObj, threeConstLang] at hcard
  have hne : Nonempty (Fin 3) := ⟨0⟩
  have hemp : Nonempty Empty := hcard.mpr hne
  exact hemp.elim Empty.elim

/-- Assignment of a nonempty model to every consistent theory cannot admit constant-preserving
model homomorphisms along both `disjToNeABHom` and `disjToNeBCHom`. -/
theorem no_modelAssignment_with_hom
    (M : ∀ T : ConsistentTheory.{0, 0}, T.toTheoryObj.theory.ModelType.{0, 0, w})
    (f₁ : @Language.Hom threeConstLang
      (M threeConstDisjConsistent) (M threeConstNeABConsistent)
      (M threeConstDisjConsistent).struc (M threeConstNeABConsistent).struc)
    (f₂ : @Language.Hom threeConstLang
      (M threeConstDisjConsistent) (M threeConstNeBCConsistent)
      (M threeConstDisjConsistent).struc (M threeConstNeBCConsistent).struc) : False := by
  let _ : threeConstLang.Structure (M threeConstDisjConsistent) :=
    (M threeConstDisjConsistent).struc
  let _ : threeConstLang.Structure (M threeConstNeABConsistent) :=
    (M threeConstNeABConsistent).struc
  let _ : threeConstLang.Structure (M threeConstNeBCConsistent) :=
    (M threeConstNeBCConsistent).struc
  have _ : (M threeConstDisjConsistent : Type w) ⊨ threeConstDisjSet :=
    (M threeConstDisjConsistent).is_model
  have hdisj : (M threeConstDisjConsistent : Type w) ⊨ disjEqSentence :=
    Theory.realize_sentence_of_mem (threeConstDisjSet : threeConstLang.Theory)
      (Set.mem_singleton disjEqSentence)
  rw [Sentence.Realize, disjEqSentence, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_equal, threeConstTerm_realize, threeConstTerm_realize,
    threeConstTerm_realize] at hdisj
  rcases hdisj with hab | hbc
  · have _ : (M threeConstNeABConsistent : Type w) ⊨ threeConstNeABSet :=
      (M threeConstNeABConsistent).is_model
    have hne : (M threeConstNeABConsistent : Type w) ⊨ neABSentence :=
      Theory.realize_sentence_of_mem (threeConstNeABSet : threeConstLang.Theory)
        (by simp [threeConstNeABSet])
    rw [Sentence.Realize, neABSentence, Formula.realize_not, Formula.realize_equal,
      threeConstTerm_realize, threeConstTerm_realize] at hne
    have h01 : ((threeConstSymb 0 : threeConstLang.Constants) : M threeConstNeABConsistent) =
        ((threeConstSymb 1 : threeConstLang.Constants) : M threeConstNeABConsistent) := by
      have hf0 :
          f₁ ((threeConstSymb 0 : threeConstLang.Constants) : M threeConstDisjConsistent) =
            ((threeConstSymb 0 : threeConstLang.Constants) : M threeConstNeABConsistent) :=
        @Language.Hom.map_constants threeConstLang _ _ _ _ f₁ (threeConstSymb 0)
      have hf1 :
          f₁ ((threeConstSymb 1 : threeConstLang.Constants) : M threeConstDisjConsistent) =
            ((threeConstSymb 1 : threeConstLang.Constants) : M threeConstNeABConsistent) :=
        @Language.Hom.map_constants threeConstLang _ _ _ _ f₁ (threeConstSymb 1)
      rw [← hf0, ← hf1]
      exact congrArg f₁ hab
    exact hne h01
  · have _ : (M threeConstNeBCConsistent : Type w) ⊨ threeConstNeBCSet :=
      (M threeConstNeBCConsistent).is_model
    have hne : (M threeConstNeBCConsistent : Type w) ⊨ neBCSentence :=
      Theory.realize_sentence_of_mem (threeConstNeBCSet : threeConstLang.Theory)
        (by simp [threeConstNeBCSet])
    rw [Sentence.Realize, neBCSentence, Formula.realize_not, Formula.realize_equal,
      threeConstTerm_realize, threeConstTerm_realize] at hne
    have h12 : ((threeConstSymb 1 : threeConstLang.Constants) : M threeConstNeBCConsistent) =
        ((threeConstSymb 2 : threeConstLang.Constants) : M threeConstNeBCConsistent) := by
      have hf1 :
          f₂ ((threeConstSymb 1 : threeConstLang.Constants) : M threeConstDisjConsistent) =
            ((threeConstSymb 1 : threeConstLang.Constants) : M threeConstNeBCConsistent) :=
        @Language.Hom.map_constants threeConstLang _ _ _ _ f₂ (threeConstSymb 1)
      have hf2 :
          f₂ ((threeConstSymb 2 : threeConstLang.Constants) : M threeConstDisjConsistent) =
            ((threeConstSymb 2 : threeConstLang.Constants) : M threeConstNeBCConsistent) :=
        @Language.Hom.map_constants threeConstLang _ _ _ _ f₂ (threeConstSymb 2)
      rw [← hf1, ← hf2]
      exact congrArg f₂ hbc
    exact hne h12

private lemma no_fiberedModel_fork_aux
    (M₀ M₁ M₂ : FiberedModel.{0, 0, w})
    (h0 : M₀.theoryObj = threeConstDisjTheoryObj)
    (h1 : M₁.theoryObj = threeConstNeABTheoryObj)
    (h2 : M₂.theoryObj = threeConstNeBCTheoryObj)
    (f₁ : FiberedModelHom M₀ M₁) (f₂ : FiberedModelHom M₀ M₂)
    (hf₁ : HEq f₁.toTheoryHom disjToNeABHom)
    (hf₂ : HEq f₂.toTheoryHom disjToNeBCHom) : False := by
  rcases M₀ with ⟨T0, m0⟩; dsimp at h0; subst h0
  rcases M₁ with ⟨T1, m1⟩; dsimp at h1; subst h1
  rcases M₂ with ⟨T2, m2⟩; dsimp at h2; subst h2
  let _ : threeConstLang.Structure m0 := m0.struc
  let _ : threeConstLang.Structure m1 := m1.struc
  let _ : threeConstLang.Structure m2 := m2.struc
  have _ : (m0 : Type w) ⊨ threeConstDisjSet := m0.is_model
  have _ : (m1 : Type w) ⊨ threeConstNeABSet := m1.is_model
  have _ : (m2 : Type w) ⊨ threeConstNeBCSet := m2.is_model
  have hft₁ : f₁.toTheoryHom = disjToNeABHom := eq_of_heq hf₁
  have hft₂ : f₂.toTheoryHom = disjToNeBCHom := eq_of_heq hf₂
  have hdisj : (m0 : Type w) ⊨ disjEqSentence :=
    Theory.realize_sentence_of_mem (threeConstDisjSet : threeConstLang.Theory)
      (Set.mem_singleton disjEqSentence)
  rw [Sentence.Realize, disjEqSentence, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_equal, threeConstTerm_realize, threeConstTerm_realize,
    threeConstTerm_realize] at hdisj
  rcases hdisj with hab | hbc
  · have hne : (m1 : Type w) ⊨ neABSentence :=
      Theory.realize_sentence_of_mem (threeConstNeABSet : threeConstLang.Theory)
        (by simp [threeConstNeABSet])
    rw [Sentence.Realize, neABSentence, Formula.realize_not, Formula.realize_equal,
      threeConstTerm_realize, threeConstTerm_realize] at hne
    have hm1 : ((threeConstSymb 0 : threeConstLang.Constants) : m1) =
        ((threeConstSymb 1 : threeConstLang.Constants) : m1) := by
      have hf0 := f₁.map_constants (threeConstSymb 0)
      have hf1 := f₁.map_constants (threeConstSymb 1)
      rw [hft₁] at hf0 hf1
      change f₁.toFun ((threeConstSymb 0 : threeConstLang.Constants) : m0) =
        ((threeConstSymb 0 : threeConstLang.Constants) : m1) at hf0
      change f₁.toFun ((threeConstSymb 1 : threeConstLang.Constants) : m0) =
        ((threeConstSymb 1 : threeConstLang.Constants) : m1) at hf1
      rw [← hf0, ← hf1]
      exact congrArg f₁.toFun hab
    exact hne hm1
  · have hne : (m2 : Type w) ⊨ neBCSentence :=
      Theory.realize_sentence_of_mem (threeConstNeBCSet : threeConstLang.Theory)
        (by simp [threeConstNeBCSet])
    rw [Sentence.Realize, neBCSentence, Formula.realize_not, Formula.realize_equal,
      threeConstTerm_realize, threeConstTerm_realize] at hne
    have hm2 : ((threeConstSymb 1 : threeConstLang.Constants) : m2) =
        ((threeConstSymb 2 : threeConstLang.Constants) : m2) := by
      have hf1 := f₂.map_constants (threeConstSymb 1)
      have hf2 := f₂.map_constants (threeConstSymb 2)
      rw [hft₂] at hf1 hf2
      change f₂.toFun ((threeConstSymb 1 : threeConstLang.Constants) : m0) =
        ((threeConstSymb 1 : threeConstLang.Constants) : m2) at hf1
      change f₂.toFun ((threeConstSymb 2 : threeConstLang.Constants) : m0) =
        ((threeConstSymb 2 : threeConstLang.Constants) : m2) at hf2
      rw [← hf1, ← hf2]
      exact congrArg f₂.toFun hbc
    exact hne hm2

/-- **Impossibility of any model-selecting functor into `FiberedModel`**: even if Definition 2.6
is repaired to allow cross-theory morphisms over theory translations (`FiberedModel`), no
functor `Φ : ConsistentTheory ⥤ FiberedModel` lifting `ConsistentTheory ⥤ TheoryObj` exists. -/
theorem no_functor_to_fiberedModel :
    ¬ ∃ Φ : ConsistentTheory.{0, 0} ⥤ FiberedModel.{0, 0, w},
      (∀ T : ConsistentTheory.{0, 0}, (Φ.obj T).theoryObj = T.toTheoryObj) ∧
        ∀ {T₁ T₂ : ConsistentTheory.{0, 0}} (φ : T₁ ⟶ T₂),
          HEq (Φ.map φ : FiberedModelHom (Φ.obj T₁) (Φ.obj T₂)).toTheoryHom φ := by
  rintro ⟨Φ, hobj, hmap⟩
  exact no_fiberedModel_fork_aux
    (Φ.obj threeConstDisjConsistent) (Φ.obj threeConstNeABConsistent)
    (Φ.obj threeConstNeBCConsistent)
    (hobj threeConstDisjConsistent) (hobj threeConstNeABConsistent)
    (hobj threeConstNeBCConsistent)
    (Φ.map disjToNeABHom) (Φ.map disjToNeBCHom)
    (hmap disjToNeABHom) (hmap disjToNeBCHom)

/-- Joint non-vacuity witness for `ConsistentTheory`, `TheoryHom`, `SameTheoryModel`, and
`FiberedModel` on nontrivial two-element carriers `Fin 2`. -/
theorem consistentTheory_and_sameTheoryModel_nonempty :
    ∃ (T₁ T₂ : ConsistentTheory.{0, 0}) (_ : Nonempty (T₁ ⟶ T₂))
      (M₁ : SameTheoryModel.{0, 0, 0}) (M₂ : FiberedModel.{0, 0, 0}),
      Nontrivial M₁.model ∧ M₁.theoryObj = T₁.toTheoryObj ∧
        Nontrivial M₂.model ∧ M₂.theoryObj = T₂.toTheoryObj := by
  let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
  have h1 : (Fin 2) ⊨ threeConstDisjSet := by
    refine Theory.Model.mono fin2ModelNeAB_models ?_
    intro x hx; simp_all [threeConstDisjSet, threeConstNeABSet]
  have h2 : (Fin 2) ⊨ threeConstNeABSet := fin2ModelNeAB_models
  let m1 : threeConstDisjTheoryObj.theory.ModelType.{0, 0, 0} :=
    @Theory.ModelType.of threeConstLang threeConstDisjSet (Fin 2)
      fin2ModelNeABStruct h1 inferInstance
  let m2 : threeConstNeABTheoryObj.theory.ModelType.{0, 0, 0} :=
    @Theory.ModelType.of threeConstLang threeConstNeABSet (Fin 2)
      fin2ModelNeABStruct h2 inferInstance
  have hn1 : Nontrivial m1 := inferInstanceAs (Nontrivial (Fin 2))
  have hn2 : Nontrivial m2 := inferInstanceAs (Nontrivial (Fin 2))
  exact ⟨threeConstDisjConsistent, threeConstNeABConsistent, ⟨disjToNeABHom⟩,
    ⟨threeConstDisjTheoryObj, m1⟩, ⟨threeConstNeABTheoryObj, m2⟩,
    hn1, rfl, hn2, rfl⟩

end TheoriesAndModels

/-! ### 4. Lawvere's Fixed-Point Theorem, Quasi-Categories, and Canonical Kripke Models -/

section LawvereAndSupplementary

open PaperLib.CategoryTheory (IsPointSurjective)

/-- **Lawvere's Fixed-Point Theorem (Section 2.3, repaired)**: in any cartesian closed category
`C` with a terminal object, if `φ : X ⟶ (X ⟹ Y)` is point-surjective (`IsPointSurjective φ`), then
every endomorphism `f : Y ⟶ Y` has a global fixed point `lift x (x ≫ φ) ≫ ev` (`y ≫ f = y`). -/
theorem lawvere_fixedPoint_of_isPointSurjective {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasTerminal C] {X Y : C}
    (φ : X ⟶ (X ⟹ Y)) (hsurj : IsPointSurjective φ) (f : Y ⟶ Y) :
    ∃ x : 𝟙_ C ⟶ X,
      (lift x (x ≫ φ) ≫ (ihom.ev X).app Y) ≫ f = lift x (x ≫ φ) ≫ (ihom.ev X).app Y :=
  PaperLib.CategoryTheory.CartesianClosed.exists_diagonal_fixedPoint_of_isPointSurjective
    φ hsurj f

/-- **Refutation of Section 2.3's unguarded Lawvere formulation (`main.tex:436-456`,
`L111-115`)**: in the cartesian closed category `Type 0`, `X = Y = Bool` admits evaluation
`(ihom.ev Bool).app Bool : Bool ⊗ (Bool ⟹ Bool) ⟶ Bool`, yet `Bool.not : Bool ⟶ Bool` admits no
global fixed point `y : 𝟙_ (Type 0) ⟶ Bool` (nor any `d : 𝟙_ (Type 0) ⟶ (Bool ⟹ Bool)` and
`x : 𝟙_ (Type 0) ⟶ Bool` whose evaluation is fixed by `Bool.not`). -/
theorem lawvere_without_pointSurjective_false :
    ∃ X Y : Type 0, ∃ f : Y ⟶ Y,
      Nonempty X ∧ Nontrivial Y ∧
      Nonempty (X ⊗ (X ⟹ Y) ⟶ Y) ∧
        (¬ ∃ y : 𝟙_ (Type 0) ⟶ Y, y ≫ f = y) ∧
        ¬ ∃ (d : 𝟙_ (Type 0) ⟶ (X ⟹ Y)) (x : 𝟙_ (Type 0) ⟶ X),
          (lift x d ≫ (ihom.ev X).app Y) ≫ f = lift x d ≫ (ihom.ev X).app Y := by
  have hno : ¬ ∃ y : 𝟙_ (Type 0) ⟶ Bool, y ≫ TypeCat.ofHom Bool.not = y := by
    rintro ⟨y, hy⟩
    have h := congrArg (fun g : 𝟙_ (Type 0) ⟶ Bool ↦ g PUnit.unit) hy
    change Bool.not (y PUnit.unit) = y PUnit.unit at h
    cases hb : y PUnit.unit <;> simp [hb] at h
  exact ⟨Bool, Bool, TypeCat.ofHom Bool.not, ⟨true⟩, inferInstance,
    ⟨(ihom.ev Bool).app Bool⟩, hno,
    fun ⟨d, x, hfix⟩ ↦ hno ⟨lift x d ≫ (ihom.ev Bool).app Bool, hfix⟩⟩

/-- **Remark (`rem:quasicat`, `main.tex:1527-1530`)**: a quasi-category `SSet.Quasicategory C` is a
simplicial set satisfying inner horn filling for `0 < i < n` (the weak Kan condition). -/
theorem quasicategory_weakKan_hornFilling {C : SSet} [SSet.Quasicategory C]
    {n : ℕ} {i : Fin (n + 1)} (h0 : 0 < i) (hl : i < Fin.last n)
    (σ₀ : (Λ[n, i] : SSet) ⟶ C) :
    ∃ σ : Δ[n] ⟶ C, σ₀ = Λ[n, i].ι ≫ σ :=
  SSet.Quasicategory.hornFilling h0 hl σ₀

/-- **Example 0.13 (`ex:kripke-modal`, `main.tex:1503-1510`) — rectified canonical Kripke truth**:
`main.tex:1503-1510` conflates propositional modal logic over Kripke frames with first-order
Henkin witness constants and term equivalence `~_T`. Replacing the ill-posed term quotient by the
modal canonical Kripke model `(canonicalRel Λ, canonicalVal Λ)` over `MaxConsistent Λ` (whose
worlds are maximal `Λ`-consistent sets playing the role of Henkin extensions), satisfaction of
any formula `φ` at `Γ : MaxConsistent Λ` coincides with `φ ∈ Γ.1`, and `Λ`-provably equivalent
formulas (`φ.iff ψ ∈ Λ`) have identical truth values at every world. -/
theorem kripke_canonical_truth_equivalence {I : Type u} {P : Type v}
    {Λ : Set (MultiModal.Formula I P)} (hΛ : MultiModal.IsNormalLogic Λ)
    (φ ψ : MultiModal.Formula I P) (heq : φ.iff ψ ∈ Λ) (Γ : MultiModal.MaxConsistent Λ) :
    (φ.KripkeSatisfies (MultiModal.canonicalRel Λ) (MultiModal.canonicalVal Λ) Γ ↔ φ ∈ Γ.1) ∧
      (φ.KripkeSatisfies (MultiModal.canonicalRel Λ) (MultiModal.canonicalVal Λ) Γ ↔
        ψ.KripkeSatisfies (MultiModal.canonicalRel Λ) (MultiModal.canonicalVal Λ) Γ) := by
  have h1 := MultiModal.truth_lemma hΛ φ Γ
  have h2 := MultiModal.truth_lemma hΛ ψ Γ
  have hiff : φ ∈ Γ.1 ↔ ψ ∈ Γ.1 :=
    ⟨fun hφ ↦ Γ.mp hΛ hφ (Γ.subset_of_isNormalLogic hΛ (hΛ.mem_iff_left heq)),
      fun hψ ↦ Γ.mp hΛ hψ (Γ.subset_of_isNormalLogic hΛ (hΛ.mem_iff_right heq))⟩
  exact ⟨h1, h1.trans (hiff.trans h2.symm)⟩

/-- **Example 0.13 (`ex:kripke-modal`, `main.tex:1503-1510`) — canonical frame completeness**:
whenever `Λ` is a consistent normal multimodal logic, `MultiModal.canonicalKripkeFrame Λ hcon` is
nonempty and `φ ∈ Λ` holds iff `φ` holds at every world of
`MultiModal.canonicalKripkeFrame Λ hcon`. -/
theorem kripke_canonical_logic_equivalence {I : Type u} {P : Type v}
    {Λ : Set (MultiModal.Formula I P)} (hΛ : MultiModal.IsNormalLogic Λ)
    (hcon : MultiModal.Consistent Λ ∅) (φ : MultiModal.Formula I P) :
    Nonempty (MultiModal.canonicalKripkeFrame Λ hcon).World ∧
      (φ ∈ Λ ↔ ∀ Γ : (MultiModal.canonicalKripkeFrame Λ hcon).World,
        φ.KripkeSatisfies (MultiModal.canonicalRel Λ) (MultiModal.canonicalVal Λ) Γ) :=
  ⟨(MultiModal.canonicalKripkeFrame Λ hcon).nonempty, MultiModal.canonical_completeness hΛ φ⟩

/-- **Example 0.13 (`ex:kripke-modal`, `main.tex:1503-1510`) — general Kripke model truth
equivalence**: in *any* Kripke model `(W, R, V)` validating a normal modal logic `Λ`, formulas
that are `Λ`-provably equivalent (`φ.iff ψ ∈ Λ`) receive identical truth values at every world
`w : W`. -/
theorem kripke_model_truth_equivalence_of_valid {I : Type u} {P : Type v} {W : Type w}
    {Λ : Set (MultiModal.Formula I P)} {R : I → SetRel W W} {V : P → Set W}
    (hval : ∀ χ ∈ Λ, χ.KripkeValidInModel R V)
    {φ ψ : MultiModal.Formula I P} (heq : φ.iff ψ ∈ Λ) (w : W) :
    φ.KripkeSatisfies R V w ↔ ψ.KripkeSatisfies R V w :=
  MultiModal.Formula.kripkeSatisfies_iff.mp (hval (φ.iff ψ) heq w)

/-- **Example 0.13 (`ex:kripke-modal`, `main.tex:1503-1510`) — non-invariance of maximal-consistent
equivalence and non-vacuity witness**: even for a consistent normal modal logic `Λ`, equivalence
inside a single maximal consistent extension `Γ : MaxConsistent Λ` (`φ.iff ψ ∈ Γ.1`, the modal
analogue of `T^*`) does *not* ensure identical Kripke interpretations in an arbitrary Kripke model
`(W, R, V)` validating `Λ` (mirroring `eta_well_defined_false_complete`). Moreover, `(Λ, hΛ, hcon)`
provides a joint non-vacuity witness for `kripke_canonical_truth_equivalence` and
`kripke_canonical_logic_equivalence`. -/
theorem kripke_mcs_equiv_not_model_invariant :
    ∃ (R₀ : Unit → SetRel Unit Unit),
      let Λ : Set (MultiModal.Formula Unit Unit) := MultiModal.kripkeFrameLogic R₀
      MultiModal.IsNormalLogic Λ ∧ MultiModal.Consistent Λ ∅ ∧
      ∃ (φ ψ : MultiModal.Formula Unit Unit) (Γ : MultiModal.MaxConsistent Λ)
        (V : Unit → Set Unit) (w : Unit),
        φ.iff ψ ∈ Γ.1 ∧ (∀ χ ∈ Λ, χ.KripkeValidInModel R₀ V) ∧
        ¬ (φ.KripkeSatisfies R₀ V w ↔ ψ.KripkeSatisfies R₀ V w) := by
  let R₀ : Unit → SetRel Unit Unit := fun _ ↦ ∅
  let Λ : Set (MultiModal.Formula Unit Unit) := MultiModal.kripkeFrameLogic R₀
  have hΛ : MultiModal.IsNormalLogic Λ := MultiModal.isNormalLogic_kripkeFrameLogic R₀
  have hbot : (MultiModal.Formula.bot : MultiModal.Formula Unit Unit) ∉ Λ := by
    intro hmem
    have := hmem (fun _ ↦ Set.univ) ()
    simp at this
  have hcon : MultiModal.Consistent Λ ∅ := (hΛ.consistent_empty_iff_bot_notMem).mpr hbot
  let φ : MultiModal.Formula Unit Unit := .var ()
  let ψ : MultiModal.Formula Unit Unit := .top
  have hcon_phi : MultiModal.Consistent Λ {φ} := by
    intro ⟨l, hl, hneg⟩
    have hsat : ¬ (MultiModal.Formula.conjList l).KripkeSatisfies R₀ (fun _ ↦ Set.univ) () := by
      simpa using hneg (fun _ ↦ Set.univ) ()
    exact hsat (MultiModal.Formula.kripkeSatisfies_conjList.mpr fun χ hχ ↦ by
      rcases hl χ hχ with rfl
      simp [φ])
  obtain ⟨Γ, hΓ⟩ := MultiModal.lindenbaum hcon_phi
  have hφ_mem : φ ∈ Γ.1 := hΓ (Set.mem_singleton φ)
  have hψ_mem : ψ ∈ Γ.1 := Γ.subset_of_isNormalLogic hΛ (fun _ _ ↦ by simp [ψ])
  have heq_mem : φ.iff ψ ∈ Γ.1 := by
    rw [MultiModal.Formula.iff_def, Γ.and_mem_iff hΛ]
    exact ⟨(Γ.imp_mem_iff hΛ _ _).mpr (fun _ ↦ hψ_mem),
      (Γ.imp_mem_iff hΛ _ _).mpr (fun _ ↦ hφ_mem)⟩
  refine ⟨R₀, hΛ, hcon, φ, ψ, Γ, (fun _ ↦ ∅), (), heq_mem, fun χ hχ ↦ hχ (fun _ ↦ ∅), ?_⟩
  simp [φ, ψ]

end LawvereAndSupplementary

end Papers.arxiv_2504_03797
