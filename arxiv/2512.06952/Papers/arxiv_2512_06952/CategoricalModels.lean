module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.PresheafSemantics

/-!
# Categorical Semantics, Interpretation, and Universal Soundness

Formalization of the categorical semantics for the graded-arrow resource-bounded calculus
(`Papers.arxiv_2512_06952.GradedSyntax` and `Papers.arxiv_2512_06952.PresheafSemantics`) in
Lean with standard axioms for Mannucci and Thuro, *Resource-Bounded Type Theory: Compositional
Cost Analysis via Graded Modalities* (`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.PaperRBStruct`,
  `Papers.arxiv_2512_06952.counterexample_rbModel_cost_preservation`,
  `Papers.arxiv_2512_06952.counterexample_rbModel_interp_unique`,
  `Papers.arxiv_2512_06952.counterexample_rbModel_well_defined`: direct formalization of the
  paper's underspecified resource-bounded model definition together with three counterexamples
  showing why cost preservation, uniqueness, and well-definedness fail without internal order,
  CCC uniqueness, and functoriality axioms.
- `Papers.arxiv_2512_06952.RBCatStruct`, `Papers.arxiv_2512_06952.InternalLe`,
  `Papers.arxiv_2512_06952.IsLawfulRBModel`, `Papers.arxiv_2512_06952.RBCatModel`: data-only
  categorical signature, internal resource-order predicate, lawfulness predicate, and subtype of
  lawful resource-bounded models.
- `Papers.arxiv_2512_06952.RBInterpRel`, `Papers.arxiv_2512_06952.rbInterp`,
  `Papers.arxiv_2512_06952.rbInterp_well_defined`,
  `Papers.arxiv_2512_06952.rbType_preservation`,
  `Papers.arxiv_2512_06952.rbCost_preservation`,
  `Papers.arxiv_2512_06952.rbCost_preservation_closed`,
  `Papers.arxiv_2512_06952.rbInterp_unique`,
  `Papers.arxiv_2512_06952.rbInterp_interpretation_unique`,
  `Papers.arxiv_2512_06952.rbEmbedding`: canonical semantic interpretation, well-definedness
  across derivations, type and internal cost preservation, uniqueness, and embedding into arbitrary
  models (concrete models and initiality live in `ConcreteModels.lean` and `InitialModel.lean`).

## Source correspondence

Formalizes and repairs Section 4.7 of `main.tex`
(`arXiv:2512.06952v1`):
- Definition: `PaperRBStruct` and the repaired `RBCatModel`.
- Construction, well-definedness, type preservation,
  cost preservation, uniqueness, and embedding corollary: `rbInterp`,
  `rbInterp_well_defined`, `rbType_preservation`, `rbCost_preservation`,
  `rbCost_preservation_closed`, `rbInterp_unique`, `rbInterp_interpretation_unique`, and
  `rbEmbedding`.

## Formalization Notes

`counterexample_rbModel_cost_preservation`, `counterexample_rbModel_interp_unique`, and
`counterexample_rbModel_well_defined` document why the six bare data clauses of
`\label{def:rb-model}` in `arXiv:2512.06952v1` are insufficient for cost preservation,
uniqueness, and well-definedness (see `Papers/arxiv_2512_06952/README.md`,
`## Formalization Notes`). Adding explicit internal-order axioms, CCC universal equations,
polymorphic conditional naturality, and modal grade functoriality in `IsLawfulRBModel` restores
all results unconditionally in Lean with standard axioms.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u₀ u v

section PaperRBModelCounterexamples

/-- Direct formalization of the raw six-clause resource-bounded model signature without
equational, order-theoretic, or functoriality laws. -/
structure PaperRBStruct (L : Type u₀) [Preorder L] (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] where
  /-- Internal resource object `L_M`. -/ resObj : C
  /-- Internal sequential composition `⊕_M`. -/ addMor : resObj ⊗ resObj ⟶ resObj
  /-- Internal join `⊔_M`. -/ supMor : resObj ⊗ resObj ⟶ resObj
  /-- Internal bottom `⊥_M`. -/ botMor : 𝟙_ C ⟶ resObj
  /-- Type interpretation `⟦A⟧_M`. -/ tyObj : Ty L → C
  /-- Global element for `tt`. -/ ttMor : 𝟙_ C ⟶ tyObj .bool
  /-- Global element for `ff`. -/ ffMor : 𝟙_ C ⟶ tyObj .bool
  /-- Global element for `natLit n`. -/ natLitMor : ℕ → (𝟙_ C ⟶ tyObj .nat)
  /-- Cost extraction morphism. -/ costMor : ∀ A : Ty L, tyObj A ⟶ resObj
  /-- Evaluation morphism on arrows. -/ evalMor : ∀ A B : Ty L, tyObj (.arr A B) ⊗ tyObj A ⟶ tyObj B
  /-- Currying operation. -/
  curry : ∀ (A B : Ty L) (X : C), (X ⊗ tyObj A ⟶ tyObj B) → (X ⟶ tyObj (.arr A B))
  /-- Box counit morphism. -/ boxCounit : ∀ (s : L) (A : Ty L), tyObj (.box s A) ⟶ tyObj A
  /-- Box monotonicity morphism. -/
  boxMono : ∀ {s₁ s₂ : L} (A : Ty L), s₁ ≤ s₂ → (tyObj (.box s₁ A) ⟶ tyObj (.box s₂ A))

private def paperTyStandard : Ty ℕ → Type 0
  | .bool => Bool | .nat => ℕ | .prod A B => paperTyStandard A × paperTyStandard B
  | .arr A B => paperTyStandard A → paperTyStandard B | .box _ A => paperTyStandard A

private def paperNonZeroCostModel : PaperRBStruct ℕ (Type 0) where
  resObj := ℕ; addMor := ↾fun p => p.1 + p.2; supMor := ↾fun p => max p.1 p.2
  botMor := ↾fun _ => 0; tyObj := paperTyStandard
  ttMor := ↾fun _ => true; ffMor := ↾fun _ => false; natLitMor n := ↾fun _ => n
  costMor _ := ↾fun _ => 100
  evalMor _ _ := ↾fun p => p.1 p.2; curry _ _ _ f := ↾fun x a => f (x, a)
  boxCounit _ _ := ↾fun x => x; boxMono _ _ := ↾fun x => x

/-- Counterexample to cost preservation under `PaperRBStruct`: `paperNonZeroCostModel` satisfies
every clause of the bare signature on `Type 0` with `resObj = ℕ`, standard type interpretations,
and distinct boolean literals (`ttMor ≠ ffMor`), yet assigns cost `100` to `tt : bool` even though
`HasType timeCostParams [] 0 0 .tt .bool` has synthesized bound `0`. -/
theorem counterexample_rbModel_cost_preservation :
    ∃ (M : PaperRBStruct ℕ (Type 0)) (hres : M.resObj = ℕ) (x : M.tyObj .bool),
      M.ttMor ≠ M.ffMor ∧
      HasType timeCostParams [] 0 0 .tt .bool ∧
      hres ▸ M.costMor .bool x = (100 : ℕ) ∧ ¬ (100 ≤ (0 : ℕ)) := by
  refine ⟨paperNonZeroCostModel, rfl, true, fun h => ?_, ?_, rfl, by decide⟩
  · exact Bool.noConfusion (ConcreteCategory.congr_hom h PUnit.unit)
  · simpa [nat_bot_eq_zero] using (HasType.tt (δ := timeCostParams) (Γ := []) (r := 0))

private def paperModelStandard : PaperRBStruct ℕ (Type 0) where
  resObj := ℕ; addMor := ↾fun p => p.1 + p.2; supMor := ↾fun p => max p.1 p.2
  botMor := ↾fun _ => 0; tyObj := paperTyStandard
  ttMor := ↾fun _ => true; ffMor := ↾fun _ => false; natLitMor n := ↾fun _ => n
  costMor _ := ↾fun _ => 0
  evalMor _ _ := ↾fun p => p.1 p.2; curry _ _ _ f := ↾fun x a => f (x, a)
  boxCounit _ _ := ↾fun x => x; boxMono _ _ := ↾fun x => x

private def paperTyRestricted : Ty ℕ → Type 0
  | .bool => Bool | .nat => ℕ | .prod A B => paperTyRestricted A × paperTyRestricted B
  | .arr .bool .bool => { f : Bool → Bool // f = id }
  | .arr A B => paperTyRestricted A → paperTyRestricted B | .box _ A => paperTyRestricted A

private def paperEvalRestricted :
    ∀ A B : Ty ℕ, paperTyRestricted (.arr A B) × paperTyRestricted A → paperTyRestricted B
  | .bool, .bool => fun p => p.1.1 p.2
  | .bool, .nat | .bool, .prod _ _ | .bool, .arr _ _ | .bool, .box _ _
  | .nat, _ | .prod _ _, _ | .arr _ _, _ | .box _ _, _ => fun p => p.1 p.2

private def paperCurryRestricted (X : Type 0) :
    ∀ A B : Ty ℕ, (X × paperTyRestricted A → paperTyRestricted B) →
      (X → paperTyRestricted (.arr A B))
  | .bool, .bool, _ => fun _ => ⟨id, rfl⟩
  | .bool, .nat, f | .bool, .prod _ _, f | .bool, .arr _ _, f | .bool, .box _ _, f
  | .nat, _, f | .prod _ _, _, f | .arr _ _, _, f | .box _ _, _, f => fun x a => f (x, a)

private def paperModelRestricted : PaperRBStruct ℕ (Type 0) where
  resObj := ℕ; addMor := ↾fun p => p.1 + p.2; supMor := ↾fun p => max p.1 p.2
  botMor := ↾fun _ => 0; tyObj := paperTyRestricted
  ttMor := ↾fun _ => true; ffMor := ↾fun _ => false; natLitMor n := ↾fun _ => n
  costMor _ := ↾fun _ => 0
  evalMor A B := ↾paperEvalRestricted A B; curry A B X f := ↾paperCurryRestricted X A B f
  boxCounit _ _ := ↾fun x => x; boxMono _ _ := ↾fun x => x

/-- Counterexample to uniqueness of type interpretations under `PaperRBStruct`:
`paperModelStandard` and `paperModelRestricted` share `resObj = ℕ` and identical base-type and
product interpretations, yet `M₁.tyObj (.arr .bool .bool)` (`Bool → Bool`) is not isomorphic to
the singleton `M₂.tyObj (.arr .bool .bool)` (`{ f : Bool → Bool // f = id }`). -/
theorem counterexample_rbModel_interp_unique :
    ∃ M₁ M₂ : PaperRBStruct ℕ (Type 0),
      M₁.tyObj .bool = M₂.tyObj .bool ∧ M₁.tyObj .nat = M₂.tyObj .nat ∧
      M₁.tyObj (.prod .bool .nat) = M₂.tyObj (.prod .bool .nat) ∧
      M₁.tyObj (.arr .bool .bool) = (Bool → Bool) ∧
      M₂.tyObj (.arr .bool .bool) = { f : Bool → Bool // f = id } ∧
      IsEmpty (M₁.tyObj (.arr .bool .bool) ≅ M₂.tyObj (.arr .bool .bool)) := by
  refine ⟨paperModelStandard, paperModelRestricted, rfl, rfl, rfl, rfl, rfl, ⟨fun e => ?_⟩⟩
  have h1 : e.hom (fun _ => true) = e.hom (fun _ => false) := by
    have hsub : Subsingleton (paperModelRestricted.tyObj (.arr .bool .bool)) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    exact Subsingleton.elim _ _
  have h2 := congrArg (ConcreteCategory.hom e.inv) h1
  have h3 := ConcreteCategory.congr_hom e.hom_inv_id (fun _ : Bool => true)
  have h4 := ConcreteCategory.congr_hom e.hom_inv_id (fun _ : Bool => false)
  exact Bool.noConfusion (congrFun (h3.symm.trans (h2.trans h4)) true)

private def paperNonFuncModel : PaperRBStruct ℕ (Type 0) where
  resObj := ℕ; addMor := ↾fun p => p.1 + p.2; supMor := ↾fun p => max p.1 p.2
  botMor := ↾fun _ => 0; tyObj _ := Bool
  ttMor := ↾fun _ => true; ffMor := ↾fun _ => false; natLitMor _ := ↾fun _ => true
  costMor _ := ↾fun _ => 0
  evalMor _ _ := ↾fun p => p.1; curry _ _ _ _ := ↾fun _ => true; boxCounit _ _ := ↾fun x => x
  boxMono {s₁ s₂} _ _ := ↾fun b => if s₁ = 0 ∧ s₂ = 2 then !b else b

/-- Counterexample to well-definedness under `PaperRBStruct`: without functoriality axioms on
`boxMono`, the composition of `0 ≤ 1` and `1 ≤ 2` (`id`) disagrees with the direct morphism for
`0 ≤ 2` (`not`), assigning distinct interpretations to two derivations of
`[] ⊢_{2; 0} box_0(tt) : □_2 Bool`. -/
theorem counterexample_rbModel_well_defined :
    ∃ (M : PaperRBStruct ℕ (Type 0))
      (ht₁ ht₂ : HasType timeCostParams [] 2 0 (.box 0 .tt) (.box 2 .bool))
      (h0 : M.tyObj (.box 0 .bool) = Bool) (h2 : M.tyObj (.box 2 .bool) = Bool),
      h2 ▸ (M.boxMono .bool (by decide : (0 : ℕ) ≤ 1) ≫
        M.boxMono .bool (by decide : (1 : ℕ) ≤ 2)) (h0 ▸ true) ≠
      h2 ▸ M.boxMono .bool (by decide : (0 : ℕ) ≤ 2) (h0 ▸ true) := by
  have h0 : HasType timeCostParams [] 2 0 (.box 0 .tt) (.box 0 .bool) := by
    simpa [nat_bot_eq_zero] using
      (HasType.box (δ := timeCostParams) (Γ := []) (r := 2) (s := 0) .tt le_rfl)
  exact ⟨paperNonFuncModel,
    .monotone (.monotone h0 (by decide : (0 : ℕ) ≤ 1)) (by decide : (1 : ℕ) ≤ 2),
    .monotone h0 (by decide : (0 : ℕ) ≤ 2), rfl, rfl, by decide⟩

end PaperRBModelCounterexamples

section RepairedCategoricalModel

/-- Recursively compute the semantic value object assigned to a graded type `A` from base,
arrow, and box objects in `C`. -/
abbrev rbValObj {L : Type u₀} {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (baseBool baseNat : C) (arrObj : L → GTy L → GTy L → C) (boxObj : L → GTy L → C) :
    GTy L → C
  | .bool => baseBool
  | .nat => baseNat
  | .prod A B =>
      rbValObj baseBool baseNat arrObj boxObj A ⊗ rbValObj baseBool baseNat arrObj boxObj B
  | .arr c A B => arrObj c A B
  | .box s A => boxObj s A

/-- Data-only categorical signature `RBCatStruct L C` for a repaired resource-bounded model
in a cartesian monoidal category `C`, separating base, product, graded arrow, and graded box
objects, an internal order object `leObj ⟶ resObj ⊗ resObj`, and constant lattice morphisms. -/
structure RBCatStruct (L : Type u₀) [ResourceLattice L]
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  /-- Internal resource object `L_M`. -/ resObj : C
  /-- Internal order subobject `≤_M`. -/ leObj : C
  /-- Monomorphic embedding `leObj ⟶ resObj ⊗ resObj`. -/ leMap : leObj ⟶ resObj ⊗ resObj
  /-- Internal sequential composition `⊕_M`. -/ addMor : resObj ⊗ resObj ⟶ resObj
  /-- Internal join `⊔_M`. -/ supMor : resObj ⊗ resObj ⟶ resObj
  /-- Internal bottom element `⊥_M`. -/ botMor : 𝟙_ C ⟶ resObj
  /-- Constant resource morphism `⟦a⟧_M`. -/ constRes : L → (𝟙_ C ⟶ resObj)
  /-- Value object for booleans. -/ baseBool : C
  /-- Value object for natural numbers. -/ baseNat : C
  /-- Value object for graded arrows `A →[c] B`. -/ arrObj : L → GTy L → GTy L → C
  /-- Value object for graded boxes `□_s A`. -/ boxObj : L → GTy L → C
  /-- Global element for `tt`. -/ ttMor : 𝟙_ C ⟶ baseBool
  /-- Global element for `ff`. -/ ffMor : 𝟙_ C ⟶ baseBool
  /-- Global element for `natLit n`. -/ natLitMor : ℕ → (𝟙_ C ⟶ baseNat)
  /-- Conditional branching morphism at type `A`. -/
  iteMor : ∀ A : GTy L,
    baseBool ⊗ ((rbValObj baseBool baseNat arrObj boxObj A ⊗ resObj) ⊗
      (rbValObj baseBool baseNat arrObj boxObj A ⊗ resObj)) ⟶
    rbValObj baseBool baseNat arrObj boxObj A ⊗ resObj
  /-- Graded arrow evaluation morphism at grade `c`. -/
  evalMor : ∀ (c : L) (A B : GTy L),
    arrObj c A B ⊗ rbValObj baseBool baseNat arrObj boxObj A ⟶
      rbValObj baseBool baseNat arrObj boxObj B ⊗ resObj
  /-- Graded arrow currying requiring an internal proof that body cost is `≤ constRes c`. -/
  curry : ∀ (c : L) (A B : GTy L) (X : C)
    (h : X ⊗ rbValObj baseBool baseNat arrObj boxObj A ⟶
      rbValObj baseBool baseNat arrObj boxObj B ⊗ resObj),
    (∃ w : X ⊗ rbValObj baseBool baseNat arrObj boxObj A ⟶ leObj,
      w ≫ leMap = lift (h ≫ snd _ _) (toUnit _ ≫ constRes c)) → (X ⟶ arrObj c A B)
  /-- Graded box introduction requiring an internal proof that term cost is `≤ constRes s`. -/
  boxIntro : ∀ (s : L) (A : GTy L) (X : C)
    (t : X ⟶ rbValObj baseBool baseNat arrObj boxObj A ⊗ resObj),
    (∃ w : X ⟶ leObj, w ≫ leMap = lift (t ≫ snd _ _) (toUnit _ ≫ constRes s)) →
    (X ⟶ boxObj s A)
  /-- Graded box counit extracting the underlying value object. -/
  boxCounit : ∀ (s : L) (A : GTy L), boxObj s A ⟶ rbValObj baseBool baseNat arrObj boxObj A
  /-- Grade monotonicity on `boxObj` for `s₁ ≤ s₂`. -/
  boxMono : ∀ {s₁ s₂ : L} (A : GTy L), s₁ ≤ s₂ → (boxObj s₁ A ⟶ boxObj s₂ A)
  /-- Grade monotonicity on `arrObj` for `c₁ ≤ c₂`. -/
  arrMono : ∀ {c₁ c₂ : L} (A B : GTy L), c₁ ≤ c₂ → (arrObj c₁ A B ⟶ arrObj c₂ A B)
  /-- Functorial action of `boxObj s` on value morphisms. -/
  boxMap : ∀ (s : L) {A B : GTy L},
    (rbValObj baseBool baseNat arrObj boxObj A ⟶ rbValObj baseBool baseNat arrObj boxObj B) →
    (boxObj s A ⟶ boxObj s B)

section RBStructAPI

variable {L : Type u₀} [ResourceLattice L]
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Semantic value object `S.valObj A` associated to a graded type `A` in `S`. -/
abbrev RBCatStruct.valObj (S : RBCatStruct L C) : GTy L → C :=
  rbValObj S.baseBool S.baseNat S.arrObj S.boxObj

/-- Semantic value object at `.bool`. -/
theorem RBCatStruct.valObj_bool (S : RBCatStruct L C) : S.valObj .bool = S.baseBool := rfl
/-- Semantic value object at `.nat`. -/
theorem RBCatStruct.valObj_nat (S : RBCatStruct L C) : S.valObj .nat = S.baseNat := rfl
/-- Semantic value object at `.prod A B`. -/
theorem RBCatStruct.valObj_prod (S : RBCatStruct L C) (A B : GTy L) :
    S.valObj (.prod A B) = S.valObj A ⊗ S.valObj B := rfl
/-- Semantic value object at `.arr c A B`. -/
theorem RBCatStruct.valObj_arr (S : RBCatStruct L C) (c : L) (A B : GTy L) :
    S.valObj (.arr c A B) = S.arrObj c A B := rfl
/-- Semantic value object at `.box s A`. -/
theorem RBCatStruct.valObj_box (S : RBCatStruct L C) (s : L) (A : GTy L) :
    S.valObj (.box s A) = S.boxObj s A := rfl

/-- Internal order relation `InternalLe S f g` on generalized elements `f g : X ⟶ S.resObj`,
holding when `lift f g` factors through `S.leMap : S.leObj ⟶ S.resObj ⊗ S.resObj`. -/
def InternalLe (S : RBCatStruct L C) {X : C} (f g : X ⟶ S.resObj) : Prop :=
  ∃ h : X ⟶ S.leObj, h ≫ S.leMap = lift f g

/-- Unfolding lemma for `InternalLe`. -/
theorem internalLe_def (S : RBCatStruct L C) {X : C} (f g : X ⟶ S.resObj) :
    InternalLe S f g = (∃ h : X ⟶ S.leObj, h ≫ S.leMap = lift f g) := rfl

/-- Precomposition preserves the internal order relation `InternalLe`. -/
theorem internalLe_precomp (S : RBCatStruct L C) {Y X : C} (k : Y ⟶ X)
    {f g : X ⟶ S.resObj} (h : InternalLe S f g) : InternalLe S (k ≫ f) (k ≫ g) := by
  rcases h with ⟨w, hw⟩; refine ⟨k ≫ w, ?_⟩; rw [Category.assoc, hw, comp_lift]

/-- Internal sequential addition of two `S.resObj`-valued morphisms from `X`. -/
def RBCatStruct.addM (S : RBCatStruct L C) {X : C} (f g : X ⟶ S.resObj) : X ⟶ S.resObj :=
  lift f g ≫ S.addMor

/-- Internal join of two `S.resObj`-valued morphisms from `X`. -/
def RBCatStruct.supM (S : RBCatStruct L C) {X : C} (f g : X ⟶ S.resObj) : X ⟶ S.resObj :=
  lift f g ≫ S.supMor

/-- Internal order laws required for `S.leMap`, `S.addMor`, `S.supMor`, and `S.botMor`. -/
def IsLawfulRBOrder (S : RBCatStruct L C) : Prop :=
  Mono S.leMap ∧
  (∀ {X : C} (f : X ⟶ S.resObj), InternalLe S f f) ∧
  (∀ {X : C} {f g h : X ⟶ S.resObj},
    InternalLe S f g → InternalLe S g h → InternalLe S f h) ∧
  (∀ {X : C} (f : X ⟶ S.resObj), InternalLe S (toUnit X ≫ S.botMor) f) ∧
  (∀ {X : C} {f₁ f₂ g₁ g₂ : X ⟶ S.resObj},
    InternalLe S f₁ f₂ → InternalLe S g₁ g₂ → InternalLe S (S.addM f₁ g₁) (S.addM f₂ g₂)) ∧
  (∀ {X : C} (f g : X ⟶ S.resObj), InternalLe S f (S.supM f g)) ∧
  (∀ {X : C} (f g : X ⟶ S.resObj), InternalLe S g (S.supM f g)) ∧
  (∀ {X : C} {f g h : X ⟶ S.resObj},
    InternalLe S f h → InternalLe S g h → InternalLe S (S.supM f g) h)

/-- Internal lattice-homomorphism laws required for `S.constRes : L → (𝟙_ C ⟶ S.resObj)`. -/
def IsLawfulRBConst (S : RBCatStruct L C) : Prop :=
  S.constRes ⊥ = S.botMor ∧
  (∀ a b : L, S.addM (S.constRes a) (S.constRes b) = S.constRes (a + b)) ∧
  (∀ a b : L, S.supM (S.constRes a) (S.constRes b) = S.constRes (a ⊔ b)) ∧
  (∀ {a b : L}, a ≤ b → InternalLe S (S.constRes a) (S.constRes b))

/-- Graded CCC laws required for `S.evalMor`, `S.curry`, and `S.arrMono`. -/
def IsLawfulRBCurrying (S : RBCatStruct L C) : Prop :=
  (∀ (c : L) (A B : GTy L),
    InternalLe S (S.evalMor c A B ≫ snd _ _) (toUnit _ ≫ S.constRes c)) ∧
  (∀ (c : L) (A B : GTy L) (X : C) (h : X ⊗ S.valObj A ⟶ S.valObj B ⊗ S.resObj)
    (hh : InternalLe S (h ≫ snd _ _) (toUnit _ ≫ S.constRes c)),
    (S.curry c A B X h hh ⊗ₘ 𝟙 (S.valObj A)) ≫ S.evalMor c A B = h) ∧
  (∀ (c : L) (A B : GTy L) (X : C) (h : X ⊗ S.valObj A ⟶ S.valObj B ⊗ S.resObj)
    (hh : InternalLe S (h ≫ snd _ _) (toUnit _ ≫ S.constRes c)) (k : X ⟶ S.arrObj c A B),
    (k ⊗ₘ 𝟙 (S.valObj A)) ≫ S.evalMor c A B = h → k = S.curry c A B X h hh) ∧
  (∀ (c : L) (A B : GTy L), S.arrMono A B (le_refl c) = 𝟙 (S.arrObj c A B)) ∧
  (∀ {c₁ c₂ c₃ : L} (A B : GTy L) (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃),
    S.arrMono A B h₁ ≫ S.arrMono A B h₂ = S.arrMono A B (h₁.trans h₂)) ∧
  (∀ {c₁ c₂ : L} (A B : GTy L) (X : C) (h : X ⊗ S.valObj A ⟶ S.valObj B ⊗ S.resObj)
    (hc : c₁ ≤ c₂)
    (hh₁ : InternalLe S (h ≫ snd _ _) (toUnit _ ≫ S.constRes c₁))
    (hh₂ : InternalLe S (h ≫ snd _ _) (toUnit _ ≫ S.constRes c₂)),
    S.curry c₁ A B X h hh₁ ≫ S.arrMono A B hc = S.curry c₂ A B X h hh₂) ∧
  (∀ {c₁ c₂ : L} (A B : GTy L) (hc : c₁ ≤ c₂),
    (S.arrMono A B hc ⊗ₘ 𝟙 (S.valObj A)) ≫ S.evalMor c₂ A B = S.evalMor c₁ A B)

/-- Graded feasibility modality laws required for `S.boxIntro`, `S.boxCounit`, `S.boxMono`, and
`S.boxMap`. -/
def IsLawfulRBBox (S : RBCatStruct L C) : Prop :=
  (∀ (s : L) (A : GTy L), S.boxMono A (le_refl s) = 𝟙 (S.boxObj s A)) ∧
  (∀ {s₁ s₂ s₃ : L} (A : GTy L) (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃),
    S.boxMono A h₁ ≫ S.boxMono A h₂ = S.boxMono A (h₁.trans h₂)) ∧
  (∀ {s₁ s₂ : L} (A : GTy L) (hs : s₁ ≤ s₂),
    S.boxMono A hs ≫ S.boxCounit s₂ A = S.boxCounit s₁ A) ∧
  (∀ {s₁ s₂ : L} (A : GTy L) (X : C) (t : X ⟶ S.valObj A ⊗ S.resObj) (hs : s₁ ≤ s₂)
    (ht₁ : InternalLe S (t ≫ snd _ _) (toUnit _ ≫ S.constRes s₁))
    (ht₂ : InternalLe S (t ≫ snd _ _) (toUnit _ ≫ S.constRes s₂)),
    S.boxIntro s₁ A X t ht₁ ≫ S.boxMono A hs = S.boxIntro s₂ A X t ht₂) ∧
  (∀ (s : L) (A : GTy L), S.boxMap s (𝟙 (S.valObj A)) = 𝟙 (S.boxObj s A)) ∧
  (∀ (s : L) {A B D : GTy L} (f : S.valObj A ⟶ S.valObj B) (g : S.valObj B ⟶ S.valObj D),
    S.boxMap s (f ≫ g) = S.boxMap s f ≫ S.boxMap s g) ∧
  (∀ (s : L) {A B : GTy L} (g : S.valObj A ⟶ S.valObj B),
    S.boxMap s g ≫ S.boxCounit s B = S.boxCounit s A ≫ g) ∧
  (∀ (s : L) {A B : GTy L} (X : C) (t : X ⟶ S.valObj A ⊗ S.resObj)
    (g : S.valObj A ⟶ S.valObj B)
    (ht : InternalLe S (t ≫ snd _ _) (toUnit _ ≫ S.constRes s))
    (ht' : InternalLe S ((t ≫ (g ⊗ₘ 𝟙 S.resObj)) ≫ snd _ _) (toUnit _ ≫ S.constRes s)),
    S.boxIntro s A X t ht ≫ S.boxMap s g = S.boxIntro s B X (t ≫ (g ⊗ₘ 𝟙 S.resObj)) ht') ∧
  (∀ {s₁ s₂ : L} {A B : GTy L} (g : S.valObj A ⟶ S.valObj B) (hs : s₁ ≤ s₂),
    S.boxMono A hs ≫ S.boxMap s₂ g = S.boxMap s₁ g ≫ S.boxMono B hs)

/-- Conditional cost-bound and polymorphism laws required for `S.iteMor`. -/
def IsLawfulRBIte (S : RBCatStruct L C) : Prop :=
  (∀ A : GTy L,
    InternalLe S (S.iteMor A ≫ snd _ _) (snd _ _ ≫ (snd _ _ ⊗ₘ snd _ _) ≫ S.supMor)) ∧
  (∀ {A B : GTy L} (g : S.valObj A ⟶ S.valObj B),
    (𝟙 S.baseBool ⊗ₘ ((g ⊗ₘ 𝟙 S.resObj) ⊗ₘ (g ⊗ₘ 𝟙 S.resObj))) ≫ S.iteMor B =
      S.iteMor A ≫ (g ⊗ₘ 𝟙 S.resObj))

/-- Complete lawfulness predicate for a categorical resource-bounded model structure
`S : RBCatStruct L C`. -/
def IsLawfulRBModel (S : RBCatStruct L C) : Prop :=
  IsLawfulRBOrder S ∧ IsLawfulRBConst S ∧ IsLawfulRBCurrying S ∧
    IsLawfulRBBox S ∧ IsLawfulRBIte S

end RBStructAPI

/-- A lawful categorical resource-bounded model `(S, hS)` in a cartesian monoidal category `C`. -/
abbrev RBCatModel (L : Type u₀) [ResourceLattice L]
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :=
  { S : RBCatStruct L C // IsLawfulRBModel S }

section RBCatModelAPI

variable {L : Type u₀} [ResourceLattice L]
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Underlying `RBCatStruct` of a lawful resource-bounded model `M`. -/
def RBCatModel.toStruct (M : RBCatModel L C) : RBCatStruct L C := M.1
/-- Semantic value object assigned to type `A` in `M`. -/
abbrev RBCatModel.valObj (M : RBCatModel L C) (A : GTy L) : C := M.1.valObj A
/-- Unfolding lemma for `RBCatModel.valObj`. -/
theorem RBCatModel.valObj_eq (M : RBCatModel L C) (A : GTy L) : M.valObj A = M.1.valObj A := rfl
/-- Semantic context object `⟦Γ⟧_M` built via right-nested categorical products from `𝟙_ C`. -/
def RBCatModel.ctxObj (M : RBCatModel L C) : List (GTy L) → C
  | [] => 𝟙_ C
  | A :: Γ => M.ctxObj Γ ⊗ M.valObj A
/-- Context object of the empty context is `𝟙_ C`. -/
@[simp] theorem RBCatModel.ctxObj_nil (M : RBCatModel L C) : M.ctxObj [] = 𝟙_ C := rfl
/-- Context object of `A :: Γ` is `M.ctxObj Γ ⊗ M.valObj A`. -/
@[simp] theorem RBCatModel.ctxObj_cons (M : RBCatModel L C) (A : GTy L) (Γ : List (GTy L)) :
    M.ctxObj (A :: Γ) = M.ctxObj Γ ⊗ M.valObj A := rfl
/-- Cost extraction morphism `snd (M.valObj A) M.1.resObj`. -/
def RBCatModel.costMor (M : RBCatModel L C) (A : GTy L) :
    M.valObj A ⊗ M.1.resObj ⟶ M.1.resObj := snd (M.valObj A) M.1.resObj
/-- De Bruijn context projection `M.ctxObj Γ ⟶ M.valObj A` for `Γ[x]? = some A`. -/
def RBCatModel.ctxProj (M : RBCatModel L C) :
    ∀ (Γ : List (GTy L)) (x : ℕ) (A : GTy L), Γ[x]? = some A → (M.ctxObj Γ ⟶ M.valObj A)
  | [], _, _, h => by simp at h
  | B :: _, 0, A, h => snd _ (M.valObj B) ≫ eqToHom (by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [h])
  | B :: Γ, n + 1, A, h => fst (M.ctxObj Γ) (M.valObj B) ≫ M.ctxProj Γ n A (by simpa using h)

private theorem m_le_trans (M : RBCatModel L C) {X : C} {f g h : X ⟶ M.1.resObj}
    (h₁ : InternalLe M.1 f g) (h₂ : InternalLe M.1 g h) : InternalLe M.1 f h := M.2.1.2.2.1 h₁ h₂
private theorem m_add_mono (M : RBCatModel L C) {X : C} {f₁ f₂ g₁ g₂ : X ⟶ M.1.resObj}
    (hf : InternalLe M.1 f₁ f₂) (hg : InternalLe M.1 g₁ g₂) :
    InternalLe M.1 (M.1.addM f₁ g₁) (M.1.addM f₂ g₂) := M.2.1.2.2.2.2.1 hf hg
private theorem m_sup_mono (M : RBCatModel L C) {X : C} {f₁ f₂ g₁ g₂ : X ⟶ M.1.resObj}
    (hf : InternalLe M.1 f₁ f₂) (hg : InternalLe M.1 g₁ g₂) :
    InternalLe M.1 (M.1.supM f₁ g₁) (M.1.supM f₂ g₂) :=
  M.2.1.2.2.2.2.2.2.2 (M.2.1.2.2.1 hf (M.2.1.2.2.2.2.2.1 f₂ g₂))
    (M.2.1.2.2.1 hg (M.2.1.2.2.2.2.2.2.1 f₂ g₂))
private theorem m_constRes_mono (M : RBCatModel L C) {a b : L} (hab : a ≤ b) :
    InternalLe M.1 (M.1.constRes a) (M.1.constRes b) := M.2.2.1.2.2.2 hab
private theorem m_constRes_add_at (M : RBCatModel L C) (X : C) (a b : L) :
    M.1.addM (toUnit X ≫ M.1.constRes a) (toUnit X ≫ M.1.constRes b) =
      toUnit X ≫ M.1.constRes (a + b) := by
  dsimp [RBCatStruct.addM]; rw [← comp_lift, Category.assoc]
  exact congrArg (toUnit X ≫ ·) (M.2.2.1.2.1 a b)
private theorem m_constRes_sup_at (M : RBCatModel L C) (X : C) (a b : L) :
    M.1.supM (toUnit X ≫ M.1.constRes a) (toUnit X ≫ M.1.constRes b) =
      toUnit X ≫ M.1.constRes (a ⊔ b) := by
  dsimp [RBCatStruct.supM]; rw [← comp_lift, Category.assoc]
  exact congrArg (toUnit X ≫ ·) (M.2.2.1.2.2.1 a b)
private theorem m_cost_eval (M : RBCatModel L C) (c : L) (A B : GTy L) :
    InternalLe M.1 (M.1.evalMor c A B ≫ snd _ _) (toUnit _ ≫ M.1.constRes c) := M.2.2.2.1.1 c A B
private theorem m_curry_eval (M : RBCatModel L C) (c : L) (A B : GTy L) (X : C)
    (h : X ⊗ M.1.valObj A ⟶ M.1.valObj B ⊗ M.1.resObj)
    (hh : InternalLe M.1 (h ≫ snd _ _) (toUnit _ ≫ M.1.constRes c)) :
    (M.1.curry c A B X h hh ⊗ₘ 𝟙 (M.1.valObj A)) ≫ M.1.evalMor c A B = h :=
  M.2.2.2.1.2.1 c A B X h hh
private theorem m_curry_unique (M : RBCatModel L C) (c : L) (A B : GTy L) (X : C)
    (h : X ⊗ M.1.valObj A ⟶ M.1.valObj B ⊗ M.1.resObj)
    (hh : InternalLe M.1 (h ≫ snd _ _) (toUnit _ ≫ M.1.constRes c)) (k : X ⟶ M.1.arrObj c A B)
    (hk : (k ⊗ₘ 𝟙 (M.1.valObj A)) ≫ M.1.evalMor c A B = h) :
    k = M.1.curry c A B X h hh := M.2.2.2.1.2.2.1 c A B X h hh k hk
private theorem m_curry_arrMono (M : RBCatModel L C) {c₁ c₂ : L} (A B : GTy L) (X : C)
    (h : X ⊗ M.1.valObj A ⟶ M.1.valObj B ⊗ M.1.resObj) (hc : c₁ ≤ c₂)
    (hh₁ : InternalLe M.1 (h ≫ snd _ _) (toUnit _ ≫ M.1.constRes c₁))
    (hh₂ : InternalLe M.1 (h ≫ snd _ _) (toUnit _ ≫ M.1.constRes c₂)) :
    M.1.curry c₁ A B X h hh₁ ≫ M.1.arrMono A B hc = M.1.curry c₂ A B X h hh₂ :=
  M.2.2.2.1.2.2.2.2.2.1 A B X h hc hh₁ hh₂
private theorem m_eval_arrMono (M : RBCatModel L C) {c₁ c₂ : L} (A B : GTy L) (hc : c₁ ≤ c₂) :
    (M.1.arrMono A B hc ⊗ₘ 𝟙 (M.1.valObj A)) ≫ M.1.evalMor c₂ A B = M.1.evalMor c₁ A B :=
  M.2.2.2.1.2.2.2.2.2.2 A B hc
private theorem m_boxIntro_mono (M : RBCatModel L C) {s₁ s₂ : L} (A : GTy L) (X : C)
    (t : X ⟶ M.1.valObj A ⊗ M.1.resObj) (hs : s₁ ≤ s₂)
    (ht₁ : InternalLe M.1 (t ≫ snd _ _) (toUnit _ ≫ M.1.constRes s₁))
    (ht₂ : InternalLe M.1 (t ≫ snd _ _) (toUnit _ ≫ M.1.constRes s₂)) :
    M.1.boxIntro s₁ A X t ht₁ ≫ M.1.boxMono A hs = M.1.boxIntro s₂ A X t ht₂ :=
  M.2.2.2.2.1.2.2.2.1 A X t hs ht₁ ht₂
private theorem m_boxIntro_boxMap (M : RBCatModel L C) (s : L) {A B : GTy L} (X : C)
    (t : X ⟶ M.1.valObj A ⊗ M.1.resObj) (g : M.1.valObj A ⟶ M.1.valObj B)
    (ht : InternalLe M.1 (t ≫ snd _ _) (toUnit _ ≫ M.1.constRes s))
    (ht' : InternalLe M.1 ((t ≫ (g ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _) (toUnit _ ≫ M.1.constRes s)) :
    M.1.boxIntro s A X t ht ≫ M.1.boxMap s g =
      M.1.boxIntro s B X (t ≫ (g ⊗ₘ 𝟙 M.1.resObj)) ht' := M.2.2.2.2.1.2.2.2.2.2.2.2.1 s X t g ht ht'

end RBCatModelAPI

end RepairedCategoricalModel

section InterpretationRelation

variable {L : Type u₀} [ResourceLattice L]
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Morphism interpreting a function application `f a` from interpretations `mf` and `ma`. -/
def rbAppMor (M : RBCatModel L C) (δ : CostParams L) {X : C} (c : L) (A B : GTy L)
    (mf : X ⟶ M.1.arrObj c A B ⊗ M.1.resObj) (ma : X ⟶ M.1.valObj A ⊗ M.1.resObj) :
    X ⟶ M.1.valObj B ⊗ M.1.resObj :=
  let resEval := lift (mf ≫ fst _ _) (ma ≫ fst _ _) ≫ M.1.evalMor c A B
  lift (resEval ≫ fst _ _)
    (M.1.addM (M.1.addM (M.1.addM (mf ≫ snd _ _) (ma ≫ snd _ _)) (resEval ≫ snd _ _))
      (toUnit X ≫ M.1.constRes δ.appCost))

/-- Morphism interpreting a conditional `ite cond thn els` from `mc`, `mt`, and `mf`. -/
def rbIteMor (M : RBCatModel L C) (δ : CostParams L) {X : C} (A : GTy L)
    (mc : X ⟶ M.1.baseBool ⊗ M.1.resObj) (mt mf : X ⟶ M.1.valObj A ⊗ M.1.resObj) :
    X ⟶ M.1.valObj A ⊗ M.1.resObj :=
  let resIte := lift (mc ≫ fst _ _) (lift mt mf) ≫ M.1.iteMor A
  lift (resIte ≫ fst _ _)
    (M.1.addM (M.1.addM (mc ≫ snd _ _) (resIte ≫ snd _ _)) (toUnit X ≫ M.1.constRes δ.ifCost))

/-- Relational specification `RBInterpRel M δ Γ b t A m` matching every syntactic typing rule of
`GHasType` to its canonical categorical morphism `m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj`. -/
inductive RBInterpRel (M : RBCatModel L C) (δ : CostParams L) :
    ∀ (Γ : List (GTy L)), L → GTerm L → ∀ (A : GTy L),
      (M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj) → Prop where
  /-- Interpretation of variable lookup `x`. -/
  | var {Γ} {x : ℕ} {A} (hget : Γ[x]? = some A) :
      RBInterpRel M δ Γ ⊥ (.var x) A
        (lift (M.ctxProj Γ x A hget) (toUnit (M.ctxObj Γ) ≫ M.1.botMor))
  /-- Interpretation of boolean true `tt`. -/
  | tt {Γ} :
      RBInterpRel M δ Γ ⊥ .tt .bool (lift (toUnit _ ≫ M.1.ttMor) (toUnit _ ≫ M.1.botMor))
  /-- Interpretation of boolean false `ff`. -/
  | ff {Γ} :
      RBInterpRel M δ Γ ⊥ .ff .bool (lift (toUnit _ ≫ M.1.ffMor) (toUnit _ ≫ M.1.botMor))
  /-- Interpretation of natural number literal `natLit n`. -/
  | natLit {Γ} (n : ℕ) :
      RBInterpRel M δ Γ ⊥ (.natLit n) .nat
        (lift (toUnit _ ≫ M.1.natLitMor n) (toUnit _ ≫ M.1.botMor))
  /-- Interpretation of graded lambda abstraction `lam A body`. -/
  | lam {Γ b c A B body} {m : M.ctxObj (A :: Γ) ⟶ M.valObj B ⊗ M.1.resObj}
      (hm : RBInterpRel M δ (A :: Γ) b body B m) (hbc : b ≤ c)
      (hh : InternalLe M.1 (m ≫ snd _ _) (toUnit _ ≫ M.1.constRes c)) :
      RBInterpRel M δ Γ ⊥ (.lam A body) (.arr c A B)
        (lift (M.1.curry c A B (M.ctxObj Γ) m hh) (toUnit (M.ctxObj Γ) ≫ M.1.botMor))
  /-- Interpretation of function application `app f a`. -/
  | app {Γ bf ba c f a A B} {mf ma} :
      RBInterpRel M δ Γ bf f (.arr c A B) mf → RBInterpRel M δ Γ ba a A ma →
      RBInterpRel M δ Γ (bf + ba + c + δ.appCost) (.app f a) B (rbAppMor M δ c A B mf ma)
  /-- Interpretation of product pair `pair a b`. -/
  | pair {Γ ba bb a b A B} {ma ma_b} :
      RBInterpRel M δ Γ ba a A ma → RBInterpRel M δ Γ bb b B ma_b →
      RBInterpRel M δ Γ (ba + bb) (.pair a b) (.prod A B)
        (lift (lift (ma ≫ fst _ _) (ma_b ≫ fst _ _)) (M.1.addM (ma ≫ snd _ _) (ma_b ≫ snd _ _)))
  /-- Interpretation of first projection `fst t`. -/
  | fst {Γ b t A B} {mt} : RBInterpRel M δ Γ b t (.prod A B) mt →
      RBInterpRel M δ Γ (b + δ.projCost) (.fst t) A
        (lift (mt ≫ fst _ _ ≫ fst _ _)
          (M.1.addM (mt ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes δ.projCost)))
  /-- Interpretation of second projection `snd t`. -/
  | snd {Γ b t A B} {mt} : RBInterpRel M δ Γ b t (.prod A B) mt →
      RBInterpRel M δ Γ (b + δ.projCost) (.snd t) B
        (lift (mt ≫ fst _ _ ≫ snd _ _)
          (M.1.addM (mt ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes δ.projCost)))
  /-- Interpretation of conditional `ite cond thn els`. -/
  | ite {Γ bc bt bf cond thn els A} {mc mt mf} :
      RBInterpRel M δ Γ bc cond .bool mc → RBInterpRel M δ Γ bt thn A mt →
      RBInterpRel M δ Γ bf els A mf →
      RBInterpRel M δ Γ (bc + (bt ⊔ bf) + δ.ifCost) (.ite cond thn els) A
        (rbIteMor M δ A mc mt mf)
  /-- Interpretation of graded box introduction `box s t`. -/
  | box {Γ b s t A} {mt} (hm : RBInterpRel M δ Γ b t A mt) (hbs : b ≤ s)
      (ht : InternalLe M.1 (mt ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes s)) :
      RBInterpRel M δ Γ b (.box s t) (.box s A)
        (lift (M.1.boxIntro s A (M.ctxObj Γ) mt ht) (mt ≫ snd _ _))
  /-- Interpretation of graded box elimination `unbox t`. -/
  | unbox {Γ b s t A} {mt} : RBInterpRel M δ Γ b t (.box s A) mt →
      RBInterpRel M δ Γ (b + δ.unboxCost) (.unbox t) A
        (lift (mt ≫ fst _ _ ≫ M.1.boxCounit s A)
          (M.1.addM (mt ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes δ.unboxCost)))
  /-- Interpretation of box grade monotonicity `□_{s₁} A → □_{s₂} A`. -/
  | monotone {Γ b s₁ s₂ t A} {mt} (hm : RBInterpRel M δ Γ b t (.box s₁ A) mt) (hs : s₁ ≤ s₂) :
      RBInterpRel M δ Γ b t (.box s₂ A) (mt ≫ (M.1.boxMono A hs ⊗ₘ 𝟙 M.1.resObj))
  /-- Interpretation of arrow grade monotonicity `(A →[c₁] B) → (A →[c₂] B)`. -/
  | arrMono {Γ b c₁ c₂ t A B} {mt} (hm : RBInterpRel M δ Γ b t (.arr c₁ A B) mt) (hc : c₁ ≤ c₂) :
      RBInterpRel M δ Γ b t (.arr c₂ A B) (mt ≫ (M.1.arrMono A B hc ⊗ₘ 𝟙 M.1.resObj))

/-- Every morphism satisfying `RBInterpRel M δ Γ b t A m` respects the synthesized resource bound
`b` in the internal order of `M`. -/
theorem rbInterpRel_cost (M : RBCatModel L C) (δ : CostParams L) {Γ : List (GTy L)} {b : L}
    {t : GTerm L} {A : GTy L} {m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj}
    (hm : RBInterpRel M δ Γ b t A m) :
    InternalLe M.1 (m ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes b) := by
  induction hm with
  | var _ | tt | ff | natLit _ | lam _ _ _ => rw [lift_snd, M.2.2.1.1]; exact M.2.1.2.1 _
  | @app Γ bf ba c f a A B mf ma _ _ ihf iha =>
      dsimp only [rbAppMor]
      rw [lift_snd, ← m_constRes_add_at M (M.ctxObj Γ) (bf + ba + c) δ.appCost,
        ← m_constRes_add_at M (M.ctxObj Γ) (bf + ba) c,
        ← m_constRes_add_at M (M.ctxObj Γ) bf ba]
      refine m_add_mono M (m_add_mono M (m_add_mono M ihf iha) ?_) (M.2.1.2.1 _)
      have hce := internalLe_precomp M.1
        (lift (mf ≫ fst (M.1.arrObj c A B) M.1.resObj) (ma ≫ fst (M.1.valObj A) M.1.resObj))
        (m_cost_eval M c A B)
      rw [← Category.assoc, ← Category.assoc] at hce
      rwa [toUnit_unique (lift _ _ ≫ toUnit _) (toUnit (M.ctxObj Γ))] at hce
  | @pair Γ ba bb _ _ _ _ ma mb _ _ iha ihb =>
      rw [lift_snd, ← m_constRes_add_at M (M.ctxObj Γ) ba bb]; exact m_add_mono M iha ihb
  | @fst Γ b _ _ _ _ _ ih | @snd Γ b _ _ _ _ _ ih | @unbox Γ b _ _ _ _ _ ih =>
      rw [lift_snd, ← m_constRes_add_at M (M.ctxObj Γ) b _]; exact m_add_mono M ih (M.2.1.2.1 _)
  | @ite Γ bc bt bf _ _ _ A mc mt mf _ _ _ ihc iht ihf =>
      dsimp only [rbIteMor]
      rw [lift_snd, ← m_constRes_add_at M (M.ctxObj Γ) (bc + (bt ⊔ bf)) δ.ifCost,
        ← m_constRes_add_at M (M.ctxObj Γ) bc (bt ⊔ bf)]
      refine m_add_mono M (m_add_mono M ihc ?_) (M.2.1.2.1 _)
      have hci := internalLe_precomp M.1
        (lift (mc ≫ fst M.1.baseBool M.1.resObj) (lift mt mf)) (M.2.2.2.2.2.1 A)
      have heq : lift (mc ≫ fst M.1.baseBool M.1.resObj) (lift mt mf) ≫
          snd _ _ ≫ (snd _ _ ⊗ₘ snd _ _) ≫ M.1.supMor = M.1.supM (mt ≫ snd _ _) (mf ≫ snd _ _) := by
        dsimp [RBCatStruct.supM]; rw [← Category.assoc, ← Category.assoc, lift_snd, lift_map]
      rw [← Category.assoc] at hci; refine m_le_trans M hci ?_
      rw [heq, ← m_constRes_sup_at M (M.ctxObj Γ) bt bf]; exact m_sup_mono M iht ihf
  | box _ _ _ ih => rw [lift_snd]; exact ih
  | monotone _ _ ih | arrMono _ _ ih =>
      rw [Category.assoc, tensorHom_snd, Category.comp_id]; exact ih

/-- Existence of a canonical interpretation morphism in `M` together with internal cost
preservation for every derivation of `GHasType`. -/
theorem rbInterpRel_exists (M : RBCatModel L C) (δ : CostParams L) {Γ : List (GTy L)} {r b : L}
    {t : GTerm L} {A : GTy L} (ht : GHasType δ Γ r b t A) :
    ∃ m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj,
      RBInterpRel M δ Γ b t A m ∧
      InternalLe M.1 (m ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes b) := by
  induction ht with
  | var hget => exact ⟨_, .var hget, rbInterpRel_cost M δ (.var hget)⟩
  | tt => exact ⟨_, .tt, rbInterpRel_cost M δ .tt⟩
  | ff => exact ⟨_, .ff, rbInterpRel_cost M δ .ff⟩
  | natLit n => exact ⟨_, .natLit n, rbInterpRel_cost M δ (.natLit n)⟩
  | @lam Γ _ b₀ c A B body _ hbc ih =>
      rcases ih with ⟨m, hm, hcost⟩
      have hcost_c := m_le_trans M hcost
        (by simpa [Category.assoc, toUnit_unique] using
          internalLe_precomp M.1 (toUnit (M.ctxObj (A :: Γ))) (m_constRes_mono M hbc))
      exact ⟨_, .lam hm hbc hcost_c, rbInterpRel_cost M δ (.lam hm hbc hcost_c)⟩
  | app _ _ ihf iha =>
      rcases ihf with ⟨mf, hmf, _⟩; rcases iha with ⟨ma, hma, _⟩
      exact ⟨_, .app hmf hma, rbInterpRel_cost M δ (.app hmf hma)⟩
  | pair _ _ iha ihb =>
      rcases iha with ⟨ma, hma, _⟩; rcases ihb with ⟨mb, hmb, _⟩
      exact ⟨_, .pair hma hmb, rbInterpRel_cost M δ (.pair hma hmb)⟩
  | fst _ ih => rcases ih with ⟨mt, hmt, _⟩; exact ⟨_, .fst hmt, rbInterpRel_cost M δ (.fst hmt)⟩
  | snd _ ih => rcases ih with ⟨mt, hmt, _⟩; exact ⟨_, .snd hmt, rbInterpRel_cost M δ (.snd hmt)⟩
  | ite _ _ _ ihc iht ihf =>
      rcases ihc with ⟨mc, hmc, _⟩; rcases iht with ⟨mt, hmt, _⟩; rcases ihf with ⟨mf, hmf, _⟩
      exact ⟨_, .ite hmc hmt hmf, rbInterpRel_cost M δ (.ite hmc hmt hmf)⟩
  | @box Γ _ b₀ s t A _ hbs ih =>
      rcases ih with ⟨mt, hmt, hcost⟩
      have hcost_s := m_le_trans M hcost
        (by simpa [Category.assoc, toUnit_unique] using
          internalLe_precomp M.1 (toUnit (M.ctxObj Γ)) (m_constRes_mono M hbs))
      exact ⟨_, .box hmt hbs hcost_s, rbInterpRel_cost M δ (.box hmt hbs hcost_s)⟩
  | unbox _ ih =>
      rcases ih with ⟨mt, hmt, _⟩; exact ⟨_, .unbox hmt, rbInterpRel_cost M δ (.unbox hmt)⟩
  | monotone _ hs ih =>
      rcases ih with ⟨mt, hmt, _⟩
      exact ⟨_, .monotone hmt hs, rbInterpRel_cost M δ (.monotone hmt hs)⟩
  | arrMono _ hc ih =>
      rcases ih with ⟨mt, hmt, _⟩
      exact ⟨_, .arrMono hmt hc, rbInterpRel_cost M δ (.arrMono hmt hc)⟩

end InterpretationRelation

section DeepSubtypingAndCoherence

/-- Structural equivalence of graded types modulo box and arrow grades, keeping base types,
products, and arrow domains identical. -/
inductive GGradeEquiv {L : Type u₀} : GTy L → GTy L → Prop where
  /-- `.bool` is grade-equivalent to `.bool`. -/ | bool : GGradeEquiv .bool .bool
  /-- `.nat` is grade-equivalent to `.nat`. -/ | nat : GGradeEquiv .nat .nat
  /-- Products are grade-equivalent componentwise. -/
  | prod {A₁ A₂ B₁ B₂ : GTy L} :
      GGradeEquiv A₁ A₂ → GGradeEquiv B₁ B₂ → GGradeEquiv (.prod A₁ B₁) (.prod A₂ B₂)
  /-- Boxes are grade-equivalent when their bodies are grade-equivalent. -/
  | box {s₁ s₂ : L} {A₁ A₂ : GTy L} :
      GGradeEquiv A₁ A₂ → GGradeEquiv (.box s₁ A₁) (.box s₂ A₂)
  /-- Arrows are grade-equivalent when domains match and codomains are grade-equivalent. -/
  | arr {c₁ c₂ : L} {A B₁ B₂ : GTy L} :
      GGradeEquiv B₁ B₂ → GGradeEquiv (.arr c₁ A B₁) (.arr c₂ A B₂)

private theorem gGradeEquiv_trans {L : Type u₀} {A B C : GTy L}
    (h₁ : GGradeEquiv A B) (h₂ : GGradeEquiv B C) : GGradeEquiv A C := by
  induction h₁ generalizing C with
  | bool | nat => exact h₂
  | prod _ _ ihA ihB => cases h₂ with | prod hA hB => exact .prod (ihA hA) (ihB hB)
  | box _ ihA => cases h₂ with | box hA => exact .box (ihA hA)
  | arr _ ihB => cases h₂ with | arr hB => exact .arr (ihB hB)

/-- Deep grade subtyping relation `GDeepSubty A₁ A₂` allowing grade weakening under products,
boxes, and arrow codomains while keeping arrow domains identical. -/
inductive GDeepSubty {L : Type u₀} [Preorder L] : GTy L → GTy L → Prop where
  /-- `.bool` is a deep subtype of `.bool`. -/ | bool : GDeepSubty .bool .bool
  /-- `.nat` is a deep subtype of `.nat`. -/ | nat : GDeepSubty .nat .nat
  /-- Deep subtyping is monotone in both product components. -/
  | prod {A₁ A₂ B₁ B₂ : GTy L} :
      GDeepSubty A₁ A₂ → GDeepSubty B₁ B₂ → GDeepSubty (.prod A₁ B₁) (.prod A₂ B₂)
  /-- Deep subtyping weakens box grades and descends into box bodies. -/
  | box {s₁ s₂ : L} {A₁ A₂ : GTy L} :
      s₁ ≤ s₂ → GDeepSubty A₁ A₂ → GDeepSubty (.box s₁ A₁) (.box s₂ A₂)
  /-- Deep subtyping weakens arrow grades and descends into arrow codomains. -/
  | arr {c₁ c₂ : L} {A B₁ B₂ : GTy L} :
      c₁ ≤ c₂ → GDeepSubty B₁ B₂ → GDeepSubty (.arr c₁ A B₁) (.arr c₂ A B₂)

private theorem gDeepSubty_refl {L : Type u₀} [Preorder L] (A : GTy L) : GDeepSubty A A := by
  induction A with
  | bool => exact .bool | nat => exact .nat | prod _ _ ihA ihB => exact .prod ihA ihB
  | arr _ _ _ _ ihB => exact .arr le_rfl ihB | box _ _ ihA => exact .box le_rfl ihA
private theorem gDeepSubty_trans {L : Type u₀} [Preorder L] {A B C : GTy L}
    (h₁ : GDeepSubty A B) (h₂ : GDeepSubty B C) : GDeepSubty A C := by
  induction h₁ generalizing C with
  | bool | nat => exact h₂
  | prod _ _ ihA ihB => cases h₂ with | prod hA hB => exact .prod (ihA hA) (ihB hB)
  | box hs₁ _ ihA => cases h₂ with | box hs₂ hA => exact .box (hs₁.trans hs₂) (ihA hA)
  | arr hc₁ _ ihB => cases h₂ with | arr hc₂ hB => exact .arr (hc₁.trans hc₂) (ihB hB)
private theorem gSubty_toDeep {L : Type u₀} [Preorder L] {A B : GTy L} (h : GSubty A B) :
    GDeepSubty A B := by
  cases h with
  | refl => exact gDeepSubty_refl _ | box hs => exact .box hs (gDeepSubty_refl _)
  | arr hc => exact .arr hc (gDeepSubty_refl _)
private theorem gDeepSubty_toGradeEquiv {L : Type u₀} [Preorder L] {A B : GTy L}
    (h : GDeepSubty A B) : GGradeEquiv A B := by induction h <;> constructor <;> assumption
private def gGradeJoin {L : Type u₀} [ResourceLattice L] : GTy L → GTy L → GTy L
  | .bool, _ => .bool | .nat, _ => .nat
  | .prod A₁ B₁, .prod A₂ B₂ => .prod (gGradeJoin A₁ A₂) (gGradeJoin B₁ B₂)
  | .box s₁ A₁, .box s₂ A₂ => .box (s₁ ⊔ s₂) (gGradeJoin A₁ A₂)
  | .arr c₁ D B₁, .arr c₂ _ B₂ => .arr (c₁ ⊔ c₂) D (gGradeJoin B₁ B₂)
  | A, _ => A
private theorem gGradeJoin_left {L : Type u₀} [ResourceLattice L] {A B : GTy L}
    (h : GGradeEquiv A B) : GDeepSubty A (gGradeJoin A B) := by
  induction h with
  | box _ ihA => exact .box le_sup_left ihA | arr _ ihB => exact .arr le_sup_left ihB
  | _ => constructor <;> assumption
private theorem gGradeJoin_right {L : Type u₀} [ResourceLattice L] {A B : GTy L}
    (h : GGradeEquiv A B) : GDeepSubty B (gGradeJoin A B) := by
  induction h with
  | box _ ihA => exact .box le_sup_right ihA | arr _ ihB => exact .arr le_sup_right ihB
  | _ => constructor <;> assumption

end DeepSubtypingAndCoherence

section InterpretationCoherence

variable {L : Type u₀} [ResourceLattice L]
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Postcomposition map on graded arrow objects induced by `g : M.valObj B₁ ⟶ M.valObj B₂`. -/
def rbPostComp (M : RBCatModel L C) (c : L) (A : GTy L) {B₁ B₂ : GTy L}
    (g : M.valObj B₁ ⟶ M.valObj B₂) : M.1.arrObj c A B₁ ⟶ M.1.arrObj c A B₂ :=
  M.1.curry c A B₂ (M.1.arrObj c A B₁) (M.1.evalMor c A B₁ ≫ (g ⊗ₘ 𝟙 M.1.resObj)) (by
    have hce := m_cost_eval M c A B₁
    rw [Category.assoc, tensorHom_snd, Category.comp_id]; exact hce)

private theorem rbPostComp_eval (M : RBCatModel L C) (c : L) (A : GTy L) {B₁ B₂ : GTy L}
    (g : M.valObj B₁ ⟶ M.valObj B₂) :
    (rbPostComp M c A g ⊗ₘ 𝟙 (M.valObj A)) ≫ M.1.evalMor c A B₂ =
      M.1.evalMor c A B₁ ≫ (g ⊗ₘ 𝟙 M.1.resObj) := m_curry_eval M c A B₂ _ _ _
private theorem rbPostComp_id (M : RBCatModel L C) (c : L) (A B : GTy L) :
    rbPostComp M c A (𝟙 (M.valObj B)) = 𝟙 (M.1.arrObj c A B) := by
  refine (m_curry_unique M c A B _ _ _ (𝟙 _) ?_).symm
  rw [id_tensorHom_id, Category.id_comp, id_tensorHom_id, Category.comp_id]
private theorem rbPostComp_comp (M : RBCatModel L C) (c : L) (A : GTy L) {B₁ B₂ B₃ : GTy L}
    (f : M.valObj B₁ ⟶ M.valObj B₂) (g : M.valObj B₂ ⟶ M.valObj B₃) :
    rbPostComp M c A (f ≫ g) = rbPostComp M c A f ≫ rbPostComp M c A g := by
  refine (m_curry_unique M c A B₃ _ _ _ (rbPostComp M c A f ≫ rbPostComp M c A g) ?_).symm
  rw [← Category.id_comp (𝟙 (M.valObj A)), ← tensorHom_comp_tensorHom, Category.assoc,
    rbPostComp_eval, ← Category.assoc, rbPostComp_eval, Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id]
private theorem rbPostComp_arrMono (M : RBCatModel L C) {c₁ c₂ : L} (A : GTy L)
    {B₁ B₂ : GTy L} (g : M.valObj B₁ ⟶ M.valObj B₂) (hc : c₁ ≤ c₂) :
    M.1.arrMono A B₁ hc ≫ rbPostComp M c₂ A g = rbPostComp M c₁ A g ≫ M.1.arrMono A B₂ hc := by
  have hh : InternalLe M.1 ((M.1.evalMor c₁ A B₁ ≫ (g ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _)
      (toUnit (M.1.arrObj c₁ A B₁ ⊗ M.valObj A) ≫ M.1.constRes c₂) := by
    rw [Category.assoc, tensorHom_snd, Category.comp_id]
    exact m_le_trans M (m_cost_eval M c₁ A B₁) (internalLe_precomp M.1 _ (m_constRes_mono M hc))
  have h1 : ((M.1.arrMono A B₁ hc ≫ rbPostComp M c₂ A g) ⊗ₘ 𝟙 _) ≫ M.1.evalMor c₂ A B₂ =
      M.1.evalMor c₁ A B₁ ≫ (g ⊗ₘ 𝟙 M.1.resObj) := by
    rw [← Category.id_comp (𝟙 (M.valObj A)), ← tensorHom_comp_tensorHom, Category.assoc,
      rbPostComp_eval, ← Category.assoc, m_eval_arrMono]
  have h2 : ((rbPostComp M c₁ A g ≫ M.1.arrMono A B₂ hc) ⊗ₘ 𝟙 _) ≫ M.1.evalMor c₂ A B₂ =
      M.1.evalMor c₁ A B₁ ≫ (g ⊗ₘ 𝟙 M.1.resObj) := by
    rw [← Category.id_comp (𝟙 (M.valObj A)), ← tensorHom_comp_tensorHom, Category.assoc,
      m_eval_arrMono, rbPostComp_eval]
  exact (m_curry_unique M c₂ A B₂ _ _ hh _ h1).trans (m_curry_unique M c₂ A B₂ _ _ hh _ h2).symm
private theorem rbCurry_postComp (M : RBCatModel L C) (c : L) (A : GTy L) {B₁ B₂ : GTy L}
    (X : C) (h : X ⊗ M.valObj A ⟶ M.valObj B₁ ⊗ M.1.resObj) (g : M.valObj B₁ ⟶ M.valObj B₂)
    (hh₁ : InternalLe M.1 (h ≫ snd _ _) (toUnit _ ≫ M.1.constRes c))
    (hh₂ : InternalLe M.1 ((h ≫ (g ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _) (toUnit _ ≫ M.1.constRes c)) :
    M.1.curry c A B₁ X h hh₁ ≫ rbPostComp M c A g =
      M.1.curry c A B₂ X (h ≫ (g ⊗ₘ 𝟙 M.1.resObj)) hh₂ := by
  refine m_curry_unique M c A B₂ X _ hh₂ _ ?_
  rw [← Category.id_comp (𝟙 (M.valObj A)), ← tensorHom_comp_tensorHom, Category.assoc,
    rbPostComp_eval, ← Category.assoc, m_curry_eval]

private def rbDeepCoerce (M : RBCatModel L C) :
    ∀ {A₁ A₂ : GTy L}, GDeepSubty A₁ A₂ → (M.valObj A₁ ⟶ M.valObj A₂)
  | .bool, .bool, _ => 𝟙 M.1.baseBool
  | .nat, .nat, _ => 𝟙 M.1.baseNat
  | .prod A₁ B₁, .prod A₂ B₂, h =>
      rbDeepCoerce M (by cases h; assumption : GDeepSubty A₁ A₂) ⊗ₘ
        rbDeepCoerce M (by cases h; assumption : GDeepSubty B₁ B₂)
  | .box s₁ A₁, .box s₂ A₂, h =>
      M.1.boxMap s₁ (rbDeepCoerce M (by cases h; assumption : GDeepSubty A₁ A₂)) ≫
        M.1.boxMono A₂ (by cases h; assumption : s₁ ≤ s₂)
  | .arr c₁ D₁ B₁, .arr c₂ D₂ B₂, h =>
      have hD : D₁ = D₂ := by cases h; rfl
      rbPostComp M c₁ D₁ (rbDeepCoerce M (by cases h; assumption : GDeepSubty B₁ B₂)) ≫
        eqToHom (by rw [hD]) ≫ M.1.arrMono D₂ B₂ (by cases h; assumption : c₁ ≤ c₂)
  | .bool, .nat, h | .bool, .prod _ _, h | .bool, .arr _ _ _, h | .bool, .box _ _, h
  | .nat, .bool, h | .nat, .prod _ _, h | .nat, .arr _ _ _, h | .nat, .box _ _, h
  | .prod _ _, .bool, h | .prod _ _, .nat, h | .prod _ _, .arr _ _ _, h | .prod _ _, .box _ _, h
  | .arr _ _ _, .bool, h | .arr _ _ _, .nat, h | .arr _ _ _, .prod _ _, h | .arr _ _ _, .box _ _, h
  | .box _ _, .bool, h | .box _ _, .nat, h | .box _ _, .prod _ _, h
  | .box _ _, .arr _ _ _, h => False.elim (by cases h)

private theorem rbDeepCoerce_refl (M : RBCatModel L C) (A : GTy L) :
    rbDeepCoerce M (gDeepSubty_refl A) = 𝟙 (M.valObj A) := by
  induction A with
  | bool | nat => rfl
  | prod _ _ ihA ihB => dsimp only [rbDeepCoerce]; rw [ihA, ihB, id_tensorHom_id]
  | box _ _ ihA =>
      dsimp only [rbDeepCoerce]
      rw [ihA, M.2.2.2.2.1.2.2.2.2.1, M.2.2.2.2.1.1, Category.comp_id]
  | arr _ _ _ _ ihB =>
      dsimp only [rbDeepCoerce]
      rw [ihB, rbPostComp_id, Category.id_comp, eqToHom_refl, Category.id_comp, M.2.2.2.1.2.2.2.1]
private theorem rbDeepCoerce_trans (M : RBCatModel L C) {A₁ A₂ A₃ : GTy L}
    (h₁ : GDeepSubty A₁ A₂) (h₂ : GDeepSubty A₂ A₃) :
    rbDeepCoerce M h₁ ≫ rbDeepCoerce M h₂ = rbDeepCoerce M (gDeepSubty_trans h₁ h₂) := by
  induction h₁ generalizing A₃ with
  | bool | nat => cases h₂; exact Category.id_comp _
  | prod _ _ ihA ihB =>
      cases h₂ with
      | prod hA₂ hB₂ => dsimp only [rbDeepCoerce]; rw [tensorHom_comp_tensorHom, ihA hA₂, ihB hB₂]
  | box hs₁ _ ihA =>
      cases h₂ with | box hs₂ hA₂ =>
        dsimp only [rbDeepCoerce]
        rw [Category.assoc, ← Category.assoc (M.1.boxMono _ hs₁), M.2.2.2.2.1.2.2.2.2.2.2.2.2,
          Category.assoc, M.2.2.2.2.1.2.1, ← Category.assoc, ← M.2.2.2.2.1.2.2.2.2.2.1, ihA hA₂]
  | @arr _ _ D _ _ _ _ ihB =>
      cases h₂ with | arr _ hB₂ =>
        dsimp only [rbDeepCoerce]; simp only [eqToHom_refl, Category.id_comp]
        rw [Category.assoc, ← Category.assoc (M.1.arrMono D _ _), rbPostComp_arrMono,
          Category.assoc, M.2.2.2.1.2.2.2.2.1, ← Category.assoc, ← rbPostComp_comp, ihB hB₂]
private theorem rbDeepCoerce_boxMono (M : RBCatModel L C) {s₁ s₂ : L} (A : GTy L)
    (hs : s₁ ≤ s₂) :
    rbDeepCoerce M (gSubty_toDeep (.box hs : GSubty (.box s₁ A) (.box s₂ A))) =
      M.1.boxMono A hs := by
  dsimp only [rbDeepCoerce]; rw [rbDeepCoerce_refl, M.2.2.2.2.1.2.2.2.2.1, Category.id_comp]
private theorem rbDeepCoerce_arrMono (M : RBCatModel L C) {c₁ c₂ : L} (A B : GTy L)
    (hc : c₁ ≤ c₂) :
    rbDeepCoerce M (gSubty_toDeep (.arr hc : GSubty (.arr c₁ A B) (.arr c₂ A B))) =
      M.1.arrMono A B hc := by
  dsimp only [rbDeepCoerce]
  rw [rbDeepCoerce_refl, rbPostComp_id, eqToHom_refl, Category.id_comp, Category.id_comp]
private theorem rbDeepCoerce_comp_fst (M : RBCatModel L C) {X : C} {A B : GTy L}
    (m : X ⟶ M.valObj A ⊗ M.1.resObj) (h : GDeepSubty A B) :
    m ≫ fst _ _ ≫ rbDeepCoerce M h = (m ≫ (rbDeepCoerce M h ⊗ₘ 𝟙 M.1.resObj)) ≫ fst _ _ := by
  rw [Category.assoc, tensorHom_fst]
private theorem rbDeepCoerce_comp_snd (M : RBCatModel L C) {X : C} {A B : GTy L}
    (m : X ⟶ M.valObj A ⊗ M.1.resObj) (h : GDeepSubty A B) :
    m ≫ snd _ _ = (m ≫ (rbDeepCoerce M h ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _ := by
  rw [Category.assoc, tensorHom_snd, Category.comp_id]
private theorem rbDeepCoerce_trans_step (M : RBCatModel L C) {X : C} {A₁ A₂ A₃ : GTy L}
    (m : X ⟶ M.valObj A₁ ⊗ M.1.resObj) (h₁ : GDeepSubty A₁ A₂) (h₂ : GDeepSubty A₂ A₃) :
    (m ≫ (rbDeepCoerce M h₁ ⊗ₘ 𝟙 M.1.resObj)) ≫ (rbDeepCoerce M h₂ ⊗ₘ 𝟙 M.1.resObj) =
      m ≫ (rbDeepCoerce M (gDeepSubty_trans h₁ h₂) ⊗ₘ 𝟙 M.1.resObj) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, rbDeepCoerce_trans]

private inductive RBInterpCore (M : RBCatModel L C) (δ : CostParams L) :
    ∀ (Γ : List (GTy L)), L → GTerm L → ∀ (A : GTy L),
      (M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj) → Prop where
  | var {Γ} {x A} (hget : Γ[x]? = some A) :
      RBInterpCore M δ Γ ⊥ (.var x) A (lift (M.ctxProj Γ x A hget) (toUnit _ ≫ M.1.botMor))
  | tt {Γ} :
      RBInterpCore M δ Γ ⊥ .tt .bool (lift (toUnit _ ≫ M.1.ttMor) (toUnit _ ≫ M.1.botMor))
  | ff {Γ} :
      RBInterpCore M δ Γ ⊥ .ff .bool (lift (toUnit _ ≫ M.1.ffMor) (toUnit _ ≫ M.1.botMor))
  | natLit {Γ} (n : ℕ) :
      RBInterpCore M δ Γ ⊥ (.natLit n) .nat
        (lift (toUnit _ ≫ M.1.natLitMor n) (toUnit _ ≫ M.1.botMor))
  | lam {Γ b c A B body} {m : M.ctxObj (A :: Γ) ⟶ M.valObj B ⊗ M.1.resObj}
      (hm : RBInterpRel M δ (A :: Γ) b body B m) (hbc : b ≤ c)
      (hh : InternalLe M.1 (m ≫ snd _ _) (toUnit _ ≫ M.1.constRes c)) :
      RBInterpCore M δ Γ ⊥ (.lam A body) (.arr c A B)
        (lift (M.1.curry c A B (M.ctxObj Γ) m hh) (toUnit _ ≫ M.1.botMor))
  | app {Γ bf ba c f a A B} {mf ma} :
      RBInterpRel M δ Γ bf f (.arr c A B) mf → RBInterpRel M δ Γ ba a A ma →
      RBInterpCore M δ Γ (bf + ba + c + δ.appCost) (.app f a) B (rbAppMor M δ c A B mf ma)
  | pair {Γ ba bb a b A B} {ma ma_b} :
      RBInterpRel M δ Γ ba a A ma → RBInterpRel M δ Γ bb b B ma_b →
      RBInterpCore M δ Γ (ba + bb) (.pair a b) (.prod A B)
        (lift (lift (ma ≫ fst _ _) (ma_b ≫ fst _ _)) (M.1.addM (ma ≫ snd _ _) (ma_b ≫ snd _ _)))
  | fst {Γ b t A B} {mt} : RBInterpRel M δ Γ b t (.prod A B) mt →
      RBInterpCore M δ Γ (b + δ.projCost) (.fst t) A
        (lift (mt ≫ fst _ _ ≫ fst _ _)
          (M.1.addM (mt ≫ snd _ _) (toUnit _ ≫ M.1.constRes δ.projCost)))
  | snd {Γ b t A B} {mt} : RBInterpRel M δ Γ b t (.prod A B) mt →
      RBInterpCore M δ Γ (b + δ.projCost) (.snd t) B
        (lift (mt ≫ fst _ _ ≫ snd _ _)
          (M.1.addM (mt ≫ snd _ _) (toUnit _ ≫ M.1.constRes δ.projCost)))
  | ite {Γ bc bt bf cond thn els A} {mc mt mf} :
      RBInterpRel M δ Γ bc cond .bool mc → RBInterpRel M δ Γ bt thn A mt →
      RBInterpRel M δ Γ bf els A mf →
      RBInterpCore M δ Γ (bc + (bt ⊔ bf) + δ.ifCost) (.ite cond thn els) A
        (rbIteMor M δ A mc mt mf)
  | box {Γ b s t A} {mt} (hm : RBInterpRel M δ Γ b t A mt) (hbs : b ≤ s)
      (ht : InternalLe M.1 (mt ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes s)) :
      RBInterpCore M δ Γ b (.box s t) (.box s A)
        (lift (M.1.boxIntro s A (M.ctxObj Γ) mt ht) (mt ≫ snd _ _))
  | unbox {Γ b s t A} {mt} : RBInterpRel M δ Γ b t (.box s A) mt →
      RBInterpCore M δ Γ (b + δ.unboxCost) (.unbox t) A
        (lift (mt ≫ fst _ _ ≫ M.1.boxCounit s A)
          (M.1.addM (mt ≫ snd _ _) (toUnit _ ≫ M.1.constRes δ.unboxCost)))

private theorem rbInterpRel_to_core (M : RBCatModel L C) (δ : CostParams L) {Γ : List (GTy L)}
    {b : L} {t : GTerm L} {A : GTy L} {m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj}
    (hm : RBInterpRel M δ Γ b t A m) :
    ∃ (A₀ : GTy L) (m₀ : M.ctxObj Γ ⟶ M.valObj A₀ ⊗ M.1.resObj) (h : GDeepSubty A₀ A),
      RBInterpCore M δ Γ b t A₀ m₀ ∧ m = m₀ ≫ (rbDeepCoerce M h ⊗ₘ 𝟙 M.1.resObj) := by
  induction hm with
  | monotone _ hs ih =>
      rcases ih with ⟨A₀, m₀, h₀, hcore, rfl⟩
      refine ⟨A₀, m₀, gDeepSubty_trans h₀ (gSubty_toDeep (.box hs)), hcore, ?_⟩
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← rbDeepCoerce_boxMono,
        rbDeepCoerce_trans]
  | arrMono _ hc ih =>
      rcases ih with ⟨A₀, m₀, h₀, hcore, rfl⟩
      refine ⟨A₀, m₀, gDeepSubty_trans h₀ (gSubty_toDeep (.arr hc)), hcore, ?_⟩
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← rbDeepCoerce_arrMono,
        rbDeepCoerce_trans]
  | _ => exact ⟨_, _, gDeepSubty_refl _, by constructor <;> assumption, by simp [rbDeepCoerce_refl]⟩

private theorem rbInterpRel_gradeEquiv (M : RBCatModel L C) (δ : CostParams L) {Γ : List (GTy L)}
    {b₁ b₂ : L} {t : GTerm L} {A₁ A₂ : GTy L}
    {m₁ : M.ctxObj Γ ⟶ M.valObj A₁ ⊗ M.1.resObj}
    {m₂ : M.ctxObj Γ ⟶ M.valObj A₂ ⊗ M.1.resObj}
    (hm₁ : RBInterpRel M δ Γ b₁ t A₁ m₁) (hm₂ : RBInterpRel M δ Γ b₂ t A₂ m₂) :
    GGradeEquiv A₁ A₂ := by
  induction hm₁ generalizing b₂ A₂ with
  | monotone _ _ ih => cases ih hm₂ with | box h => exact .box h
  | arrMono _ _ ih => cases ih hm₂ with | arr h => exact .arr h
  | var hget₁ =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with
      | var hget₂ => rw [hget₁] at hget₂; cases hget₂; exact gDeepSubty_toGradeEquiv h₂'
  | tt | ff | natLit _ =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩; cases hc₂
      exact gDeepSubty_toGradeEquiv h₂'
  | lam _ _ _ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | lam h => exact gGradeEquiv_trans (.arr (ih h)) (gDeepSubty_toGradeEquiv h₂')
  | app _ _ ihf _ =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | app hf _ => cases ihf hf with | arr h =>
        exact gGradeEquiv_trans h (gDeepSubty_toGradeEquiv h₂')
  | pair _ _ iha ihb =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | pair ha hb =>
        exact gGradeEquiv_trans (.prod (iha ha) (ihb hb)) (gDeepSubty_toGradeEquiv h₂')
  | fst _ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | fst ht => cases ih ht with | prod h _ =>
        exact gGradeEquiv_trans h (gDeepSubty_toGradeEquiv h₂')
  | snd _ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | snd ht => cases ih ht with | prod _ h =>
        exact gGradeEquiv_trans h (gDeepSubty_toGradeEquiv h₂')
  | ite _ _ _ _ iht _ =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | ite _ ht _ => exact gGradeEquiv_trans (iht ht) (gDeepSubty_toGradeEquiv h₂')
  | box _ _ _ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with
      | box ht _ _ => exact gGradeEquiv_trans (.box (ih ht)) (gDeepSubty_toGradeEquiv h₂')
  | unbox _ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, _⟩
      cases hc₂ with | unbox ht => cases ih ht with | box h =>
        exact gGradeEquiv_trans h (gDeepSubty_toGradeEquiv h₂')

private theorem boxIntro_congr (M : RBCatModel L C) (s : L) (B : GTy L) (X : C)
    {t₁ t₂ : X ⟶ M.valObj B ⊗ M.1.resObj} (ht : t₁ = t₂)
    (h₁ : InternalLe M.1 (t₁ ≫ snd _ _) (toUnit _ ≫ M.1.constRes s))
    (h₂ : InternalLe M.1 (t₂ ≫ snd _ _) (toUnit _ ≫ M.1.constRes s)) :
    M.1.boxIntro s B X t₁ h₁ = M.1.boxIntro s B X t₂ h₂ := by subst ht; rfl
private theorem curry_congr (M : RBCatModel L C) (c : L) (D B : GTy L) (X : C)
    {h₁ h₂ : X ⊗ M.valObj D ⟶ M.valObj B ⊗ M.1.resObj} (hh : h₁ = h₂)
    (hle₁ : InternalLe M.1 (h₁ ≫ snd _ _) (toUnit _ ≫ M.1.constRes c))
    (hle₂ : InternalLe M.1 (h₂ ≫ snd _ _) (toUnit _ ≫ M.1.constRes c)) :
    M.1.curry c D B X h₁ hle₁ = M.1.curry c D B X h₂ hle₂ := by subst hh; rfl
private theorem cohere_fst_proj (M : RBCatModel L C) {X : C} {A₁ A₂ B₁ B₂ : GTy L}
    (hA : GDeepSubty A₁ A₂) (hB : GDeepSubty B₁ B₂)
    (mt : X ⟶ M.valObj (.prod A₁ B₁) ⊗ M.1.resObj) :
    mt ≫ fst _ _ ≫ fst _ _ ≫ rbDeepCoerce M hA =
      (mt ≫ (rbDeepCoerce M (GDeepSubty.prod hA hB) ⊗ₘ 𝟙 M.1.resObj)) ≫ fst _ _ ≫ fst _ _ := by
  dsimp only [rbDeepCoerce]
  rw [Category.assoc mt, ← Category.assoc _ (fst _ _) (fst _ _), tensorHom_fst, Category.assoc,
    tensorHom_fst]
private theorem cohere_snd_proj (M : RBCatModel L C) {X : C} {A₁ A₂ B₁ B₂ : GTy L}
    (hA : GDeepSubty A₁ A₂) (hB : GDeepSubty B₁ B₂)
    (mt : X ⟶ M.valObj (.prod A₁ B₁) ⊗ M.1.resObj) :
    mt ≫ fst _ _ ≫ snd _ _ ≫ rbDeepCoerce M hB =
      (mt ≫ (rbDeepCoerce M (GDeepSubty.prod hA hB) ⊗ₘ 𝟙 M.1.resObj)) ≫ fst _ _ ≫ snd _ _ := by
  dsimp only [rbDeepCoerce]
  rw [Category.assoc mt, ← Category.assoc _ (fst _ _) (snd _ _), tensorHom_fst, Category.assoc,
    tensorHom_snd]

private theorem rbInterpRel_cohere (M : RBCatModel L C) (δ : CostParams L) {Γ : List (GTy L)}
    {b₁ b₂ : L} {t : GTerm L} {A₁ A₂ A : GTy L}
    {m₁ : M.ctxObj Γ ⟶ M.valObj A₁ ⊗ M.1.resObj}
    {m₂ : M.ctxObj Γ ⟶ M.valObj A₂ ⊗ M.1.resObj}
    (hm₁ : RBInterpRel M δ Γ b₁ t A₁ m₁) (hm₂ : RBInterpRel M δ Γ b₂ t A₂ m₂)
    (h₁ : GDeepSubty A₁ A) (h₂ : GDeepSubty A₂ A) :
    m₁ ≫ (rbDeepCoerce M h₁ ⊗ₘ 𝟙 M.1.resObj) =
      m₂ ≫ (rbDeepCoerce M h₂ ⊗ₘ 𝟙 M.1.resObj) := by
  induction hm₁ generalizing b₂ A₂ A with
  | @var Γ x A₀ hget₁ =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨A₂', _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | var hget₂ =>
          have hEq : A₀ = A₂' := Option.some.inj (hget₁.symm.trans hget₂)
          subst hEq; have hctx : M.ctxProj Γ x A₀ hget₁ = M.ctxProj Γ x A₀ hget₂ := rfl; rw [hctx]
  | tt | ff | natLit _ =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂; cases h₁; cases gDeepSubty_trans h₂' h₂; rfl
  | @lam Γ b₁₀ c₁ D B₁ body mb₁ _ _ hh₁ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | @lam _ c₂ _ B₂ _ mb₂ hm_b₂ _ hh₂ =>
          cases h₁ with | arr hc₁ hB₁ => cases gDeepSubty_trans h₂' h₂ with | arr hc₂ hB₂ =>
            rename_i c B; have ih_b := ih hm_b₂ hB₁ hB₂
            have hle1 : InternalLe M.1 ((mb₁ ≫ (rbDeepCoerce M hB₁ ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _)
                (toUnit (M.ctxObj Γ ⊗ M.valObj D) ≫ M.1.constRes c) := by
              rw [← rbDeepCoerce_comp_snd]
              exact m_le_trans M hh₁ (internalLe_precomp M.1 _ (m_constRes_mono M hc₁))
            have hle2 : InternalLe M.1 ((mb₁ ≫ (rbDeepCoerce M hB₁ ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _)
                (toUnit (M.ctxObj Γ ⊗ M.valObj D) ≫ M.1.constRes c₁) := by
              rwa [← rbDeepCoerce_comp_snd]
            have hle2'' : InternalLe M.1 ((mb₂ ≫ (rbDeepCoerce M hB₂ ⊗ₘ 𝟙 M.1.resObj)) ≫ snd _ _)
                (toUnit (M.ctxObj Γ ⊗ M.valObj D) ≫ M.1.constRes c₂) := by
              rwa [← rbDeepCoerce_comp_snd]
            have hle2' := hle1; rw [ih_b] at hle2'
            rw [lift_map, lift_map, Category.comp_id]
            dsimp only [rbDeepCoerce]; simp only [eqToHom_refl, Category.id_comp, ← Category.assoc]
            rw [rbCurry_postComp M c₁ D _ mb₁ _ hh₁ hle2, m_curry_arrMono M D B (M.ctxObj Γ)
                (mb₁ ≫ (rbDeepCoerce M hB₁ ⊗ₘ 𝟙 M.1.resObj)) hc₁ hle2 hle1,
              rbCurry_postComp M c₂ D _ mb₂ _ hh₂ hle2'', m_curry_arrMono M D B (M.ctxObj Γ)
                (mb₂ ≫ (rbDeepCoerce M hB₂ ⊗ₘ 𝟙 M.1.resObj)) hc₂ hle2'' hle2']
            exact congrArg (fun f => lift f (toUnit (M.ctxObj Γ) ≫ M.1.botMor))
              (curry_congr M c D B (M.ctxObj Γ) ih_b hle1 hle2')
  | @app Γ bf₁ ba₁ c₁ f a D B₁ mf₁ ma₁ hmf₁ hma₁ ihf iha =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨B₂, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | @app _ _ c₂ _ _ _ _ mf₂ ma₂ hmf₂ hma₂ =>
          cases rbInterpRel_gradeEquiv M δ hmf₁ hmf₂ with
          | arr _ =>
              have hma_eq : ma₁ = ma₂ := by
                simpa [rbDeepCoerce_refl] using iha hma₂ (gDeepSubty_refl D) (gDeepSubty_refl D)
              let c := c₁ ⊔ c₂
              have h₁' : GDeepSubty (.arr c₁ D B₁) (.arr c D A) := .arr le_sup_left h₁
              have h₂'' : GDeepSubty (.arr c₂ D B₂) (.arr c D A) :=
                .arr le_sup_right (gDeepSubty_trans h₂' h₂)
              have hmf_eq := ihf hmf₂ h₁' h₂''
              have hval {c' B'} {mf' : M.ctxObj Γ ⟶ M.valObj (.arr c' D B') ⊗ M.1.resObj}
                  {ma' : M.ctxObj Γ ⟶ M.valObj D ⊗ M.1.resObj} (hc' : c' ≤ c)
                  (hB' : GDeepSubty B' A) :
                  (lift (mf' ≫ fst _ _) (ma' ≫ fst _ _) ≫ M.1.evalMor c' D B') ≫
                    (rbDeepCoerce M hB' ⊗ₘ 𝟙 M.1.resObj) =
                  lift ((mf' ≫ (rbDeepCoerce M (GDeepSubty.arr hc' hB') ⊗ₘ 𝟙 M.1.resObj)) ≫
                    fst _ _) (ma' ≫ fst _ _) ≫ M.1.evalMor c D A := by
                dsimp only [rbDeepCoerce]; simp only [eqToHom_refl, Category.id_comp]
                rw [Category.assoc mf', tensorHom_fst, ← Category.assoc mf',
                  ← Category.comp_id (ma' ≫ fst _ _),
                  ← lift_map (mf' ≫ fst _ _) (ma' ≫ fst _ _), Category.comp_id (ma' ≫ fst _ _),
                  ← Category.comp_id (𝟙 (M.valObj D)), ← tensorHom_comp_tensorHom]
                simp only [Category.assoc]; rw [m_eval_arrMono, rbPostComp_eval]
              dsimp only [rbAppMor]
              rw [lift_map, Category.comp_id, lift_map, Category.comp_id,
                Category.assoc _ (fst _ _) (rbDeepCoerce M h₁),
                Category.assoc _ (fst _ _) (rbDeepCoerce M (gDeepSubty_trans h₂' h₂)),
                rbDeepCoerce_comp_fst M _ h₁, rbDeepCoerce_comp_fst M _ (gDeepSubty_trans h₂' h₂),
                rbDeepCoerce_comp_snd M _ h₁, rbDeepCoerce_comp_snd M _ (gDeepSubty_trans h₂' h₂),
                hval le_sup_left h₁, hval le_sup_right (gDeepSubty_trans h₂' h₂),
                rbDeepCoerce_comp_snd M mf₁ h₁', rbDeepCoerce_comp_snd M mf₂ h₂'', hmf_eq, hma_eq]
  | @pair Γ ba₁ bb₁ a b A₁' B₁' ma₁ mb₁ _ _ iha ihb =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | @pair _ _ _ _ A₂' B₂' ma₂ mb₂ hma₂ hmb₂ =>
          cases h₁ with | prod hA₁ hB₁ => cases gDeepSubty_trans h₂' h₂ with | prod hA₂ hB₂ =>
            have iha' := iha hma₂ hA₁ hA₂; have ihb' := ihb hmb₂ hB₁ hB₂
            dsimp only [rbDeepCoerce]
            rw [lift_map, lift_map, Category.comp_id, lift_map, lift_map, Category.comp_id,
              Category.assoc, Category.assoc, Category.assoc, Category.assoc,
              rbDeepCoerce_comp_fst M ma₁ hA₁, rbDeepCoerce_comp_fst M ma₂ hA₂,
              rbDeepCoerce_comp_fst M mb₁ hB₁, rbDeepCoerce_comp_fst M mb₂ hB₂,
              rbDeepCoerce_comp_snd M ma₁ hA₁, rbDeepCoerce_comp_snd M ma₂ hA₂,
              rbDeepCoerce_comp_snd M mb₁ hB₁, rbDeepCoerce_comp_snd M mb₂ hB₂, iha', ihb']
  | @fst Γ b₁₀ t' A₁' B₁' mt₁ hmt₁ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | @fst _ _ A₂' B₂' mt₂ hmt₂ =>
          cases rbInterpRel_gradeEquiv M δ hmt₁ hmt₂ with | prod _ hB =>
            have hB₁ := gGradeJoin_left hB; have hB₂ := gGradeJoin_right hB
            have ih' := ih hmt₂ (.prod h₁ hB₁) (.prod (gDeepSubty_trans h₂' h₂) hB₂)
            rw [lift_map, Category.comp_id, lift_map, Category.comp_id, Category.assoc,
              Category.assoc, Category.assoc, Category.assoc, cohere_fst_proj M h₁ hB₁ mt₁,
              cohere_fst_proj M (gDeepSubty_trans h₂' h₂) hB₂ mt₂,
              rbDeepCoerce_comp_snd M mt₁ (.prod h₁ hB₁),
              rbDeepCoerce_comp_snd M mt₂ (.prod (gDeepSubty_trans h₂' h₂) hB₂), ih']
  | @snd Γ b₁₀ t' A₁' B₁' mt₁ hmt₁ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | @snd _ _ A₂' B₂' mt₂ hmt₂ =>
          cases rbInterpRel_gradeEquiv M δ hmt₁ hmt₂ with | prod hA _ =>
            have hA₁ := gGradeJoin_left hA; have hA₂ := gGradeJoin_right hA
            have ih' := ih hmt₂ (.prod hA₁ h₁) (.prod hA₂ (gDeepSubty_trans h₂' h₂))
            rw [lift_map, Category.comp_id, lift_map, Category.comp_id, Category.assoc,
              Category.assoc, Category.assoc, Category.assoc, cohere_snd_proj M hA₁ h₁ mt₁,
              cohere_snd_proj M hA₂ (gDeepSubty_trans h₂' h₂) mt₂,
              rbDeepCoerce_comp_snd M mt₁ (.prod hA₁ h₁),
              rbDeepCoerce_comp_snd M mt₂ (.prod hA₂ (gDeepSubty_trans h₂' h₂)), ih']
  | @ite Γ bc₁ bt₁ bf₁ cond thn els A₁' mc₁ mt₁ mf₁ _ _ _ ihc iht ihf =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨A₂', _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | ite hmc₂ hmt₂ hmf₂ =>
          rename_i bc₂ bt₂ bf₂ mc₂ mt₂ mf₂
          have hmc_eq : mc₁ = mc₂ := by simpa [rbDeepCoerce_refl] using ihc hmc₂ .bool .bool
          have hmt_eq := iht hmt₂ h₁ (gDeepSubty_trans h₂' h₂)
          have hmf_eq := ihf hmf₂ h₁ (gDeepSubty_trans h₂' h₂)
          have hres {A' : GTy L} (h' : GDeepSubty A' A)
              (mc' : M.ctxObj Γ ⟶ M.valObj .bool ⊗ M.1.resObj)
              (mt' mf' : M.ctxObj Γ ⟶ M.valObj A' ⊗ M.1.resObj) :
              (lift (mc' ≫ fst _ _) (lift mt' mf') ≫ M.1.iteMor A') ≫
                (rbDeepCoerce M h' ⊗ₘ 𝟙 M.1.resObj) =
              lift (mc' ≫ fst _ _) (lift (mt' ≫ (rbDeepCoerce M h' ⊗ₘ 𝟙 M.1.resObj))
                (mf' ≫ (rbDeepCoerce M h' ⊗ₘ 𝟙 M.1.resObj))) ≫ M.1.iteMor A := by
            rw [Category.assoc, ← M.2.2.2.2.2.2, ← Category.assoc, lift_map, Category.comp_id,
              lift_map]
          dsimp only [rbIteMor]
          rw [lift_map, Category.comp_id, lift_map, Category.comp_id,
            Category.assoc _ (fst _ _) (rbDeepCoerce M h₁),
            Category.assoc _ (fst _ _) (rbDeepCoerce M (gDeepSubty_trans h₂' h₂)),
            rbDeepCoerce_comp_fst M _ h₁, rbDeepCoerce_comp_fst M _ (gDeepSubty_trans h₂' h₂),
            rbDeepCoerce_comp_snd M _ h₁, rbDeepCoerce_comp_snd M _ (gDeepSubty_trans h₂' h₂),
            hres h₁ mc₁ mt₁ mf₁, hres (gDeepSubty_trans h₂' h₂) mc₂ mt₂ mf₂, hmc_eq, hmt_eq, hmf_eq]
  | @box Γ b₁₀ s t' A₁' mt₁ _ _ ht₁ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨_, _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | @box _ _ _ A₂' mt₂ hmt₂ _ ht₂ =>
          cases h₁ with | box hs₁ hB₁ => cases gDeepSubty_trans h₂' h₂ with | box hs₂ hB₂ =>
            rename_i s' B; have ih_b := ih hmt₂ hB₁ hB₂
            have hle1 := ht₁; rw [rbDeepCoerce_comp_snd M mt₁ hB₁] at hle1
            have hle1' := m_le_trans M hle1 (internalLe_precomp M.1 _ (m_constRes_mono M hs₁))
            have hle2 := ht₂; rw [rbDeepCoerce_comp_snd M mt₂ hB₂] at hle2
            have hle2' := hle1'; rw [ih_b] at hle2'
            have hbox_eq := boxIntro_congr M s' B (M.ctxObj Γ) ih_b hle1' hle2'
            rw [lift_map, Category.comp_id, lift_map, Category.comp_id]; dsimp only [rbDeepCoerce]
            rw [← Category.assoc, ← Category.assoc, m_boxIntro_boxMap M s _ mt₁ _ ht₁ hle1,
              m_boxIntro_mono M B _ _ hs₁ hle1 hle1', m_boxIntro_boxMap M s _ mt₂ _ ht₂ hle2,
              m_boxIntro_mono M B _ _ hs₂ hle2 hle2', rbDeepCoerce_comp_snd M mt₁ hB₁,
              rbDeepCoerce_comp_snd M mt₂ hB₂, hbox_eq, ih_b]
  | @unbox Γ b₁₀ s₁ t' A₁' mt₁ _ ih =>
      rcases rbInterpRel_to_core M δ hm₂ with ⟨A₂', _, h₂', hc₂, rfl⟩
      rw [rbDeepCoerce_trans_step]; cases hc₂ with
      | unbox hmt₂ =>
          rename_i b₂₀ s₂ mt₂; let s := s₁ ⊔ s₂
          have h₁' : GDeepSubty (.box s₁ A₁') (.box s A) := .box le_sup_left h₁
          have h₂'' : GDeepSubty (.box s₂ A₂') (.box s A) :=
            .box le_sup_right (gDeepSubty_trans h₂' h₂)
          have ih_b := ih hmt₂ h₁' h₂''
          have hfst {s₀ : L} {A₀ : GTy L} (hs₀ : s₀ ≤ s) (hA₀ : GDeepSubty A₀ A)
              (mt₀ : M.ctxObj Γ ⟶ M.valObj (.box s₀ A₀) ⊗ M.1.resObj) :
              mt₀ ≫ fst _ _ ≫ M.1.boxCounit s₀ A₀ ≫ rbDeepCoerce M hA₀ =
                (mt₀ ≫ (rbDeepCoerce M (GDeepSubty.box hs₀ hA₀) ⊗ₘ 𝟙 M.1.resObj)) ≫
                  fst _ _ ≫ M.1.boxCounit s A := by
            rw [Category.assoc mt₀, ← Category.assoc _ (fst _ _) (M.1.boxCounit s A),
              tensorHom_fst]; dsimp only [rbDeepCoerce]
            rw [Category.assoc, Category.assoc, M.2.2.2.2.1.2.2.1, M.2.2.2.2.1.2.2.2.2.2.2.1]
          rw [lift_map, Category.comp_id, lift_map, Category.comp_id, Category.assoc,
            Category.assoc, Category.assoc, Category.assoc, hfst le_sup_left h₁ mt₁,
            hfst le_sup_right (gDeepSubty_trans h₂' h₂) mt₂,
            rbDeepCoerce_comp_snd M mt₁ h₁', rbDeepCoerce_comp_snd M mt₂ h₂'', ih_b]
  | monotone _ hs ih =>
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← rbDeepCoerce_boxMono,
        rbDeepCoerce_trans]; exact ih hm₂ _ h₂
  | arrMono _ hc ih =>
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← rbDeepCoerce_arrMono,
        rbDeepCoerce_trans]; exact ih hm₂ _ h₂

/-- Uniqueness of the relational interpretation `RBInterpRel M δ Γ b t A m` across all derivations
for a fixed `(Γ, b, t, A)` (even when intermediate bounds or grades differ). -/
theorem rbInterpRel_unique (M : RBCatModel L C) (δ : CostParams L) {Γ : List (GTy L)} {b₁ b₂ : L}
    {t : GTerm L} {A : GTy L} {m₁ m₂ : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj}
    (hm₁ : RBInterpRel M δ Γ b₁ t A m₁) (hm₂ : RBInterpRel M δ Γ b₂ t A m₂) : m₁ = m₂ := by
  have h := rbInterpRel_cohere M δ hm₁ hm₂ (gDeepSubty_refl A) (gDeepSubty_refl A)
  simpa [rbDeepCoerce_refl] using h

end InterpretationCoherence

section InterpretationFunction

variable {L : Type u₀} [ResourceLattice L] {δ : CostParams L}
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Canonical categorical interpretation `rbInterp M ht : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj`
of a well-typed term derivation `ht : GHasType δ Γ r b t A` in any lawful resource-bounded model
`M : RBCatModel L C`. -/
noncomputable def rbInterp (M : RBCatModel L C) {Γ : List (GTy L)} {r b : L} {t : GTerm L}
    {A : GTy L} (ht : GHasType δ Γ r b t A) : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj :=
  Classical.choose (rbInterpRel_exists M δ ht)

/-- `rbInterp M ht` satisfies the relational interpretation specification `RBInterpRel`. -/
theorem rbInterp_spec (M : RBCatModel L C) {Γ : List (GTy L)} {r b : L} {t : GTerm L}
    {A : GTy L} (ht : GHasType δ Γ r b t A) : RBInterpRel M δ Γ b t A (rbInterp M ht) :=
  (Classical.choose_spec (rbInterpRel_exists M δ ht)).1

/-- Cost preservation theorem: the semantic cost `rbInterp M ht ≫ M.costMor A` is internally
bounded by `toUnit (M.ctxObj Γ) ≫ M.1.constRes b`. -/
theorem rbCost_preservation (M : RBCatModel L C) {Γ : List (GTy L)} {r b : L} {t : GTerm L}
    {A : GTy L} (ht : GHasType δ Γ r b t A) :
    InternalLe M.1 (rbInterp M ht ≫ M.costMor A) (toUnit (M.ctxObj Γ) ≫ M.1.constRes b) :=
  (Classical.choose_spec (rbInterpRel_exists M δ ht)).2

/-- Well-definedness of `rbInterp`: any two typing derivations of the same judgment have equal
semantic morphisms in `M`. -/
theorem rbInterp_well_defined (M : RBCatModel L C) {Γ : List (GTy L)} {r b : L} {t : GTerm L}
    {A : GTy L} (ht₁ ht₂ : GHasType δ Γ r b t A) : rbInterp M ht₁ = rbInterp M ht₂ :=
  rbInterpRel_unique M δ (rbInterp_spec M ht₁) (rbInterp_spec M ht₂)

/-- Budget- and grade-coherence uniqueness of `rbInterp` across derivations with possibly
different budgets `r₁, r₂` and synthesized bounds `b₁, b₂`. -/
theorem rbInterp_unique (M : RBCatModel L C) {Γ : List (GTy L)} {r₁ r₂ b₁ b₂ : L}
    {t : GTerm L} {A : GTy L} (ht₁ : GHasType δ Γ r₁ b₁ t A) (ht₂ : GHasType δ Γ r₂ b₂ t A) :
    rbInterp M ht₁ = rbInterp M ht₂ :=
  rbInterpRel_unique M δ (rbInterp_spec M ht₁) (rbInterp_spec M ht₂)

/-- Identification lemma equating `rbInterp M ht` with any morphism satisfying `RBInterpRel`. -/
theorem rbInterp_eq_of_rel (M : RBCatModel L C) {Γ : List (GTy L)} {r b b' : L} {t : GTerm L}
    {A : GTy L} (ht : GHasType δ Γ r b t A)
    {m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj} (hm : RBInterpRel M δ Γ b' t A m) :
    rbInterp M ht = m := rbInterpRel_unique M δ (rbInterp_spec M ht) hm

/-- Soundness equation for variable lookup `.var x`. -/
theorem rbInterp_var (M : RBCatModel L C) {Γ r x A} (hget : Γ[x]? = some A)
    (ht : GHasType δ Γ r ⊥ (.var x) A) :
    rbInterp M ht = lift (M.ctxProj Γ x A hget) (toUnit (M.ctxObj Γ) ≫ M.1.botMor) :=
  rbInterp_eq_of_rel M ht (.var hget)
/-- Soundness equation for `.tt`. -/
theorem rbInterp_tt (M : RBCatModel L C) {Γ r} (ht : GHasType δ Γ r ⊥ .tt .bool) :
    rbInterp M ht = lift (toUnit (M.ctxObj Γ) ≫ M.1.ttMor) (toUnit (M.ctxObj Γ) ≫ M.1.botMor) :=
  rbInterp_eq_of_rel M ht .tt
/-- Soundness equation for `.ff`. -/
theorem rbInterp_ff (M : RBCatModel L C) {Γ r} (ht : GHasType δ Γ r ⊥ .ff .bool) :
    rbInterp M ht = lift (toUnit (M.ctxObj Γ) ≫ M.1.ffMor) (toUnit (M.ctxObj Γ) ≫ M.1.botMor) :=
  rbInterp_eq_of_rel M ht .ff
/-- Soundness equation for `.natLit n`. -/
theorem rbInterp_natLit (M : RBCatModel L C) {Γ r} (n : ℕ)
    (ht : GHasType δ Γ r ⊥ (.natLit n) .nat) :
    rbInterp M ht =
      lift (toUnit (M.ctxObj Γ) ≫ M.1.natLitMor n) (toUnit (M.ctxObj Γ) ≫ M.1.botMor) :=
  rbInterp_eq_of_rel M ht (.natLit n)
/-- Soundness equation for graded lambda abstraction `.lam A body`. -/
theorem rbInterp_lam (M : RBCatModel L C) {Γ r b c A B body}
    (hbody : GHasType δ (A :: Γ) r b body B) (hbc : b ≤ c)
    (ht : GHasType δ Γ r ⊥ (.lam A body) (.arr c A B)) :
    ∃ hh : InternalLe M.1 (rbInterp M hbody ≫ snd _ _) (toUnit _ ≫ M.1.constRes c),
      rbInterp M ht = lift (M.1.curry c A B (M.ctxObj Γ) (rbInterp M hbody) hh)
        (toUnit (M.ctxObj Γ) ≫ M.1.botMor) := by
  have hh := m_le_trans M (rbCost_preservation M hbody) (by
    simpa [Category.assoc, toUnit_unique] using
      internalLe_precomp M.1 (toUnit (M.ctxObj (A :: Γ))) (m_constRes_mono M hbc))
  exact ⟨hh, rbInterp_eq_of_rel M ht (.lam (rbInterp_spec M hbody) hbc hh)⟩
/-- Soundness equation for function application `.app f a`. -/
theorem rbInterp_app (M : RBCatModel L C) {Γ r bf ba c f a A B}
    (hf : GHasType δ Γ r bf f (.arr c A B)) (ha : GHasType δ Γ r ba a A)
    (ht : GHasType δ Γ r (bf + ba + c + δ.appCost) (.app f a) B) :
    rbInterp M ht = rbAppMor M δ c A B (rbInterp M hf) (rbInterp M ha) :=
  rbInterp_eq_of_rel M ht (.app (rbInterp_spec M hf) (rbInterp_spec M ha))
/-- Soundness equation for product pair `.pair a b`. -/
theorem rbInterp_pair (M : RBCatModel L C) {Γ r ba bb a b A B}
    (ha : GHasType δ Γ r ba a A) (hb : GHasType δ Γ r bb b B)
    (ht : GHasType δ Γ r (ba + bb) (.pair a b) (.prod A B)) :
    rbInterp M ht = lift (lift (rbInterp M ha ≫ fst _ _) (rbInterp M hb ≫ fst _ _))
      (M.1.addM (rbInterp M ha ≫ snd _ _) (rbInterp M hb ≫ snd _ _)) :=
  rbInterp_eq_of_rel M ht (.pair (rbInterp_spec M ha) (rbInterp_spec M hb))
/-- Soundness equation for first projection `.fst t`. -/
theorem rbInterp_fst (M : RBCatModel L C) {Γ r b t A B}
    (hsub : GHasType δ Γ r b t (.prod A B)) (ht : GHasType δ Γ r (b + δ.projCost) (.fst t) A) :
    rbInterp M ht = lift (rbInterp M hsub ≫ fst _ _ ≫ fst _ _)
      (M.1.addM (rbInterp M hsub ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes δ.projCost)) :=
  rbInterp_eq_of_rel M ht (.fst (rbInterp_spec M hsub))
/-- Soundness equation for second projection `.snd t`. -/
theorem rbInterp_snd (M : RBCatModel L C) {Γ r b t A B}
    (hsub : GHasType δ Γ r b t (.prod A B)) (ht : GHasType δ Γ r (b + δ.projCost) (.snd t) B) :
    rbInterp M ht = lift (rbInterp M hsub ≫ fst _ _ ≫ snd _ _)
      (M.1.addM (rbInterp M hsub ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes δ.projCost)) :=
  rbInterp_eq_of_rel M ht (.snd (rbInterp_spec M hsub))
/-- Soundness equation for conditional `.ite cond thn els`. -/
theorem rbInterp_ite (M : RBCatModel L C) {Γ r bc bt bf cond thn els A}
    (hc : GHasType δ Γ r bc cond .bool) (hthn : GHasType δ Γ r bt thn A)
    (hels : GHasType δ Γ r bf els A)
    (ht : GHasType δ Γ r (bc + (bt ⊔ bf) + δ.ifCost) (.ite cond thn els) A) :
    rbInterp M ht = rbIteMor M δ A (rbInterp M hc) (rbInterp M hthn) (rbInterp M hels) :=
  rbInterp_eq_of_rel M ht (.ite (rbInterp_spec M hc) (rbInterp_spec M hthn) (rbInterp_spec M hels))
/-- Soundness equation for graded box introduction `.box s t`. -/
theorem rbInterp_box (M : RBCatModel L C) {Γ r b s t A} (hsub : GHasType δ Γ r b t A)
    (hbs : b ≤ s) (ht : GHasType δ Γ r b (.box s t) (.box s A)) :
    ∃ hh : InternalLe M.1 (rbInterp M hsub ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes s),
      rbInterp M ht = lift (M.1.boxIntro s A (M.ctxObj Γ) (rbInterp M hsub) hh)
        (rbInterp M hsub ≫ snd _ _) := by
  have hh := m_le_trans M (rbCost_preservation M hsub) (by
    simpa [Category.assoc, toUnit_unique] using
      internalLe_precomp M.1 (toUnit (M.ctxObj Γ)) (m_constRes_mono M hbs))
  exact ⟨hh, rbInterp_eq_of_rel M ht (.box (rbInterp_spec M hsub) hbs hh)⟩
/-- Soundness equation for graded box elimination `.unbox t`. -/
theorem rbInterp_unbox (M : RBCatModel L C) {Γ r b s t A}
    (hsub : GHasType δ Γ r b t (.box s A))
    (ht : GHasType δ Γ r (b + δ.unboxCost) (.unbox t) A) :
    rbInterp M ht = lift (rbInterp M hsub ≫ fst _ _ ≫ M.1.boxCounit s A)
      (M.1.addM (rbInterp M hsub ≫ snd _ _) (toUnit (M.ctxObj Γ) ≫ M.1.constRes δ.unboxCost)) :=
  rbInterp_eq_of_rel M ht (.unbox (rbInterp_spec M hsub))
/-- Soundness equation for box grade monotonicity `.monotone`. -/
theorem rbInterp_monotone (M : RBCatModel L C) {Γ r b s₁ s₂ t A}
    (hsub : GHasType δ Γ r b t (.box s₁ A)) (hs : s₁ ≤ s₂)
    (ht : GHasType δ Γ r b t (.box s₂ A)) :
    rbInterp M ht = rbInterp M hsub ≫ (M.1.boxMono A hs ⊗ₘ 𝟙 M.1.resObj) :=
  rbInterp_eq_of_rel M ht (.monotone (rbInterp_spec M hsub) hs)
/-- Soundness equation for arrow grade monotonicity `.arrMono`. -/
theorem rbInterp_arrMono (M : RBCatModel L C) {Γ r b c₁ c₂ t A B}
    (hsub : GHasType δ Γ r b t (.arr c₁ A B)) (hc : c₁ ≤ c₂)
    (ht : GHasType δ Γ r b t (.arr c₂ A B)) :
    rbInterp M ht = rbInterp M hsub ≫ (M.1.arrMono A B hc ⊗ₘ 𝟙 M.1.resObj) :=
  rbInterp_eq_of_rel M ht (.arrMono (rbInterp_spec M hsub) hc)

/-- Syntactic-to-categorical soundness and embedding theorem: every `GHasType δ Γ r b t A`
derivation has a unique canonical semantic morphism `m = rbInterp M ht` in any lawful
resource-bounded model `M : RBCatModel L C`, invariant across all derivations of the term
at the same type (even across varying budgets/bounds), and preserving the internal cost bound `b`
(and hence `r` whenever `b ≤ r`). -/
theorem rbEmbedding (M : RBCatModel L C) {Γ : List (GTy L)} {r b : L} {t : GTerm L}
    {A : GTy L} (ht : GHasType δ Γ r b t A) :
    ∃! m : M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj,
      RBInterpRel M δ Γ b t A m ∧
      InternalLe M.1 (m ≫ M.costMor A) (toUnit (M.ctxObj Γ) ≫ M.1.constRes b) ∧
      (∀ {r' b' : L} (ht' : GHasType δ Γ r' b' t A), rbInterp M ht' = m) ∧
      (b ≤ r → InternalLe M.1 (m ≫ M.costMor A) (toUnit (M.ctxObj Γ) ≫ M.1.constRes r)) := by
  refine ⟨rbInterp M ht, ⟨rbInterp_spec M ht, rbCost_preservation M ht,
    fun ht' => rbInterp_unique M ht' ht, fun hbr => m_le_trans M (rbCost_preservation M ht) ?_⟩,
    fun m ⟨hm, _⟩ => (rbInterp_eq_of_rel M ht hm).symm⟩
  simpa [Category.assoc, toUnit_unique] using
    internalLe_precomp M.1 (toUnit (M.ctxObj Γ)) (m_constRes_mono M hbr)

/-- Type preservation theorem: every typing derivation
`GHasType δ Γ r b t A` induces a canonical semantic morphism `M.ctxObj Γ ⟶ M.valObj A` in any
lawful resource-bounded model `M`, obtained by projecting out the value component of
`rbInterp M ht`. -/
noncomputable def rbType_preservation (M : RBCatModel L C) {Γ : List (GTy L)} {r b : L}
    {t : GTerm L} {A : GTy L} (ht : GHasType δ Γ r b t A) :
    M.ctxObj Γ ⟶ M.valObj A :=
  rbInterp M ht ≫ fst _ _

/-- Well-definedness of `rbType_preservation` across typing derivations. -/
theorem rbType_preservation_well_defined (M : RBCatModel L C) {Γ : List (GTy L)} {r₁ r₂ b₁ b₂ : L}
    {t : GTerm L} {A : GTy L} (ht₁ : GHasType δ Γ r₁ b₁ t A) (ht₂ : GHasType δ Γ r₂ b₂ t A) :
    rbType_preservation M ht₁ = rbType_preservation M ht₂ :=
  congrArg (· ≫ fst _ _) (rbInterp_unique M ht₁ ht₂)

/-- Closed cost preservation theorem: for a closed well-typed term
`GHasType δ [] r b t A` evaluating via `GEval δ t v k`, operational cost satisfies `k ≤ b` and
the categorical interpretation's cost in `M` is internally bounded by `constRes b` (and by
`constRes r` when `b ≤ r`). -/
theorem rbCost_preservation_closed (M : RBCatModel L C) {r b : L} {t v : GTerm L} {A : GTy L}
    {k : L} (ht : GHasType δ [] r b t A) (he : GEval δ t v k) :
    k ≤ b ∧
      InternalLe M.1 (rbInterp M ht ≫ M.costMor A) (toUnit (M.ctxObj []) ≫ M.1.constRes b) ∧
      (b ≤ r →
        InternalLe M.1 (rbInterp M ht ≫ M.costMor A) (toUnit (M.ctxObj []) ≫ M.1.constRes r)) := by
  obtain ⟨v', k', he', hkb, _⟩ := gCost_soundness ht
  obtain ⟨rfl, rfl⟩ := gDeterminism he he'
  refine ⟨hkb, rbCost_preservation M ht, fun hbr => m_le_trans M (rbCost_preservation M ht) ?_⟩
  simpa [Category.assoc, toUnit_unique] using
    internalLe_precomp M.1 (toUnit (M.ctxObj [])) (m_constRes_mono M hbr)

/-- Uniqueness of compositional term interpretations: any two
interpretations mapping typing derivations into `M` in accordance with the categorical
clauses `RBInterpRel` agree on all terms and contexts. -/
theorem rbInterp_interpretation_unique (M : RBCatModel L C)
    (I₁ I₂ : ∀ {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L},
      GHasType δ Γ r b t A → (M.ctxObj Γ ⟶ M.valObj A ⊗ M.1.resObj))
    (hI₁ : ∀ {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L}
      (ht : GHasType δ Γ r b t A), RBInterpRel M δ Γ b t A (I₁ ht))
    (hI₂ : ∀ {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L}
      (ht : GHasType δ Γ r b t A), RBInterpRel M δ Γ b t A (I₂ ht))
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L} (ht : GHasType δ Γ r b t A) :
    I₁ ht = I₂ ht :=
  rbInterpRel_unique M δ (hI₁ ht) (hI₂ ht)

end InterpretationFunction

end Papers.arxiv_2512_06952
