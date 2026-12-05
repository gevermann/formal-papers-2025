module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Jansson, Nicola Botta, Tim Richter,
   "Optimization under uncertainty: understanding orders and testing programs with
   specifications", arXiv:2503.18561, https://arxiv.org/abs/2503.18561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18561.FunctorialUncertainty
public import Papers.arxiv_2503_18561.MultiObjective

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Uncertainty Functors, Monotonicity Counterexamples, and Combined Uncertainty

This module formalizes the concrete uncertainty functors (`IdVal`, `SimpleProb`, `Interval`, and
`HistogramPDF`), their pointwise and structural monotonicity properties and counterexamples, and
combined value-based and functorial uncertainty optimization from Patrik Jansson, Nicola Botta, and
Tim Richter, *Optimization under uncertainty: understanding orders and testing programs with
specifications* (`arXiv:2503.18561`), under standard Lean axioms.

## Main declarations

- **Identity functor**: `IdVal`, `instUncertaintyFunctorIdVal`, `pointwiseMonotoneM1_idVal_unwrap`,
  `strictlyMonotoneM2_idVal_unwrap`, `minU_idVal_eq_singleton`, `card_minU_idVal_eq_one`,
  `argminU_idVal_eq_argmin`, `not_strictlyMonotoneM2_idVal_const`, `fIdSq`,
  `card_minU_idVal_const_fIdSq`.
- **Simple probability**: `SimpleProb`, `SimpleProb.elemsSP`, `IsSP`, `isSP_map`,
  `instUncertaintyFunctorSimpleProb`, `expValSP`, `bestSP`, `worstSP`, `probMassSP`,
  `mostLikelySP`, `strictlyMonotoneM2On_expValSP`, `strictlyMonotoneM2On_bestSP`,
  `strictlyMonotoneM2On_worstSP`, `strictDom_simpleProb_shift`, `fSP`, `minUSpec31_expValSP_fSP`,
  `not_minUSpec31_const_fSP`, `strictlyMonotoneM2On_mostLikelySP`,
  `not_pointwiseMonotoneM1_mostLikelySP`, `m2_not_implies_m1_mostLikelySP`.
- **Real intervals**: `Interval`, `IsInterval`, `instUncertaintyFunctorInterval`,
  `strictDom_interval_iff_finish_lt_start`, `strictDom_interval_iff_forall_mem_Icc`,
  `disjoint_Icc_of_strictDom_interval`, `sumInterval`, `averageInterval`, `bestInterval`,
  `worstInterval`, `widthInterval`, `strictlyMonotoneM2_sumInterval`,
  `strictlyMonotoneM2_averageInterval`, `strictlyMonotoneM2_bestInterval`,
  `strictlyMonotoneM2_worstInterval`, `strictDom_interval_shift`, `fInterval`,
  `not_pointwiseMonotoneM1_widthInterval`, `not_strictlyMonotoneM2On_widthInterval`,
  `not_minUSpec31_widthInterval_fInterval`.
- **Histogram PDFs**: `HistogramPDF`, `IsHistogramPDF`, `instUncertaintyFunctorHistogramPDF`,
  `binMidpoint`, `expValPDF`, `mostLikelyIdx`, `mostLikelyPDF`, `pointwiseMonotoneM1On_expValPDF`,
  `strictlyMonotoneM2On_expValPDF`, `pointwiseMonotoneM1_mostLikelyPDF`,
  `strictlyMonotoneM2_mostLikelyPDF`, `strictlyMonotoneM2On_mostLikelyPDF`,
  `strictDom_histogramPDF_shift`, `fPDF`, `minUSpec31_expValPDF_and_mostLikelyPDF_fPDF`,
  `not_minUSpec31_const_fPDF`.
- **Combined uncertainty**: `combinedObjective`, `multiFunctorialObjective`,
  `not_cost_le_and_strictDom_of_mem_argparetoMin`, `not_all_strictDom_of_mem_argparetoMin`,
  `climatePolicySet`, `climatePolicyDamages`, `climatePolicyDamages_extreme_strictDom`,
  `climatePolicyDamages_wider_intermediate`, `argparetoMin_climate_best_ne_worst`,
  `climate_optimal_policy_divergence_by_risk_attitude`.

## Source correspondence

- Section 3.3 (`\label{subsection:ufexamples}`, lines 2632–2994):
  - Identity (`\label{subsubsection:id}`, lines 2644–2705): `IdVal`, `minU_idVal_eq_singleton`,
    `card_minU_idVal_eq_one`, `argminU_idVal_eq_argmin`, `fIdSq`, `card_minU_idVal_const_fIdSq`.
  - Simple probability (lines 2707–2785, 2965–2973): `SimpleProb`, `IsSP`, `expValSP`, `bestSP`,
    `worstSP`, `strictDom_simpleProb_shift`, `fSP`, `minUSpec31_expValSP_fSP`, `mostLikelySP`,
    `strictlyMonotoneM2On_mostLikelySP`, `m2_not_implies_m1_mostLikelySP`.
  - Real intervals (lines 2787–2895): `Interval`, `IsInterval`, `instUncertaintyFunctorInterval`,
    `strictDom_interval_iff_forall_mem_Icc`, `disjoint_Icc_of_strictDom_interval`, `sumInterval`,
    `averageInterval`, `bestInterval`, `worstInterval`, `widthInterval`, `fInterval`,
    `not_minUSpec31_widthInterval_fInterval`.
  - Histogram PDF (lines 2897–2990): `HistogramPDF`, `IsHistogramPDF`, `binMidpoint`,
    `expValPDF`, `mostLikelyPDF`, `pointwiseMonotoneM1_mostLikelyPDF`,
    `strictlyMonotoneM2On_mostLikelyPDF`, `fPDF`, `minUSpec31_expValPDF_and_mostLikelyPDF_fPDF`.
- Section 5 (`\label{section:conclusion}`, lines 3310–3417):
  - Combined value & functorial uncertainty and stakeholder divergence (lines 3358–3416):
    `combinedObjective`, `multiFunctorialObjective`, `climatePolicyDamages`,
    `argparetoMin_climate_best_ne_worst`, `climate_optimal_policy_divergence_by_risk_attitude`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_18561

universe u

/-! ### Identity uncertainty functor `IdVal` -/

section IdentityFunctor

/-- Wrapper representing the identity uncertainty functor `IdVal B` around `B : Type u`. -/
@[ext] structure IdVal (B : Type u) : Type u where
  /-- Unwrap the underlying value of an `IdVal`. -/
  unwrap : B

/-- Decidable equality on `IdVal B` lifted from `[DecidableEq B]`. -/
instance instDecidableEqIdVal {B : Type u} [DecidableEq B] : DecidableEq (IdVal B) :=
  fun a b ↦ decidable_of_iff (a.unwrap = b.unwrap) IdVal.ext_iff.symm

/-- Constructive decidable-equality preservation instance for `IdVal`. -/
instance instPresDecEqIdVal : PresDecEq IdVal where
  presDecEq _ _ := instDecidableEqIdVal

/-- `Functor` instance for `IdVal`. -/
instance instFunctorIdVal : Functor IdVal where
  map f x := ⟨f x.unwrap⟩

/-- `LawfulFunctor` instance for `IdVal`. -/
instance instLawfulFunctorIdVal : LawfulFunctor IdVal where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

/-- `ZippableFunctor` instance for `IdVal`. -/
instance instZippableFunctorIdVal : ZippableFunctor IdVal where
  toFunctor := instFunctorIdVal
  fzip x y := ⟨(x.unwrap, y.unwrap)⟩

/-- `UncertaintyFunctor` instance for `IdVal`: all values have a single shape, while `strictDom`
and `pointwiseLe` lift `<` and `≤` on the wrapped values. -/
instance instUncertaintyFunctorIdVal : UncertaintyFunctor IdVal where
  toFunctor := instFunctorIdVal
  sameShape _ _ := True
  strictDom x y := x.unwrap < y.unwrap
  pointwiseLe x y := x.unwrap ≤ y.unwrap

@[simp, grind =] theorem idVal_map_unwrap {A B : Type u} (f : A → B) (x : IdVal A) :
    (f <$> x).unwrap = f x.unwrap := rfl

@[simp, grind =] theorem sameShape_idVal_iff {B : Type u} {x y : IdVal B} :
    UncertaintyFunctor.sameShape x y ↔ True := Iff.rfl

@[simp, grind =] theorem strictDom_idVal_iff {B : Type u} [Preorder B] {x y : IdVal B} :
    UncertaintyFunctor.strictDom x y ↔ x.unwrap < y.unwrap := Iff.rfl

@[simp, grind =] theorem pointwiseLe_idVal_iff {B : Type u} [Preorder B] {x y : IdVal B} :
    UncertaintyFunctor.pointwiseLe x y ↔ x.unwrap ≤ y.unwrap := Iff.rfl

@[simp, grind =] theorem genericSameShape_idVal {A : Type u} (x y : IdVal A) :
    genericSameShape x y = true := by
  rw [genericSameShape_eq_true_iff]; rfl

@[simp, grind =] theorem genericStrictDom_idVal_iff {B : Type} [Preorder B] [DecidableLT B]
    {x y : IdVal B} :
    genericStrictDom x y = true ↔ UncertaintyFunctor.strictDom x y := by
  rw [genericStrictDom_def, genericAll_eq_true_iff, strictDom_idVal_iff]
  change IdVal.mk (genericAll (IdVal.mk (decide (x.unwrap < y.unwrap)))) =
      IdVal.mk (Function.const Bool true (genericAll (IdVal.mk (decide (x.unwrap < y.unwrap))))) ↔
    x.unwrap < y.unwrap
  simp only [Function.const_apply, IdVal.mk.injEq]
  rw [genericAll_eq_true_iff]
  change IdVal.mk (decide (x.unwrap < y.unwrap)) = IdVal.mk true ↔ x.unwrap < y.unwrap
  simp

@[simp, grind =] theorem genericPointwiseLe_idVal_iff {B : Type} [Preorder B] [DecidableLE B]
    {x y : IdVal B} :
    genericPointwiseLe x y = true ↔ UncertaintyFunctor.pointwiseLe x y := by
  rw [genericPointwiseLe_def, genericSameShape_idVal, Bool.true_and, genericAll_eq_true_iff,
    pointwiseLe_idVal_iff]
  change IdVal.mk (decide (x.unwrap ≤ y.unwrap)) = IdVal.mk true ↔ x.unwrap ≤ y.unwrap
  simp

/-- `IdVal.unwrap` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_idVal_unwrap {B : Type u} [Preorder B] :
    PointwiseMonotoneM1 (@IdVal.unwrap B) := fun _ _ h ↦ h

/-- `IdVal.unwrap` satisfies structural strict monotonicity `(M2)`. -/
theorem strictlyMonotoneM2_idVal_unwrap {B : Type u} [Preorder B] :
    StrictlyMonotoneM2 (@IdVal.unwrap B) := fun _ _ h ↦ h

private theorem strictMono_comp_idVal_mk {B : Type u} {C : Type*} [Preorder B] [Preorder C]
    {μ : IdVal B → C} (hm2 : StrictlyMonotoneM2 μ) :
    StrictMono (fun b : B ↦ μ ⟨b⟩) :=
  fun _ _ hlt ↦ hm2 ⟨_⟩ ⟨_⟩ hlt

private theorem le_iff_idVal_le {B : Type u} {C : Type*} [LinearOrder B] [Preorder C]
    {μ : IdVal B → C} (hm2 : StrictlyMonotoneM2 μ) {x y : B} :
    μ ⟨x⟩ ≤ μ ⟨y⟩ ↔ x ≤ y :=
  (strictMono_comp_idVal_mk hm2).le_iff_le

/-- For any `(M2)`-monotone measure `μ : IdVal B → C` on linear orders, `argminU μ (IdVal.mk ∘ f)`
coincides with `argmin f as` for every finite set `as : Finset A` (empty or nonempty). -/
theorem argminU_idVal_eq_argmin {A : Type*} {B : Type u} {C : Type*}
    [LinearOrder B] [LinearOrder C] {μ : IdVal B → C} (hm2 : StrictlyMonotoneM2 μ)
    (f : A → B) (as : Finset A) :
    argminU μ (IdVal.mk ∘ f) as = argmin f as := by
  ext a
  simp only [mem_argminU_iff, Function.comp_apply, mem_argmin_iff, le_iff_idVal_le hm2]

/-- For any `(M2)`-monotone measure `μ : IdVal B → C` on linear orders and any nonempty finite set
`as : Finset A`, `minU μ (IdVal.mk ∘ f) as` returns the singleton `{⟨finMin f as hne⟩}`. -/
theorem minU_idVal_eq_singleton {A : Type*} {B : Type u} {C : Type*}
    [LinearOrder B] [LinearOrder C] {μ : IdVal B → C} (hm2 : StrictlyMonotoneM2 μ)
    (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    minU μ (IdVal.mk ∘ f) as = {⟨finMin f as hne⟩} := by
  rw [← image_argminU_eq_minU, argminU_idVal_eq_argmin hm2, ← Finset.image_image,
    image_argmin_eq_singleton f hne, Finset.image_singleton]

/-- For any `(M2)`-monotone measure `μ : IdVal B → C` on linear orders and any nonempty finite set
`as : Finset A`, `minU μ (IdVal.mk ∘ f) as` is a singleton (`card = 1`). -/
theorem card_minU_idVal_eq_one {A : Type*} {B : Type u} {C : Type*}
    [LinearOrder B] [LinearOrder C] {μ : IdVal B → C} (hm2 : StrictlyMonotoneM2 μ)
    (f : A → B) {as : Finset A} (hne : as.Nonempty) :
    (minU μ (IdVal.mk ∘ f) as).card = 1 := by
  rw [minU_idVal_eq_singleton hm2 f hne, Finset.card_singleton]

/-- Constant measures on `IdVal ℤ` violate structural monotonicity `(M2)`. -/
theorem not_strictlyMonotoneM2_idVal_const (c : ℤ) :
    ¬ StrictlyMonotoneM2 (Function.const (IdVal ℤ) c) :=
  not_strictlyMonotoneM2_const c (ub₁ := ⟨0⟩) (ub₂ := ⟨1⟩) (by simp)

/-- Quadratic test objective `x ↦ ⟨x * x⟩` into `IdVal ℤ`. -/
def fIdSq (x : ℤ) : IdVal ℤ := ⟨x * x⟩

theorem fIdSq_def (x : ℤ) : fIdSq x = ⟨x * x⟩ := rfl

@[simp, grind =] theorem fIdSq_apply (x : ℤ) : fIdSq x = ⟨x * x⟩ := rfl

/-- Under `Function.const (IdVal ℤ) 7`, `minU` on `fIdSq` and `{0, 1}` returns `{⟨0⟩, ⟨1⟩}`. -/
theorem minU_idVal_const_fIdSq :
    minU (Function.const (IdVal ℤ) (7 : ℤ)) fIdSq ({0, 1} : Finset ℤ) = {⟨0⟩, ⟨1⟩} := by
  rw [minU_const]; ext x; simp

/-- Under `Function.const (IdVal ℤ) 7`, `minU` on `fIdSq` and `{0, 1}` has cardinality `2 ≠ 1`,
falsifying the singleton requirement on nonempty inputs. -/
theorem card_minU_idVal_const_fIdSq :
    (minU (Function.const (IdVal ℤ) (7 : ℤ)) fIdSq ({0, 1} : Finset ℤ)).card = 2 := by
  rw [minU_idVal_const_fIdSq]; decide

end IdentityFunctor

/-! ### Simple probability uncertainty functor `SimpleProb` -/

section SimpleProbability

/-- Finite discrete probability distribution represented as an association list of outcome-weight
pairs `(b, p) : B × ℝ`. -/
@[ext] structure SimpleProb (B : Type u) : Type u where
  /-- Association list of `(outcome, probability)` pairs. -/
  pairs : List (B × ℝ)

/-- Classical decidable equality on `SimpleProb B` when `[DecidableEq B]` holds. -/
noncomputable instance instDecidableEqSimpleProb {B : Type u} [DecidableEq B] :
    DecidableEq (SimpleProb B) := by
  classical
  exact fun a b ↦ decidable_of_iff (a.pairs = b.pairs) SimpleProb.ext_iff.symm

/-- `Functor` instance for `SimpleProb`, mapping outcomes while preserving weights. -/
instance instFunctorSimpleProb : Functor SimpleProb where
  map f sp := ⟨sp.pairs.map (fun p ↦ (f p.1, p.2))⟩

/-- `LawfulFunctor` instance for `SimpleProb`. -/
instance instLawfulFunctorSimpleProb : LawfulFunctor SimpleProb where
  map_const := rfl
  id_map sp := by cases sp; simp [Functor.map]
  comp_map g h sp := by cases sp; simp [Functor.map, Function.comp_def]

@[simp, grind =] theorem simpleProb_map_pairs {A B : Type u} (f : A → B) (sp : SimpleProb A) :
    (f <$> sp).pairs = sp.pairs.map (fun p ↦ (f p.1, p.2)) := rfl

/-- List of outcomes carried by `sp : SimpleProb B` (forgetting weights). -/
def SimpleProb.elemsSP {B : Type u} (sp : SimpleProb B) : List B := sp.pairs.map Prod.fst

theorem elemsSP_def {B : Type u} (sp : SimpleProb B) :
    sp.elemsSP = sp.pairs.map Prod.fst := rfl

@[simp, grind =] theorem elemsSP_map {A B : Type u} (f : A → B) (sp : SimpleProb A) :
    (f <$> sp).elemsSP = sp.elemsSP.map f := by
  simp [SimpleProb.elemsSP, Function.comp_def]

/-- Validity invariant `IsSP` for `SimpleProb B`: nonempty support, strictly positive weights, and
weights summing to `1`. -/
def IsSP {B : Type u} (sp : SimpleProb B) : Prop :=
  sp.pairs ≠ [] ∧ (∀ p ∈ sp.pairs, 0 < p.2) ∧ (sp.pairs.map Prod.snd).sum = 1

theorem isSP_def {B : Type u} (sp : SimpleProb B) :
    IsSP sp = (sp.pairs ≠ [] ∧ (∀ p ∈ sp.pairs, 0 < p.2) ∧ (sp.pairs.map Prod.snd).sum = 1) :=
  rfl

@[simp, grind =] theorem isSP_iff {B : Type u} {sp : SimpleProb B} :
    IsSP sp ↔ sp.pairs ≠ [] ∧ (∀ p ∈ sp.pairs, 0 < p.2) ∧ (sp.pairs.map Prod.snd).sum = 1 :=
  Iff.rfl

/-- Mapping a function over `SimpleProb` preserves the distribution invariant `IsSP`. -/
theorem isSP_map {A B : Type u} (f : A → B) (sp : SimpleProb A) :
    IsSP (f <$> sp) ↔ IsSP sp := by
  simp only [isSP_iff, simpleProb_map_pairs, ne_eq, List.map_eq_nil_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.map_map]
  rfl

/-- `UncertaintyFunctor` instance for `SimpleProb`: same shape compares weight vectors, `strictDom`
requires every outcome of `sp₁` to be strictly less than every outcome of `sp₂`, and `pointwiseLe`
lifts `≤` entrywise on outcomes with identical weights. -/
instance instUncertaintyFunctorSimpleProb : UncertaintyFunctor SimpleProb where
  toFunctor := instFunctorSimpleProb
  sameShape sp₁ sp₂ := sp₁.pairs.map Prod.snd = sp₂.pairs.map Prod.snd
  strictDom sp₁ sp₂ := ∀ x ∈ sp₁.elemsSP, ∀ y ∈ sp₂.elemsSP, x < y
  pointwiseLe sp₁ sp₂ := List.Forall₂ (fun p q ↦ p.1 ≤ q.1 ∧ p.2 = q.2) sp₁.pairs sp₂.pairs

@[simp, grind =] theorem sameShape_simpleProb_iff {B : Type u} {sp₁ sp₂ : SimpleProb B} :
    UncertaintyFunctor.sameShape sp₁ sp₂ ↔
      sp₁.pairs.map Prod.snd = sp₂.pairs.map Prod.snd := Iff.rfl

@[simp, grind =] theorem strictDom_simpleProb_iff {B : Type u} [Preorder B]
    {sp₁ sp₂ : SimpleProb B} :
    UncertaintyFunctor.strictDom sp₁ sp₂ ↔ ∀ x ∈ sp₁.elemsSP, ∀ y ∈ sp₂.elemsSP, x < y :=
  Iff.rfl

@[simp, grind =] theorem pointwiseLe_simpleProb_iff {B : Type u} [Preorder B]
    {sp₁ sp₂ : SimpleProb B} :
    UncertaintyFunctor.pointwiseLe sp₁ sp₂ ↔
      List.Forall₂ (fun p q ↦ p.1 ≤ q.1 ∧ p.2 = q.2) sp₁.pairs sp₂.pairs := Iff.rfl

/-- `UncertaintyFunctor.pointwiseLe` on `SimpleProb` implies `UncertaintyFunctor.sameShape`. -/
theorem sameShape_of_pointwiseLe_simpleProb {B : Type u} [Preorder B] {sp₁ sp₂ : SimpleProb B}
    (h : UncertaintyFunctor.pointwiseLe sp₁ sp₂) :
    UncertaintyFunctor.sameShape sp₁ sp₂ := by
  rw [sameShape_simpleProb_iff]
  rw [pointwiseLe_simpleProb_iff] at h
  rcases sp₁ with ⟨ps₁⟩; rcases sp₂ with ⟨ps₂⟩; dsimp at h ⊢
  induction h with
  | nil => rfl
  | cons hp _ ih => simp [hp.2, ih]

/-- Expected value measure `expValSP` on `SimpleProb ℝ`. -/
noncomputable def expValSP (sp : SimpleProb ℝ) : ℝ := (sp.pairs.map (fun p ↦ p.1 * p.2)).sum

theorem expValSP_def (sp : SimpleProb ℝ) :
    expValSP sp = (sp.pairs.map (fun p ↦ p.1 * p.2)).sum := rfl

@[simp, grind =] theorem expValSP_apply (sp : SimpleProb ℝ) :
    expValSP sp = (sp.pairs.map (fun p ↦ p.1 * p.2)).sum := rfl

/-- Best-case (minimum) outcome measure `bestSP` on `SimpleProb B` with empty fallback `d`. -/
def bestSP {B : Type u} [LinearOrder B] (d : B) (sp : SimpleProb B) : B := listBest d sp.elemsSP

theorem bestSP_def {B : Type u} [LinearOrder B] (d : B) (sp : SimpleProb B) :
    bestSP d sp = listBest d sp.elemsSP := rfl

/-- Worst-case (maximum) outcome measure `worstSP` on `SimpleProb B` with empty fallback `d`. -/
def worstSP {B : Type u} [LinearOrder B] (d : B) (sp : SimpleProb B) : B := listWorst d sp.elemsSP

theorem worstSP_def {B : Type u} [LinearOrder B] (d : B) (sp : SimpleProb B) :
    worstSP d sp = listWorst d sp.elemsSP := rfl

/-- On any distribution with nonempty support, `bestSP d sp` belongs to `sp.elemsSP`. -/
theorem bestSP_mem {B : Type u} [LinearOrder B] (d : B) {sp : SimpleProb B}
    (hsp : sp.pairs ≠ []) : bestSP d sp ∈ sp.elemsSP :=
  listBest_mem d (by simp [elemsSP_def, hsp])

/-- On any distribution with nonempty support, `worstSP d sp` belongs to `sp.elemsSP`. -/
theorem worstSP_mem {B : Type u} [LinearOrder B] (d : B) {sp : SimpleProb B}
    (hsp : sp.pairs ≠ []) : worstSP d sp ∈ sp.elemsSP :=
  listWorst_mem d (by simp [elemsSP_def, hsp])

private theorem forall₂_elemsSP_of_pointwiseLe {B : Type u} [Preorder B]
    {sp₁ sp₂ : SimpleProb B} (h : UncertaintyFunctor.pointwiseLe sp₁ sp₂) :
    UncertaintyFunctor.pointwiseLe sp₁.elemsSP sp₂.elemsSP := by
  rw [pointwiseLe_list_iff, elemsSP_def, elemsSP_def, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff]
  exact (pointwiseLe_simpleProb_iff.mp h).imp (fun {_ _} hxy ↦ hxy.1)

/-- `bestSP d` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_bestSP {B : Type u} [LinearOrder B] (d : B) :
    PointwiseMonotoneM1 (bestSP d : SimpleProb B → B) := fun _ _ h ↦
  pointwiseMonotoneM1_listBest d _ _ (forall₂_elemsSP_of_pointwiseLe h)

/-- `worstSP d` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_worstSP {B : Type u} [LinearOrder B] (d : B) :
    PointwiseMonotoneM1 (worstSP d : SimpleProb B → B) := fun _ _ h ↦
  pointwiseMonotoneM1_listWorst d _ _ (forall₂_elemsSP_of_pointwiseLe h)

/-- `bestSP d` satisfies structural strict monotonicity `(M2)` on nonempty distributions. -/
theorem strictlyMonotoneM2On_bestSP_nonempty {B : Type u} [LinearOrder B] (d : B) :
    StrictlyMonotoneM2On {sp : SimpleProb B | sp.pairs ≠ []} (bestSP d) :=
  fun _ h₁ _ h₂ hdom ↦ hdom _ (bestSP_mem d h₁) _ (bestSP_mem d h₂)

/-- `bestSP d` satisfies structural strict monotonicity `(M2)` on valid distributions `IsSP`. -/
theorem strictlyMonotoneM2On_bestSP {B : Type u} [LinearOrder B] (d : B) :
    StrictlyMonotoneM2On {sp : SimpleProb B | IsSP sp} (bestSP d) :=
  fun _ h₁ _ h₂ hdom ↦ strictlyMonotoneM2On_bestSP_nonempty d _ h₁.1 _ h₂.1 hdom

/-- `worstSP d` satisfies structural strict monotonicity `(M2)` on nonempty distributions. -/
theorem strictlyMonotoneM2On_worstSP_nonempty {B : Type u} [LinearOrder B] (d : B) :
    StrictlyMonotoneM2On {sp : SimpleProb B | sp.pairs ≠ []} (worstSP d) :=
  fun _ h₁ _ h₂ hdom ↦ hdom _ (worstSP_mem d h₁) _ (worstSP_mem d h₂)

/-- `worstSP d` satisfies structural strict monotonicity `(M2)` on valid distributions `IsSP`. -/
theorem strictlyMonotoneM2On_worstSP {B : Type u} [LinearOrder B] (d : B) :
    StrictlyMonotoneM2On {sp : SimpleProb B | IsSP sp} (worstSP d) :=
  fun _ h₁ _ h₂ hdom ↦ strictlyMonotoneM2On_worstSP_nonempty d _ h₁.1 _ h₂.1 hdom

/-- Pointwise monotonicity of `expValSP` whenever weights are nonnegative. -/
theorem expValSP_le_of_pointwiseLe_of_nonneg {sp₁ sp₂ : SimpleProb ℝ}
    (hnonneg : ∀ p ∈ sp₁.pairs, 0 ≤ p.2) (hle : UncertaintyFunctor.pointwiseLe sp₁ sp₂) :
    expValSP sp₁ ≤ expValSP sp₂ := by
  rw [expValSP_def, expValSP_def]; rw [pointwiseLe_simpleProb_iff] at hle
  rcases sp₁ with ⟨ps₁⟩; rcases sp₂ with ⟨ps₂⟩; dsimp at hnonneg hle ⊢
  induction hle with
  | nil => simp
  | @cons p q _ _ hpq _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have hmul : p.1 * p.2 ≤ q.1 * q.2 := by
      rw [← hpq.2]; exact mul_le_mul_of_nonneg_right hpq.1 (hnonneg p List.mem_cons_self)
    exact add_le_add hmul (ih fun r hr ↦ hnonneg r (List.mem_cons_of_mem p hr))

/-- Pointwise monotonicity of `expValSP` on valid distributions `IsSP`. -/
theorem pointwiseMonotoneM1On_expValSP {sp₁ sp₂ : SimpleProb ℝ}
    (h₁ : IsSP sp₁) (hle : UncertaintyFunctor.pointwiseLe sp₁ sp₂) :
    expValSP sp₁ ≤ expValSP sp₂ :=
  expValSP_le_of_pointwiseLe_of_nonneg (fun p hp ↦ (h₁.2.1 p hp).le) hle

private theorem sum_weighted_le_mul_sum (ps : List (ℝ × ℝ)) (M : ℝ)
    (h : ∀ p ∈ ps, 0 ≤ p.2 ∧ p.1 ≤ M) :
    (ps.map (fun p ↦ p.1 * p.2)).sum ≤ M * (ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := h p List.mem_cons_self
    have h1 := mul_le_mul_of_nonneg_right hp.2 hp.1
    linarith [ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq))]

private theorem mul_sum_le_sum_weighted (ps : List (ℝ × ℝ)) (m : ℝ)
    (h : ∀ p ∈ ps, 0 ≤ p.2 ∧ m ≤ p.1) :
    m * (ps.map Prod.snd).sum ≤ (ps.map (fun p ↦ p.1 * p.2)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := h p List.mem_cons_self
    have h1 := mul_le_mul_of_nonneg_right hp.2 hp.1
    linarith [ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq))]

/-- On any valid distribution `IsSP sp`, `bestSP 0 sp ≤ expValSP sp ≤ worstSP 0 sp`. -/
theorem bestSP_le_expValSP_and_expValSP_le_worstSP {sp : SimpleProb ℝ} (hsp : IsSP sp) :
    bestSP 0 sp ≤ expValSP sp ∧ expValSP sp ≤ worstSP 0 sp := by
  rw [expValSP_def]
  have h1 := mul_sum_le_sum_weighted sp.pairs (bestSP 0 sp) fun p hp ↦
    ⟨(hsp.2.1 p hp).le, listBest_le 0 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
  have h2 := sum_weighted_le_mul_sum sp.pairs (worstSP 0 sp) fun p hp ↦
    ⟨(hsp.2.1 p hp).le, le_listWorst 0 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
  rw [hsp.2.2, mul_one] at h1 h2; exact ⟨h1, h2⟩

/-- Expected value `expValSP` satisfies structural strict monotonicity `(M2)` on `IsSP`. -/
theorem strictlyMonotoneM2On_expValSP :
    StrictlyMonotoneM2On {sp : SimpleProb ℝ | IsSP sp} expValSP := by
  intro sp₁ h₁ sp₂ h₂ hdom
  have hwb : worstSP 0 sp₁ < bestSP 0 sp₂ := hdom _ (worstSP_mem 0 h₁.1) _ (bestSP_mem 0 h₂.1)
  exact (bestSP_le_expValSP_and_expValSP_le_worstSP h₁).2.trans_lt
    (hwb.trans_le (bestSP_le_expValSP_and_expValSP_le_worstSP h₂).1)

/-- Shift test property for `SimpleProb ℤ`: shifting all outcomes by
`1 + (listWorst 0 ub₁.elemsSP - listBest 0 ub₁.elemsSP)` produces a strictly dominated distribution
preserving `IsSP`. -/
theorem strictDom_simpleProb_shift (ub₁ : SimpleProb ℤ) :
    let shift := 1 + (listWorst 0 ub₁.elemsSP - listBest 0 ub₁.elemsSP)
    UncertaintyFunctor.strictDom ub₁ ((shift + ·) <$> ub₁) := by
  intro shift
  rw [strictDom_simpleProb_iff, elemsSP_map]
  simpa [strictDom_list_iff] using strictDom_list_shift ub₁.elemsSP

/-- Paper benchmark stochastic objective `fSP : Bool → SimpleProb ℤ`. -/
noncomputable def fSP (b : Bool) : SimpleProb ℤ :=
  if b then ⟨[(3, 2 / 5), (4, 3 / 10), (4, 3 / 10)]⟩
  else ⟨[(2, 2 / 5), (0, 3 / 10), (1, 3 / 10)]⟩

@[simp, grind =] theorem fSP_false :
    fSP false = ⟨[(2, 2 / 5), (0, 3 / 10), (1, 3 / 10)]⟩ := rfl

@[simp, grind =] theorem fSP_true :
    fSP true = ⟨[(3, 2 / 5), (4, 3 / 10), (4, 3 / 10)]⟩ := rfl

/-- Both outcomes of `fSP` satisfy the distribution invariant `IsSP`. -/
theorem isSP_fSP (b : Bool) : IsSP (fSP b) := by
  cases b <;> simp [isSP_iff] <;> norm_num

/-- `fSP false` strictly dominates `fSP true`. -/
theorem strictDom_fSP_false_true :
    UncertaintyFunctor.strictDom (fSP false) (fSP true) := by
  rw [fSP_false, fSP_true, strictDom_simpleProb_iff]
  simp only [SimpleProb.elemsSP, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> norm_num

/-- Expected values of the integer-cast distributions `(Int.cast <$> fSP ·)`. -/
theorem expValSP_fSP_false : expValSP (Int.cast <$> fSP false) = 11 / 10 := by
  simp [expValSP, fSP_false]; norm_num

/-- Expected value of `Int.cast <$> fSP true` is `18 / 5`. -/
theorem expValSP_fSP_true : expValSP (Int.cast <$> fSP true) = 18 / 5 := by
  simp [expValSP, fSP_true]; norm_num

/-- On `fSP` over `{false, true}`, `expValSP ∘ Functor.map Int.cast` satisfies `MinUSpec31` and
selects `{false}` as minimizer. -/
theorem minUSpec31_expValSP_fSP :
    MinUSpec31 (expValSP ∘ Functor.map (Int.cast : ℤ → ℝ)) fSP ({false, true} : Finset Bool) ∧
      argminU (expValSP ∘ Functor.map (Int.cast : ℤ → ℝ)) fSP ({false, true} : Finset Bool) =
        {false} := by
  have hm2 : StrictlyMonotoneM2On {sp : SimpleProb ℤ | IsSP sp}
      (expValSP ∘ Functor.map (Int.cast : ℤ → ℝ)) := by
    intro sp₁ h₁ sp₂ h₂ hdom
    apply strictlyMonotoneM2On_expValSP (Int.cast <$> sp₁) ((isSP_map _ _).mpr h₁)
      (Int.cast <$> sp₂) ((isSP_map _ _).mpr h₂)
    rw [strictDom_simpleProb_iff]
    intro x hx y hy
    rcases List.mem_map.mp (by simpa [elemsSP_map] using hx) with ⟨x', hx', rfl⟩
    rcases List.mem_map.mp (by simpa [elemsSP_map] using hy) with ⟨y', hy', rfl⟩
    exact Int.cast_lt.mpr (hdom x' hx' y' hy')
  refine ⟨minUSpec31_of_strictlyMonotoneM2On hm2 (fun b _ ↦ isSP_fSP b), ?_⟩
  ext b
  simp only [mem_argminU_iff, Function.comp_apply, Finset.mem_insert, Finset.mem_singleton]
  cases b
  · simp only [true_or, true_and, forall_eq_or_imp, forall_eq, le_refl, true_and]
    rw [expValSP_fSP_false, expValSP_fSP_true]; norm_num
  · simp only [or_true, true_and, forall_eq_or_imp, forall_eq, expValSP_fSP_false,
      expValSP_fSP_true]
    norm_num

/-- Any constant measure violates `MinUSpec31` on `fSP` and `{false, true}`. -/
theorem not_minUSpec31_const_fSP (c : ℝ) :
    ¬ MinUSpec31 (Function.const (SimpleProb ℤ) c) fSP ({false, true} : Finset Bool) := by
  rw [minUSpec31_iff]
  intro h
  have hmem :
      fSP true ∈ minU (Function.const (SimpleProb ℤ) c) fSP ({false, true} : Finset Bool) := by
    rw [minU_const]; exact Finset.mem_image_of_mem fSP (by simp)
  exact h false (by simp) (fSP true) hmem strictDom_fSP_false_true

/-- Total probability mass assigned to outcome `b` by `sp : SimpleProb B` (summing over duplicate
entries). -/
noncomputable def probMassSP {B : Type u} [DecidableEq B] (sp : SimpleProb B) (b : B) : ℝ :=
  ((sp.pairs.filter (fun p ↦ p.1 = b)).map Prod.snd).sum

theorem probMassSP_def {B : Type u} [DecidableEq B] (sp : SimpleProb B) (b : B) :
    probMassSP sp b = ((sp.pairs.filter (fun p ↦ p.1 = b)).map Prod.snd).sum := rfl

/-- Left-to-right argmax fold helper over a nonempty list of outcomes with real-valued score. -/
noncomputable def argmaxListSP {B : Type u} (score : B → ℝ) : B → List B → B
  | best, [] => best
  | best, y :: ys =>
    if score best < score y then argmaxListSP score y ys else argmaxListSP score best ys

/-- Membership invariant of `argmaxListSP`. -/
theorem argmaxListSP_mem {B : Type u} (score : B → ℝ) (best : B) (ys : List B) :
    argmaxListSP score best ys ∈ best :: ys := by
  induction ys generalizing best with
  | nil => simp [argmaxListSP]
  | cons y ys ih =>
    simp only [argmaxListSP]
    split_ifs
    · exact List.mem_cons_of_mem best (ih y)
    · rcases List.mem_cons.mp (ih best) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem y h)

/-- Optimality invariant of `argmaxListSP`. -/
theorem le_argmaxListSP {B : Type u} (score : B → ℝ) (best : B) (ys : List B) :
    ∀ x ∈ best :: ys, score x ≤ score (argmaxListSP score best ys) := by
  induction ys generalizing best with
  | nil => simp [argmaxListSP]
  | cons y ys ih =>
    intro x hx
    simp only [argmaxListSP]
    split_ifs with hlt
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt.le.trans (ih y y List.mem_cons_self)
      · exact ih y x hx'
    · have hle : score y ≤ score best := le_of_not_gt hlt
      rcases List.mem_cons.mp hx with hxb | hx'
      · rw [hxb]; exact ih best best List.mem_cons_self
      · rcases List.mem_cons.mp hx' with hxy | hy'
        · rw [hxy]; exact hle.trans (ih best best List.mem_cons_self)
        · exact ih best x (List.mem_cons_of_mem best hy')

/-- Most-likely outcome measure `mostLikelySP`: selects an outcome in `sp.elemsSP` maximizing total
probability mass `probMassSP sp`, returning fallback `d` when `sp` is empty. -/
noncomputable def mostLikelySP {B : Type u} [DecidableEq B] (d : B) (sp : SimpleProb B) : B :=
  match sp.elemsSP with
  | [] => d
  | x :: xs => argmaxListSP (probMassSP sp) x xs

/-- On any nonempty distribution, `mostLikelySP d sp` belongs to `sp.elemsSP`. -/
theorem mostLikelySP_mem {B : Type u} [DecidableEq B] (d : B) {sp : SimpleProb B}
    (hsp : sp.pairs ≠ []) : mostLikelySP d sp ∈ sp.elemsSP := by
  unfold mostLikelySP
  cases h : sp.elemsSP with
  | nil => simp [elemsSP_def, hsp] at h
  | cons x xs => dsimp only; exact argmaxListSP_mem (probMassSP sp) x xs

/-- On any nonempty distribution, `mostLikelySP d sp` maximizes `probMassSP sp` over
`sp.elemsSP`. -/
theorem le_probMassSP_mostLikelySP {B : Type u} [DecidableEq B] (d : B) {sp : SimpleProb B} :
    ∀ b ∈ sp.elemsSP, probMassSP sp b ≤ probMassSP sp (mostLikelySP d sp) := by
  intro b hb
  unfold mostLikelySP
  cases h : sp.elemsSP with
  | nil => rw [h] at hb; cases hb
  | cons x xs =>
    rw [h] at hb
    dsimp only
    exact le_argmaxListSP (probMassSP sp) x xs b hb

/-- `mostLikelySP d` satisfies structural strict monotonicity `(M2)` on nonempty distributions. -/
theorem strictlyMonotoneM2On_mostLikelySP_nonempty {B : Type u} [Preorder B] [DecidableEq B]
    (d : B) :
    StrictlyMonotoneM2On {sp : SimpleProb B | sp.pairs ≠ []} (mostLikelySP d) :=
  fun _ h₁ _ h₂ hdom ↦ hdom _ (mostLikelySP_mem d h₁) _ (mostLikelySP_mem d h₂)

/-- `mostLikelySP d` satisfies structural strict monotonicity `(M2)` on valid distributions `IsSP`.
-/
theorem strictlyMonotoneM2On_mostLikelySP {B : Type u} [Preorder B] [DecidableEq B] (d : B) :
    StrictlyMonotoneM2On {sp : SimpleProb B | IsSP sp} (mostLikelySP d) :=
  fun _ h₁ _ h₂ hdom ↦ strictlyMonotoneM2On_mostLikelySP_nonempty d _ h₁.1 _ h₂.1 hdom

/-- First distribution in Ionescu's counterexample showing `(M2) ⇏ (M1)` for `mostLikelySP`. -/
noncomputable def spIonescu₁ : SimpleProb ℤ := ⟨[(0, 3 / 10), (1, 3 / 10), (2, 4 / 10)]⟩

/-- Second distribution in Ionescu's counterexample, obtained by increasing outcome `0` to `1` while
coalescing duplicate probability mass onto `1`. -/
noncomputable def spIonescu₂ : SimpleProb ℤ := ⟨[(1, 3 / 10), (1, 3 / 10), (2, 4 / 10)]⟩

/-- Both distributions in Ionescu's counterexample satisfy `IsSP`. -/
theorem isSP_spIonescu : IsSP spIonescu₁ ∧ IsSP spIonescu₂ := by
  constructor <;> simp [spIonescu₁, spIonescu₂, isSP_iff] <;> norm_num

/-- `spIonescu₁` is pointwise less than or equal to `spIonescu₂`. -/
theorem pointwiseLe_spIonescu : UncertaintyFunctor.pointwiseLe spIonescu₁ spIonescu₂ := by
  simp [spIonescu₁, spIonescu₂]

/-- The most-likely outcome of `spIonescu₁` is `2` (unique mode with mass `4 / 10`), whereas the
most-likely outcome of `spIonescu₂` drops to `1` (coalesced mass `3 / 5 > 4 / 10`). -/
theorem mostLikelySP_spIonescu_values :
    mostLikelySP (0 : ℤ) spIonescu₁ = 2 ∧ mostLikelySP (0 : ℤ) spIonescu₂ = 1 := by
  have h1_mem : mostLikelySP (0 : ℤ) spIonescu₁ ∈ ([0, 1, 2] : List ℤ) := by
    simpa [spIonescu₁, SimpleProb.elemsSP] using mostLikelySP_mem (0 : ℤ) (isSP_spIonescu.1).1
  have h1_max := le_probMassSP_mostLikelySP (0 : ℤ) (sp := spIonescu₁) 2
    (by simp [spIonescu₁, SimpleProb.elemsSP])
  have h1_eq : mostLikelySP (0 : ℤ) spIonescu₁ = 2 := by
    rcases List.mem_cons.mp h1_mem with h | h
    · exfalso; rw [h] at h1_max
      simp [probMassSP, spIonescu₁] at h1_max; norm_num at h1_max
    · rcases List.mem_cons.mp h with h | h
      · exfalso; rw [h] at h1_max
        simp [probMassSP, spIonescu₁] at h1_max; norm_num at h1_max
      · exact (List.mem_singleton.mp h)
  have h2_mem : mostLikelySP (0 : ℤ) spIonescu₂ ∈ ([1, 1, 2] : List ℤ) := by
    simpa [spIonescu₂, SimpleProb.elemsSP] using mostLikelySP_mem (0 : ℤ) (isSP_spIonescu.2).1
  have h2_max := le_probMassSP_mostLikelySP (0 : ℤ) (sp := spIonescu₂) 1
    (by simp [spIonescu₂, SimpleProb.elemsSP])
  have h2_eq : mostLikelySP (0 : ℤ) spIonescu₂ = 1 := by
    rcases List.mem_cons.mp h2_mem with h | h
    · exact h
    · rcases List.mem_cons.mp h with h | h
      · exact h
      · exfalso; rw [List.mem_singleton.mp h] at h2_max
        simp [probMassSP, spIonescu₂] at h2_max; norm_num at h2_max
  exact ⟨h1_eq, h2_eq⟩

/-- `mostLikelySP 0` violates pointwise monotonicity `(M1)` even on valid distributions `IsSP`. -/
theorem not_pointwiseMonotoneM1_mostLikelySP :
    ¬ PointwiseMonotoneM1 (mostLikelySP (0 : ℤ)) := by
  intro hm1
  have hle := hm1 spIonescu₁ spIonescu₂ pointwiseLe_spIonescu
  rw [mostLikelySP_spIonescu_values.1, mostLikelySP_spIonescu_values.2] at hle
  omega

/-- Separation theorem `(M2) ⇏ (M1)`: `mostLikelySP 0` satisfies structural strict monotonicity
`(M2)` on `IsSP`, yet fails pointwise monotonicity `(M1)` on a pair of `IsSP` distributions. -/
theorem m2_not_implies_m1_mostLikelySP :
    StrictlyMonotoneM2On {sp : SimpleProb ℤ | IsSP sp} (mostLikelySP (0 : ℤ)) ∧
      ∃ ub₁ ub₂ : SimpleProb ℤ, IsSP ub₁ ∧ IsSP ub₂ ∧
        UncertaintyFunctor.pointwiseLe ub₁ ub₂ ∧
        mostLikelySP (0 : ℤ) ub₂ < mostLikelySP (0 : ℤ) ub₁ :=
  ⟨strictlyMonotoneM2On_mostLikelySP 0, spIonescu₁, spIonescu₂, isSP_spIonescu.1,
    isSP_spIonescu.2, pointwiseLe_spIonescu, by
      rw [mostLikelySP_spIonescu_values.1, mostLikelySP_spIonescu_values.2]; omega⟩

end SimpleProbability

/-! ### Interval uncertainty functor `Interval` -/

section RealIntervals

/-- Ordered endpoint pair `Interval B` representing a bounded interval `[start, finish]`. -/
@[ext] structure Interval (B : Type u) : Type u where
  /-- Lower endpoint of the interval. -/
  start : B
  /-- Upper endpoint of the interval. -/
  finish : B

/-- Decidable equality on `Interval B` lifted from `[DecidableEq B]`. -/
instance instDecidableEqInterval {B : Type u} [DecidableEq B] : DecidableEq (Interval B) :=
  fun a b ↦ decidable_of_iff (a.start = b.start ∧ a.finish = b.finish)
    (by rw [Interval.ext_iff])

/-- Constructive decidable-equality preservation instance for `Interval`. -/
instance instPresDecEqInterval : PresDecEq Interval where
  presDecEq _ _ := instDecidableEqInterval

/-- `Functor` instance for `Interval`. -/
instance instFunctorInterval : Functor Interval where
  map f iv := ⟨f iv.start, f iv.finish⟩

/-- `LawfulFunctor` instance for `Interval`. -/
instance instLawfulFunctorInterval : LawfulFunctor Interval where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

/-- `ZippableFunctor` instance for `Interval`. -/
instance instZippableFunctorInterval : ZippableFunctor Interval where
  toFunctor := instFunctorInterval
  fzip a b := ⟨(a.start, b.start), (a.finish, b.finish)⟩

@[simp, grind =] theorem interval_map_start {A B : Type u} (f : A → B) (iv : Interval A) :
    (f <$> iv).start = f iv.start := rfl

@[simp, grind =] theorem interval_map_finish {A B : Type u} (f : A → B) (iv : Interval A) :
    (f <$> iv).finish = f iv.finish := rfl

/-- Validity invariant `IsInterval`: lower endpoint does not exceed upper endpoint. -/
def IsInterval {B : Type u} [Preorder B] (iv : Interval B) : Prop := iv.start ≤ iv.finish

theorem isInterval_def {B : Type u} [Preorder B] (iv : Interval B) :
    IsInterval iv = (iv.start ≤ iv.finish) := rfl

@[simp, grind =] theorem isInterval_iff {B : Type u} [Preorder B] {iv : Interval B} :
    IsInterval iv ↔ iv.start ≤ iv.finish := Iff.rfl

/-- Translation by a constant preserves `IsInterval` on `Interval ℝ`. -/
theorem isInterval_add_const {iv : Interval ℝ} (hiv : IsInterval iv) (c : ℝ) :
    IsInterval ((c + ·) <$> iv) := by
  simpa [isInterval_iff] using add_le_add_right hiv c

/-- `UncertaintyFunctor` instance for `Interval`, defined via two-element endpoint lists. -/
instance instUncertaintyFunctorInterval : UncertaintyFunctor Interval where
  toFunctor := instFunctorInterval
  sameShape _ _ := True
  strictDom i₁ i₂ := UncertaintyFunctor.strictDom [i₁.start, i₁.finish] [i₂.start, i₂.finish]
  pointwiseLe i₁ i₂ :=
    UncertaintyFunctor.pointwiseLe [i₁.start, i₁.finish] [i₂.start, i₂.finish]

@[simp, grind =] theorem sameShape_interval_iff {B : Type u} {i₁ i₂ : Interval B} :
    UncertaintyFunctor.sameShape i₁ i₂ ↔ True := Iff.rfl

@[simp, grind =] theorem strictDom_interval_iff {B : Type u} [Preorder B] {i₁ i₂ : Interval B} :
    UncertaintyFunctor.strictDom i₁ i₂ ↔
      i₁.start < i₂.start ∧ i₁.start < i₂.finish ∧
        i₁.finish < i₂.start ∧ i₁.finish < i₂.finish := by
  change UncertaintyFunctor.strictDom [i₁.start, i₁.finish] [i₂.start, i₂.finish] ↔ _
  rw [strictDom_list_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl) _ (Or.inl rfl), h _ (Or.inl rfl) _ (Or.inr rfl),
      h _ (Or.inr rfl) _ (Or.inl rfl), h _ (Or.inr rfl) _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩ x (rfl | rfl) y (rfl | rfl) <;> assumption

@[simp, grind =] theorem pointwiseLe_interval_iff {B : Type u} [Preorder B] {i₁ i₂ : Interval B} :
    UncertaintyFunctor.pointwiseLe i₁ i₂ ↔ i₁.start ≤ i₂.start ∧ i₁.finish ≤ i₂.finish := by
  change UncertaintyFunctor.pointwiseLe [i₁.start, i₁.finish] [i₂.start, i₂.finish] ↔ _
  rw [pointwiseLe_list_iff]
  simp

/-- For valid intervals `IsInterval i₁` and `IsInterval i₂`, `strictDom i₁ i₂` is equivalent to
`i₁.finish < i₂.start`. -/
theorem strictDom_interval_iff_finish_lt_start {B : Type u} [Preorder B] {i₁ i₂ : Interval B}
    (h₁ : IsInterval i₁) (h₂ : IsInterval i₂) :
    UncertaintyFunctor.strictDom i₁ i₂ ↔ i₁.finish < i₂.start := by
  rw [strictDom_interval_iff]
  refine ⟨fun h ↦ h.2.2.1, fun h ↦ ?_⟩
  exact ⟨lt_of_le_of_lt h₁ h, lt_of_le_of_lt h₁ (lt_of_lt_of_le h h₂),
    h, lt_of_lt_of_le h h₂⟩

/-- For valid intervals, `strictDom i₁ i₂` holds if and only if every point in
`Set.Icc i₁.start i₁.finish` is strictly less than every point in `Set.Icc i₂.start i₂.finish`. -/
theorem strictDom_interval_iff_forall_mem_Icc {B : Type u} [Preorder B] {i₁ i₂ : Interval B}
    (h₁ : IsInterval i₁) (h₂ : IsInterval i₂) :
    UncertaintyFunctor.strictDom i₁ i₂ ↔
      ∀ x ∈ Set.Icc i₁.start i₁.finish, ∀ y ∈ Set.Icc i₂.start i₂.finish, x < y := by
  rw [strictDom_interval_iff_finish_lt_start h₁ h₂]
  exact ⟨fun h _ hx _ hy ↦ lt_of_le_of_lt hx.2 (lt_of_lt_of_le h hy.1),
    fun h ↦ h i₁.finish ⟨h₁, le_rfl⟩ i₂.start ⟨le_rfl, h₂⟩⟩

/-- Strict dominance `strictDom i₁ i₂` on valid intervals implies disjointness of the closed
intervals `Set.Icc i₁.start i₁.finish` and `Set.Icc i₂.start i₂.finish`. -/
theorem disjoint_Icc_of_strictDom_interval {B : Type u} [Preorder B] {i₁ i₂ : Interval B}
    (h₁ : IsInterval i₁) (h₂ : IsInterval i₂) (hdom : UncertaintyFunctor.strictDom i₁ i₂) :
    Disjoint (Set.Icc i₁.start i₁.finish) (Set.Icc i₂.start i₂.finish) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact lt_irrefl x ((strictDom_interval_iff_forall_mem_Icc h₁ h₂).mp hdom x hx₁ x hx₂)

/-- Overlapping witness for `pointwiseLe` on `Interval ℝ`: `[0, 2] ≤· [1, 3]` even though `1` lies
in both closed intervals. -/
theorem pointwiseLe_interval_overlap_witness :
    let i₁ : Interval ℝ := ⟨0, 2⟩
    let i₂ : Interval ℝ := ⟨1, 3⟩
    IsInterval i₁ ∧ IsInterval i₂ ∧ UncertaintyFunctor.pointwiseLe i₁ i₂ ∧
      (1 : ℝ) ∈ Set.Icc i₁.start i₁.finish ∩ Set.Icc i₂.start i₂.finish := by
  refine ⟨by norm_num, by norm_num, by simp; norm_num, ?_⟩
  norm_num

/-- Sum of interval endpoints `sumInterval`. -/
def sumInterval (iv : Interval ℝ) : ℝ := iv.start + iv.finish

theorem sumInterval_def (iv : Interval ℝ) : sumInterval iv = iv.start + iv.finish := rfl

/-- Midpoint (average) measure `averageInterval`. -/
noncomputable def averageInterval (iv : Interval ℝ) : ℝ := (iv.start + iv.finish) / 2

theorem averageInterval_def (iv : Interval ℝ) :
    averageInterval iv = (iv.start + iv.finish) / 2 := rfl

/-- Best-case (lower endpoint) interval measure `bestInterval`. -/
def bestInterval {B : Type u} (iv : Interval B) : B := iv.start

theorem bestInterval_def {B : Type u} (iv : Interval B) : bestInterval iv = iv.start := rfl

/-- Worst-case (upper endpoint) interval measure `worstInterval`. -/
def worstInterval {B : Type u} (iv : Interval B) : B := iv.finish

theorem worstInterval_def {B : Type u} (iv : Interval B) : worstInterval iv = iv.finish := rfl

/-- Width measure `widthInterval` on `Interval ℝ`. -/
def widthInterval (iv : Interval ℝ) : ℝ := iv.finish - iv.start

theorem widthInterval_def (iv : Interval ℝ) : widthInterval iv = iv.finish - iv.start := rfl

/-- `sumInterval` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_sumInterval : PointwiseMonotoneM1 sumInterval := by
  intro _ _ h; rw [pointwiseLe_interval_iff] at h
  simp only [sumInterval_def]; linarith

/-- `sumInterval` satisfies structural strict monotonicity `(M2)` globally. -/
theorem strictlyMonotoneM2_sumInterval : StrictlyMonotoneM2 sumInterval := by
  intro _ _ h; rw [strictDom_interval_iff] at h
  simp only [sumInterval_def]; linarith

/-- `averageInterval` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_averageInterval : PointwiseMonotoneM1 averageInterval := by
  intro _ _ h; rw [pointwiseLe_interval_iff] at h
  simp only [averageInterval_def]; linarith

/-- `averageInterval` satisfies structural strict monotonicity `(M2)` globally. -/
theorem strictlyMonotoneM2_averageInterval : StrictlyMonotoneM2 averageInterval := by
  intro _ _ h; rw [strictDom_interval_iff] at h
  simp only [averageInterval_def]; linarith

/-- `bestInterval` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_bestInterval {B : Type u} [Preorder B] :
    PointwiseMonotoneM1 (@bestInterval B) := by
  intro _ _ h; rw [pointwiseLe_interval_iff] at h; exact h.1

/-- `bestInterval` satisfies structural strict monotonicity `(M2)` globally. -/
theorem strictlyMonotoneM2_bestInterval {B : Type u} [Preorder B] :
    StrictlyMonotoneM2 (@bestInterval B) := by
  intro _ _ h; rw [strictDom_interval_iff] at h; exact h.1

/-- `worstInterval` satisfies pointwise monotonicity `(M1)`. -/
theorem pointwiseMonotoneM1_worstInterval {B : Type u} [Preorder B] :
    PointwiseMonotoneM1 (@worstInterval B) := by
  intro _ _ h; rw [pointwiseLe_interval_iff] at h; exact h.2

/-- `worstInterval` satisfies structural strict monotonicity `(M2)` globally. -/
theorem strictlyMonotoneM2_worstInterval {B : Type u} [Preorder B] :
    StrictlyMonotoneM2 (@worstInterval B) := by
  intro _ _ h; rw [strictDom_interval_iff] at h; exact h.2.2.2

/-- Shift test property for `Interval ℝ`: shifting a valid interval `ub₁` by `1 + widthInterval ub₁`
yields a valid interval strictly dominated by `ub₁`. -/
theorem strictDom_interval_shift {ub₁ : Interval ℝ} (hub : IsInterval ub₁) :
    let shift := 1 + widthInterval ub₁
    IsInterval ((shift + ·) <$> ub₁) ∧
      UncertaintyFunctor.strictDom ub₁ ((shift + ·) <$> ub₁) := by
  intro shift
  refine ⟨isInterval_add_const hub shift, ?_⟩
  rw [strictDom_interval_iff_finish_lt_start hub (isInterval_add_const hub shift),
    interval_map_start]
  have h1 : ub₁.start ≤ ub₁.finish := hub
  simp only [shift, widthInterval_def]
  linarith

/-- `widthInterval` violates pointwise monotonicity `(M1)`. -/
theorem not_pointwiseMonotoneM1_widthInterval : ¬ PointwiseMonotoneM1 widthInterval := by
  intro hm1
  have hle : UncertaintyFunctor.pointwiseLe (⟨0, 1⟩ : Interval ℝ) ⟨1, 1⟩ := by simp
  have h := hm1 ⟨0, 1⟩ ⟨1, 1⟩ hle
  simp [widthInterval_def] at h; norm_num at h

/-- Paper counterexample `fInterval : Bool → Interval ℝ` for `widthInterval`. -/
noncomputable def fInterval (b : Bool) : Interval ℝ :=
  if b then ⟨0, 1⟩ else ⟨11 / 10, 6 / 5⟩

@[simp, grind =] theorem fInterval_false : fInterval false = ⟨11 / 10, 6 / 5⟩ := rfl
@[simp, grind =] theorem fInterval_true : fInterval true = ⟨0, 1⟩ := rfl

/-- Both outcomes of `fInterval` satisfy `IsInterval`. -/
theorem isInterval_fInterval (b : Bool) : IsInterval (fInterval b) := by
  cases b <;> simp [isInterval_iff]; norm_num

/-- `fInterval true = ⟨0, 1⟩` strictly dominates `fInterval false = ⟨11 / 10, 6 / 5⟩`. -/
theorem strictDom_fInterval_true_false :
    UncertaintyFunctor.strictDom (fInterval true) (fInterval false) := by
  rw [fInterval_true, fInterval_false, strictDom_interval_iff]
  norm_num

/-- `widthInterval` violates structural strict monotonicity `(M2)` even on valid intervals
`IsInterval`. -/
theorem not_strictlyMonotoneM2On_widthInterval :
    ¬ StrictlyMonotoneM2On {iv : Interval ℝ | IsInterval iv} widthInterval := by
  intro hm2
  have hlt := hm2 (fInterval true) (isInterval_fInterval true)
    (fInterval false) (isInterval_fInterval false) strictDom_fInterval_true_false
  simp [widthInterval_def] at hlt
  norm_num at hlt

/-- Minimizing `widthInterval` over `fInterval` on `{false, true}` selects `{false}` and violates
`MinUSpec31`. -/
theorem not_minUSpec31_widthInterval_fInterval :
    argminU widthInterval fInterval ({false, true} : Finset Bool) = {false} ∧
      ¬ MinUSpec31 widthInterval fInterval ({false, true} : Finset Bool) := by
  have harg : argminU widthInterval fInterval ({false, true} : Finset Bool) = {false} := by
    ext b
    simp only [mem_argminU_iff, Finset.mem_insert, Finset.mem_singleton]
    cases b <;> simp [widthInterval_def] <;> norm_num
  refine ⟨harg, ?_⟩
  rw [minUSpec31_iff]
  intro hspec
  have hmem :
      fInterval false ∈ minU widthInterval fInterval ({false, true} : Finset Bool) := by
    rw [← image_argminU_eq_minU, harg, Finset.image_singleton]
    exact Finset.mem_singleton_self _
  exact hspec true (by simp) (fInterval false) hmem strictDom_fInterval_true_false

end RealIntervals

/-! ### Histogram probability density functor `HistogramPDF` -/

section HistogramPDFSection

/-- Discrete histogram approximation of a continuous probability density over a support interval
`support : Interval B` together with normalized bin probabilities `bins : List ℝ`. -/
@[ext] structure HistogramPDF (B : Type u) : Type u where
  /-- Support interval over which the histogram bins are uniformly partitioned. -/
  support : Interval B
  /-- Nonnegative bin probabilities summing to `1`. -/
  bins : List ℝ

/-- Classical decidable equality on `HistogramPDF B` when `[DecidableEq B]` holds. -/
noncomputable instance instDecidableEqHistogramPDF {B : Type u} [DecidableEq B] :
    DecidableEq (HistogramPDF B) := by
  classical
  exact fun a b ↦
    decidable_of_iff (a.support = b.support ∧ a.bins = b.bins) (by rw [HistogramPDF.ext_iff])

/-- `Functor` instance for `HistogramPDF`, mapping over the support interval while keeping bins
fixed. -/
instance instFunctorHistogramPDF : Functor HistogramPDF where
  map f p := ⟨f <$> p.support, p.bins⟩

/-- `LawfulFunctor` instance for `HistogramPDF`. -/
instance instLawfulFunctorHistogramPDF : LawfulFunctor HistogramPDF where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

@[simp, grind =] theorem histogramPDF_map_support {A B : Type u} (f : A → B)
    (p : HistogramPDF A) : (f <$> p).support = f <$> p.support := rfl

@[simp, grind =] theorem histogramPDF_map_bins {A B : Type u} (f : A → B)
    (p : HistogramPDF A) : (f <$> p).bins = p.bins := rfl

/-- Validity invariant `IsHistogramPDF`: non-degenerate support interval (`start < finish`), at
least one bin, nonnegative bin probabilities, and bin weights summing to `1`. -/
def IsHistogramPDF (pdf : HistogramPDF ℝ) : Prop :=
  pdf.support.start < pdf.support.finish ∧ pdf.bins ≠ [] ∧
    (∀ w ∈ pdf.bins, 0 ≤ w) ∧ pdf.bins.sum = 1

theorem isHistogramPDF_def (pdf : HistogramPDF ℝ) :
    IsHistogramPDF pdf = (pdf.support.start < pdf.support.finish ∧ pdf.bins ≠ [] ∧
      (∀ w ∈ pdf.bins, 0 ≤ w) ∧ pdf.bins.sum = 1) := rfl

@[simp, grind =] theorem isHistogramPDF_iff {pdf : HistogramPDF ℝ} :
    IsHistogramPDF pdf ↔ pdf.support.start < pdf.support.finish ∧ pdf.bins ≠ [] ∧
      (∀ w ∈ pdf.bins, 0 ≤ w) ∧ pdf.bins.sum = 1 := Iff.rfl

/-- Constant translation of the support preserves `IsHistogramPDF`. -/
theorem isHistogramPDF_add_const {pdf : HistogramPDF ℝ} (hpdf : IsHistogramPDF pdf) (c : ℝ) :
    IsHistogramPDF ((c + ·) <$> pdf) := by
  rcases hpdf with ⟨hs, hne, hnn, hsum⟩
  refine ⟨?_, hne, hnn, hsum⟩
  simpa using add_lt_add_right hs c

/-- `UncertaintyFunctor` instance for `HistogramPDF`: same shape compares bin-weight vectors,
`strictDom` compares support intervals, and `pointwiseLe` requires identical bin profiles together
with pointwise `≤` on support intervals. -/
instance instUncertaintyFunctorHistogramPDF : UncertaintyFunctor HistogramPDF where
  toFunctor := instFunctorHistogramPDF
  sameShape p₁ p₂ := p₁.bins = p₂.bins
  strictDom p₁ p₂ := UncertaintyFunctor.strictDom p₁.support p₂.support
  pointwiseLe p₁ p₂ :=
    p₁.bins = p₂.bins ∧ UncertaintyFunctor.pointwiseLe p₁.support p₂.support

@[simp, grind =] theorem sameShape_histogramPDF_iff {B : Type u} {p₁ p₂ : HistogramPDF B} :
    UncertaintyFunctor.sameShape p₁ p₂ ↔ p₁.bins = p₂.bins := Iff.rfl

@[simp, grind =] theorem strictDom_histogramPDF_iff {B : Type u} [Preorder B]
    {p₁ p₂ : HistogramPDF B} :
    UncertaintyFunctor.strictDom p₁ p₂ ↔
      UncertaintyFunctor.strictDom p₁.support p₂.support := Iff.rfl

@[simp, grind =] theorem pointwiseLe_histogramPDF_iff {B : Type u} [Preorder B]
    {p₁ p₂ : HistogramPDF B} :
    UncertaintyFunctor.pointwiseLe p₁ p₂ ↔
      p₁.bins = p₂.bins ∧ UncertaintyFunctor.pointwiseLe p₁.support p₂.support := Iff.rfl

/-- Midpoint of the `j`-th of `k` equal-width bins partitioning `iv : Interval ℝ`. -/
noncomputable def binMidpoint (iv : Interval ℝ) (k j : ℕ) : ℝ :=
  iv.start + ((j : ℝ) + 1 / 2) / (k : ℝ) * (iv.finish - iv.start)

theorem binMidpoint_def (iv : Interval ℝ) (k j : ℕ) :
    binMidpoint iv k j = iv.start + ((j : ℝ) + 1 / 2) / (k : ℝ) * (iv.finish - iv.start) := rfl

private theorem binMidpoint_eq_convex (iv : Interval ℝ) (k j : ℕ) :
    let θ : ℝ := ((j : ℝ) + 1 / 2) / (k : ℝ)
    binMidpoint iv k j = (1 - θ) * iv.start + θ * iv.finish := by
  intro θ; rw [binMidpoint_def]; ring

private theorem binWeight_pos_and_lt_one {k j : ℕ} (hjk : j < k) :
    0 < ((j : ℝ) + 1 / 2) / (k : ℝ) ∧ ((j : ℝ) + 1 / 2) / (k : ℝ) < 1 := by
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
  constructor
  · exact div_pos (by positivity) hk
  · rw [div_lt_one hk]; linarith

/-- Monotonicity of `binMidpoint` under `UncertaintyFunctor.pointwiseLe` for `j < k`. -/
theorem binMidpoint_le_of_pointwiseLe {iv₁ iv₂ : Interval ℝ} {k j : ℕ} (hjk : j < k)
    (hle : UncertaintyFunctor.pointwiseLe iv₁ iv₂) :
    binMidpoint iv₁ k j ≤ binMidpoint iv₂ k j := by
  rw [pointwiseLe_interval_iff] at hle
  rw [binMidpoint_eq_convex, binMidpoint_eq_convex]
  obtain ⟨h0, h1⟩ := binWeight_pos_and_lt_one hjk
  nlinarith

/-- Bounding `binMidpoint iv k j` by the min and max of `iv`'s endpoints for `j < k`. -/
theorem min_le_binMidpoint_and_le_max {iv : Interval ℝ} {k j : ℕ} (hjk : j < k) :
    min iv.start iv.finish ≤ binMidpoint iv k j ∧
      binMidpoint iv k j ≤ max iv.start iv.finish := by
  rw [binMidpoint_eq_convex]
  obtain ⟨h0, h1⟩ := binWeight_pos_and_lt_one hjk
  constructor
  · nlinarith [min_le_left iv.start iv.finish, min_le_right iv.start iv.finish]
  · nlinarith [le_max_left iv.start iv.finish, le_max_right iv.start iv.finish]

private theorem max_lt_min_of_strictDom_interval {iv₁ iv₂ : Interval ℝ}
    (hdom : UncertaintyFunctor.strictDom iv₁ iv₂) :
    max iv₁.start iv₁.finish < min iv₂.start iv₂.finish := by
  rw [strictDom_interval_iff] at hdom
  exact max_lt (lt_min hdom.1 hdom.2.1) (lt_min hdom.2.2.1 hdom.2.2.2)

/-- Strict monotonicity of `binMidpoint` under `UncertaintyFunctor.strictDom` across arbitrary bin
counts `k₁, k₂` and valid indices `j₁ < k₁`, `j₂ < k₂`. -/
theorem binMidpoint_lt_of_strictDom {iv₁ iv₂ : Interval ℝ} {k₁ j₁ k₂ j₂ : ℕ}
    (h₁ : j₁ < k₁) (h₂ : j₂ < k₂) (hdom : UncertaintyFunctor.strictDom iv₁ iv₂) :
    binMidpoint iv₁ k₁ j₁ < binMidpoint iv₂ k₂ j₂ := by
  have hlt := max_lt_min_of_strictDom_interval hdom
  exact (min_le_binMidpoint_and_le_max h₁).2.trans_lt
    (hlt.trans_le (min_le_binMidpoint_and_le_max h₂).1)

/-- Expected value measure `expValPDF` on `HistogramPDF ℝ`, summing bin weight times bin midpoint.
-/
noncomputable def expValPDF (pdf : HistogramPDF ℝ) : ℝ :=
  (pdf.bins.zipIdx.map (fun p ↦ p.1 * binMidpoint pdf.support pdf.bins.length p.2)).sum

theorem expValPDF_def (pdf : HistogramPDF ℝ) :
    expValPDF pdf =
      (pdf.bins.zipIdx.map (fun p ↦ p.1 * binMidpoint pdf.support pdf.bins.length p.2)).sum := rfl

private theorem zipIdx_mem_fst_and_snd_lt (xs : List ℝ) (n : ℕ) :
    ∀ p ∈ xs.zipIdx n, p.1 ∈ xs ∧ n ≤ p.2 ∧ p.2 < n + xs.length := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    intro p hp
    rw [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · simp
    · obtain ⟨hm, h1, h2⟩ := ih (n + 1) p hp'
      simp only [List.length_cons]
      exact ⟨List.mem_cons_of_mem x hm, by omega, by omega⟩

private theorem zipIdx_zero_mem {xs : List ℝ} {p : ℝ × ℕ} (hp : p ∈ xs.zipIdx) :
    p.1 ∈ xs ∧ p.2 < xs.length := by
  have h := zipIdx_mem_fst_and_snd_lt xs 0 p hp
  exact ⟨h.1, Nat.zero_add xs.length ▸ h.2.2⟩

private theorem sum_zipIdx_map_mul_le (xs : List ℝ) (n : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ p ∈ xs.zipIdx n, 0 ≤ p.1 ∧ f p.2 ≤ g p.2) :
    ((xs.zipIdx n).map (fun p ↦ p.1 * f p.2)).sum ≤
      ((xs.zipIdx n).map (fun p ↦ p.1 * g p.2)).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have hx := hf (x, n) List.mem_cons_self
    exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hx.1)
      (ih (n + 1) fun p hp ↦ hf p (List.mem_cons_of_mem (x, n) hp))

private theorem sum_zipIdx_map_le_mul_sum (xs : List ℝ) (n : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ p ∈ xs.zipIdx n, 0 ≤ p.1 ∧ f p.2 ≤ M) :
    ((xs.zipIdx n).map (fun p ↦ p.1 * f p.2)).sum ≤ M * xs.sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have hx := hf (x, n) List.mem_cons_self
    have hmul : x * f n ≤ M * x := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2 hx.1
    linarith [ih (n + 1) fun p hp ↦ hf p (List.mem_cons_of_mem (x, n) hp)]

private theorem mul_sum_le_sum_zipIdx_map (xs : List ℝ) (n : ℕ) (f : ℕ → ℝ) (m : ℝ)
    (hf : ∀ p ∈ xs.zipIdx n, 0 ≤ p.1 ∧ m ≤ f p.2) :
    m * xs.sum ≤ ((xs.zipIdx n).map (fun p ↦ p.1 * f p.2)).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have hx := hf (x, n) List.mem_cons_self
    have hmul : m * x ≤ x * f n := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2 hx.1
    linarith [ih (n + 1) fun p hp ↦ hf p (List.mem_cons_of_mem (x, n) hp)]

/-- Pointwise monotonicity `(M1)` of `expValPDF` whenever bin weights are nonnegative. -/
theorem pointwiseMonotoneM1On_expValPDF {pdf₁ pdf₂ : HistogramPDF ℝ}
    (hnonneg : ∀ w ∈ pdf₁.bins, 0 ≤ w) (hle : UncertaintyFunctor.pointwiseLe pdf₁ pdf₂) :
    expValPDF pdf₁ ≤ expValPDF pdf₂ := by
  rw [pointwiseLe_histogramPDF_iff] at hle; rcases hle with ⟨hbins, hsup⟩
  rw [expValPDF_def, expValPDF_def, ← hbins]
  apply sum_zipIdx_map_mul_le pdf₁.bins 0
  intro p hp; obtain ⟨hp1, hp2⟩ := zipIdx_zero_mem hp
  exact ⟨hnonneg p.1 hp1, binMidpoint_le_of_pointwiseLe hp2 hsup⟩

private theorem expValPDF_bounds_of_isHistogramPDF {pdf : HistogramPDF ℝ}
    (h : IsHistogramPDF pdf) :
    pdf.support.start ≤ expValPDF pdf ∧ expValPDF pdf ≤ pdf.support.finish := by
  rw [expValPDF_def]
  have h1 := mul_sum_le_sum_zipIdx_map pdf.bins 0 (binMidpoint pdf.support pdf.bins.length)
    pdf.support.start fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := zipIdx_zero_mem hp
      have hbd := min_le_binMidpoint_and_le_max (iv := pdf.support) hp2
      rw [min_eq_left h.1.le] at hbd; exact ⟨h.2.2.1 p.1 hp1, hbd.1⟩
  have h2 := sum_zipIdx_map_le_mul_sum pdf.bins 0 (binMidpoint pdf.support pdf.bins.length)
    pdf.support.finish fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := zipIdx_zero_mem hp
      have hbd := min_le_binMidpoint_and_le_max (iv := pdf.support) hp2
      rw [max_eq_right h.1.le] at hbd; exact ⟨h.2.2.1 p.1 hp1, hbd.2⟩
  rw [h.2.2.2, mul_one] at h1 h2; exact ⟨h1, h2⟩

/-- `expValPDF` satisfies structural strict monotonicity `(M2)` on `IsHistogramPDF`. -/
theorem strictlyMonotoneM2On_expValPDF :
    StrictlyMonotoneM2On {pdf : HistogramPDF ℝ | IsHistogramPDF pdf} expValPDF := by
  intro pdf₁ h₁ pdf₂ h₂ hdom
  rw [strictDom_histogramPDF_iff] at hdom
  have hgap := (strictDom_interval_iff_finish_lt_start h₁.1.le h₂.1.le).mp hdom
  exact (expValPDF_bounds_of_isHistogramPDF h₁).2.trans_lt
    (hgap.trans_le (expValPDF_bounds_of_isHistogramPDF h₂).1)

/-- Helper selecting the index of a maximum-weight entry in a list of `(weight, index)` pairs. -/
noncomputable def argmaxZipIdx (best : ℝ × ℕ) : List (ℝ × ℕ) → ℕ
  | [] => best.2
  | p :: ps => if best.1 < p.1 then argmaxZipIdx p ps else argmaxZipIdx best ps

private theorem argmaxZipIdx_lt {k : ℕ} (best : ℝ × ℕ) (ps : List (ℝ × ℕ))
    (hb : best.2 < k) (hps : ∀ p ∈ ps, p.2 < k) : argmaxZipIdx best ps < k := by
  induction ps generalizing best with
  | nil => exact hb
  | cons p ps ih =>
    simp only [argmaxZipIdx]; split_ifs
    · exact ih p (hps p List.mem_cons_self) (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
    · exact ih best hb (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

/-- Index of the first highest-weight histogram bin (defaulting to `0` on `[]`). -/
noncomputable def mostLikelyIdx (bins : List ℝ) : ℕ :=
  match bins.zipIdx with | [] => 0 | p :: ps => argmaxZipIdx p ps

/-- When `bins` is nonempty, `mostLikelyIdx bins < bins.length`. -/
theorem mostLikelyIdx_lt {bins : List ℝ} (hne : bins ≠ []) : mostLikelyIdx bins < bins.length := by
  unfold mostLikelyIdx
  cases h : bins.zipIdx with
  | nil => simp [List.zipIdx_eq_nil_iff, hne] at h
  | cons p ps =>
    have hall : ∀ q ∈ bins.zipIdx, q.2 < bins.length := fun q hq ↦ (zipIdx_zero_mem hq).2
    rw [h] at hall
    exact argmaxZipIdx_lt p ps (hall p List.mem_cons_self)
      (fun q hq ↦ hall q (List.mem_cons_of_mem p hq))

/-- Most-likely outcome measure `mostLikelyPDF`: returns the midpoint of the highest-weight bin,
falling back to `averageInterval pdf.support` when `pdf.bins = []`. -/
noncomputable def mostLikelyPDF (pdf : HistogramPDF ℝ) : ℝ :=
  if pdf.bins = [] then averageInterval pdf.support
  else binMidpoint pdf.support pdf.bins.length (mostLikelyIdx pdf.bins)

/-- `mostLikelyPDF` satisfies pointwise monotonicity `(M1)` globally on all `HistogramPDF ℝ`. -/
theorem pointwiseMonotoneM1_mostLikelyPDF : PointwiseMonotoneM1 mostLikelyPDF := by
  intro pdf₁ pdf₂ hle
  rw [pointwiseLe_histogramPDF_iff] at hle; rcases hle with ⟨hbins, hsup⟩
  simp only [mostLikelyPDF, hbins]; split_ifs with hne
  · exact pointwiseMonotoneM1_averageInterval pdf₁.support pdf₂.support hsup
  · rw [← hbins]; exact binMidpoint_le_of_pointwiseLe (mostLikelyIdx_lt (hbins ▸ hne)) hsup

private theorem min_le_mostLikelyPDF_and_le_max (pdf : HistogramPDF ℝ) :
    min pdf.support.start pdf.support.finish ≤ mostLikelyPDF pdf ∧
      mostLikelyPDF pdf ≤ max pdf.support.start pdf.support.finish := by
  unfold mostLikelyPDF; split_ifs with hne
  · simp only [averageInterval_def]
    exact ⟨by linarith [min_le_left pdf.support.start pdf.support.finish,
        min_le_right pdf.support.start pdf.support.finish],
      by linarith [le_max_left pdf.support.start pdf.support.finish,
        le_max_right pdf.support.start pdf.support.finish]⟩
  · exact min_le_binMidpoint_and_le_max (mostLikelyIdx_lt hne)

/-- `mostLikelyPDF` satisfies structural strict monotonicity `(M2)` globally on all
`HistogramPDF ℝ`. -/
theorem strictlyMonotoneM2_mostLikelyPDF : StrictlyMonotoneM2 mostLikelyPDF := by
  intro pdf₁ pdf₂ hdom
  rw [strictDom_histogramPDF_iff] at hdom
  exact (min_le_mostLikelyPDF_and_le_max pdf₁).2.trans_lt
    ((max_lt_min_of_strictDom_interval hdom).trans_le (min_le_mostLikelyPDF_and_le_max pdf₂).1)

/-- `mostLikelyPDF` satisfies structural strict monotonicity `(M2)` on `IsHistogramPDF`. -/
theorem strictlyMonotoneM2On_mostLikelyPDF :
    StrictlyMonotoneM2On {pdf : HistogramPDF ℝ | IsHistogramPDF pdf} mostLikelyPDF :=
  fun _ _ _ _ hdom ↦ strictlyMonotoneM2_mostLikelyPDF _ _ hdom

/-- Shift test property for `HistogramPDF ℝ`: shifting a valid histogram `ub₁` by
`1 + widthInterval ub₁.support` preserves `IsHistogramPDF` and yields a strictly dominated
histogram. -/
theorem strictDom_histogramPDF_shift {ub₁ : HistogramPDF ℝ} (hub : IsHistogramPDF ub₁) :
    let shift := 1 + widthInterval ub₁.support
    IsHistogramPDF ((shift + ·) <$> ub₁) ∧
      UncertaintyFunctor.strictDom ub₁ ((shift + ·) <$> ub₁) := by
  intro shift; refine ⟨isHistogramPDF_add_const hub shift, ?_⟩
  rw [strictDom_histogramPDF_iff, histogramPDF_map_support]
  exact (strictDom_interval_shift hub.1.le).2

/-- Paper benchmark histogram objective `fPDF : Bool → HistogramPDF ℝ`. -/
noncomputable def fPDF (b : Bool) : HistogramPDF ℝ :=
  if b then ⟨⟨0, 1 / 10⟩, [3 / 5, 2 / 5]⟩ else ⟨⟨1, 2⟩, [3 / 5, 2 / 5]⟩

@[simp, grind =] theorem fPDF_false : fPDF false = ⟨⟨1, 2⟩, [3 / 5, 2 / 5]⟩ := rfl
@[simp, grind =] theorem fPDF_true : fPDF true = ⟨⟨0, 1 / 10⟩, [3 / 5, 2 / 5]⟩ := rfl

/-- Both outcomes of `fPDF` satisfy `IsHistogramPDF`. -/
theorem isHistogramPDF_fPDF (b : Bool) : IsHistogramPDF (fPDF b) := by
  cases b <;> (simp [isHistogramPDF_iff]; norm_num)

/-- `fPDF true` strictly dominates `fPDF false`. -/
theorem strictDom_fPDF_true_false :
    UncertaintyFunctor.strictDom (fPDF true) (fPDF false) := by
  rw [fPDF_true, fPDF_false, strictDom_histogramPDF_iff, strictDom_interval_iff]; norm_num

private theorem argminU_bool_eq_true_of_lt {U : Type u → Type u} {B : Type u} [DecidableEq (U B)]
    (μ : U B → ℝ) (f : Bool → U B) (hlt : μ (f true) < μ (f false)) :
    argminU μ f ({false, true} : Finset Bool) = {true} := by
  ext b; simp only [mem_argminU_iff, Finset.mem_insert, Finset.mem_singleton]
  cases b
  · exact ⟨fun ⟨_, h⟩ ↦ absurd (h true (Or.inr rfl)) (not_le_of_gt hlt), by simp⟩
  · simp only [Bool.true_eq_false, or_true, true_and, forall_eq_or_imp, forall_eq, le_refl,
      and_true]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hlt.le⟩

/-- On `fPDF` over `{false, true}`, both `expValPDF` and `mostLikelyPDF` satisfy `MinUSpec31` and
select `{true}` as the unique minimizer. -/
theorem minUSpec31_expValPDF_and_mostLikelyPDF_fPDF :
    (MinUSpec31 expValPDF fPDF ({false, true} : Finset Bool) ∧
      argminU expValPDF fPDF ({false, true} : Finset Bool) = {true}) ∧
    (MinUSpec31 mostLikelyPDF fPDF ({false, true} : Finset Bool) ∧
      argminU mostLikelyPDF fPDF ({false, true} : Finset Bool) = {true}) :=
  ⟨⟨minUSpec31_of_strictlyMonotoneM2On strictlyMonotoneM2On_expValPDF
      (fun b _ ↦ isHistogramPDF_fPDF b),
    argminU_bool_eq_true_of_lt expValPDF fPDF
      (strictlyMonotoneM2On_expValPDF _ (isHistogramPDF_fPDF true) _ (isHistogramPDF_fPDF false)
        strictDom_fPDF_true_false)⟩,
   ⟨minUSpec31_of_strictlyMonotoneM2 strictlyMonotoneM2_mostLikelyPDF fPDF {false, true},
    argminU_bool_eq_true_of_lt mostLikelyPDF fPDF
      (strictlyMonotoneM2_mostLikelyPDF _ _ strictDom_fPDF_true_false)⟩⟩

/-- Any constant measure violates `MinUSpec31` on `fPDF` and `{false, true}`. -/
theorem not_minUSpec31_const_fPDF (c : ℝ) :
    ¬ MinUSpec31 (Function.const (HistogramPDF ℝ) c) fPDF ({false, true} : Finset Bool) := by
  rw [minUSpec31_iff]; intro h
  have hmem : fPDF false ∈
      minU (Function.const (HistogramPDF ℝ) c) fPDF ({false, true} : Finset Bool) := by
    rw [minU_const]; exact Finset.mem_image_of_mem fPDF (by simp)
  exact h true (by simp) (fPDF false) hmem strictDom_fPDF_true_false

end HistogramPDFSection

/-! ### Combined value-based and functorial uncertainty -/

section CombinedUncertainty

/-- Combined two-criteria objective pairing deterministic short-term cost `cost a` with measured
uncertain damages `μ (damages a)`. -/
def combinedObjective {A C : Type*} {U : Type u → Type u} {B : Type u}
    (μ : U B → C) (cost : A → C) (damages : A → U B) (a : A) : Fin 2 → C :=
  ![cost a, μ (damages a)]

theorem combinedObjective_def {A C : Type*} {U : Type u → Type u} {B : Type u}
    (μ : U B → C) (cost : A → C) (damages : A → U B) (a : A) :
    combinedObjective μ cost damages a = ![cost a, μ (damages a)] := rfl

@[simp, grind =] theorem combinedObjective_zero {A C : Type*} {U : Type u → Type u} {B : Type u}
    (μ : U B → C) (cost : A → C) (damages : A → U B) (a : A) :
    combinedObjective μ cost damages a 0 = cost a := rfl

@[simp, grind =] theorem combinedObjective_one {A C : Type*} {U : Type u → Type u} {B : Type u}
    (μ : U B → C) (cost : A → C) (damages : A → U B) (a : A) :
    combinedObjective μ cost damages a 1 = μ (damages a) := rfl

/-- General `ι`-indexed lifting of functorial objectives `fs : A → ι → U B` via coordinatewise
uncertainty measures `μ : ι → U B → C`. -/
def multiFunctorialObjective {A ι C : Type*} {U : Type u → Type u} {B : Type u}
    (μ : ι → U B → C) (fs : A → ι → U B) (a : A) (i : ι) : C :=
  μ i (fs a i)

theorem multiFunctorialObjective_def {A ι C : Type*} {U : Type u → Type u} {B : Type u}
    (μ : ι → U B → C) (fs : A → ι → U B) (a : A) (i : ι) :
    multiFunctorialObjective μ fs a i = μ i (fs a i) := rfl

@[simp, grind =] theorem multiFunctorialObjective_apply {A ι C : Type*} {U : Type u → Type u}
    {B : Type u} (μ : ι → U B → C) (fs : A → ι → U B) (a : A) (i : ι) :
    multiFunctorialObjective μ fs a i = μ i (fs a i) := rfl

/-- Structural soundness of combined multi-objective functorial optimization: if `μ` satisfies
`(M2)` on `P` and `a*` is Pareto optimal for `combinedObjective μ cost damages` on `as`, then no
feasible control `a ∈ as` has both `cost a ≤ cost a*` and `strictDom (damages a) (damages a*)`. -/
theorem not_cost_le_and_strictDom_of_mem_argparetoMin {A C : Type*} {U : Type u → Type u}
    [UncertaintyFunctor U] {B : Type u} [Preorder B] [LinearOrder C] {P : Set (U B)}
    {μ : U B → C} (hm2 : StrictlyMonotoneM2On P μ) (cost : A → C) (damages : A → U B)
    {as : Finset A} (hP : ∀ x ∈ as, damages x ∈ P)
    {aStar : A} (haStar : aStar ∈ argparetoMin (combinedObjective μ cost damages) as)
    {a : A} (ha : a ∈ as) :
    ¬ (cost a ≤ cost aStar ∧ UncertaintyFunctor.strictDom (damages a) (damages aStar)) := by
  rintro ⟨hcost, hdom⟩
  have hnd := (mem_argparetoMin_iff.mp haStar).2 a ha
  have haStar_as : aStar ∈ as := (mem_argparetoMin_iff.mp haStar).1
  have hlt : μ (damages a) < μ (damages aStar) := hm2 _ (hP a ha) _ (hP aStar haStar_as) hdom
  exact hnd (paretoDom_fin_two.mpr ⟨hcost, hlt.le, Or.inr hlt⟩)

/-- Structural soundness of general `ι`-indexed functorial MOO: if `[Nonempty ι]` and every `μ i`
satisfies `(M2)` on `P i`, no `a ∈ as` can strictly dominate a Pareto-optimal `a*` across all
uncertainty coordinates `i : ι`. -/
theorem not_all_strictDom_of_mem_argparetoMin {A ι C : Type*} {U : Type u → Type u}
    [UncertaintyFunctor U] {B : Type u} [Preorder B] [Fintype ι] [Nonempty ι] [LinearOrder C]
    (P : ι → Set (U B)) (μ : ι → U B → C) (hm2 : ∀ i, StrictlyMonotoneM2On (P i) (μ i))
    (fs : A → ι → U B) {as : Finset A} (hP : ∀ x ∈ as, ∀ i, fs x i ∈ P i)
    {aStar : A} (haStar : aStar ∈ argparetoMin (multiFunctorialObjective μ fs) as)
    {a : A} (ha : a ∈ as) :
    ¬ ∀ i, UncertaintyFunctor.strictDom (fs a i) (fs aStar i) := by
  intro hdom
  have hnd := (mem_argparetoMin_iff.mp haStar).2 a ha
  have haStar_as : aStar ∈ as := (mem_argparetoMin_iff.mp haStar).1
  have hlt : ∀ i, μ i (fs a i) < μ i (fs aStar i) :=
    fun i ↦ hm2 i _ (hP a ha i) _ (hP aStar haStar_as i) (hdom i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact hnd (paretoDom_iff.mpr ⟨fun i ↦ (hlt i).le, i₀, hlt i₀⟩)

/-- Stylized feasible short-term climate investment set `{0, 1, 2, 3}`. -/
noncomputable def climatePolicySet : Finset ℝ := {0, 1, 2, 3}

/-- Stylized uncertain climate damages `Interval ℝ` as a function of short-term investment `c`:
low investment `0` yields narrow high damages `[8, 9]`, intermediate investments `1, 2` have wider
uncertainty `[4, 10]` and `[3, 7]`, and high investment `3` yields narrow low damages `[2, 3]`. -/
noncomputable def climatePolicyDamages (c : ℝ) : Interval ℝ :=
  if c = 0 then ⟨8, 9⟩ else if c = 1 then ⟨4, 10⟩ else if c = 2 then ⟨3, 7⟩ else ⟨2, 3⟩

/-- Every policy in `climatePolicySet` yields a valid interval under `climatePolicyDamages`. -/
theorem isInterval_climatePolicyDamages :
    ∀ c ∈ climatePolicySet, IsInterval (climatePolicyDamages c) := by
  intro c hc
  simp only [climatePolicySet, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [climatePolicyDamages, isInterval_iff] <;> norm_num

/-- High short-term investment (`c = 3`) yields strictly lower damages in every possible outcome
than very low short-term investment (`c = 0`). -/
theorem climatePolicyDamages_extreme_strictDom :
    UncertaintyFunctor.strictDom (climatePolicyDamages 3) (climatePolicyDamages 0) := by
  simp only [climatePolicyDamages]; norm_num

/-- Intermediate investments (`c ∈ {1, 2}`) have strictly greater uncertainty width than extreme
low/high investments (`e ∈ {0, 3}`). -/
theorem climatePolicyDamages_wider_intermediate :
    ∀ c ∈ ({1, 2} : Finset ℝ), ∀ e ∈ ({0, 3} : Finset ℝ),
      widthInterval (climatePolicyDamages e) < widthInterval (climatePolicyDamages c) := by
  intro c hc e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc he
  rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;>
    simp [climatePolicyDamages, widthInterval_def] <;> norm_num

/-- Pareto-front divergence under identical empirical damages: both `bestInterval` and
`worstInterval` satisfy `(M1)` and `(M2)`, yet `c = 1` is Pareto optimal under `bestInterval` and
strictly dominated (hence excluded from `argparetoMin`) under `worstInterval`. -/
theorem argparetoMin_climate_best_ne_worst :
    (PointwiseMonotoneM1 (bestInterval : Interval ℝ → ℝ) ∧
      StrictlyMonotoneM2 (bestInterval : Interval ℝ → ℝ)) ∧
    (PointwiseMonotoneM1 (worstInterval : Interval ℝ → ℝ) ∧
      StrictlyMonotoneM2 (worstInterval : Interval ℝ → ℝ)) ∧
    (1 ∈ argparetoMin (combinedObjective bestInterval id climatePolicyDamages) climatePolicySet ∧
      1 ∉ argparetoMin (combinedObjective worstInterval id climatePolicyDamages) climatePolicySet) ∧
    argparetoMin (combinedObjective bestInterval id climatePolicyDamages) climatePolicySet ≠
      argparetoMin (combinedObjective worstInterval id climatePolicyDamages) climatePolicySet := by
  have h1_in :
      (1 : ℝ) ∈ argparetoMin (combinedObjective bestInterval id climatePolicyDamages)
        climatePolicySet := by
    rw [mem_argparetoMin_iff]
    refine ⟨by simp [climatePolicySet], fun a' ha' hdom ↦ ?_⟩
    rw [paretoDom_fin_two] at hdom
    simp only [combinedObjective_zero, combinedObjective_one, id_eq,
      climatePolicySet, Finset.mem_insert, Finset.mem_singleton] at ha' hdom
    rcases ha' with rfl | rfl | rfl | rfl <;> simp [climatePolicyDamages, bestInterval] at hdom
    norm_num at hdom
  have h1_out :
      (1 : ℝ) ∉ argparetoMin (combinedObjective worstInterval id climatePolicyDamages)
        climatePolicySet := by
    rw [mem_argparetoMin_iff]
    intro ⟨_, hnd⟩
    apply hnd 0 (by simp [climatePolicySet])
    rw [paretoDom_fin_two]
    simp [climatePolicyDamages, worstInterval]; norm_num
  refine ⟨⟨pointwiseMonotoneM1_bestInterval, strictlyMonotoneM2_bestInterval⟩,
    ⟨pointwiseMonotoneM1_worstInterval, strictlyMonotoneM2_worstInterval⟩, ⟨h1_in, h1_out⟩,
    fun heq ↦ h1_out (heq ▸ h1_in)⟩

private theorem filter_argmin_climate_eq (μ : Interval ℝ → ℝ) {k : ℝ} (hk : k ∈ climatePolicySet)
    (hkt : μ (climatePolicyDamages k) ≤ 5)
    (hle : ∀ c ∈ climatePolicySet, μ (climatePolicyDamages c) ≤ 5 → k ≤ c) :
    argmin id (climatePolicySet.filter (fun c ↦ μ (climatePolicyDamages c) ≤ 5)) = {k} := by
  ext c; simp only [mem_argmin_iff, Finset.mem_filter, Finset.mem_singleton, id_eq]
  refine ⟨fun ⟨⟨hc, hct⟩, hm⟩ ↦ le_antisymm (hm k ⟨hk, hkt⟩) (hle c hc hct), ?_⟩
  rintro rfl; exact ⟨⟨hk, hkt⟩, fun c' ⟨hc', hle'⟩ ↦ hle c' hc' hle'⟩

/-- Threshold-policy divergence by stakeholder risk attitude: among policies keeping measured
damages `≤ 5`, the optimistic (`bestInterval`), expected-value (`averageInterval`), and
precautionary (`worstInterval`) stakeholders all use `(M1)`/`(M2)`-consistent measures on the exact
same empirical `climatePolicyDamages` map yet select disjoint cost-minimizing policies (`1`, `2`,
and `3`). -/
theorem climate_optimal_policy_divergence_by_risk_attitude :
    argmin id (climatePolicySet.filter (fun c ↦ bestInterval (climatePolicyDamages c) ≤ 5)) =
      {1} ∧
    argmin id (climatePolicySet.filter (fun c ↦ averageInterval (climatePolicyDamages c) ≤ 5)) =
      {2} ∧
    argmin id (climatePolicySet.filter (fun c ↦ worstInterval (climatePolicyDamages c) ≤ 5)) =
      {3} := by
  refine ⟨filter_argmin_climate_eq bestInterval (by simp [climatePolicySet])
      (by simp [climatePolicyDamages, bestInterval]; norm_num) ?_,
    filter_argmin_climate_eq averageInterval (by simp [climatePolicySet])
      (by simp [climatePolicyDamages, averageInterval]; norm_num) ?_,
    filter_argmin_climate_eq worstInterval (by simp [climatePolicySet])
      (by simp [climatePolicyDamages, worstInterval]; norm_num) ?_⟩
  · intro c hc hle; simp only [climatePolicySet, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [climatePolicyDamages, bestInterval] at hle
    all_goals norm_num at hle
    all_goals norm_num
  · intro c hc hle; simp only [climatePolicySet, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [climatePolicyDamages, averageInterval] at hle
    all_goals norm_num at hle
    all_goals norm_num
  · intro c hc hle; simp only [climatePolicySet, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [climatePolicyDamages, worstInterval] at hle
    all_goals norm_num at hle
    norm_num

end CombinedUncertainty

end Papers.arxiv_2503_18561
