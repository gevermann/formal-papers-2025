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

public import Papers.arxiv_2512_06952.Progress
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Syntactic Term Model in the Presheaf Topos `L ⥤ Type u`

Formalization of the syntactic presheaf term model in `L ⥤ Type u` (Sections 4.1–4.6 and
reification/canonical forms) for the recursion-free calculus of Mannucci and Thuro,
*Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities*
(`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.downsetPresheaf`,
  `Papers.arxiv_2512_06952.downsetSupNat`,
  `Papers.arxiv_2512_06952.downsetBotNat`: the downset presheaf `L : L ⥤ Type u` sending `r` to
  `{ a : L // a ≤ r }`, together with the internal join `⊔̃` and bottom `⊥̃` natural
  transformations.
- `Papers.arxiv_2512_06952.counterexample_downset_add`,
  `Papers.arxiv_2512_06952.no_downsetAddNat`,
  `Papers.arxiv_2512_06952.constResourcePresheaf`,
  `Papers.arxiv_2512_06952.downsetToConst`,
  `Papers.arxiv_2512_06952.constAddNat`,
  `Papers.arxiv_2512_06952.downsetAddSubpresheaf`,
  `Papers.arxiv_2512_06952.downsetAddOnSub`: counterexample showing `a + b` does not preserve
  `{ a ≤ r }`, together with both sharp repairs (embedding into the constant presheaf `(L)` via
  `downsetToConst` and restricting to the bounded-sum subpresheaf `downsetAddSubpresheaf`).
- `Papers.arxiv_2512_06952.synTypePresheaf`,
  `Papers.arxiv_2512_06952.synCostNat`,
  `Papers.arxiv_2512_06952.synCostNat_naturality`,
  `Papers.arxiv_2512_06952.synReify`,
  `Papers.arxiv_2512_06952.synCanonical_forms`: the syntactic type presheaf `⟦A⟧`, the natural
  cost-extraction transformation `cost`, reification, canonical forms, and type-constructor
  characterizations.
- `Papers.arxiv_2512_06952.PaperFuncInterp`,
  `Papers.arxiv_2512_06952.counterexample_function_interp_empty`,
  `Papers.arxiv_2512_06952.counterexample_function_interp_lam`,
  `Papers.arxiv_2512_06952.counterexample_semantic_soundness_box`: formalization of the paper's
  function interpretation predicate and counterexamples showing why `def:function-interp` and
  `thm:semantic-soundness` fail on the raw calculus over `ℕ` with `timeCostParams`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2512.06952v1`):
- Section 4.1: preorder category `L` and presheaf category
  `L ⥤ Type u`.
- Section 4.2 (`\label{def:internal-lattice}`, Lemma 4.3): `downsetPresheaf`, `downsetSupNat`,
  `downsetBotNat`, and the counterexample and sharp repairs for sequential composition `⊕̃`.
- Section 4.3 (`\label{def:type-interpretation}`, Lemma 4.5): `synTypePresheaf`, `synCostNat`,
  `synCostNat_naturality`.
- Section 4.4 (type constructors, Lemma 4.9):
  `synTypePresheaf_{bool,nat,prod}_iff`, `synBoxMonotoneNat`, and `PaperFuncInterp`.
- Section 4.5: counterexamples on `ℕ` with `timeCostParams`.
- Section 4.6:
  `synReify`, `synCanonical_forms`, and `synReify_redVal`.

## Formalization Notes

1. Section 4.2 (Lemma 4.3, item 1): the proof claims that `a ≤ r` and `b ≤ r` imply `a + b ≤ r` by
   monotonicity of `+`; monotonicity instead yields `a + b ≤ r + r`. Over `L = ℕ`, `1 ≤ 1` yet
   `¬ (1 + 1 ≤ 1)` (`counterexample_downset_add`, `no_downsetAddNat`). Two sharp repairs are
   formalized (`constAddNat` via `downsetToConst`, and `downsetAddOnSub` on
   `downsetAddSubpresheaf`).
2. Section 4.4 and Section 4.5:
   requiring `∀ r_a, ∀ (v, b_a) ∈ ⟦A⟧(r_a), ∃ r_b, ∃ (w, b_b) ∈ ⟦B⟧(r_b), k_b ≤ b_b ∧
   b_a + b_b + δ_{\mathrm{app}} ≤ r` makes `⟦(Bool → Bool) → Bool⟧(r)` empty for every `r : ℕ`
   (`counterexample_function_interp_empty`) and excludes `λ x : Bool. if x then tt else ff` from
   `⟦Bool → Bool⟧(1)` (`counterexample_function_interp_lam`), while `if tt then box_0(tt) else
   box_0(ff)` has bound `1` exceeding grade `0` (`counterexample_semantic_soundness_box`).
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

open CategoryTheory MonoidalCategory

universe u

section PresheafToposAndInternalLattice

/-- Downset presheaf `L : L ⥤ Type u` associated with a resource lattice `L`, assigning to each
budget `r` the subtype `{ a : L // a ≤ r }` and to each inequality `r₁ ≤ r₂` the canonical
inclusion. -/
def downsetPresheaf (L : Type u) [ResourceLattice L] : L ⥤ Type u where
  obj r := { a : L // a ≤ r }
  map {_ _} f := ↾fun x => ⟨x.1, x.2.trans f.le⟩
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

/-- Object evaluation of `downsetPresheaf`. -/
theorem downsetPresheaf_obj (L : Type u) [ResourceLattice L] (r : L) :
    (downsetPresheaf L).obj r = { a : L // a ≤ r } :=
  rfl

/-- Underlying resource value after applying a transition map of `downsetPresheaf`. -/
@[simp]
theorem downsetPresheaf_map_apply {L : Type u} [ResourceLattice L] {r₁ r₂ : L}
    (f : r₁ ⟶ r₂) (x : { a : L // a ≤ r₁ }) :
    ((downsetPresheaf L).map f x).1 = x.1 :=
  rfl

/-- Internal join natural transformation `⊔̃ : L ⊗ L ⟶ L` on the downset presheaf, mapping
`(a, b)` with `a ≤ r` and `b ≤ r` to `a ⊔ b ≤ r`. -/
def downsetSupNat (L : Type u) [ResourceLattice L] :
    downsetPresheaf L ⊗ downsetPresheaf L ⟶ downsetPresheaf L where
  app (r : L) :=
    ↾fun (p : { a : L // a ≤ r } × { b : L // b ≤ r }) => ⟨p.1.1 ⊔ p.2.1, sup_le p.1.2 p.2.2⟩
  naturality _ _ _ := by
    ext p
    rfl

/-- Componentwise value of `downsetSupNat`. -/
theorem downsetSupNat_app_apply {L : Type u} [ResourceLattice L] (r : L)
    (p : { a : L // a ≤ r } × { b : L // b ≤ r }) :
    ((downsetSupNat L).app r p).1 = p.1.1 ⊔ p.2.1 :=
  rfl

/-- Internal bottom natural transformation `⊥̃ : 𝟙_ (L ⥤ Type u) ⟶ L` on the downset presheaf,
selecting `⊥ ≤ r` at every budget `r`. -/
def downsetBotNat (L : Type u) [ResourceLattice L] :
    𝟙_ (L ⥤ Type u) ⟶ downsetPresheaf L where
  app (r : L) := ↾fun (_ : PUnit) => ⟨(⊥ : L), bot_le⟩
  naturality _ _ _ := by
    ext _
    rfl

/-- Componentwise value of `downsetBotNat`. -/
theorem downsetBotNat_app_apply {L : Type u} [ResourceLattice L] (r : L) (u : PUnit) :
    ((downsetBotNat L).app r u).1 = ⊥ :=
  rfl

/-- Counterexample showing that addition `+` does not preserve the downset `{ a : L // a ≤ r }`:
over `L = ℕ`, `1 ≤ 1` and `1 ≤ 1`, yet `¬ (1 + 1 ≤ 1)`, so no element of `(downsetPresheaf ℕ).obj 1`
has value `1 + 1`. -/
theorem counterexample_downset_add :
    ∃ (a b : (downsetPresheaf ℕ).obj 1), a.1 = 1 ∧ b.1 = 1 ∧ ¬ (a.1 + b.1 ≤ 1) ∧
      ¬ ∃ c : (downsetPresheaf ℕ).obj 1, c.1 = a.1 + b.1 := by
  refine ⟨⟨1, le_rfl⟩, ⟨1, le_rfl⟩, rfl, rfl, by decide, ?_⟩
  rintro ⟨⟨c, hc⟩, hEq⟩
  dsimp at hEq
  omega

/-- No natural transformation `(downsetPresheaf ℕ ⊗ downsetPresheaf ℕ) ⟶ downsetPresheaf ℕ` can
compute `a + b` on underlying values at every budget `r`. -/
theorem no_downsetAddNat :
    ¬ ∃ f : downsetPresheaf ℕ ⊗ downsetPresheaf ℕ ⟶ downsetPresheaf ℕ,
      ∀ r (p : (downsetPresheaf ℕ ⊗ downsetPresheaf ℕ).obj r),
        (f.app r p).1 = p.1.1 + p.2.1 := by
  rintro ⟨f, hf⟩
  let a : (downsetPresheaf ℕ).obj 1 := ⟨1, le_rfl⟩
  have hc : (f.app 1 (a, a)).1 ≤ 1 := (f.app 1 (a, a)).2
  rw [hf 1 (a, a)] at hc
  simp [a] at hc

/-- Constant presheaf `(Functor.const L).obj L : L ⥤ Type u` whose value at every budget `r` is the
ambient resource lattice `L` itself. -/
def constResourcePresheaf (L : Type u) [ResourceLattice L] : L ⥤ Type u :=
  (Functor.const L).obj L

/-- Unfolding lemma for `constResourcePresheaf`. -/
theorem constResourcePresheaf_def (L : Type u) [ResourceLattice L] :
    constResourcePresheaf L = (Functor.const L).obj L :=
  rfl

/-- Object evaluation of `constResourcePresheaf`. -/
theorem constResourcePresheaf_obj (L : Type u) [ResourceLattice L] (r : L) :
    (constResourcePresheaf L).obj r = L :=
  rfl

/-- Morphism action of `constResourcePresheaf` is the identity on `L`. -/
@[simp]
theorem constResourcePresheaf_map_apply {L : Type u} [ResourceLattice L] {r₁ r₂ : L}
    (f : r₁ ⟶ r₂) (x : L) :
    (constResourcePresheaf L).map f x = x :=
  rfl

/-- Canonical inclusion natural transformation `downsetPresheaf L ⟶ constResourcePresheaf L`
forgetting the budget upper bound `a ≤ r`. -/
def downsetToConst (L : Type u) [ResourceLattice L] :
    downsetPresheaf L ⟶ constResourcePresheaf L where
  app (r : L) := ↾fun (x : { a : L // a ≤ r }) => x.1
  naturality _ _ _ := by
    ext x
    rfl

/-- Componentwise action of `downsetToConst`. -/
@[simp]
theorem downsetToConst_app_apply {L : Type u} [ResourceLattice L] (r : L)
    (x : { a : L // a ≤ r }) :
    (downsetToConst L).app r x = x.1 :=
  rfl

/-- The inclusion `downsetToConst L` is a monomorphism in `L ⥤ Type u`. -/
theorem downsetToConst_mono (L : Type u) [ResourceLattice L] :
    Mono (downsetToConst L) where
  right_cancellation {G} g h eq := by
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply Subtype.ext
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app eq r) x
    change (g.app r x).1 = (h.app r x).1 at hcomp
    exact hcomp

/-- Sequential composition `+` internalized as a natural transformation on the ambient constant
resource presheaf `constResourcePresheaf L`. -/
def constAddNat (L : Type u) [ResourceLattice L] :
    constResourcePresheaf L ⊗ constResourcePresheaf L ⟶ constResourcePresheaf L where
  app _ := (↾(fun p : L × L => p.1 + p.2) : (L × L) ⟶ L)
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rfl

/-- Componentwise action of `constAddNat`. -/
theorem constAddNat_app_apply {L : Type u} [ResourceLattice L] (r : L) (p : L × L) :
    (constAddNat L).app r p = p.1 + p.2 :=
  rfl

/-- Internal join `⊔` as a natural transformation on `constResourcePresheaf L`. -/
def constSupNat (L : Type u) [ResourceLattice L] :
    constResourcePresheaf L ⊗ constResourcePresheaf L ⟶ constResourcePresheaf L where
  app _ := (↾(fun p : L × L => p.1 ⊔ p.2) : (L × L) ⟶ L)
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rfl

/-- Componentwise action of `constSupNat`. -/
theorem constSupNat_app_apply {L : Type u} [ResourceLattice L] (r : L) (p : L × L) :
    (constSupNat L).app r p = p.1 ⊔ p.2 :=
  rfl

/-- Internal bottom `⊥` as a natural transformation into `constResourcePresheaf L`. -/
def constBotNat (L : Type u) [ResourceLattice L] :
    𝟙_ (L ⥤ Type u) ⟶ constResourcePresheaf L where
  app _ := (↾(fun _ : PUnit => (⊥ : L)) : PUnit ⟶ L)
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl

/-- Componentwise action of `constBotNat`. -/
theorem constBotNat_app_apply {L : Type u} [ResourceLattice L] (r : L) (u : PUnit) :
    (constBotNat L).app r u = (⊥ : L) :=
  rfl

/-- The inclusion `downsetToConst L` commutes with the internal join operations. -/
theorem downsetSupNat_comp_downsetToConst (L : Type u) [ResourceLattice L] :
    downsetSupNat L ≫ downsetToConst L =
      (downsetToConst L ⊗ₘ downsetToConst L) ≫ constSupNat L := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
  rfl

/-- The inclusion `downsetToConst L` commutes with the internal bottom operations. -/
theorem downsetBotNat_comp_downsetToConst (L : Type u) [ResourceLattice L] :
    downsetBotNat L ≫ downsetToConst L = constBotNat L := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun u => ?_)
  rfl

/-- Bounded-sum subpresheaf of `downsetPresheaf L ⊗ downsetPresheaf L` consisting at each budget `r`
of pairs `(a, b)` satisfying `a + b ≤ r`. -/
def downsetAddSubpresheaf (L : Type u) [ResourceLattice L] : L ⥤ Type u where
  obj r := { p : (downsetPresheaf L ⊗ downsetPresheaf L).obj r // p.1.1 + p.2.1 ≤ r }
  map {_ _} f :=
    ↾fun p => ⟨(downsetPresheaf L ⊗ downsetPresheaf L).map f p.1, p.2.trans f.le⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    rfl

/-- Object evaluation of `downsetAddSubpresheaf`. -/
theorem downsetAddSubpresheaf_obj (L : Type u) [ResourceLattice L] (r : L) :
    (downsetAddSubpresheaf L).obj r =
      { p : (downsetPresheaf L ⊗ downsetPresheaf L).obj r // p.1.1 + p.2.1 ≤ r } :=
  rfl

/-- Transition maps on `downsetAddSubpresheaf` preserve the underlying resource coordinates. -/
@[simp]
theorem downsetAddSubpresheaf_map_apply {L : Type u} [ResourceLattice L] {r₁ r₂ : L}
    (f : r₁ ⟶ r₂)
    (p : { q : { a : L // a ≤ r₁ } × { b : L // b ≤ r₁ } // q.1.1 + q.2.1 ≤ r₁ }) :
    ((downsetAddSubpresheaf L).map f p).1.1.1 = p.1.1.1 ∧
      ((downsetAddSubpresheaf L).map f p).1.2.1 = p.1.2.1 :=
  ⟨rfl, rfl⟩

/-- Monic inclusion of the bounded-sum subpresheaf `downsetAddSubpresheaf L` into
`downsetPresheaf L ⊗ downsetPresheaf L`. -/
def downsetAddSubIncl (L : Type u) [ResourceLattice L] :
    downsetAddSubpresheaf L ⟶ downsetPresheaf L ⊗ downsetPresheaf L where
  app (r : L) := ↾fun (p : (downsetAddSubpresheaf L).obj r) => p.1
  naturality _ _ _ := by
    ext p
    rfl

/-- Componentwise action of `downsetAddSubIncl`. -/
theorem downsetAddSubIncl_app_apply {L : Type u} [ResourceLattice L] (r : L)
    (p : { q : { a : L // a ≤ r } × { b : L // b ≤ r } // q.1.1 + q.2.1 ≤ r }) :
    (downsetAddSubIncl L).app r p = p.1 :=
  rfl

/-- The inclusion `downsetAddSubIncl L` is a monomorphism in `L ⥤ Type u`. -/
theorem downsetAddSubIncl_mono (L : Type u) [ResourceLattice L] :
    Mono (downsetAddSubIncl L) where
  right_cancellation {G} g h eq := by
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply Subtype.ext
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app eq r) x
    change (g.app r x).1 = (h.app r x).1 at hcomp
    exact hcomp

/-- Natural addition transformation `downsetAddSubpresheaf L ⟶ downsetPresheaf L` defined on the
subpresheaf of pairs `(a, b)` whose sum `a + b` fits within the budget `r`. -/
def downsetAddOnSub (L : Type u) [ResourceLattice L] :
    downsetAddSubpresheaf L ⟶ downsetPresheaf L where
  app (r : L) := ↾fun (p : (downsetAddSubpresheaf L).obj r) => ⟨p.1.1.1 + p.1.2.1, p.2⟩
  naturality _ _ _ := by
    ext p
    rfl

/-- Componentwise value of `downsetAddOnSub`. -/
theorem downsetAddOnSub_app_apply {L : Type u} [ResourceLattice L] (r : L)
    (p : { q : { a : L // a ≤ r } × { b : L // b ≤ r } // q.1.1 + q.2.1 ≤ r }) :
    ((downsetAddOnSub L).app r p).1 = p.1.1.1 + p.1.2.1 :=
  rfl

/-- Compatibility between `downsetAddOnSub` and `constAddNat` along `downsetToConst`. -/
theorem downsetAddOnSub_comp_downsetToConst (L : Type u) [ResourceLattice L] :
    downsetAddOnSub L ≫ downsetToConst L =
      downsetAddSubIncl L ≫ (downsetToConst L ⊗ₘ downsetToConst L) ≫ constAddNat L := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
  rfl

end PresheafToposAndInternalLattice

section SyntacticTypePresheaf

/-- Syntactic type interpretation `⟦A⟧ : L ⥤ Type u` sending each budget `r` to the set of
closed values `v : Term L` with certified bound `b ≤ r` and derivation `∅ ⊢_{r; b} v : A`, and
acting on `r₁ ≤ r₂` via budget parametricity (`hasType_rebudget`) and `b ≤ r₁ ≤ r₂`. -/
def synTypePresheaf {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : Ty L) :
    L ⥤ Type u where
  obj r := { p : Term L × L // IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 A }
  map {_ _} f :=
    ↾fun x => ⟨x.1, x.2.1, x.2.2.1.trans f.le, hasType_rebudget x.2.2.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- Object evaluation of `synTypePresheaf`. -/
theorem synTypePresheaf_obj {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : Ty L)
    (r : L) :
    (synTypePresheaf δ A).obj r =
      { p : Term L × L // IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 A } :=
  rfl

/-- Underlying `(value, bound)` pair after applying a transition map of `synTypePresheaf`. -/
@[simp]
theorem synTypePresheaf_map_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (A : Ty L) {r₁ r₂ : L} (f : r₁ ⟶ r₂)
    (x : { p : Term L × L // IsValue p.1 ∧ p.2 ≤ r₁ ∧ HasType δ [] r₁ p.2 p.1 A }) :
    ((synTypePresheaf δ A).map f x).1 = x.1 :=
  rfl

/-- Natural transformation `cost : ⟦A⟧ ⟶ L` projecting each semantic element `(v, b)` to its
certified bound `b ≤ r` in the downset presheaf. -/
def synCostNat {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : Ty L) :
    synTypePresheaf δ A ⟶ downsetPresheaf L where
  app (r : L) := ↾fun (x : (synTypePresheaf δ A).obj r) => ⟨x.1.2, x.2.2.1⟩
  naturality _ _ _ := by
    ext x
    rfl

/-- Componentwise value of `synCostNat`. -/
@[simp]
theorem synCostNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : Ty L)
    (r : L) (x : { p : Term L × L // IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 A }) :
    ((synCostNat δ A).app r x).1 = x.1.2 :=
  rfl

/-- Explicit naturality square for `synCostNat` along any inequality `r₁ ≤ r₂`. -/
theorem synCostNat_naturality {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : Ty L)
    {r₁ r₂ : L} (h : r₁ ≤ r₂) :
    (synTypePresheaf δ A).map (homOfLE h) ≫ (synCostNat δ A).app r₂ =
      (synCostNat δ A).app r₁ ≫ (downsetPresheaf L).map (homOfLE h) :=
  (synCostNat δ A).naturality (homOfLE h)

/-- Elementwise naturality of `synCostNat` along any inequality `r₁ ≤ r₂`. -/
theorem synCostNat_naturality_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (A : Ty L) {r₁ r₂ : L} (h : r₁ ≤ r₂) (x : (synTypePresheaf δ A).obj r₁) :
    (synCostNat δ A).app r₂ ((synTypePresheaf δ A).map (homOfLE h) x) =
      (downsetPresheaf L).map (homOfLE h) ((synCostNat δ A).app r₁ x) :=
  ConcreteCategory.congr_hom (synCostNat_naturality δ A h) x

/-- Reification map extracting the underlying syntactic value `v` from an element `(v, b)` of
`synTypePresheaf δ A` at budget `r`. -/
def synReify {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : Ty L} {r : L}
    (x : (synTypePresheaf δ A).obj r) : Term L :=
  x.1.1

/-- Unfolding lemma for `synReify`. -/
theorem synReify_def {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : Ty L} {r : L}
    (x : (synTypePresheaf δ A).obj r) :
    synReify x = x.1.1 :=
  rfl

/-- Reification is invariant under transition maps of `synTypePresheaf`. -/
@[simp]
theorem synReify_map {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : Ty L}
    {r₁ r₂ : L} (f : r₁ ⟶ r₂) (x : (synTypePresheaf δ A).obj r₁) :
    synReify ((synTypePresheaf δ A).map f x) = synReify x :=
  rfl

/-- Canonical forms via reification for any element `x = (v, b)` of `(synTypePresheaf δ A).obj r`:
(1) `∅ ⊢_{r; b} synReify x : A`, (2) `synReify x = v`, and (3) `v ⇓ v ▷ ⊥`. -/
theorem synCanonical_forms {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : Ty L} {r : L} (x : (synTypePresheaf δ A).obj r) :
    HasType δ [] r x.1.2 (synReify x) A ∧
      synReify x = x.1.1 ∧
      Eval δ x.1.1 x.1.1 ⊥ :=
  ⟨x.2.2.2, rfl, .val x.2.1⟩

/-- Budget-checked version of `synCanonical_forms` recording `HasTypeWithin δ [] r x.1.2`. -/
theorem synCanonical_forms_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : Ty L} {r : L} (x : (synTypePresheaf δ A).obj r) :
    HasTypeWithin δ [] r x.1.2 (synReify x) A ∧
      synReify x = x.1.1 ∧
      Eval δ x.1.1 x.1.1 ⊥ :=
  ⟨(hasTypeWithin_iff).mpr ⟨x.2.2.2, x.2.2.1⟩, rfl, .val x.2.1⟩

/-- Every reified element of `synTypePresheaf δ A` satisfies Tait value reducibility
`RedVal δ A`. -/
theorem synReify_redVal {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : Ty L} {r : L} (x : (synTypePresheaf δ A).obj r) :
    RedVal δ A (synReify x) := by
  have hred : Red δ A (substEnv Term.var x.1.1) :=
    fundamental_reducible x.2.2.2 (substRed_nil δ Term.var)
  rw [substEnv_id, red_iff] at hred
  obtain ⟨v, _, hev, hv⟩ := hred
  obtain ⟨rfl, _⟩ := eval_of_isValue x.2.1 hev
  exact hv

/-- Characterization of `(synTypePresheaf δ .bool).obj r`: its pairs `(v, b)` are precisely
`(.tt, ⊥)` and `(.ff, ⊥)`. -/
theorem synTypePresheaf_bool_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (p : Term L × L) :
    (IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 .bool) ↔
      (p.1 = .tt ∨ p.1 = .ff) ∧ p.2 = ⊥ := by
  rcases p with ⟨v, b⟩
  dsimp only
  constructor
  · rintro ⟨hv, _, ht⟩
    have hb : b = ⊥ := hasType_isValue_bound_eq_bot_of_isFirstOrder hv .bool ht
    cases hv with
    | tt => exact ⟨Or.inl rfl, hb⟩
    | ff => exact ⟨Or.inr rfl, hb⟩
    | natLit => cases (hasType_natLit_inv ht).1
    | lam =>
        obtain ⟨_, hEq, _⟩ := hasType_lam_inv ht
        cases hEq
    | pair =>
        obtain ⟨_, _, _, _, hEq, _⟩ := hasType_pair_inv ht
        cases hEq
    | box =>
        obtain ⟨_, _, hEq, _⟩ := hasType_box_inv ht
        cases hEq
  · rintro ⟨htf, hb⟩
    rw [hb]
    rcases htf with rfl | rfl
    · exact ⟨.tt, bot_le, .tt⟩
    · exact ⟨.ff, bot_le, .ff⟩

/-- Characterization of `(synTypePresheaf δ .nat).obj r`: its pairs `(v, b)` are precisely
`(.natLit n, ⊥)` for `n : ℕ`. -/
theorem synTypePresheaf_nat_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (p : Term L × L) :
    (IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 .nat) ↔
      (∃ n : ℕ, p.1 = .natLit n) ∧ p.2 = ⊥ := by
  rcases p with ⟨v, b⟩
  dsimp only
  constructor
  · rintro ⟨hv, _, ht⟩
    have hb : b = ⊥ := hasType_isValue_bound_eq_bot_of_isFirstOrder hv .nat ht
    cases hv with
    | natLit n => exact ⟨⟨n, rfl⟩, hb⟩
    | tt => cases (hasType_tt_inv ht).1
    | ff => cases (hasType_ff_inv ht).1
    | lam =>
        obtain ⟨_, hEq, _⟩ := hasType_lam_inv ht
        cases hEq
    | pair =>
        obtain ⟨_, _, _, _, hEq, _⟩ := hasType_pair_inv ht
        cases hEq
    | box =>
        obtain ⟨_, _, hEq, _⟩ := hasType_box_inv ht
        cases hEq
  · rintro ⟨⟨n, rfl⟩, hb⟩
    rw [hb]
    exact ⟨.natLit n, bot_le, .natLit n⟩

/-- Characterization of `(synTypePresheaf δ (.prod A B)).obj r` as pairs `(.pair v₁ v₂, b₁ + b₂)`
built from elements `(v₁, b₁) ∈ synTypePresheaf δ A` and `(v₂, b₂) ∈ synTypePresheaf δ B` whose
sum satisfies `b₁ + b₂ ≤ r`. -/
theorem synTypePresheaf_prod_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (A B : Ty L) (p : Term L × L) :
    (IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 (.prod A B)) ↔
      ∃ (x : (synTypePresheaf δ A).obj r) (y : (synTypePresheaf δ B).obj r),
        p = (.pair x.1.1 y.1.1, x.1.2 + y.1.2) ∧ x.1.2 + y.1.2 ≤ r := by
  rcases p with ⟨v, b⟩
  dsimp only
  constructor
  · rintro ⟨hv, hle, ht⟩
    cases hv with
    | tt => cases (hasType_tt_inv ht).1
    | ff => cases (hasType_ff_inv ht).1
    | natLit => cases (hasType_natLit_inv ht).1
    | lam =>
        obtain ⟨_, hEq, _⟩ := hasType_lam_inv ht
        cases hEq
    | box =>
        obtain ⟨_, _, hEq, _⟩ := hasType_box_inv ht
        cases hEq
    | pair hv₁ hv₂ =>
        obtain ⟨A', B', b₁, b₂, hEq, hb, ht₁, ht₂⟩ := hasType_pair_inv ht
        cases hEq
        have hle' : b₁ + b₂ ≤ r := hb ▸ hle
        have hb₁ : b₁ ≤ r := (le_add_right_of_resourceLattice b₁ b₂).trans hle'
        have hb₂ : b₂ ≤ r := (le_add_left_of_resourceLattice b₁ b₂).trans hle'
        refine ⟨⟨(_, b₁), hv₁, hb₁, ht₁⟩, ⟨(_, b₂), hv₂, hb₂, ht₂⟩, ?_, hle'⟩
        exact Prod.ext rfl hb
  · rintro ⟨x, y, hp, hsum⟩
    cases hp
    exact ⟨.pair x.2.1 y.2.1, hsum, .pair x.2.2.2 y.2.2.2⟩

/-- Monotonicity of the graded box modality lifted to a natural transformation on
`synTypePresheaf` whenever `s₁ ≤ s₂`. -/
def synBoxMonotoneNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {s₁ s₂ : L} (A : Ty L) (hs : s₁ ≤ s₂) :
    synTypePresheaf δ (.box s₁ A) ⟶ synTypePresheaf δ (.box s₂ A) where
  app (r : L) :=
    ↾fun (x : (synTypePresheaf δ (.box s₁ A)).obj r) => ⟨x.1, x.2.1, x.2.2.1, .monotone x.2.2.2 hs⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- Componentwise action of `synBoxMonotoneNat` preserves the underlying `(value, bound)` pair. -/
@[simp]
theorem synBoxMonotoneNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {s₁ s₂ : L} (A : Ty L) (hs : s₁ ≤ s₂) (r : L)
    (x : { p : Term L × L // IsValue p.1 ∧ p.2 ≤ r ∧ HasType δ [] r p.2 p.1 (.box s₁ A) }) :
    ((synBoxMonotoneNat δ A hs).app r x).1 = x.1 :=
  rfl

end SyntacticTypePresheaf

section Section44Counterexamples

private theorem timeCostParams_appCost : timeCostParams.appCost = 1 := rfl

private theorem timeCostParams_ifCost : timeCostParams.ifCost = 1 := rfl

/-- Formalization of the paper's arrow interpretation `⟦A → B⟧(r)`: pairs
`(λ x : A. t, b_{\mathrm{body}})` typed at `A → B` with bound `b_{\mathrm{body}}` such that for
every `r_a` and every `(v, b_a) ∈ (synTypePresheaf δ A).obj r_a`, there exist `r_b`,
`(w, b_b) ∈ (synTypePresheaf δ B).obj r_b`, and evaluation cost `k_b` with `t[x := v] ⇓ w ▷ k_b`,
`k_b ≤ b_b`, and `b_a + b_b + δ_{\mathrm{app}} ≤ r`. -/
def PaperFuncInterp {L : Type u} [ResourceLattice L] (δ : CostParams L) (r : L)
    (A B : Ty L) (p : Term L × L) : Prop :=
  ∃ body, p.1 = .lam A body ∧
    HasType δ [] r p.2 (.lam A body) (.arr A B) ∧
    ∀ (r_a : L) (va : (synTypePresheaf δ A).obj r_a),
      ∃ (r_b : L) (wb : (synTypePresheaf δ B).obj r_b) (kb : L),
        Eval δ (subst0 va.1.1 body) wb.1.1 kb ∧
          kb ≤ wb.1.2 ∧
          va.1.2 + wb.1.2 + δ.appCost ≤ r

/-- Unfolding lemma for `PaperFuncInterp`. -/
theorem paperFuncInterp_def {L : Type u} [ResourceLattice L] (δ : CostParams L) (r : L)
    (A B : Ty L) (p : Term L × L) :
    PaperFuncInterp δ r A B p =
      (∃ body, p.1 = .lam A body ∧
        HasType δ [] r p.2 (.lam A body) (.arr A B) ∧
        ∀ (r_a : L) (va : (synTypePresheaf δ A).obj r_a),
          ∃ (r_b : L) (wb : (synTypePresheaf δ B).obj r_b) (kb : L),
            Eval δ (subst0 va.1.1 body) wb.1.1 kb ∧
              kb ≤ wb.1.2 ∧
              va.1.2 + wb.1.2 + δ.appCost ≤ r) :=
  rfl

/-- Characterization of `PaperFuncInterp`. -/
@[simp]
theorem paperFuncInterp_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) (r : L)
    (A B : Ty L) (p : Term L × L) :
    PaperFuncInterp δ r A B p ↔
      ∃ body, p.1 = .lam A body ∧
        HasType δ [] r p.2 (.lam A body) (.arr A B) ∧
        ∀ (r_a : L) (va : (synTypePresheaf δ A).obj r_a),
          ∃ (r_b : L) (wb : (synTypePresheaf δ B).obj r_b) (kb : L),
            Eval δ (subst0 va.1.1 body) wb.1.1 kb ∧
              kb ≤ wb.1.2 ∧
              va.1.2 + wb.1.2 + δ.appCost ≤ r :=
  Iff.rfl

private def iterIte : ℕ → Term ℕ
  | 0 => .var 0
  | n + 1 => .ite (iterIte n) .tt .ff

private theorem hasType_iterIte (r : ℕ) (n : ℕ) :
    HasType timeCostParams [.bool] r n (iterIte n) .bool := by
  induction n with
  | zero =>
      simpa [iterIte, nat_bot_eq_zero] using
        (HasType.var (δ := timeCostParams) (Γ := [.bool]) (r := r) (idx := 0) (A := .bool) rfl)
  | succ m ih =>
      have hite := HasType.ite ih (.tt (δ := timeCostParams)) (.ff (δ := timeCostParams))
      simpa [iterIte, timeCostParams_ifCost, nat_bot_eq_zero] using hite

/-- Counterexample showing `PaperFuncInterp` makes `⟦(Bool → Bool) → Bool⟧(r)` empty for every
budget `r : ℕ` under `timeCostParams`: an argument `λ x : Bool. iterIte (r + 1)` inhabits
`(synTypePresheaf timeCostParams (.arr .bool .bool)).obj (r + 1)` with latent bound `r + 1`,
refuting `va.1.2 + wb.1.2 + timeCostParams.appCost ≤ r`. -/
theorem counterexample_function_interp_empty :
    ∀ r : ℕ, ∀ p : Term ℕ × ℕ,
      ¬ PaperFuncInterp timeCostParams r (.arr .bool .bool) .bool p := by
  intro r p hp
  rw [paperFuncInterp_iff] at hp
  obtain ⟨_, _, _, hspec⟩ := hp
  let vaTerm : Term ℕ := .lam .bool (iterIte (r + 1))
  have hvaType :
      HasType timeCostParams [] (r + 1) (r + 1) vaTerm (.arr .bool .bool) :=
    .lam (hasType_iterIte (r + 1) (r + 1))
  let va : (synTypePresheaf timeCostParams (.arr .bool .bool)).obj (r + 1) :=
    ⟨(vaTerm, r + 1), .lam _ _, le_rfl, hvaType⟩
  obtain ⟨_, _, _, _, _, hbd⟩ := hspec (r + 1) va
  dsimp [va] at hbd
  rw [timeCostParams_appCost] at hbd
  omega

/-- Counterexample showing `λ x : Bool. if x then tt else ff` with bound `1` fails
`PaperFuncInterp` at budget `r = 1`: applying it to `(.tt, 0)` evaluates with cost `kb = 1`,
whereas any `(w, b_b)` in `(synTypePresheaf timeCostParams .bool).obj r_b` has `b_b = 0`, refuting
`kb ≤ b_b`. -/
theorem counterexample_function_interp_lam :
    ¬ PaperFuncInterp timeCostParams 1 .bool .bool
        (.lam .bool (.ite (.var 0) .tt .ff), 1) := by
  intro hp
  rw [paperFuncInterp_iff] at hp
  obtain ⟨body, hEq, _, hspec⟩ := hp
  cases hEq
  let va : (synTypePresheaf timeCostParams .bool).obj 0 :=
    ⟨(.tt, 0), .tt, le_rfl, by simpa [nat_bot_eq_zero] using (HasType.tt (δ := timeCostParams))⟩
  obtain ⟨r_b, wb, kb, heval, hkb, _⟩ := hspec 0 va
  have hsub :
      Eval timeCostParams (subst0 (.tt : Term ℕ) (.ite (.var 0) .tt .ff)) .tt 1 := by
    simp only [subst0_def, subst_ite, subst_var, Nat.not_lt_zero, ↓reduceIte, shift_zero,
      subst_tt, subst_ff]
    simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
      (Eval.iteT (δ := timeCostParams) (.val .tt) (.val .tt))
  obtain ⟨_, rfl⟩ := determinism heval hsub
  have hbot : wb.1.2 = ⊥ :=
    hasType_isValue_bound_eq_bot_of_isFirstOrder wb.2.1 .bool wb.2.2.2
  rw [nat_bot_eq_zero] at hbot
  omega

/-- Combined counterexample to the paper's semantic soundness claim on lambda abstractions under
`PaperFuncInterp`: `v = λ x : Bool. if x then tt else ff` is well-typed within budget `1` with
bound `1` and evaluates to itself with cost `0`, yet `(v, 1)` does not satisfy
`PaperFuncInterp timeCostParams 1 .bool .bool`. -/
theorem counterexample_semantic_soundness_lam :
    let v : Term ℕ := .lam .bool (.ite (.var 0) .tt .ff)
    HasTypeWithin timeCostParams [] 1 1 v (.arr .bool .bool) ∧
      Eval timeCostParams v v 0 ∧
      ¬ PaperFuncInterp timeCostParams 1 .bool .bool (v, 1) := by
  intro v
  have hbody : HasType timeCostParams [.bool] 1 1 (.ite (.var 0) .tt .ff) .bool := by
    simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
      (HasType.ite (δ := timeCostParams) (Γ := [.bool]) (r := 1) (.var rfl) .tt .ff)
  refine ⟨(hasTypeWithin_iff).mpr ⟨.lam hbody, le_rfl⟩, ?_, counterexample_function_interp_lam⟩
  simpa [nat_bot_eq_zero] using
    (Eval.val (δ := timeCostParams) (.lam .bool (.ite (.var 0) .tt .ff)))

/-- Counterexample to the paper's semantic soundness claim for graded box types on the raw
calculus: `t = if tt then box_0(tt) else box_0(ff)` has `HasType timeCostParams [] 10 1 t
(□_0 Bool)` and `Eval timeCostParams t (box_0(tt)) 1`, yet `¬ (1 ≤ 0)`, violating the grade side
condition `b ≤ s` on `⟦□_0 Bool⟧(1)`. -/
theorem counterexample_semantic_soundness_box :
    let t : Term ℕ := .ite .tt (.box 0 .tt) (.box 0 .ff)
    HasType timeCostParams [] 10 1 t (.box 0 .bool) ∧
      Eval timeCostParams t (.box 0 .tt) 1 ∧
      ¬ ((1 : ℕ) ≤ 0) := by
  intro t
  have hboxT : HasType timeCostParams [] 10 0 (.box 0 .tt) (.box 0 .bool) := by
    simpa [nat_bot_eq_zero] using
      (HasType.box (δ := timeCostParams) (Γ := []) (r := 10) .tt (le_refl 0))
  have hboxF : HasType timeCostParams [] 10 0 (.box 0 .ff) (.box 0 .bool) := by
    simpa [nat_bot_eq_zero] using
      (HasType.box (δ := timeCostParams) (Γ := []) (r := 10) .ff (le_refl 0))
  have ht : HasType timeCostParams [] 10 1 t (.box 0 .bool) := by
    simpa [t, timeCostParams_ifCost, nat_bot_eq_zero] using
      (HasType.ite (δ := timeCostParams) (Γ := []) (r := 10) .tt hboxT hboxF)
  have hev : Eval timeCostParams t (.box 0 .tt) 1 := by
    simpa [t, timeCostParams_ifCost, nat_bot_eq_zero] using
      (Eval.iteT (δ := timeCostParams) (.val .tt) (.val (.box 0 .tt)))
  exact ⟨ht, hev, by decide⟩

end Section44Counterexamples

end Papers.arxiv_2512_06952
