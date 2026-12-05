module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12523.BoxedAtomNF

/-!
# Existential Pull-Out and Prenex Normal Form of Simple Antecedents (Section 4.2, Step 4)

This module formalizes Step 4 of Section 4.2 ("Pulling-out Existential Quantifiers") of
*Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence* (`arXiv:2503.12523v1`),
extracting the prenex conjunction `REL ∧ AT ∧ BOXED` and existentially quantified bound variables
`z₁, …, zᵣ` from any `⊥`-free simple Sahlqvist antecedent `SortedFormula s`.

## Main declarations

- `Papers.arxiv_2503_12523.RootVar`, `evalRootNode`, `bvarInl`, `bvarInr`, `bvarSplitLeft`,
  `bvarSplitRight`: single free-variable representation and bound-variable context splitting.
- `Papers.arxiv_2503_12523.RelAtom`, `AtAtom`, `BoxedAtom`, `SimpleAntNF`,
  `extractSimpleAntNF`, `extractSimpleAntNF_sound`:
  computable extraction of `(z₁...zᵣ, REL, AT, BOXED)` from a `⊥`-free simple antecedent and full
  semantic adequacy.
- `Papers.arxiv_2503_12523.InequalitySystem.step4Body`, `InequalitySystem.step4Formula`,
  `InequalitySystem.realize_step4Formula_iff`,
  `InequalitySystem.realize_step4Formula_iff_guardedSO`:
  syntactic prenex Step 4 formula `\eqref{step1-modified so}` and equivalence with the guarded
  second-order translation (`\eqref{guarded}`).

## Source correspondence

- `main.tex`: Section `\label{reduction structure section}`
  (Step 4), Section `\label{box and diamond section}` (Pulling-out Existential Quantifiers,
  Equation `\eqref{step1-modified so}`), Section `\label{negation section}`, and Section
  `\label{implication section}` (`⊙`, `▷` in simple antecedents).

## Formalization Notes

None in the definitions and results of this module.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section BVarAppendAndRootVar

/-- Single free root variable `u` of sort `s₀` for `SimpleAntNF s₀`. -/
inductive RootVar (s₀ : FrameSort) : FrameSort → Type
  | root : RootVar s₀ s₀

/-- Evaluate `RootVar s₀` at `w : Z s₀`. -/
def RootVar.eval {Z : FrameSort → Type*} {s₀ : FrameSort} (w : Z s₀) :
    ∀ s : FrameSort, RootVar s₀ s → Z s
  | _, .root => w

/-- Evaluate a `RootVar s₀ t ⊕ BVar Γ t` node under `(w, ds)`. -/
def evalRootNode {Z : FrameSort → Type*} {s₀ : FrameSort} {Γ : List FrameSort}
    (w : Z s₀) (ds : ∀ ⦃t⦄, BVar Γ t → Z t) {t : FrameSort}
    (u : RootVar s₀ t ⊕ BVar Γ t) : Z t :=
  Sum.elim (RootVar.eval w t) (@ds t) u

/-- Left injection `BVar A t → BVar (A ++ B) t`. -/
def bvarInl {S : Type*} : ∀ (A B : List S) {t : S}, BVar A t → BVar (A ++ B) t
  | [], _, _, v => nomatch v
  | _ :: _, _, _, .zero => .zero
  | _ :: A, B, _, .succ v => .succ (bvarInl A B v)

/-- Right injection `BVar B t → BVar (A ++ B) t`. -/
abbrev bvarInr {S : Type*} (A B : List S) {t : S} (v : BVar B t) : BVar (A ++ B) t :=
  bvarAppendPrefix A v

/-- Left restriction of a valuation on `BVar (A ++ B)` to `BVar A`. -/
def bvarSplitLeft {S : Type*} {M : S → Sort*} (A B : List S)
    (ds : ∀ ⦃t⦄, BVar (A ++ B) t → M t) : ∀ ⦃t⦄, BVar A t → M t :=
  fun _ v ↦ ds (bvarInl A B v)

/-- Right restriction of a valuation on `BVar (A ++ B)` to `BVar B`. -/
def bvarSplitRight {S : Type*} {M : S → Sort*} (A B : List S)
    (ds : ∀ ⦃t⦄, BVar (A ++ B) t → M t) : ∀ ⦃t⦄, BVar B t → M t :=
  fun _ v ↦ ds (bvarInr A B v)

lemma bvarConcat_bvarInl {S : Type*} {M : S → Sort*} :
    ∀ (A B : List S) (dsA : ∀ ⦃t⦄, BVar A t → M t) (dsB : ∀ ⦃t⦄, BVar B t → M t)
      {t : S} (v : BVar A t),
      bvarConcat dsA dsB (bvarInl A B v) = dsA v
  | [], _, _, _, _, v => nomatch v
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: A, B, dsA, dsB, _, .succ v =>
    bvarConcat_bvarInl A B (fun _ w ↦ dsA (.succ w)) dsB v

lemma bvarConcat_bvarInr {S : Type*} {M : S → Sort*} (A B : List S)
    (dsA : ∀ ⦃t⦄, BVar A t → M t) (dsB : ∀ ⦃t⦄, BVar B t → M t)
    {t : S} (v : BVar B t) :
    bvarConcat dsA dsB (bvarInr A B v) = dsB v :=
  bvarConcat_appendPrefix A dsA dsB v

end BVarAppendAndRootVar

section SimpleAntecedentNormalForm

universe u

/-- Relational atomic conjunct appearing in `REL` of `\eqref{step1-modified so}`. -/
inductive RelAtom (s₀ : FrameSort) (Γ : List FrameSort) : Type
  | rDia (u v : RootVar s₀ .one ⊕ BVar Γ .one) : RelAtom s₀ Γ
  | r111 (tu tz tx : RootVar s₀ .one ⊕ BVar Γ .one) : RelAtom s₀ Γ
  | rBox (u v : RootVar s₀ .dual ⊕ BVar Γ .dual) : RelAtom s₀ Γ
  | rNeg (u : RootVar s₀ .dual ⊕ BVar Γ .dual) (v : RootVar s₀ .one ⊕ BVar Γ .one) :
      RelAtom s₀ Γ
  | tImp (ty : RootVar s₀ .dual ⊕ BVar Γ .dual) (tx : RootVar s₀ .one ⊕ BVar Γ .one)
      (tv : RootVar s₀ .dual ⊕ BVar Γ .dual) : RelAtom s₀ Γ

/-- Rename nodes in a `RelAtom`. -/
def RelAtom.mapNodes {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t) :
    RelAtom s₁ Δ → RelAtom s₀ Ω
  | .rDia u v => .rDia (g u) (g v)
  | .r111 tu tz tx => .r111 (g tu) (g tz) (g tx)
  | .rBox u v => .rBox (g u) (g v)
  | .rNeg u v => .rNeg (g u) (g v)
  | .tImp ty tx tv => .tImp (g ty) (g tx) (g tv)

/-- Pure `frameLang` formula corresponding to a `RelAtom`. -/
def RelAtom.toFormula {s₀ : FrameSort} {Γ : List FrameSort} :
    RelAtom s₀ Γ → frameLang.MSBoundedFormula (RootVar s₀) Γ
  | .rDia u v => relRDiaFormula (.var u) (.var v)
  | .r111 tu tz tx => r111Formula (.var tu) (.var tz) (.var tx)
  | .rBox u v => relRBoxFormula (.var u) (.var v)
  | .rNeg u v => relRNegFormula (.var u) (.var v)
  | .tImp ty tx tv => relTImpFormula (.var ty) (.var tx) (.var tv)

/-- Semantic truth condition for a `RelAtom` on a frame `F`. -/
def RelAtom.Holds {s₀ : FrameSort} {Γ : List FrameSort} (F : SortedFrame.{u})
    (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar Γ t → F.carrier t) : RelAtom s₀ Γ → Prop
  | .rDia u v => F.RDia (evalRootNode w ds u) (evalRootNode w ds v)
  | .r111 tu tz tx =>
    F.R111 (evalRootNode w ds tu) (evalRootNode w ds tz) (evalRootNode w ds tx)
  | .rBox u v => F.RBox (evalRootNode w ds u) (evalRootNode w ds v)
  | .rNeg u v => F.RNeg (evalRootNode w ds u) (evalRootNode w ds v)
  | .tImp ty tx tv =>
    F.TImp (evalRootNode w ds ty) (evalRootNode w ds tx) (evalRootNode w ds tv)

lemma RelAtom.realize_toFormula_iff {s₀ : FrameSort} {Γ : List FrameSort}
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar Γ t → F.carrier t)
    (r : RelAtom s₀ Γ) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        r.toFormula (RootVar.eval w) ds ↔ r.Holds F w ds := by
  cases r with
  | rDia u v => exact realize_relRDiaFormula (.var u) (.var v)
  | r111 tu tz tx => exact realize_r111Formula (.var tu) (.var tz) (.var tx)
  | rBox u v => exact realize_relRBoxFormula (.var u) (.var v)
  | rNeg u v => exact realize_relRNegFormula (.var u) (.var v)
  | tImp ty tx tv => exact realize_relTImpFormula (.var ty) (.var tx) (.var tv)

lemma RelAtom.holds_mapNodes_iff {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    (F : SortedFrame.{u}) (w₁ : F.carrier s₁) (ds₁ : ∀ ⦃t⦄, BVar Δ t → F.carrier t)
    (w₀ : F.carrier s₀) (ds₀ : ∀ ⦃t⦄, BVar Ω t → F.carrier t)
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t)
    (hg : ∀ ⦃t⦄ (u : RootVar s₁ t ⊕ BVar Δ t),
      evalRootNode w₀ ds₀ (g u) = evalRootNode w₁ ds₁ u)
    (r : RelAtom s₁ Δ) :
    (r.mapNodes g).Holds F w₀ ds₀ ↔ r.Holds F w₁ ds₁ := by
  cases r <;> simp only [RelAtom.mapNodes, RelAtom.Holds, hg]

/-- Atomic proposition conjunct `Pᵢ(u)` / `P^i(v)` in `AT` of `\eqref{step1-modified so}`. -/
structure AtAtom (s₀ : FrameSort) (Γ : List FrameSort) where
  /-- Sort of the propositional variable (`1` or `∂`). -/
  sort : FrameSort
  /-- Index of the propositional variable. -/
  varIdx : ℕ
  /-- Node variable (root or bound) where the atom holds. -/
  node : RootVar s₀ sort ⊕ BVar Γ sort

/-- Rename nodes in an `AtAtom`. -/
def AtAtom.mapNodes {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t)
    (a : AtAtom s₁ Δ) : AtAtom s₀ Ω :=
  ⟨a.sort, a.varIdx, g a.node⟩

/-- `modelLang` formula `P(u)` for an `AtAtom`. -/
def AtAtom.toFormula {s₀ : FrameSort} {Γ : List FrameSort} (a : AtAtom s₀ Γ) :
    modelLang.MSBoundedFormula (RootVar s₀) Γ :=
  .rel (propToModelLHom.onRelation (.prop a.sort a.varIdx)) (term1 (.var a.node))

/-- Semantic truth condition for an `AtAtom` in a `SortedModel`. -/
def AtAtom.Holds {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (M : SortedModel F) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar Γ t → F.carrier t)
    (a : AtAtom s₀ Γ) : Prop :=
  evalRootNode w ds a.node ∈ M.valAt a.sort a.varIdx

lemma AtAtom.realize_toFormula_iff {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (M : SortedModel F) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar Γ t → F.carrier t)
    (a : AtAtom s₀ Γ) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        a.toFormula (RootVar.eval w) ds ↔ a.Holds M w ds := Iff.rfl

lemma AtAtom.holds_mapNodes_iff {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    {F : SortedFrame.{u}} (M : SortedModel F)
    (w₁ : F.carrier s₁) (ds₁ : ∀ ⦃t⦄, BVar Δ t → F.carrier t)
    (w₀ : F.carrier s₀) (ds₀ : ∀ ⦃t⦄, BVar Ω t → F.carrier t)
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t)
    (hg : ∀ ⦃t⦄ (u : RootVar s₁ t ⊕ BVar Δ t),
      evalRootNode w₀ ds₀ (g u) = evalRootNode w₁ ds₁ u)
    (a : AtAtom s₁ Δ) :
    (a.mapNodes g).Holds M w₀ ds₀ ↔ a.Holds M w₁ ds₁ := by
  dsimp only [AtAtom.mapNodes, AtAtom.Holds]
  rw [hg]

/-- Boxed-atom conjunct `∀ z (x R''_* z → P(z))` in `BOXED` of `\eqref{step1-modified so}`. -/
structure BoxedAtom (s₀ : FrameSort) (Γ : List FrameSort) where
  /-- Source sort of the boxed atom. -/
  startSort : FrameSort
  /-- Target sort of the inner propositional variable. -/
  endSort : FrameSort
  /-- Nonempty sequence of box operators wrapping the atom. -/
  chain : NonemptyBoxChain startSort endSort
  /-- Index of the inner propositional variable. -/
  varIdx : ℕ
  /-- Node variable (root or bound) where the boxed atom is evaluated. -/
  node : RootVar s₀ startSort ⊕ BVar Γ startSort

/-- Rename nodes in a `BoxedAtom`. -/
def BoxedAtom.mapNodes {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t)
    (b : BoxedAtom s₁ Δ) : BoxedAtom s₀ Ω :=
  ⟨b.startSort, b.endSort, b.chain, b.varIdx, g b.node⟩

/-- `modelLang` formula `∀ z (c.relFormula node z → P(z))` for a `BoxedAtom`. -/
def BoxedAtom.toFormula {s₀ : FrameSort} {Γ : List FrameSort} (b : BoxedAtom s₀ Γ) :
    modelLang.MSBoundedFormula (RootVar s₀) Γ :=
  let node' := Sum.map id BVar.succ b.node
  (frameToModelLHom.onBoundedFormula (b.chain.relFormula (.var node') (bvar0 b.endSort)) ⟹
    .rel (propToModelLHom.onRelation (.prop b.endSort b.varIdx))
      (term1 (.var (.inr .zero)))).all b.endSort

/-- Semantic truth condition for a `BoxedAtom` in a `SortedModel`. -/
def BoxedAtom.Holds {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (M : SortedModel F) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar Γ t → F.carrier t)
    (b : BoxedAtom s₀ Γ) : Prop :=
  ∀ z : F.carrier b.endSort,
    b.chain.Rel (evalRootNode w ds b.node) z → z ∈ M.valAt b.endSort b.varIdx

lemma BoxedAtom.realize_toFormula_iff {s₀ : FrameSort} {Γ : List FrameSort}
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s₀)
    (ds : ∀ ⦃t⦄, BVar Γ t → F.carrier t) (b : BoxedAtom s₀ Γ) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        b.toFormula (RootVar.eval w) ds ↔ b.Holds M w ds := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [BoxedAtom.toFormula, MSBoundedFormula.realize_all]
  change (∀ z : F.carrier b.endSort, _) ↔ _
  refine forall_congr' fun z ↦ ?_
  rw [MSBoundedFormula.realize_imp, realize_frameToModel, b.chain.realize_relFormula]
  have hn :
      @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun t ↦ Sum.elim (RootVar.eval w t) (fun u ↦ BVar.cons z ds u)) _
          (.var (Sum.map id BVar.succ b.node)) =
        evalRootNode w ds b.node := by
    cases hb : b.node <;> rfl
  rw [hn]
  exact imp_congr_right fun _ ↦ Iff.rfl

lemma BoxedAtom.holds_mapNodes_iff {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    {F : SortedFrame.{u}} (M : SortedModel F)
    (w₁ : F.carrier s₁) (ds₁ : ∀ ⦃t⦄, BVar Δ t → F.carrier t)
    (w₀ : F.carrier s₀) (ds₀ : ∀ ⦃t⦄, BVar Ω t → F.carrier t)
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t)
    (hg : ∀ ⦃t⦄ (u : RootVar s₁ t ⊕ BVar Δ t),
      evalRootNode w₀ ds₀ (g u) = evalRootNode w₁ ds₁ u)
    (b : BoxedAtom s₁ Δ) :
    (b.mapNodes g).Holds M w₀ ds₀ ↔ b.Holds M w₁ ds₁ := by
  dsimp only [BoxedAtom.mapNodes, BoxedAtom.Holds]
  rw [hg]

/-- Prenex decomposition `(vars, rels, ats, boxeds)` of `ST_x(α)` for a `⊥`-free simple
Sahlqvist antecedent `α : SortedFormula s₀` (Step 4, `\eqref{step1-modified so}`). -/
structure SimpleAntNF (s₀ : FrameSort) where
  /-- Existentially quantified world variables `z₁, …, zᵣ` pulled out of `ST_x(α)`. -/
  vars : List FrameSort
  /-- Pure relational conjuncts (`REL`). -/
  rels : List (RelAtom s₀ vars)
  /-- Atomic proposition conjuncts (`AT`). -/
  ats : List (AtAtom s₀ vars)
  /-- Boxed-atom conjuncts (`BOXED`). -/
  boxeds : List (BoxedAtom s₀ vars)

/-- `REL` formula in `frameLang` for a `SimpleAntNF`. -/
def SimpleAntNF.relFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) :
    frameLang.MSBoundedFormula (RootVar s₀) nf.vars :=
  MSBoundedFormula.listInf (nf.rels.map RelAtom.toFormula)

/-- `AT` formula in `modelLang` for a `SimpleAntNF`. -/
def SimpleAntNF.atFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) :
    modelLang.MSBoundedFormula (RootVar s₀) nf.vars :=
  MSBoundedFormula.listInf (nf.ats.map AtAtom.toFormula)

/-- `BOXED` formula in `modelLang` for a `SimpleAntNF`. -/
def SimpleAntNF.boxedFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) :
    modelLang.MSBoundedFormula (RootVar s₀) nf.vars :=
  MSBoundedFormula.listInf (nf.boxeds.map BoxedAtom.toFormula)

/-- Quantifier-body conjunction `REL ∧ AT ∧ BOXED` in `modelLang`. -/
def SimpleAntNF.bodyFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) :
    modelLang.MSBoundedFormula (RootVar s₀) nf.vars :=
  frameToModelLHom.onBoundedFormula nf.relFormula ⊓ (nf.atFormula ⊓ nf.boxedFormula)

/-- Existential prefix `∃ z₁ ... zᵣ (REL ∧ AT ∧ BOXED)` in `modelLang`. -/
def SimpleAntNF.prefixedFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) :
    modelLang.MSFormula (RootVar s₀) :=
  exsClosed nf.vars nf.bodyFormula

/-- Semantic conjunction of all `REL` atoms. -/
def SimpleAntNF.RelsHold {s₀ : FrameSort} (nf : SimpleAntNF s₀) (F : SortedFrame.{u})
    (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) : Prop :=
  ∀ r ∈ nf.rels, r.Holds F w ds

/-- Semantic conjunction of all `AT` atoms. -/
def SimpleAntNF.AtsHold {s₀ : FrameSort} (nf : SimpleAntNF s₀) {F : SortedFrame.{u}}
    (M : SortedModel F) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) : Prop :=
  ∀ a ∈ nf.ats, a.Holds M w ds

/-- Semantic conjunction of all `BOXED` atoms. -/
def SimpleAntNF.BoxedsHold {s₀ : FrameSort} (nf : SimpleAntNF s₀) {F : SortedFrame.{u}}
    (M : SortedModel F) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) : Prop :=
  ∀ b ∈ nf.boxeds, b.Holds M w ds

lemma SimpleAntNF.realize_relFormula_iff {s₀ : FrameSort} (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        nf.relFormula (RootVar.eval w) ds ↔ nf.RelsHold F w ds := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [SimpleAntNF.relFormula, MSBoundedFormula.realize_listInf]
  constructor
  · intro h r hr
    exact (r.realize_toFormula_iff F w ds).mp (h r.toFormula (List.mem_map_of_mem hr))
  · intro h φ hφ
    rw [List.mem_map] at hφ
    rcases hφ with ⟨r, hr, rfl⟩
    exact (r.realize_toFormula_iff F w ds).mpr (h r hr)

lemma SimpleAntNF.realize_atFormula_iff {s₀ : FrameSort} (nf : SimpleAntNF s₀)
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s₀)
    (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        nf.atFormula (RootVar.eval w) ds ↔ nf.AtsHold M w ds := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [SimpleAntNF.atFormula, MSBoundedFormula.realize_listInf]
  constructor
  · intro h a ha
    exact (a.realize_toFormula_iff M w ds).mp (h a.toFormula (List.mem_map_of_mem ha))
  · intro h φ hφ
    rw [List.mem_map] at hφ
    rcases hφ with ⟨a, ha, rfl⟩
    exact (a.realize_toFormula_iff M w ds).mpr (h a ha)

lemma SimpleAntNF.realize_boxedFormula_iff {s₀ : FrameSort} (nf : SimpleAntNF s₀)
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s₀)
    (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        nf.boxedFormula (RootVar.eval w) ds ↔ nf.BoxedsHold M w ds := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [SimpleAntNF.boxedFormula, MSBoundedFormula.realize_listInf]
  constructor
  · intro h b hb
    exact (b.realize_toFormula_iff M w ds).mp (h b.toFormula (List.mem_map_of_mem hb))
  · intro h φ hφ
    rw [List.mem_map] at hφ
    rcases hφ with ⟨b, hb, rfl⟩
    exact (b.realize_toFormula_iff M w ds).mpr (h b hb)

lemma SimpleAntNF.realize_bodyFormula_iff {s₀ : FrameSort} (nf : SimpleAntNF s₀)
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s₀)
    (ds : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        nf.bodyFormula (RootVar.eval w) ds ↔
      nf.RelsHold F w ds ∧ nf.AtsHold M w ds ∧ nf.BoxedsHold M w ds := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [SimpleAntNF.bodyFormula, MSBoundedFormula.realize_inf, MSBoundedFormula.realize_inf,
    realize_frameToModel, nf.realize_relFormula_iff, nf.realize_atFormula_iff,
    nf.realize_boxedFormula_iff]

lemma SimpleAntNF.realize_prefixedFormula_iff {s₀ : FrameSort} (nf : SimpleAntNF s₀)
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s₀) :
    @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
        nf.prefixedFormula (RootVar.eval w) ↔
      ∃ ds : (∀ ⦃t⦄, BVar nf.vars t → F.carrier t),
        nf.RelsHold F w ds ∧ nf.AtsHold M w ds ∧ nf.BoxedsHold M w ds := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [SimpleAntNF.prefixedFormula, realize_exsClosed_iff nf.vars nf.bodyFormula (RootVar.eval w)]
  exact exists_congr fun ds ↦ nf.realize_bodyFormula_iff M w ds

/-- Extract a single-node `SimpleAntNF s` from a boxed-atom formula (or empty NF otherwise). -/
def SimpleAntNF.ofBoxedAtom {s : FrameSort} (φ : SortedFormula s) : SimpleAntNF s :=
  match decomposeBoxedAtom φ with
  | some (.inl i) => ⟨[], [], [⟨s, i, .inl .root⟩], []⟩
  | some (.inr ⟨s_end, c, i⟩) => ⟨[], [], [], [⟨s, s_end, c, i, .inl .root⟩]⟩
  | none => ⟨[], [], [], []⟩

/-- Extract `SimpleAntNF s` (vars `z₁...zᵣ`, `REL`, `AT`, `BOXED`) from any `SortedFormula s`. -/
def extractSimpleAntNF : ∀ {s : FrameSort}, SortedFormula s → SimpleAntNF s
  | _, .top _ => ⟨[], [], [], []⟩
  | s, .inter a b =>
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ := nf₁.vars ++ nf₂.vars
    let g₁ : ∀ ⦃t⦄, RootVar s t ⊕ BVar nf₁.vars t → RootVar s t ⊕ BVar Δ t :=
      fun _ ↦ Sum.map id (bvarInl nf₁.vars nf₂.vars)
    let g₂ : ∀ ⦃t⦄, RootVar s t ⊕ BVar nf₂.vars t → RootVar s t ⊕ BVar Δ t :=
      fun _ ↦ Sum.map id (bvarInr nf₁.vars nf₂.vars)
    ⟨Δ,
      nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂),
      nf₁.ats.map (·.mapNodes g₁) ++ nf₂.ats.map (·.mapNodes g₂),
      nf₁.boxeds.map (·.mapNodes g₁) ++ nf₂.boxeds.map (·.mapNodes g₂)⟩
  | .one, .diaVert a =>
    let nf := extractSimpleAntNF a
    let Δ := nf.vars ++ [FrameSort.one]
    let zNode : RootVar .one .one ⊕ BVar Δ .one :=
      .inr (bvarInr nf.vars ([FrameSort.one]) .zero)
    let g : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => zNode
        | .inr v => .inr (bvarInl nf.vars ([FrameSort.one]) v)
    ⟨Δ, .rDia (.inl .root) zNode :: nf.rels.map (·.mapNodes g),
      nf.ats.map (·.mapNodes g), nf.boxeds.map (·.mapNodes g)⟩
  | .one, .odot a b =>
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ₁₂ := nf₁.vars ++ nf₂.vars
    let tail : List FrameSort := [FrameSort.one, FrameSort.one]
    let Δ := Δ₁₂ ++ tail
    let z₁Node : RootVar .one .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail .zero)
    let z₂Node : RootVar .one .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail (.succ .zero))
    let g₁ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₁.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => z₁Node
        | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v))
    let g₂ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₂.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => z₂Node
        | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v))
    ⟨Δ,
      .r111 (.inl .root) z₁Node z₂Node ::
        (nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂)),
      nf₁.ats.map (·.mapNodes g₁) ++ nf₂.ats.map (·.mapNodes g₂),
      nf₁.boxeds.map (·.mapNodes g₁) ++ nf₂.boxeds.map (·.mapNodes g₂)⟩
  | .dual, .diaMinus b =>
    let nf := extractSimpleAntNF b
    let Δ := nf.vars ++ [FrameSort.dual]
    let zNode : RootVar .dual .dual ⊕ BVar Δ .dual :=
      .inr (bvarInr nf.vars ([FrameSort.dual]) .zero)
    let g : ∀ ⦃t⦄, RootVar .dual t ⊕ BVar nf.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => zNode
        | .inr v => .inr (bvarInl nf.vars ([FrameSort.dual]) v)
    ⟨Δ, .rBox (.inl .root) zNode :: nf.rels.map (·.mapNodes g),
      nf.ats.map (·.mapNodes g), nf.boxeds.map (·.mapNodes g)⟩
  | .dual, .tdown a =>
    let nf := extractSimpleAntNF a
    let Δ := nf.vars ++ [FrameSort.one]
    let zNode : RootVar .dual .one ⊕ BVar Δ .one :=
      .inr (bvarInr nf.vars ([FrameSort.one]) .zero)
    let g : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => zNode
        | .inr v => .inr (bvarInl nf.vars ([FrameSort.one]) v)
    ⟨Δ, .rNeg (.inl .root) zNode :: nf.rels.map (·.mapNodes g),
      nf.ats.map (·.mapNodes g), nf.boxeds.map (·.mapNodes g)⟩
  | .dual, .tright a b =>
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ₁₂ := nf₁.vars ++ nf₂.vars
    let tail : List FrameSort := [FrameSort.one, FrameSort.dual]
    let Δ := Δ₁₂ ++ tail
    let xNode : RootVar .dual .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail .zero)
    let vNode : RootVar .dual .dual ⊕ BVar Δ .dual := .inr (bvarInr Δ₁₂ tail (.succ .zero))
    let g₁ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₁.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => xNode
        | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v))
    let g₂ : ∀ ⦃t⦄, RootVar .dual t ⊕ BVar nf₂.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => vNode
        | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v))
    ⟨Δ,
      .tImp (.inl .root) xNode vNode ::
        (nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂)),
      nf₁.ats.map (·.mapNodes g₁) ++ nf₂.ats.map (·.mapNodes g₂),
      nf₁.boxeds.map (·.mapNodes g₁) ++ nf₂.boxeds.map (·.mapNodes g₂)⟩
  | _, .var s' i => SimpleAntNF.ofBoxedAtom (.var s' i)
  | _, .bboxOne a => SimpleAntNF.ofBoxedAtom (.bboxOne a)
  | _, .boxMinus a => SimpleAntNF.ofBoxedAtom (.boxMinus a)
  | _, .bnegPow b => SimpleAntNF.ofBoxedAtom (.bnegPow b)
  | _, .bboxDual b => SimpleAntNF.ofBoxedAtom (.bboxDual b)
  | _, .boxVert b => SimpleAntNF.ofBoxedAtom (.boxVert b)
  | _, .bot s' => SimpleAntNF.ofBoxedAtom (.bot s')
  | _, .union a b => SimpleAntNF.ofBoxedAtom (.union a b)
  | _, .prime a => SimpleAntNF.ofBoxedAtom (.prime a)
  | _, .impPow a b => SimpleAntNF.ofBoxedAtom (.impPow a b)

private lemma mapNodes_hold_iff {s₁ s₀ : FrameSort} {Ω : List FrameSort}
    {F : SortedFrame.{u}} (M : SortedModel F) (nf : SimpleAntNF s₁)
    (w₁ : F.carrier s₁) (ds₁ : ∀ ⦃t⦄, BVar nf.vars t → F.carrier t)
    (w₀ : F.carrier s₀) (ds₀ : ∀ ⦃t⦄, BVar Ω t → F.carrier t)
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar nf.vars t → RootVar s₀ t ⊕ BVar Ω t)
    (hg : ∀ ⦃t⦄ (u : RootVar s₁ t ⊕ BVar nf.vars t),
      evalRootNode w₀ ds₀ (g u) = evalRootNode w₁ ds₁ u) :
    (∀ r ∈ nf.rels.map (·.mapNodes g), r.Holds F w₀ ds₀) ∧
    (∀ a ∈ nf.ats.map (·.mapNodes g), a.Holds M w₀ ds₀) ∧
    (∀ b ∈ nf.boxeds.map (·.mapNodes g), b.Holds M w₀ ds₀) ↔
    (nf.RelsHold F w₁ ds₁ ∧ nf.AtsHold M w₁ ds₁ ∧ nf.BoxedsHold M w₁ ds₁) := by
  constructor
  · rintro ⟨hr, ha, hb⟩
    exact ⟨fun r hr' ↦ (r.holds_mapNodes_iff F w₁ ds₁ w₀ ds₀ g hg).mp
        (hr _ (List.mem_map_of_mem hr')),
      fun a ha' ↦ (a.holds_mapNodes_iff M w₁ ds₁ w₀ ds₀ g hg).mp
        (ha _ (List.mem_map_of_mem ha')),
      fun b hb' ↦ (b.holds_mapNodes_iff M w₁ ds₁ w₀ ds₀ g hg).mp
        (hb _ (List.mem_map_of_mem hb'))⟩
  · rintro ⟨hr, ha, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r hr'; rw [List.mem_map] at hr'; rcases hr' with ⟨r₀, hr₀, rfl⟩
      exact (r₀.holds_mapNodes_iff F w₁ ds₁ w₀ ds₀ g hg).mpr (hr r₀ hr₀)
    · intro a ha'; rw [List.mem_map] at ha'; rcases ha' with ⟨a₀, ha₀, rfl⟩
      exact (a₀.holds_mapNodes_iff M w₁ ds₁ w₀ ds₀ g hg).mpr (ha a₀ ha₀)
    · intro b hb'; rw [List.mem_map] at hb'; rcases hb' with ⟨b₀, hb₀, rfl⟩
      exact (b₀.holds_mapNodes_iff M w₁ ds₁ w₀ ds₀ g hg).mpr (hb b₀ hb₀)

private lemma ofBoxedAtom_sound {F : SortedFrame.{u}} (M : SortedModel F) {s : FrameSort}
    (φ : SortedFormula s) (hba : φ.isBoxedAtom = true) (w : F.carrier s) :
    (∃ ds : (∀ ⦃t⦄, BVar (SimpleAntNF.ofBoxedAtom φ).vars t → F.carrier t),
      (SimpleAntNF.ofBoxedAtom φ).RelsHold F w ds ∧
      (SimpleAntNF.ofBoxedAtom φ).AtsHold M w ds ∧
      (SimpleAntNF.ofBoxedAtom φ).BoxedsHold M w ds) ↔ w ∈ φ.evalSet M := by
  rcases decomposeBoxedAtom_some_of_isBoxedAtom φ hba with ⟨r, hr⟩
  have hde := decomposeBoxedAtom_evalSet M φ
  cases r with
  | inl i =>
    have hnf : SimpleAntNF.ofBoxedAtom φ = ⟨[], [], [⟨s, i, .inl .root⟩], []⟩ := by
      simp [SimpleAntNF.ofBoxedAtom, hr]
    rw [hnf, hde.1 i hr]
    constructor
    · rintro ⟨ds, _, ha, _⟩
      exact ha ⟨s, i, .inl .root⟩ List.mem_cons_self
    · intro hw
      refine ⟨BVar.elimNil, fun _ hr' ↦ (by cases hr'), fun a ha' ↦ ?_,
        fun _ hb' ↦ (by cases hb')⟩
      obtain rfl := List.mem_singleton.mp ha'
      exact hw
  | inr p =>
    rcases p with ⟨s_end, c, i⟩
    have hnf : SimpleAntNF.ofBoxedAtom φ = ⟨[], [], [], [⟨s, s_end, c, i, .inl .root⟩]⟩ := by
      simp [SimpleAntNF.ofBoxedAtom, hr]
    rw [hnf, hde.2 s_end c i hr, c.mem_toFormula_evalSet M i w]
    constructor
    · rintro ⟨ds, _, _, hb⟩
      exact hb ⟨s, s_end, c, i, .inl .root⟩ List.mem_cons_self
    · intro hw
      refine ⟨BVar.elimNil, fun _ hr' ↦ (by cases hr'), fun _ ha' ↦ (by cases ha'),
        fun b hb' ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hb'
      exact hw

/-- Adequacy of `extractSimpleAntNF` (Step 4): for any `⊥`-free simple antecedent `φ`,
the extracted normal form `nf = extractSimpleAntNF φ` has existential satisfaction equivalent
to `w ∈ φ.evalSet M`. -/
theorem extractSimpleAntNF_sound {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.isSimpleAntecedent = true → φ.containsBot = false → ∀ w : F.carrier s,
      (∃ ds : (∀ ⦃t⦄, BVar (extractSimpleAntNF φ).vars t → F.carrier t),
        (extractSimpleAntNF φ).RelsHold F w ds ∧
        (extractSimpleAntNF φ).AtsHold M w ds ∧
        (extractSimpleAntNF φ).BoxedsHold M w ds) ↔ w ∈ φ.evalSet M
  | s, .top _, _, _, w => by
    have htr : w ∈ (SortedFormula.top s).evalSet M := by cases s <;> exact Set.mem_univ w
    refine ⟨fun _ ↦ htr, fun _ ↦ ⟨BVar.elimNil, fun _ hr ↦ (by cases hr),
      fun _ ha ↦ (by cases ha), fun _ hb ↦ (by cases hb)⟩⟩
  | s, .inter a b, hs, hb, w => by
    obtain ⟨hsa, hsb⟩ := Bool.and_eq_true_iff.mp hs
    change (a.containsBot || b.containsBot) = false at hb
    rw [Bool.or_eq_false_iff] at hb
    have iha := extractSimpleAntNF_sound M a hsa hb.1 w
    have ihb := extractSimpleAntNF_sound M b hsb hb.2 w
    rw [SortedFormula.evalSet_inter, Set.mem_inter_iff, ← iha, ← ihb]
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ := nf₁.vars ++ nf₂.vars
    let g₁ : ∀ ⦃t⦄, RootVar s t ⊕ BVar nf₁.vars t → RootVar s t ⊕ BVar Δ t :=
      fun _ ↦ Sum.map id (bvarInl nf₁.vars nf₂.vars)
    let g₂ : ∀ ⦃t⦄, RootVar s t ⊕ BVar nf₂.vars t → RootVar s t ⊕ BVar Δ t :=
      fun _ ↦ Sum.map id (bvarInr nf₁.vars nf₂.vars)
    have hmap : ∀ ds : (∀ ⦃t⦄, BVar Δ t → F.carrier t),
        ((extractSimpleAntNF (.inter a b)).RelsHold F w ds ∧
         (extractSimpleAntNF (.inter a b)).AtsHold M w ds ∧
         (extractSimpleAntNF (.inter a b)).BoxedsHold M w ds) ↔
        ((nf₁.RelsHold F w (bvarSplitLeft nf₁.vars nf₂.vars ds) ∧
          nf₁.AtsHold M w (bvarSplitLeft nf₁.vars nf₂.vars ds) ∧
          nf₁.BoxedsHold M w (bvarSplitLeft nf₁.vars nf₂.vars ds)) ∧
         (nf₂.RelsHold F w (bvarSplitRight nf₁.vars nf₂.vars ds) ∧
          nf₂.AtsHold M w (bvarSplitRight nf₁.vars nf₂.vars ds) ∧
          nf₂.BoxedsHold M w (bvarSplitRight nf₁.vars nf₂.vars ds))) := by
      intro ds
      have hg₁ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t), evalRootNode w ds (g₁ u) =
          evalRootNode w (bvarSplitLeft nf₁.vars nf₂.vars ds) u := by
        intro t u; cases u <;> rfl
      have hg₂ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t), evalRootNode w ds (g₂ u) =
          evalRootNode w (bvarSplitRight nf₁.vars nf₂.vars ds) u := by
        intro t u; cases u <;> rfl
      have hm₁ := mapNodes_hold_iff M nf₁ w (bvarSplitLeft nf₁.vars nf₂.vars ds) w ds g₁ hg₁
      have hm₂ := mapNodes_hold_iff M nf₂ w (bvarSplitRight nf₁.vars nf₂.vars ds) w ds g₂ hg₂
      change (∀ r ∈ nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂), _) ∧
          (∀ x ∈ nf₁.ats.map (·.mapNodes g₁) ++ nf₂.ats.map (·.mapNodes g₂), _) ∧
          (∀ y ∈ nf₁.boxeds.map (·.mapNodes g₁) ++ nf₂.boxeds.map (·.mapNodes g₂), _) ↔ _
      simp only [List.mem_append, or_imp, forall_and]
      constructor
      · rintro ⟨⟨hr₁, hr₂⟩, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩
        exact ⟨hm₁.mp ⟨hr₁, ha₁, hb₁⟩, hm₂.mp ⟨hr₂, ha₂, hb₂⟩⟩
      · rintro ⟨h₁, h₂⟩
        have h₁' := hm₁.mpr h₁
        have h₂' := hm₂.mpr h₂
        exact ⟨⟨h₁'.1, h₂'.1⟩, ⟨h₁'.2.1, h₂'.2.1⟩, ⟨h₁'.2.2, h₂'.2.2⟩⟩
    constructor
    · rintro ⟨ds, hds⟩
      have h' := (hmap ds).mp hds
      exact ⟨⟨bvarSplitLeft nf₁.vars nf₂.vars ds, h'.1⟩,
        ⟨bvarSplitRight nf₁.vars nf₂.vars ds, h'.2⟩⟩
    · rintro ⟨⟨ds₁, h₁⟩, ⟨ds₂, h₂⟩⟩
      let ds := bvarConcat ds₁ ds₂
      refine ⟨ds, (hmap ds).mpr ?_⟩
      have hsp₁ : bvarSplitLeft nf₁.vars nf₂.vars ds = ds₁ := by
        funext t v; exact bvarConcat_bvarInl nf₁.vars nf₂.vars ds₁ ds₂ v
      have hsp₂ : bvarSplitRight nf₁.vars nf₂.vars ds = ds₂ := by
        funext t v; exact bvarConcat_bvarInr nf₁.vars nf₂.vars ds₁ ds₂ v
      rw [hsp₁, hsp₂]; exact ⟨h₁, h₂⟩
  | .one, .diaVert a, hs, hb, w => by
    have ih := extractSimpleAntNF_sound M a hs hb
    rw [SortedFormula.evalSet_diaVert, SortedFrame.mem_diaVert_iff]
    let nf := extractSimpleAntNF a
    let Δ := nf.vars ++ [FrameSort.one]
    let zNode : RootVar .one .one ⊕ BVar Δ .one :=
      .inr (bvarInr nf.vars ([FrameSort.one]) .zero)
    let g : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with | .inl .root => zNode | .inr v => .inr (bvarInl nf.vars _ v)
    constructor
    · rintro ⟨ds, hr, ha, hb'⟩
      let z := ds (bvarInr nf.vars ([FrameSort.one]) .zero)
      have hzRel : F.RDia w z := hr (.rDia (.inl .root) zNode) List.mem_cons_self
      have hg : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t), evalRootNode w ds (g u) =
          evalRootNode z (bvarSplitLeft nf.vars ([FrameSort.one]) ds) u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v => rfl
      have hm := (mapNodes_hold_iff M nf z
          (bvarSplitLeft nf.vars ([FrameSort.one]) ds) w ds g hg).mp
        ⟨fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr'), ha, hb'⟩
      exact ⟨z, hzRel, (ih z).mp ⟨bvarSplitLeft nf.vars ([FrameSort.one]) ds, hm⟩⟩
    · rintro ⟨z, hzRel, hzA⟩
      obtain ⟨ds₁, hds₁⟩ := (ih z).mpr hzA
      let dsTail : ∀ ⦃t⦄, BVar ([FrameSort.one]) t → F.carrier t := BVar.cons z BVar.elimNil
      let ds := bvarConcat ds₁ dsTail
      have hsp : bvarSplitLeft nf.vars ([FrameSort.one]) ds = ds₁ := by
        funext t v; exact bvarConcat_bvarInl nf.vars ([FrameSort.one]) ds₁ dsTail v
      have hzNode : evalRootNode w ds zNode = z := by
        change ds (bvarInr nf.vars ([FrameSort.one]) .zero) = z
        exact bvarConcat_bvarInr nf.vars ([FrameSort.one]) ds₁ dsTail .zero
      have hg : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g u) = evalRootNode z ds₁ u := by
        intro t u; cases u with | inl r => cases r; exact hzNode | inr v => rw [← hsp]; rfl
      have hm := (mapNodes_hold_iff M nf z ds₁ w ds g hg).mpr hds₁
      refine ⟨ds, fun r hr' ↦ ?_, hm.2.1, hm.2.2⟩
      rcases List.mem_cons.mp hr' with rfl | hrest
      · change F.RDia w (evalRootNode w ds zNode); rw [hzNode]; exact hzRel
      · exact hm.1 r hrest
  | .one, .odot a b, hs, hb, w => by
    obtain ⟨hsa, hsb⟩ := Bool.and_eq_true_iff.mp hs
    change (a.containsBot || b.containsBot) = false at hb
    rw [Bool.or_eq_false_iff] at hb
    have iha := extractSimpleAntNF_sound M a hsa hb.1
    have ihb := extractSimpleAntNF_sound M b hsb hb.2
    rw [SortedFormula.evalSet_odot, SortedFrame.mem_odot_iff]
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ₁₂ := nf₁.vars ++ nf₂.vars
    let tail : List FrameSort := [FrameSort.one, FrameSort.one]
    let Δ := Δ₁₂ ++ tail
    let z₁Node : RootVar .one .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail .zero)
    let z₂Node : RootVar .one .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail (.succ .zero))
    let g₁ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₁.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => z₁Node | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v))
    let g₂ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₂.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => z₂Node | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v))
    constructor
    · rintro ⟨ds, hr, ha, hb'⟩
      let z₁ := ds (bvarInr Δ₁₂ tail .zero)
      let z₂ := ds (bvarInr Δ₁₂ tail (.succ .zero))
      have hR : F.R111 w z₁ z₂ := hr (.r111 (.inl .root) z₁Node z₂Node) List.mem_cons_self
      let ds₁₂ := bvarSplitLeft Δ₁₂ tail ds
      let ds₁ := bvarSplitLeft nf₁.vars nf₂.vars ds₁₂
      let ds₂ := bvarSplitRight nf₁.vars nf₂.vars ds₁₂
      have hg₁ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₁ u) = evalRootNode z₁ ds₁ u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v => rfl
      have hg₂ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₂ u) = evalRootNode z₂ ds₂ u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v => rfl
      have hrrest : ∀ r ∈ nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂),
          r.Holds F w ds := fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr')
      change ∀ r ∈ nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂), _ at hrrest
      change ∀ x ∈ nf₁.ats.map (·.mapNodes g₁) ++ nf₂.ats.map (·.mapNodes g₂), _ at ha
      change ∀ y ∈ nf₁.boxeds.map (·.mapNodes g₁) ++ nf₂.boxeds.map (·.mapNodes g₂), _ at hb'
      simp only [List.mem_append, or_imp, forall_and] at hrrest ha hb'
      have h₁ := (mapNodes_hold_iff M nf₁ z₁ ds₁ w ds g₁ hg₁).mp ⟨hrrest.1, ha.1, hb'.1⟩
      have h₂ := (mapNodes_hold_iff M nf₂ z₂ ds₂ w ds g₂ hg₂).mp ⟨hrrest.2, ha.2, hb'.2⟩
      exact ⟨z₁, z₂, (iha z₁).mp ⟨ds₁, h₁⟩, (ihb z₂).mp ⟨ds₂, h₂⟩, hR⟩
    · rintro ⟨z₁, z₂, ha₁, hb₁, hR⟩
      obtain ⟨ds₁, hds₁⟩ := (iha z₁).mpr ha₁
      obtain ⟨ds₂, hds₂⟩ := (ihb z₂).mpr hb₁
      let ds₁₂ := bvarConcat ds₁ ds₂
      let dsPair : ∀ ⦃t⦄, BVar tail t → F.carrier t := BVar.cons z₁ (BVar.cons z₂ BVar.elimNil)
      let ds := bvarConcat ds₁₂ dsPair
      have hsp₁ : bvarSplitLeft nf₁.vars nf₂.vars (bvarSplitLeft Δ₁₂ tail ds) = ds₁ := by
        funext t v
        change ds (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v)) = ds₁ v
        dsimp only [ds, ds₁₂]
        rw [bvarConcat_bvarInl]; exact bvarConcat_bvarInl nf₁.vars nf₂.vars ds₁ ds₂ v
      have hsp₂ : bvarSplitRight nf₁.vars nf₂.vars (bvarSplitLeft Δ₁₂ tail ds) = ds₂ := by
        funext t v
        change ds (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v)) = ds₂ v
        dsimp only [ds, ds₁₂]
        rw [bvarConcat_bvarInl]; exact bvarConcat_bvarInr nf₁.vars nf₂.vars ds₁ ds₂ v
      have hz₁ : evalRootNode w ds z₁Node = z₁ := by
        change ds (bvarInr Δ₁₂ tail .zero) = z₁
        exact bvarConcat_bvarInr Δ₁₂ tail ds₁₂ dsPair .zero
      have hz₂ : evalRootNode w ds z₂Node = z₂ := by
        change ds (bvarInr Δ₁₂ tail (.succ .zero)) = z₂
        exact bvarConcat_bvarInr Δ₁₂ tail ds₁₂ dsPair (.succ .zero)
      have hg₁ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₁ u) = evalRootNode z₁ ds₁ u := by
        intro t u; cases u with | inl r => cases r; exact hz₁ | inr v => rw [← hsp₁]; rfl
      have hg₂ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₂ u) = evalRootNode z₂ ds₂ u := by
        intro t u; cases u with | inl r => cases r; exact hz₂ | inr v => rw [← hsp₂]; rfl
      have hm₁ := (mapNodes_hold_iff M nf₁ z₁ ds₁ w ds g₁ hg₁).mpr hds₁
      have hm₂ := (mapNodes_hold_iff M nf₂ z₂ ds₂ w ds g₂ hg₂).mpr hds₂
      refine ⟨ds, fun r hr' ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hrest
        · change F.R111 w (evalRootNode w ds z₁Node) (evalRootNode w ds z₂Node)
          rw [hz₁, hz₂]; exact hR
        · rcases List.mem_append.mp hrest with h1 | h2
          · exact hm₁.1 r h1
          · exact hm₂.1 r h2
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hm₁.2.1 x h1
        · exact hm₂.2.1 x h2
      · rcases List.mem_append.mp hy with h1 | h2
        · exact hm₁.2.2 y h1
        · exact hm₂.2.2 y h2
  | .dual, .diaMinus b, hs, hb, w => by
    have ih := extractSimpleAntNF_sound M b hs hb
    rw [SortedFormula.evalSet_diaMinus, SortedFrame.mem_diaMinus_iff]
    let nf := extractSimpleAntNF b
    let Δ := nf.vars ++ [FrameSort.dual]
    let zNode : RootVar .dual .dual ⊕ BVar Δ .dual :=
      .inr (bvarInr nf.vars ([FrameSort.dual]) .zero)
    let g : ∀ ⦃t⦄, RootVar .dual t ⊕ BVar nf.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with | .inl .root => zNode | .inr v => .inr (bvarInl nf.vars _ v)
    constructor
    · rintro ⟨ds, hr, ha, hb'⟩
      let z := ds (bvarInr nf.vars ([FrameSort.dual]) .zero)
      have hzRel : F.RBox w z := hr (.rBox (.inl .root) zNode) List.mem_cons_self
      have hg : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g u) =
          evalRootNode z (bvarSplitLeft nf.vars ([FrameSort.dual]) ds) u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v => rfl
      have hm := (mapNodes_hold_iff M nf z
          (bvarSplitLeft nf.vars ([FrameSort.dual]) ds) w ds g hg).mp
        ⟨fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr'), ha, hb'⟩
      exact ⟨z, hzRel, (ih z).mp ⟨bvarSplitLeft nf.vars ([FrameSort.dual]) ds, hm⟩⟩
    · rintro ⟨z, hzRel, hzB⟩
      obtain ⟨ds₁, hds₁⟩ := (ih z).mpr hzB
      let dsTail : ∀ ⦃t⦄, BVar ([FrameSort.dual]) t → F.carrier t := BVar.cons z BVar.elimNil
      let ds := bvarConcat ds₁ dsTail
      have hsp : bvarSplitLeft nf.vars ([FrameSort.dual]) ds = ds₁ := by
        funext t v; exact bvarConcat_bvarInl nf.vars ([FrameSort.dual]) ds₁ dsTail v
      have hzNode : evalRootNode w ds zNode = z := by
        change ds (bvarInr nf.vars ([FrameSort.dual]) .zero) = z
        exact bvarConcat_bvarInr nf.vars ([FrameSort.dual]) ds₁ dsTail .zero
      have hg : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g u) = evalRootNode z ds₁ u := by
        intro t u; cases u with | inl r => cases r; exact hzNode | inr v => rw [← hsp]; rfl
      have hm := (mapNodes_hold_iff M nf z ds₁ w ds g hg).mpr hds₁
      refine ⟨ds, fun r hr' ↦ ?_, hm.2.1, hm.2.2⟩
      rcases List.mem_cons.mp hr' with rfl | hrest
      · change F.RBox w (evalRootNode w ds zNode); rw [hzNode]; exact hzRel
      · exact hm.1 r hrest
  | .dual, .tdown a, hs, hb, w => by
    have ih := extractSimpleAntNF_sound M a hs hb
    rw [SortedFormula.evalSet_tdown, SortedFrame.mem_tdown_iff]
    let nf := extractSimpleAntNF a
    let Δ := nf.vars ++ [FrameSort.one]
    let zNode : RootVar .dual .one ⊕ BVar Δ .one :=
      .inr (bvarInr nf.vars ([FrameSort.one]) .zero)
    let g : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with | .inl .root => zNode | .inr v => .inr (bvarInl nf.vars _ v)
    constructor
    · rintro ⟨ds, hr, ha, hb'⟩
      let z := ds (bvarInr nf.vars ([FrameSort.one]) .zero)
      have hzRel : F.RNeg w z := hr (.rNeg (.inl .root) zNode) List.mem_cons_self
      have hg : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g u) =
          evalRootNode z (bvarSplitLeft nf.vars ([FrameSort.one]) ds) u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v => rfl
      have hm := (mapNodes_hold_iff M nf z
          (bvarSplitLeft nf.vars ([FrameSort.one]) ds) w ds g hg).mp
        ⟨fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr'), ha, hb'⟩
      exact ⟨z, hzRel, (ih z).mp ⟨bvarSplitLeft nf.vars ([FrameSort.one]) ds, hm⟩⟩
    · rintro ⟨z, hzRel, hzA⟩
      obtain ⟨ds₁, hds₁⟩ := (ih z).mpr hzA
      let dsTail : ∀ ⦃t⦄, BVar ([FrameSort.one]) t → F.carrier t := BVar.cons z BVar.elimNil
      let ds := bvarConcat ds₁ dsTail
      have hsp : bvarSplitLeft nf.vars ([FrameSort.one]) ds = ds₁ := by
        funext t v; exact bvarConcat_bvarInl nf.vars ([FrameSort.one]) ds₁ dsTail v
      have hzNode : evalRootNode w ds zNode = z := by
        change ds (bvarInr nf.vars ([FrameSort.one]) .zero) = z
        exact bvarConcat_bvarInr nf.vars ([FrameSort.one]) ds₁ dsTail .zero
      have hg : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g u) = evalRootNode z ds₁ u := by
        intro t u; cases u with | inl r => cases r; exact hzNode | inr v => rw [← hsp]; rfl
      have hm := (mapNodes_hold_iff M nf z ds₁ w ds g hg).mpr hds₁
      refine ⟨ds, fun r hr' ↦ ?_, hm.2.1, hm.2.2⟩
      rcases List.mem_cons.mp hr' with rfl | hrest
      · change F.RNeg w (evalRootNode w ds zNode); rw [hzNode]; exact hzRel
      · exact hm.1 r hrest
  | .dual, .tright a b, hs, hb, w => by
    obtain ⟨hsa, hsb⟩ := Bool.and_eq_true_iff.mp hs
    change (a.containsBot || b.containsBot) = false at hb
    rw [Bool.or_eq_false_iff] at hb
    have iha := extractSimpleAntNF_sound M a hsa hb.1
    have ihb := extractSimpleAntNF_sound M b hsb hb.2
    rw [SortedFormula.evalSet_tright, SortedFrame.mem_tright_iff]
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ₁₂ := nf₁.vars ++ nf₂.vars
    let tail : List FrameSort := [FrameSort.one, FrameSort.dual]
    let Δ := Δ₁₂ ++ tail
    let xNode : RootVar .dual .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail .zero)
    let vNode : RootVar .dual .dual ⊕ BVar Δ .dual := .inr (bvarInr Δ₁₂ tail (.succ .zero))
    let g₁ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₁.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => xNode | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v))
    let g₂ : ∀ ⦃t⦄, RootVar .dual t ⊕ BVar nf₂.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => vNode | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v))
    constructor
    · rintro ⟨ds, hr, ha, hb'⟩
      let x := ds (bvarInr Δ₁₂ tail .zero)
      let v := ds (bvarInr Δ₁₂ tail (.succ .zero))
      have hT : F.TImp w x v := hr (.tImp (.inl .root) xNode vNode) List.mem_cons_self
      let ds₁₂ := bvarSplitLeft Δ₁₂ tail ds
      let ds₁ := bvarSplitLeft nf₁.vars nf₂.vars ds₁₂
      let ds₂ := bvarSplitRight nf₁.vars nf₂.vars ds₁₂
      have hg₁ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₁ u) = evalRootNode x ds₁ u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v' => rfl
      have hg₂ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₂ u) = evalRootNode v ds₂ u := by
        intro t u; cases u with | inl r => cases r; rfl | inr v' => rfl
      have hrrest : ∀ r ∈ nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂),
          r.Holds F w ds := fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr')
      change ∀ r ∈ nf₁.rels.map (·.mapNodes g₁) ++ nf₂.rels.map (·.mapNodes g₂), _ at hrrest
      change ∀ a₀ ∈ nf₁.ats.map (·.mapNodes g₁) ++ nf₂.ats.map (·.mapNodes g₂), _ at ha
      change ∀ b₀ ∈ nf₁.boxeds.map (·.mapNodes g₁) ++ nf₂.boxeds.map (·.mapNodes g₂), _ at hb'
      simp only [List.mem_append, or_imp, forall_and] at hrrest ha hb'
      have h₁ := (mapNodes_hold_iff M nf₁ x ds₁ w ds g₁ hg₁).mp ⟨hrrest.1, ha.1, hb'.1⟩
      have h₂ := (mapNodes_hold_iff M nf₂ v ds₂ w ds g₂ hg₂).mp ⟨hrrest.2, ha.2, hb'.2⟩
      exact ⟨x, v, (iha x).mp ⟨ds₁, h₁⟩, (ihb v).mp ⟨ds₂, h₂⟩, hT⟩
    · rintro ⟨x, v, ha₁, hb₁, hT⟩
      obtain ⟨ds₁, hds₁⟩ := (iha x).mpr ha₁
      obtain ⟨ds₂, hds₂⟩ := (ihb v).mpr hb₁
      let ds₁₂ := bvarConcat ds₁ ds₂
      let dsPair : ∀ ⦃t⦄, BVar tail t → F.carrier t := BVar.cons x (BVar.cons v BVar.elimNil)
      let ds := bvarConcat ds₁₂ dsPair
      have hsp₁ : bvarSplitLeft nf₁.vars nf₂.vars (bvarSplitLeft Δ₁₂ tail ds) = ds₁ := by
        funext t u
        change ds (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars u)) = ds₁ u
        dsimp only [ds, ds₁₂]
        rw [bvarConcat_bvarInl]; exact bvarConcat_bvarInl nf₁.vars nf₂.vars ds₁ ds₂ u
      have hsp₂ : bvarSplitRight nf₁.vars nf₂.vars (bvarSplitLeft Δ₁₂ tail ds) = ds₂ := by
        funext t u
        change ds (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars u)) = ds₂ u
        dsimp only [ds, ds₁₂]
        rw [bvarConcat_bvarInl]; exact bvarConcat_bvarInr nf₁.vars nf₂.vars ds₁ ds₂ u
      have hx : evalRootNode w ds xNode = x := by
        change ds (bvarInr Δ₁₂ tail .zero) = x
        exact bvarConcat_bvarInr Δ₁₂ tail ds₁₂ dsPair .zero
      have hv : evalRootNode w ds vNode = v := by
        change ds (bvarInr Δ₁₂ tail (.succ .zero)) = v
        exact bvarConcat_bvarInr Δ₁₂ tail ds₁₂ dsPair (.succ .zero)
      have hg₁ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₁ u) = evalRootNode x ds₁ u := by
        intro t u; cases u with | inl r => cases r; exact hx | inr v' => rw [← hsp₁]; rfl
      have hg₂ : ∀ ⦃t⦄ (u : RootVar _ t ⊕ BVar _ t),
          evalRootNode w ds (g₂ u) = evalRootNode v ds₂ u := by
        intro t u; cases u with | inl r => cases r; exact hv | inr v' => rw [← hsp₂]; rfl
      have hm₁ := (mapNodes_hold_iff M nf₁ x ds₁ w ds g₁ hg₁).mpr hds₁
      have hm₂ := (mapNodes_hold_iff M nf₂ v ds₂ w ds g₂ hg₂).mpr hds₂
      refine ⟨ds, fun r hr' ↦ ?_, fun a₀ ha₀ ↦ ?_, fun b₀ hb₀ ↦ ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hrest
        · change F.TImp w (evalRootNode w ds xNode) (evalRootNode w ds vNode)
          rw [hx, hv]; exact hT
        · rcases List.mem_append.mp hrest with h1 | h2
          · exact hm₁.1 r h1
          · exact hm₂.1 r h2
      · rcases List.mem_append.mp ha₀ with h1 | h2
        · exact hm₁.2.1 a₀ h1
        · exact hm₂.2.1 a₀ h2
      · rcases List.mem_append.mp hb₀ with h1 | h2
        · exact hm₁.2.2 b₀ h1
        · exact hm₂.2.2 b₀ h2
  | _, .var s' i, hs, _, w => ofBoxedAtom_sound M (.var s' i) hs w
  | _, .bboxOne a, hs, _, w => ofBoxedAtom_sound M (.bboxOne a) hs w
  | _, .boxMinus a, hs, _, w => ofBoxedAtom_sound M (.boxMinus a) hs w
  | _, .bnegPow b, hs, _, w => ofBoxedAtom_sound M (.bnegPow b) hs w
  | _, .bboxDual b, hs, _, w => ofBoxedAtom_sound M (.bboxDual b) hs w
  | _, .boxVert b, hs, _, w => ofBoxedAtom_sound M (.boxVert b) hs w
  | _, .bot _, _, hb, _ => by cases hb
  | _, .union _ _, hs, _, _ | _, .prime _, hs, _, _ | _, .impPow _ _, hs, _, _ => by
    cases hs

/-- Prenex Step 4 body formula `(t-INV ∧ REL ∧ AT ∧ BOXED) → liftClosed ST_u(cons)` in
`modelLang` (inner matrix of `\eqref{step1-modified so}`). -/
def InequalitySystem.step4Body {s : FrameSort} (S : InequalitySystem s) :
    modelLang.MSBoundedFormula (RootVar s) (extractSimpleAntNF S.ant).vars :=
  let nf := extractSimpleAntNF S.ant
  (liftClosed nf.vars (S.tInvFormula (αVar := RootVar s) (Γ := [])) ⊓ nf.bodyFormula) ⟹
    liftClosed nf.vars (S.cons.stdTrans (α := RootVar s) (Γ := []) (.inl .root))

/-- Prenex Step 4 formula `∀ z₁ ... zᵣ ((t-INV ∧ REL ∧ AT ∧ BOXED) → ST_u(cons))` in
`modelLang` (`\eqref{step1-modified so}`). -/
def InequalitySystem.step4Formula {s : FrameSort} (S : InequalitySystem s) :
    modelLang.MSFormula (RootVar s) :=
  allsClosed (extractSimpleAntNF S.ant).vars S.step4Body

/-- Exact semantic characterization of `S.step4Formula` at `(M, w)`. -/
theorem InequalitySystem.realize_step4Formula_iff {s : FrameSort} (S : InequalitySystem s)
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s) :
    @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
        S.step4Formula (RootVar.eval w) ↔
      ∀ ds : (∀ ⦃t⦄, BVar (extractSimpleAntNF S.ant).vars t → F.carrier t),
        (∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) →
        (extractSimpleAntNF S.ant).RelsHold F w ds →
        (extractSimpleAntNF S.ant).AtsHold M w ds →
        (extractSimpleAntNF S.ant).BoxedsHold M w ds →
        w ∈ S.cons.evalSet M := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  let nf := extractSimpleAntNF S.ant
  rw [InequalitySystem.step4Formula,
    realize_allsClosed_iff nf.vars S.step4Body (RootVar.eval w)]
  refine forall_congr' fun ds ↦ ?_
  rw [InequalitySystem.step4Body, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    realize_liftClosed, realize_liftClosed, nf.realize_bodyFormula_iff M w ds,
    MSFormula.realize_iff, MSFormula.realize_iff,
    InequalitySystem.realize_tInvFormula_iff, SortedFormula.realize_stdTrans]
  change ((_ ∧ _) → w ∈ S.cons.evalSet M) ↔ _
  constructor
  · intro h ht hr ha hb; exact h ⟨ht, hr, ha, hb⟩
  · rintro h ⟨ht, hr, ha, hb⟩; exact h ht hr ha hb

/-- Step 4 existential pull-out equivalence (`\eqref{guarded}` ↔ `\eqref{step1-modified so}`):
for any `⊥`-free simple Sahlqvist antecedent `S.ant`, `S.step4Formula` is semantically equivalent to
the guarded second-order formula `S.guardedSOBody (.inl .root)` at `(M, w)`. -/
theorem InequalitySystem.realize_step4Formula_iff_guardedSO {s : FrameSort}
    (S : InequalitySystem s) (hs : S.ant.isSimpleAntecedent = true)
    (hnb : S.ant.containsBot = false) {F : SortedFrame.{u}} (M : SortedModel F)
    (w : F.carrier s) :
    @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
        S.step4Formula (RootVar.eval w) ↔
      @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
        (S.guardedSOBody (αVar := RootVar s) (Γ := []) (.inl .root)) (RootVar.eval w) := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [S.realize_step4Formula_iff M w, MSFormula.realize_iff]
  change _ ↔ ((S.tInvFormula ⊓ S.ant.stdTrans (α := RootVar s) (Γ := []) (.inl .root)) ⟹
      S.cons.stdTrans (α := RootVar s) (Γ := []) (.inl .root)).Realize
        (RootVar.eval w) BVar.elimNil
  rw [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    InequalitySystem.realize_tInvFormula_iff, SortedFormula.realize_stdTrans,
    SortedFormula.realize_stdTrans]
  change (∀ ds, _ → _ → _ → _ → w ∈ S.cons.evalSet M) ↔
    ((_ ∧ w ∈ S.ant.evalSet M) → w ∈ S.cons.evalSet M)
  have hnf := extractSimpleAntNF_sound M S.ant hs hnb w
  constructor
  · rintro h ⟨ht, hant⟩
    obtain ⟨ds, hr, ha, hb⟩ := hnf.mpr hant
    exact h ds ht hr ha hb
  · intro h ds ht hr ha hb
    exact h ⟨ht, hnf.mp ⟨ds, hr, ha, hb⟩⟩

lemma RelAtom.frameOnlyRels_toFormula_mapNodes (allowNeg allowImp : Bool)
    {s₁ s₀ : FrameSort} {Δ Ω : List FrameSort}
    (g : ∀ ⦃t⦄, RootVar s₁ t ⊕ BVar Δ t → RootVar s₀ t ⊕ BVar Ω t) (r : RelAtom s₁ Δ)
    (hr : FrameOnlyRels (FrameRel.allows allowNeg allowImp) r.toFormula) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (r.mapNodes g).toFormula := by
  cases r with
  | rDia => exact frameOnlyRels_relRDiaFormula _ _
  | r111 =>
    exact (frameOnlyRels_r111Formula _ _ _).mpr ((frameOnlyRels_r111Formula _ _ _).mp hr)
  | rBox => exact frameOnlyRels_relRBoxFormula _ _
  | rNeg =>
    exact (frameOnlyRels_relRNegFormula _ _).mpr ((frameOnlyRels_relRNegFormula _ _).mp hr)
  | tImp =>
    exact (frameOnlyRels_relTImpFormula _ _ _).mpr ((frameOnlyRels_relTImpFormula _ _ _).mp hr)

private lemma ofBoxedAtom_onlyOps (allowNeg allowImp : Bool) {s : FrameSort}
    (φ : SortedFormula s) (h : φ.onlyOps allowNeg allowImp = true) :
    (∀ r ∈ (SimpleAntNF.ofBoxedAtom φ).rels,
      FrameOnlyRels (FrameRel.allows allowNeg allowImp) r.toFormula) ∧
    (∀ b ∈ (SimpleAntNF.ofBoxedAtom φ).boxeds, b.chain.onlyOps allowNeg = true) := by
  cases hdec : decomposeBoxedAtom φ with
  | none =>
    have hnf : SimpleAntNF.ofBoxedAtom φ = ⟨[], [], [], []⟩ := by
      dsimp only [SimpleAntNF.ofBoxedAtom]; rw [hdec]
    rw [hnf]; exact ⟨fun _ hr ↦ (by cases hr), fun _ hb ↦ (by cases hb)⟩
  | some x =>
    cases x with
    | inl i =>
      have hnf : SimpleAntNF.ofBoxedAtom φ = ⟨[], [], [⟨s, i, .inl .root⟩], []⟩ := by
        dsimp only [SimpleAntNF.ofBoxedAtom]; rw [hdec]
      rw [hnf]; exact ⟨fun _ hr ↦ (by cases hr), fun _ hb ↦ (by cases hb)⟩
    | inr p =>
      rcases p with ⟨s_end, c, i⟩
      have hnf : SimpleAntNF.ofBoxedAtom φ = ⟨[], [], [], [⟨s, s_end, c, i, .inl .root⟩]⟩ := by
        dsimp only [SimpleAntNF.ofBoxedAtom]; rw [hdec]
      rw [hnf]
      refine ⟨fun _ hr ↦ (by cases hr), fun b hb ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hb
      have heq : φ = c.toFormula i := (decomposeBoxedAtom_formula_eq φ).2 s_end c i hdec
      rw [← c.onlyOps_toFormula allowNeg allowImp i, ← heq]
      exact h

/-- Operator-fragment preservation for `extractSimpleAntNF`: every relational atom in `rels`
uses only allowed frame relations, and every box chain in `boxeds` uses only allowed box steps. -/
theorem extractSimpleAntNF_onlyOps (allowNeg allowImp : Bool) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.onlyOps allowNeg allowImp = true →
      (∀ r ∈ (extractSimpleAntNF φ).rels,
        FrameOnlyRels (FrameRel.allows allowNeg allowImp) r.toFormula) ∧
      (∀ b ∈ (extractSimpleAntNF φ).boxeds, b.chain.onlyOps allowNeg = true)
  | _, .top _, _ => ⟨fun _ hr ↦ (by cases hr), fun _ hb ↦ (by cases hb)⟩
  | s, .inter a b, h => by
    rw [SortedFormula.onlyOps_inter, Bool.and_eq_true] at h
    have iha := extractSimpleAntNF_onlyOps allowNeg allowImp a h.1
    have ihb := extractSimpleAntNF_onlyOps allowNeg allowImp b h.2
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ := nf₁.vars ++ nf₂.vars
    let g₁ : ∀ ⦃t⦄, RootVar s t ⊕ BVar nf₁.vars t → RootVar s t ⊕ BVar Δ t :=
      fun _ ↦ Sum.map id (bvarInl nf₁.vars nf₂.vars)
    let g₂ : ∀ ⦃t⦄, RootVar s t ⊕ BVar nf₂.vars t → RootVar s t ⊕ BVar Δ t :=
      fun _ ↦ Sum.map id (bvarInr nf₁.vars nf₂.vars)
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_append.mp hr with h₁ | h₂
      · rcases List.mem_map.mp h₁ with ⟨r₀, hr₀, rfl⟩
        exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g₁ (iha.1 r₀ hr₀)
      · rcases List.mem_map.mp h₂ with ⟨r₀, hr₀, rfl⟩
        exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g₂ (ihb.1 r₀ hr₀)
    · rcases List.mem_append.mp hx with h₁ | h₂
      · rcases List.mem_map.mp h₁ with ⟨b₀, hb₀, rfl⟩; exact iha.2 b₀ hb₀
      · rcases List.mem_map.mp h₂ with ⟨b₀, hb₀, rfl⟩; exact ihb.2 b₀ hb₀
  | .one, .diaVert a, h => by
    have iha := extractSimpleAntNF_onlyOps allowNeg allowImp a h
    let nf := extractSimpleAntNF a
    let Δ := nf.vars ++ [FrameSort.one]
    let zNode : RootVar .one .one ⊕ BVar Δ .one :=
      .inr (bvarInr nf.vars ([FrameSort.one]) .zero)
    let g : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with | .inl .root => zNode | .inr v => .inr (bvarInl nf.vars _ v)
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact frameOnlyRels_relRDiaFormula _ _
      · rcases List.mem_map.mp hrest with ⟨r₀, hr₀, rfl⟩
        exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g (iha.1 r₀ hr₀)
    · rcases List.mem_map.mp hx with ⟨b₀, hb₀, rfl⟩; exact iha.2 b₀ hb₀
  | .one, .odot a b, h => by
    rw [SortedFormula.onlyOps_odot, Bool.and_eq_true, Bool.and_eq_true] at h
    have iha := extractSimpleAntNF_onlyOps allowNeg allowImp a h.1.2
    have ihb := extractSimpleAntNF_onlyOps allowNeg allowImp b h.2
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ₁₂ := nf₁.vars ++ nf₂.vars
    let tail : List FrameSort := [FrameSort.one, FrameSort.one]
    let Δ := Δ₁₂ ++ tail
    let z₁Node : RootVar .one .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail .zero)
    let z₂Node : RootVar .one .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail (.succ .zero))
    let g₁ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₁.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => z₁Node | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v))
    let g₂ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₂.vars t → RootVar .one t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => z₂Node | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v))
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact (frameOnlyRels_r111Formula _ _ _).mpr h.1.1
      · rcases List.mem_append.mp hrest with h₁ | h₂
        · rcases List.mem_map.mp h₁ with ⟨r₀, hr₀, rfl⟩
          exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g₁ (iha.1 r₀ hr₀)
        · rcases List.mem_map.mp h₂ with ⟨r₀, hr₀, rfl⟩
          exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g₂ (ihb.1 r₀ hr₀)
    · rcases List.mem_append.mp hx with h₁ | h₂
      · rcases List.mem_map.mp h₁ with ⟨b₀, hb₀, rfl⟩; exact iha.2 b₀ hb₀
      · rcases List.mem_map.mp h₂ with ⟨b₀, hb₀, rfl⟩; exact ihb.2 b₀ hb₀
  | .dual, .diaMinus b, h => by
    have ihb := extractSimpleAntNF_onlyOps allowNeg allowImp b h
    let nf := extractSimpleAntNF b
    let Δ := nf.vars ++ [FrameSort.dual]
    let zNode : RootVar .dual .dual ⊕ BVar Δ .dual :=
      .inr (bvarInr nf.vars ([FrameSort.dual]) .zero)
    let g : ∀ ⦃t⦄, RootVar .dual t ⊕ BVar nf.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with | .inl .root => zNode | .inr v => .inr (bvarInl nf.vars _ v)
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact frameOnlyRels_relRBoxFormula _ _
      · rcases List.mem_map.mp hrest with ⟨r₀, hr₀, rfl⟩
        exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g (ihb.1 r₀ hr₀)
    · rcases List.mem_map.mp hx with ⟨b₀, hb₀, rfl⟩; exact ihb.2 b₀ hb₀
  | .dual, .tdown a, h => by
    rw [SortedFormula.onlyOps_tdown, Bool.and_eq_true] at h
    have iha := extractSimpleAntNF_onlyOps allowNeg allowImp a h.2
    let nf := extractSimpleAntNF a
    let Δ := nf.vars ++ [FrameSort.one]
    let zNode : RootVar .dual .one ⊕ BVar Δ .one :=
      .inr (bvarInr nf.vars ([FrameSort.one]) .zero)
    let g : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with | .inl .root => zNode | .inr v => .inr (bvarInl nf.vars _ v)
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact (frameOnlyRels_relRNegFormula _ _).mpr h.1
      · rcases List.mem_map.mp hrest with ⟨r₀, hr₀, rfl⟩
        exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g (iha.1 r₀ hr₀)
    · rcases List.mem_map.mp hx with ⟨b₀, hb₀, rfl⟩; exact iha.2 b₀ hb₀
  | .dual, .tright a b, h => by
    rw [SortedFormula.onlyOps_tright, Bool.and_eq_true, Bool.and_eq_true] at h
    have iha := extractSimpleAntNF_onlyOps allowNeg allowImp a h.1.2
    have ihb := extractSimpleAntNF_onlyOps allowNeg allowImp b h.2
    let nf₁ := extractSimpleAntNF a
    let nf₂ := extractSimpleAntNF b
    let Δ₁₂ := nf₁.vars ++ nf₂.vars
    let tail : List FrameSort := [FrameSort.one, FrameSort.dual]
    let Δ := Δ₁₂ ++ tail
    let xNode : RootVar .dual .one ⊕ BVar Δ .one := .inr (bvarInr Δ₁₂ tail .zero)
    let vNode : RootVar .dual .dual ⊕ BVar Δ .dual := .inr (bvarInr Δ₁₂ tail (.succ .zero))
    let g₁ : ∀ ⦃t⦄, RootVar .one t ⊕ BVar nf₁.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => xNode | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInl nf₁.vars nf₂.vars v))
    let g₂ : ∀ ⦃t⦄, RootVar .dual t ⊕ BVar nf₂.vars t → RootVar .dual t ⊕ BVar Δ t :=
      fun _ x ↦ match x with
        | .inl .root => vNode | .inr v => .inr (bvarInl Δ₁₂ tail (bvarInr nf₁.vars nf₂.vars v))
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact (frameOnlyRels_relTImpFormula _ _ _).mpr h.1.1
      · rcases List.mem_append.mp hrest with h₁ | h₂
        · rcases List.mem_map.mp h₁ with ⟨r₀, hr₀, rfl⟩
          exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g₁ (iha.1 r₀ hr₀)
        · rcases List.mem_map.mp h₂ with ⟨r₀, hr₀, rfl⟩
          exact r₀.frameOnlyRels_toFormula_mapNodes allowNeg allowImp g₂ (ihb.1 r₀ hr₀)
    · rcases List.mem_append.mp hx with h₁ | h₂
      · rcases List.mem_map.mp h₁ with ⟨b₀, hb₀, rfl⟩; exact iha.2 b₀ hb₀
      · rcases List.mem_map.mp h₂ with ⟨b₀, hb₀, rfl⟩; exact ihb.2 b₀ hb₀
  | _, .var s' i, h => ofBoxedAtom_onlyOps allowNeg allowImp (.var s' i) h
  | _, .bboxOne a, h => ofBoxedAtom_onlyOps allowNeg allowImp (.bboxOne a) h
  | _, .boxMinus a, h => ofBoxedAtom_onlyOps allowNeg allowImp (.boxMinus a) h
  | _, .bnegPow b, h => ofBoxedAtom_onlyOps allowNeg allowImp (.bnegPow b) h
  | _, .bboxDual b, h => ofBoxedAtom_onlyOps allowNeg allowImp (.bboxDual b) h
  | _, .boxVert b, h => ofBoxedAtom_onlyOps allowNeg allowImp (.boxVert b) h
  | _, .bot s', h => ofBoxedAtom_onlyOps allowNeg allowImp (.bot s') h
  | _, .union a b, h => ofBoxedAtom_onlyOps allowNeg allowImp (.union a b) h
  | _, .prime a, h => ofBoxedAtom_onlyOps allowNeg allowImp (.prime a) h
  | _, .impPow a b, h => ofBoxedAtom_onlyOps allowNeg allowImp (.impPow a b) h

/-- Syntactic relation-restriction theorem for `extractSimpleAntNF.relFormula`. -/
theorem frameOnlyRels_relFormula_extractSimpleAntNF (allowNeg allowImp : Bool)
    {s : FrameSort} (φ : SortedFormula s) (h : φ.onlyOps allowNeg allowImp = true) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (extractSimpleAntNF φ).relFormula := by
  dsimp only [SimpleAntNF.relFormula]
  rw [frameOnlyRels_listInf]
  intro ψ hψ
  rw [List.mem_map] at hψ
  rcases hψ with ⟨r, hr, rfl⟩
  exact (extractSimpleAntNF_onlyOps allowNeg allowImp φ h).1 r hr

end SimpleAntecedentNormalForm

end Papers.arxiv_2503_12523
