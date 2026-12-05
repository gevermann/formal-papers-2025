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

public import Papers.arxiv_2503_12523.SimpleAntecedentNF

/-!
# Minimal Instantiations and Local First-Order Correspondents (Section 4.2, Steps 5--6)

This module formalizes Steps 5 and 6 of the sorted Sahlqvist--Van Benthem correspondence algorithm
in Section 4.2 of *Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence*
(`arXiv:2503.12523v1`), eliminating the second-order predicate variables of any canonical
Sahlqvist inequality system via minimal Galois-closed instantiations `λ_P`.

## Main declarations

- `Papers.arxiv_2503_12523.baseSet`, `minimalVal`, `minimalModel`,
  `minimalModel_isGalois`, `minimalModel_atsHold`, `minimalModel_boxedsHold`,
  `minimalModel_le`:
  minimal sorted-model valuation satisfying `t-INV`, `AT`, and `BOXED` for a `SimpleAntNF`
  without requiring `(F0)` or `(F2)`.
- `Papers.arxiv_2503_12523.baseFormula`, `closureOneFormula`, `closureDualFormula`,
  `lambdaFormula`, `substPropFormula`, `realize_substPropFormula`:
  pure `frameLang` minimal predicate definitions `λ_P(z)` and syntactic substitution into any
  `modelLang` bounded formula (in particular `ST_u(cons)`).
- `Papers.arxiv_2503_12523.InequalitySystem.localCorrespondent`, `localFormulaToSentence`,
  `InequalitySystem.localCorrespondent_correct_local`,
  `InequalitySystem.localCorrespondent_correct`:
  local first-order correspondent `Φ : frameLang.MSFormula (RootVar s)` and frame-wide closed
  sentence equivalence with `GuardedSOValid F` and `SatisfiesConstraints` validity.

## Source correspondence

- `main.tex`: Section `\label{reduction structure section}`
  (Steps 5--6), Section `\label{box and diamond section}` (Determining Minimal Instantiations
  and Checking Equivalence), Section `\label{negation section}`, and Section
  `\label{implication section}`.

## Formalization Notes

None in the definitions and results of this module.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section MinimalInstantiationModel

universe u

/-- Extract a single matching world equality set `{node}` from an `AtAtom` for `(t, j)`,
avoiding dependent sort casts. -/
def AtAtom.matchSet {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r)
    (t : FrameSort) (j : ℕ) (a : AtAtom s₀ Γ) : Set (F.carrier t) :=
  match t, a with
  | .one, ⟨.one, i, node⟩ => if i = j then {evalRootNode w ds node} else ∅
  | .dual, ⟨.dual, i, node⟩ => if i = j then {evalRootNode w ds node} else ∅
  | _, _ => ∅

lemma AtAtom.self_mem_matchSet {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r) (a : AtAtom s₀ Γ) :
    evalRootNode w ds a.node ∈ a.matchSet w ds a.sort a.varIdx := by
  rcases a with ⟨sa, i, node⟩
  cases sa <;> simp [AtAtom.matchSet]

lemma AtAtom.matchSet_subset_of_holds {s₀ : FrameSort} {Γ : List FrameSort}
    {F : SortedFrame.{u}} {M : SortedModel F} (w : F.carrier s₀)
    (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r) {a : AtAtom s₀ Γ} (ha : a.Holds M w ds)
    (t : FrameSort) (j : ℕ) :
    a.matchSet w ds t j ⊆ M.valAt t j := by
  intro z hz
  rcases a with ⟨sa, i, node⟩
  cases t <;> cases sa <;> simp only [AtAtom.matchSet] at hz
  · split_ifs at hz with hij
    · subst hij; cases hz; exact ha
    · cases hz
  · cases hz
  · cases hz
  · split_ifs at hz with hij
    · subst hij; cases hz; exact ha
    · cases hz

/-- Extract a single matching accessibility fiber `{z | c.Rel node z}` from a `BoxedAtom` for
`(t, j)`. -/
def BoxedAtom.matchSet {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r)
    (t : FrameSort) (j : ℕ) (b : BoxedAtom s₀ Γ) : Set (F.carrier t) :=
  match t, b with
  | .one, ⟨_, .one, c, i, node⟩ => if i = j then {z | c.Rel (evalRootNode w ds node) z} else ∅
  | .dual, ⟨_, .dual, c, i, node⟩ => if i = j then {z | c.Rel (evalRootNode w ds node) z} else ∅
  | _, _ => ∅

lemma BoxedAtom.subset_matchSet_rel {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r) (b : BoxedAtom s₀ Γ)
    {z : F.carrier b.endSort} (hz : b.chain.Rel (evalRootNode w ds b.node) z) :
    z ∈ b.matchSet w ds b.endSort b.varIdx := by
  rcases b with ⟨ss, es, c, i, node⟩
  cases es <;> simp [BoxedAtom.matchSet, hz]

lemma BoxedAtom.matchSet_subset_of_holds {s₀ : FrameSort} {Γ : List FrameSort}
    {F : SortedFrame.{u}} {M : SortedModel F} (w : F.carrier s₀)
    (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r) {b : BoxedAtom s₀ Γ} (hb : b.Holds M w ds)
    (t : FrameSort) (j : ℕ) :
    b.matchSet w ds t j ⊆ M.valAt t j := by
  intro z hz
  rcases b with ⟨ss, es, c, i, node⟩
  cases t <;> cases es <;> simp only [BoxedAtom.matchSet] at hz
  · split_ifs at hz with hij
    · subst hij; exact hb z hz
    · cases hz
  · cases hz
  · cases hz
  · split_ifs at hz with hij
    · subst hij; exact hb z hz
    · cases hz

/-- Unclosed minimal instantiation set `δ(P)` determined by the `AT` and `BOXED` conjuncts of
`nf` at `(w, ds)`. -/
def baseSet {s₀ : FrameSort} (nf : SimpleAntNF s₀) (F : SortedFrame.{u})
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) : Set (F.carrier t) :=
  (⋃ a ∈ nf.ats, a.matchSet w ds t j) ∪ (⋃ b ∈ nf.boxeds, b.matchSet w ds t j)

lemma mem_baseSet_iff {s₀ : FrameSort} (nf : SimpleAntNF s₀) (F : SortedFrame.{u})
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) (z : F.carrier t) :
    z ∈ baseSet nf F w ds t j ↔
      (∃ a ∈ nf.ats, z ∈ a.matchSet w ds t j) ∨
      (∃ b ∈ nf.boxeds, z ∈ b.matchSet w ds t j) := by
  simp [baseSet]

/-- Minimal instantiation valuation `λ(P)`: Galois closure of `baseSet` when `P` is constrained in
`S`, and unclosed `baseSet` otherwise. -/
def minimalVal {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) : Set (F.carrier t) :=
  if S.isConstrained (t, j) then closureAt F.I t (baseSet nf F w ds t j)
  else baseSet nf F w ds t j

/-- Minimal sorted model `M_{min}` induced by `minimalVal S nf F w ds`. -/
def minimalModel {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) :
    SortedModel F where
  valOne j := minimalVal S nf F w ds .one j
  valDual j := minimalVal S nf F w ds .dual j

lemma minimalModel_valAt {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) :
    (minimalModel S nf F w ds).valAt t j = minimalVal S nf F w ds t j := by
  cases t <;> rfl

/-- `minimalModel` satisfies every `t-INV` Galois-closedness constraint of `S`. -/
theorem minimalModel_isGalois {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (p : FrameSort × ℕ) (hp : S.isConstrained p = true) :
    IsGaloisAt F.I p.1 ((minimalModel S nf F w ds).valAt p.1 p.2) := by
  rw [minimalModel_valAt]
  have hp' : S.isConstrained (p.1, p.2) = true := hp
  simp only [minimalVal, hp', ↓reduceIte]
  exact isGaloisAt_closureAt (baseSet nf F w ds p.1 p.2)

private lemma baseSet_subset_minimalVal {s₀ : FrameSort} (S : InequalitySystem s₀)
    (nf : SimpleAntNF s₀) (F : SortedFrame.{u}) (w : F.carrier s₀)
    (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) (t : FrameSort) (j : ℕ) :
    baseSet nf F w ds t j ⊆ minimalVal S nf F w ds t j := by
  dsimp only [minimalVal]
  split_ifs
  · exact subset_closureAt _
  · exact le_rfl

/-- `minimalModel` satisfies every `AT` conjunct of `nf` at `(w, ds)`. -/
theorem minimalModel_atsHold {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) :
    nf.AtsHold (minimalModel S nf F w ds) w ds := by
  intro a ha
  change evalRootNode w ds a.node ∈ (minimalModel S nf F w ds).valAt a.sort a.varIdx
  rw [minimalModel_valAt]
  apply baseSet_subset_minimalVal
  exact (mem_baseSet_iff nf F w ds a.sort a.varIdx _).mpr
    (.inl ⟨a, ha, a.self_mem_matchSet w ds⟩)

/-- `minimalModel` satisfies every `BOXED` conjunct of `nf` at `(w, ds)`. -/
theorem minimalModel_boxedsHold {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) :
    nf.BoxedsHold (minimalModel S nf F w ds) w ds := by
  intro b hb z hrel
  rw [minimalModel_valAt]
  apply baseSet_subset_minimalVal
  exact (mem_baseSet_iff nf F w ds b.endSort b.varIdx z).mpr
    (.inr ⟨b, hb, b.subset_matchSet_rel w ds hrel⟩)

/-- Minimality property: `minimalModel S nf F w ds` is pointwise below any model `M` satisfying
`S`'s `t-INV` constraints together with `nf.AtsHold` and `nf.BoxedsHold` at `(w, ds)`. -/
theorem minimalModel_le {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    {F : SortedFrame.{u}} (M : SortedModel F) (w : F.carrier s₀)
    (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (hgal : ∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2))
    (hats : nf.AtsHold M w ds) (hboxes : nf.BoxedsHold M w ds) :
    (minimalModel S nf F w ds).Le M := by
  intro t j
  rw [minimalModel_valAt]
  have hbase : baseSet nf F w ds t j ⊆ M.valAt t j := by
    intro z hz
    rw [mem_baseSet_iff] at hz
    rcases hz with ⟨a, ha, hza⟩ | ⟨b, hb, hzb⟩
    · exact a.matchSet_subset_of_holds w ds (hats a ha) t j hza
    · exact b.matchSet_subset_of_holds w ds (hboxes b hb) t j hzb
  dsimp only [minimalVal]
  split_ifs with hcon
  · rw [closureAt_subset_iff (hgal (t, j) hcon)]
    exact hbase
  · exact hbase

end MinimalInstantiationModel

section SyntacticMinimalSubstitution

universe u

/-- Extract the underlying variable of any `modelLang.MSTerm` (since `modelLang` has no function
symbols). -/
def termVar {β : FrameSort → Type*} : ∀ {r : FrameSort}, modelLang.MSTerm β r → β r
  | _, .var x => x
  | _, .func f _ => by cases f with | inl e => exact e.elim | inr e => exact e.elim

lemma realize_termVar_model {F : SortedFrame.{u}} (M : SortedModel F) {β : FrameSort → Type*}
    (v : ∀ s, β s → F.carrier s) :
    ∀ {r : FrameSort} (t : modelLang.MSTerm β r),
      @MSTerm.realize FrameSort modelLang F.carrier M.toModelStructure _ v _ t = v r (termVar t)
  | _, .var _ => rfl
  | _, .func f _ => by cases f with | inl e => exact e.elim | inr e => exact e.elim

lemma realize_termVar_frame {F : SortedFrame.{u}} {β : FrameSort → Type*}
    (v : ∀ s, β s → F.carrier s) :
    ∀ {r : FrameSort} (t : modelLang.MSTerm β r),
      @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _ v _
        (.var (termVar t)) = v r (termVar t)
  | _, _ => rfl

/-- Syntactic equality formula `z =' a.node` in `frameLang` when `a` matches `(t, j)`. -/
def AtAtom.matchEqFormula {s₀ : FrameSort} {Γ : List FrameSort}
    (t : FrameSort) (j : ℕ) (a : AtAtom s₀ Γ) :
    Option (frameLang.MSBoundedFormula (RootVar s₀) (t :: Γ)) :=
  match t, a with
  | .one, ⟨.one, i, node⟩ =>
    if i = j then some (.equal (bvar0 .one) (.var (Sum.map id BVar.succ node))) else none
  | .dual, ⟨.dual, i, node⟩ =>
    if i = j then some (.equal (bvar0 .dual) (.var (Sum.map id BVar.succ node))) else none
  | _, _ => none

lemma AtAtom.realize_matchEqFormula {s₀ : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r)
    (t : FrameSort) (j : ℕ) (a : AtAtom s₀ Γ) {φ : frameLang.MSBoundedFormula (RootVar s₀) (t :: Γ)}
    (h : a.matchEqFormula t j = some φ) (z : F.carrier t) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        φ (RootVar.eval w) (BVar.cons z ds) ↔ z ∈ a.matchSet w ds t j := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rcases a with ⟨sa, i, node⟩
  cases t <;> cases sa <;> simp only [AtAtom.matchEqFormula, AtAtom.matchSet] at h ⊢
  all_goals try cases h
  · split_ifs at h with hij
    · obtain rfl := Option.some.inj h
      simp only [hij, ↓reduceIte, MSBoundedFormula.realize_equal]
      have hn : @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (RootVar.eval w r) (fun u ↦ BVar.cons z ds u)) _
          (.var (Sum.map id BVar.succ node)) = evalRootNode w ds node := by cases node <;> rfl
      rw [hn]; exact Iff.rfl
  · split_ifs at h with hij
    · obtain rfl := Option.some.inj h
      simp only [hij, ↓reduceIte, MSBoundedFormula.realize_equal]
      have hn : @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (RootVar.eval w r) (fun u ↦ BVar.cons z ds u)) _
          (.var (Sum.map id BVar.succ node)) = evalRootNode w ds node := by cases node <;> rfl
      rw [hn]; exact Iff.rfl

lemma AtAtom.mem_matchSet_exists_formula {s₀ : FrameSort} {Γ : List FrameSort}
    {F : SortedFrame.{u}} (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r)
    (t : FrameSort) (j : ℕ) (a : AtAtom s₀ Γ) {z : F.carrier t}
    (hz : z ∈ a.matchSet w ds t j) :
    ∃ φ, a.matchEqFormula t j = some φ := by
  rcases a with ⟨sa, i, node⟩
  cases t <;> cases sa <;> simp only [AtAtom.matchSet, AtAtom.matchEqFormula] at hz ⊢
  all_goals try exact False.elim hz
  · split_ifs at hz with hij
    · exact ⟨.equal (bvar0 .one) (.var (Sum.map id BVar.succ node)),
        by simp only [hij, ↓reduceIte]⟩
    · exact False.elim hz
  · split_ifs at hz with hij
    · exact ⟨.equal (bvar0 .dual) (.var (Sum.map id BVar.succ node)),
        by simp only [hij, ↓reduceIte]⟩
    · exact False.elim hz

/-- Syntactic relational formula `c.Rel node z` in `frameLang` when `b` matches `(t, j)`. -/
def BoxedAtom.matchRelFormula {s₀ : FrameSort} {Γ : List FrameSort}
    (t : FrameSort) (j : ℕ) (b : BoxedAtom s₀ Γ) :
    Option (frameLang.MSBoundedFormula (RootVar s₀) (t :: Γ)) :=
  match t, b with
  | .one, ⟨_, .one, c, i, node⟩ =>
    if i = j then some (c.relFormula (.var (Sum.map id BVar.succ node)) (bvar0 .one)) else none
  | .dual, ⟨_, .dual, c, i, node⟩ =>
    if i = j then some (c.relFormula (.var (Sum.map id BVar.succ node)) (bvar0 .dual)) else none
  | _, _ => none

lemma BoxedAtom.realize_matchRelFormula {s₀ : FrameSort} {Γ : List FrameSort}
    {F : SortedFrame.{u}} (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r)
    (t : FrameSort) (j : ℕ) (b : BoxedAtom s₀ Γ)
    {φ : frameLang.MSBoundedFormula (RootVar s₀) (t :: Γ)}
    (h : b.matchRelFormula t j = some φ) (z : F.carrier t) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        φ (RootVar.eval w) (BVar.cons z ds) ↔ z ∈ b.matchSet w ds t j := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rcases b with ⟨ss, es, c, i, node⟩
  cases t <;> cases es <;> simp only [BoxedAtom.matchRelFormula, BoxedAtom.matchSet] at h ⊢
  all_goals try cases h
  · split_ifs at h with hij
    · obtain rfl := Option.some.inj h
      simp only [hij, ↓reduceIte, c.realize_relFormula]
      have hn : @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (RootVar.eval w r) (fun u ↦ BVar.cons z ds u)) _
          (.var (Sum.map id BVar.succ node)) = evalRootNode w ds node := by cases node <;> rfl
      rw [hn]; exact Iff.rfl
  · split_ifs at h with hij
    · obtain rfl := Option.some.inj h
      simp only [hij, ↓reduceIte, c.realize_relFormula]
      have hn : @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (RootVar.eval w r) (fun u ↦ BVar.cons z ds u)) _
          (.var (Sum.map id BVar.succ node)) = evalRootNode w ds node := by cases node <;> rfl
      rw [hn]; exact Iff.rfl

lemma BoxedAtom.mem_matchSet_exists_formula {s₀ : FrameSort} {Γ : List FrameSort}
    {F : SortedFrame.{u}} (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r)
    (t : FrameSort) (j : ℕ) (b : BoxedAtom s₀ Γ) {z : F.carrier t}
    (hz : z ∈ b.matchSet w ds t j) :
    ∃ φ, b.matchRelFormula t j = some φ := by
  rcases b with ⟨ss, es, c, i, node⟩
  cases t <;> cases es <;> simp only [BoxedAtom.matchSet, BoxedAtom.matchRelFormula] at hz ⊢
  all_goals try exact False.elim hz
  · split_ifs at hz with hij
    · exact ⟨c.relFormula (.var (Sum.map id BVar.succ node)) (bvar0 .one),
        by simp only [hij, ↓reduceIte]⟩
    · exact False.elim hz
  · split_ifs at hz with hij
    · exact ⟨c.relFormula (.var (Sum.map id BVar.succ node)) (bvar0 .dual),
        by simp only [hij, ↓reduceIte]⟩
    · exact False.elim hz

/-- Pure `frameLang` disjunction defining `baseSet nf F w ds t j`. -/
def baseFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) (t : FrameSort) (j : ℕ) :
    frameLang.MSBoundedFormula (RootVar s₀) (t :: nf.vars) :=
  MSBoundedFormula.listSup
    (nf.ats.filterMap (AtAtom.matchEqFormula t j) ++
     nf.boxeds.filterMap (BoxedAtom.matchRelFormula t j))

theorem realize_baseFormula {s₀ : FrameSort} (nf : SimpleAntNF s₀) (F : SortedFrame.{u})
    (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) (z : F.carrier t) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (baseFormula nf t j) (RootVar.eval w) (BVar.cons z ds) ↔
      z ∈ baseSet nf F w ds t j := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [baseFormula, MSBoundedFormula.realize_listSup, mem_baseSet_iff]
  constructor
  · rintro ⟨φ, hmem, hreal⟩
    rcases List.mem_append.mp hmem with ha | hb
    · rcases List.mem_filterMap.mp ha with ⟨a, ha, hsome⟩
      exact .inl ⟨a, ha, (a.realize_matchEqFormula w ds t j hsome z).mp hreal⟩
    · rcases List.mem_filterMap.mp hb with ⟨b, hb, hsome⟩
      exact .inr ⟨b, hb, (b.realize_matchRelFormula w ds t j hsome z).mp hreal⟩
  · rintro (⟨a, ha, hza⟩ | ⟨b, hb, hzb⟩)
    · obtain ⟨φ, hsome⟩ := a.mem_matchSet_exists_formula w ds t j hza
      exact ⟨φ, List.mem_append_left _ (List.mem_filterMap.mpr ⟨a, ha, hsome⟩),
        (a.realize_matchEqFormula w ds t j hsome z).mpr hza⟩
    · obtain ⟨φ, hsome⟩ := b.mem_matchSet_exists_formula w ds t j hzb
      exact ⟨φ, List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, hb, hsome⟩),
        (b.realize_matchRelFormula w ds t j hsome z).mpr hzb⟩

/-- Variable lifting from `(t₀ :: Γ)` into `(t₀ :: t₁ :: t₀ :: Γ)` mapping `.zero` to inner `.zero`
and skipping `t₁, t₀`. -/
def liftClosureVarMap {s : FrameSort} {Γ : List FrameSort} {t₀ t₁ : FrameSort} :
    ∀ ⦃r : FrameSort⦄, RootVar s r ⊕ BVar (t₀ :: Γ) r →
      RootVar s r ⊕ BVar (t₀ :: t₁ :: t₀ :: Γ) r
  | _, .inl a => .inl a
  | _, .inr .zero => .inr .zero
  | _, .inr (.succ v) => .inr (.succ (.succ (.succ v)))

/-- Syntactic sort-`1` Galois closure formula `∀^∂ y (x I y → ∃^1 z (z I y ∧ ψ(z)))`. -/
def closureOneFormula {s : FrameSort} {Γ : List FrameSort}
    (ψ : frameLang.MSBoundedFormula (RootVar s) (.one :: Γ)) :
    frameLang.MSBoundedFormula (RootVar s) (.one :: Γ) :=
  (relIFormula (bvar1 .dual .one) (bvar0 .dual) ⟹
    (relIFormula (bvar0 .one) (bvar1 .one .dual) ⊓
      ψ.mapVars (liftClosureVarMap (t₀ := .one) (t₁ := .dual))).ex .one).all .dual

/-- Syntactic sort-`∂` Galois closure formula `∀^1 x (x I y → ∃^∂ v (x I v ∧ ψ(v)))`. -/
def closureDualFormula {s : FrameSort} {Γ : List FrameSort}
    (ψ : frameLang.MSBoundedFormula (RootVar s) (.dual :: Γ)) :
    frameLang.MSBoundedFormula (RootVar s) (.dual :: Γ) :=
  (relIFormula (bvar0 .one) (bvar1 .one .dual) ⟹
    (relIFormula (bvar1 .dual .one) (bvar0 .dual) ⊓
      ψ.mapVars (liftClosureVarMap (t₀ := .dual) (t₁ := .one))).ex .dual).all .one

lemma realize_closureOneFormula {s : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (ψ : frameLang.MSBoundedFormula (RootVar s) (.one :: Γ))
    (w : F.carrier s) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r) (x : F.Z₁) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (closureOneFormula ψ) (RootVar.eval w) (BVar.cons x ds) ↔
      x ∈ closureOne F.I {z : F.Z₁ |
        @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
          ψ (RootVar.eval w) (BVar.cons z ds)} := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [← rhoI_lambdaI_eq_closureOne, closureOneFormula, MSBoundedFormula.realize_all]
  change (∀ y : F.Z₂, _) ↔ ∀ y : F.Z₂, F.I x y → ∃ z : F.Z₁, F.I z y ∧ _
  refine forall_congr' fun y ↦ ?_
  rw [MSBoundedFormula.realize_imp, realize_relIFormula]
  refine imp_congr (by rfl) ?_
  rw [MSBoundedFormula.realize_ex]
  refine exists_congr fun z ↦ ?_
  rw [MSBoundedFormula.realize_inf, realize_relIFormula, MSBoundedFormula.realize_mapVars]
  refine and_congr (by rfl) ?_
  have hv : (fun r a ↦ Sum.elim (RootVar.eval w r)
      (fun u ↦ BVar.cons z (BVar.cons y (BVar.cons x ds)) u)
      (liftClosureVarMap (t₀ := .one) (t₁ := .dual) (.inl a))) = RootVar.eval w := by
    funext r a; rfl
  have hxs : (fun ⦃r⦄ u ↦ Sum.elim (RootVar.eval w r)
      (fun u' ↦ BVar.cons z (BVar.cons y (BVar.cons x ds)) u')
      (liftClosureVarMap (t₀ := .one) (t₁ := .dual) (.inr u))) = BVar.cons z ds := by
    funext r u; cases u <;> rfl
  rw [hv, hxs]; exact Iff.rfl

lemma realize_closureDualFormula {s : FrameSort} {Γ : List FrameSort} {F : SortedFrame.{u}}
    (ψ : frameLang.MSBoundedFormula (RootVar s) (.dual :: Γ))
    (w : F.carrier s) (ds : ∀ ⦃r⦄, BVar Γ r → F.carrier r) (y : F.Z₂) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (closureDualFormula ψ) (RootVar.eval w) (BVar.cons y ds) ↔
      y ∈ closureDual F.I {v : F.Z₂ |
        @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
          ψ (RootVar.eval w) (BVar.cons v ds)} := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [← rhoDualI_lambdaDualI_eq_closureDual, closureDualFormula, MSBoundedFormula.realize_all]
  change (∀ x : F.Z₁, _) ↔ ∀ x : F.Z₁, F.I x y → ∃ v : F.Z₂, F.I x v ∧ _
  refine forall_congr' fun x ↦ ?_
  rw [MSBoundedFormula.realize_imp, realize_relIFormula]
  refine imp_congr (by rfl) ?_
  rw [MSBoundedFormula.realize_ex]
  refine exists_congr fun v ↦ ?_
  rw [MSBoundedFormula.realize_inf, realize_relIFormula, MSBoundedFormula.realize_mapVars]
  refine and_congr (by rfl) ?_
  have hv : (fun r a ↦ Sum.elim (RootVar.eval w r)
      (fun u ↦ BVar.cons v (BVar.cons x (BVar.cons y ds)) u)
      (liftClosureVarMap (t₀ := .dual) (t₁ := .one) (.inl a))) = RootVar.eval w := by
    funext r a; rfl
  have hxs : (fun ⦃r⦄ u ↦ Sum.elim (RootVar.eval w r)
      (fun u' ↦ BVar.cons v (BVar.cons x (BVar.cons y ds)) u')
      (liftClosureVarMap (t₀ := .dual) (t₁ := .one) (.inr u))) = BVar.cons v ds := by
    funext r u; cases u <;> rfl
  rw [hv, hxs]; exact Iff.rfl

/-- Pure `frameLang` minimal instantiation formula `λ_P(z)` for propositional variable `(t, j)`:
Galois closure of `baseFormula` if `(t, j)` is constrained in `S`, and `baseFormula` otherwise. -/
def lambdaFormula {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (t : FrameSort) (j : ℕ) :
    frameLang.MSBoundedFormula (RootVar s₀) (t :: nf.vars) :=
  if S.isConstrained (t, j) then
    match t with
    | .one => closureOneFormula (baseFormula nf .one j)
    | .dual => closureDualFormula (baseFormula nf .dual j)
  else baseFormula nf t j

theorem realize_lambdaFormula {s₀ : FrameSort} (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (F : SortedFrame.{u}) (w : F.carrier s₀) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) (z : F.carrier t) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (lambdaFormula S nf t j) (RootVar.eval w) (BVar.cons z ds) ↔
      z ∈ minimalVal S nf F w ds t j := by
  dsimp only [lambdaFormula, minimalVal]
  split_ifs with hcon
  · cases t with
    | one =>
      rw [realize_closureOneFormula]
      have hset : {z' : F.Z₁ |
          @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
            (baseFormula nf .one j) (RootVar.eval w) (BVar.cons z' ds)} =
          baseSet nf F w ds .one j := by
        ext z'; exact realize_baseFormula nf F w ds .one j z'
      rw [hset]; exact Iff.rfl
    | dual =>
      rw [realize_closureDualFormula]
      have hset : {v' : F.Z₂ |
          @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
            (baseFormula nf .dual j) (RootVar.eval w) (BVar.cons v' ds)} =
          baseSet nf F w ds .dual j := by
        ext v'; exact realize_baseFormula nf F w ds .dual j v'
      rw [hset]; exact Iff.rfl
  · exact realize_baseFormula nf F w ds t j z

/-- Variable map substituting a target node `y` for the leading argument of `lam t j` while
embedding `nf.vars` into `Γ` via `ρ`. -/
def substVarMap {s : FrameSort} {Ω Γ : List FrameSort}
    (ρ : ∀ ⦃r⦄, BVar Ω r → BVar Γ r) {t : FrameSort} (y : RootVar s t ⊕ BVar Γ t) :
    ∀ ⦃r : FrameSort⦄, RootVar s r ⊕ BVar (t :: Ω) r → RootVar s r ⊕ BVar Γ r
  | _, .inl a => .inl a
  | _, .inr .zero => y
  | _, .inr (.succ v) => .inr (ρ v)

/-- Substitute pure `frameLang` formulas `lam t j` for all propositional predicates `P_j`/`P^j`
in a `modelLang` bounded formula over any context `Γ` extending `nf.vars` via `ρ`. -/
def substPropFormula {s : FrameSort} (nf : SimpleAntNF s)
    (lam : ∀ t, ℕ → frameLang.MSBoundedFormula (RootVar s) (t :: nf.vars)) :
    ∀ {Γ : List FrameSort}, (∀ ⦃r⦄, BVar nf.vars r → BVar Γ r) →
      modelLang.MSBoundedFormula (RootVar s) Γ →
      frameLang.MSBoundedFormula (RootVar s) Γ
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (.var (termVar t₁)) (.var (termVar t₂))
  | _, _, .rel (.inl rf) ts => .rel rf (fun i ↦ .var (termVar (ts i)))
  | _, ρ, .rel (.inr (.prop t j)) ts => (lam t j).mapVars (substVarMap ρ (termVar (ts 0)))
  | _, ρ, .imp φ₁ φ₂ => .imp (substPropFormula nf lam ρ φ₁) (substPropFormula nf lam ρ φ₂)
  | _, ρ, .all r φ => .all r (substPropFormula nf lam (fun _ v ↦ .succ (ρ v)) φ)

/-- `SortedModel F` interpreting `(t, j)` via `lam t j` at `(w, ds)`. -/
def modelOfLam {s : FrameSort} (nf : SimpleAntNF s)
    (lam : ∀ t, ℕ → frameLang.MSBoundedFormula (RootVar s) (t :: nf.vars))
    (F : SortedFrame.{u}) (w : F.carrier s) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) :
    SortedModel F where
  valOne j := {z : F.Z₁ |
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
      (lam .one j) (RootVar.eval w) (BVar.cons z ds)}
  valDual j := {z : F.Z₂ |
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
      (lam .dual j) (RootVar.eval w) (BVar.cons z ds)}

lemma modelOfLam_valAt {s : FrameSort} (nf : SimpleAntNF s)
    (lam : ∀ t, ℕ → frameLang.MSBoundedFormula (RootVar s) (t :: nf.vars))
    (F : SortedFrame.{u}) (w : F.carrier s) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r)
    (t : FrameSort) (j : ℕ) (z : F.carrier t) :
    z ∈ (modelOfLam nf lam F w ds).valAt t j ↔
      @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (lam t j) (RootVar.eval w) (BVar.cons z ds) := by
  cases t <;> exact Iff.rfl

/-- Syntactic predicate substitution agrees semantically with evaluating in `modelOfLam`. -/
theorem realize_substPropFormula {s : FrameSort} (nf : SimpleAntNF s)
    (lam : ∀ t, ℕ → frameLang.MSBoundedFormula (RootVar s) (t :: nf.vars))
    {F : SortedFrame.{u}} (w : F.carrier s) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) :
    ∀ {Γ : List FrameSort} (ρ : ∀ ⦃r⦄, BVar nf.vars r → BVar Γ r)
      (φ : modelLang.MSBoundedFormula (RootVar s) Γ)
      (ys : ∀ ⦃r⦄, BVar Γ r → F.carrier r),
      (∀ ⦃r⦄ (v : BVar nf.vars r), ys (ρ v) = ds v) →
      (@MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
          (substPropFormula nf lam ρ φ) (RootVar.eval w) ys ↔
        @MSBoundedFormula.Realize FrameSort modelLang F.carrier
            (modelOfLam nf lam F w ds).toModelStructure _ _
          φ (RootVar.eval w) ys)
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, ys, _ => by
    let _ : frameLang.MSStructure F.carrier := F.toMSStructure
    let _ : modelLang.MSStructure F.carrier := (modelOfLam nf lam F w ds).toModelStructure
    dsimp only [substPropFormula]
    rw [MSBoundedFormula.realize_equal, MSBoundedFormula.realize_equal,
      realize_termVar_frame, realize_termVar_frame,
      realize_termVar_model, realize_termVar_model]
  | _, _, .rel (.inl rf) ts, ys, _ => by
    let _ : frameLang.MSStructure F.carrier := F.toMSStructure
    let _ : modelLang.MSStructure F.carrier := (modelOfLam nf lam F w ds).toModelStructure
    dsimp only [substPropFormula]
    have hr' : @MSBoundedFormula.Realize FrameSort modelLang F.carrier
        (modelOfLam nf lam F w ds).toModelStructure _ _
        (MSBoundedFormula.rel (Sum.inl rf : modelLang.Relations _ _) ts)
        (RootVar.eval w) ys ↔
      (fun i ↦ @MSTerm.realize FrameSort modelLang F.carrier
          (modelOfLam nf lam F w ds).toModelStructure _
          (fun r ↦ Sum.elim (RootVar.eval w r) (@ys r)) _ (ts i)) ∈
        F.toMSStructure.relMap rf := Iff.rfl
    rw [MSBoundedFormula.realize_rel, hr']
    simp only [realize_termVar_frame, realize_termVar_model]
  | _, ρ, .rel (.inr (.prop t j)) ts, ys, hρ => by
    let _ : frameLang.MSStructure F.carrier := F.toMSStructure
    let _ : modelLang.MSStructure F.carrier := (modelOfLam nf lam F w ds).toModelStructure
    dsimp only [substPropFormula]
    have hr : @MSBoundedFormula.Realize FrameSort modelLang F.carrier
        (modelOfLam nf lam F w ds).toModelStructure _ _
        (MSBoundedFormula.rel (Sum.inr (PropRel.prop t j)) ts) (RootVar.eval w) ys ↔
      @MSTerm.realize FrameSort modelLang F.carrier
          (modelOfLam nf lam F w ds).toModelStructure _
          (fun r ↦ Sum.elim (RootVar.eval w r) (@ys r)) _ (ts 0) ∈
        (modelOfLam nf lam F w ds).valAt t j := Iff.rfl
    rw [MSBoundedFormula.realize_mapVars, hr, realize_termVar_model, modelOfLam_valAt]
    have hv : (fun r a ↦ Sum.elim (RootVar.eval w r) (@ys r)
        (substVarMap ρ (termVar (ts 0)) (.inl a))) = RootVar.eval w := by
      funext r a; rfl
    have hxs : (fun ⦃r⦄ u ↦ Sum.elim (RootVar.eval w r) (@ys r)
        (substVarMap ρ (termVar (ts 0)) (.inr u))) =
        BVar.cons (Sum.elim (RootVar.eval w t) (@ys t) (termVar (ts 0))) ds := by
      funext r u; cases u with | zero => rfl | succ v => exact hρ v
    rw [hv, hxs]
  | _, ρ, .imp φ₁ φ₂, ys, hρ => by
    let _ : frameLang.MSStructure F.carrier := F.toMSStructure
    let _ : modelLang.MSStructure F.carrier := (modelOfLam nf lam F w ds).toModelStructure
    dsimp only [substPropFormula]
    rw [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_imp,
      realize_substPropFormula nf lam w ds ρ φ₁ ys hρ,
      realize_substPropFormula nf lam w ds ρ φ₂ ys hρ]
  | _, ρ, .all r φ, ys, hρ => by
    let _ : frameLang.MSStructure F.carrier := F.toMSStructure
    let _ : modelLang.MSStructure F.carrier := (modelOfLam nf lam F w ds).toModelStructure
    dsimp only [substPropFormula]
    rw [MSBoundedFormula.realize_all, MSBoundedFormula.realize_all]
    refine forall_congr' fun a ↦
      realize_substPropFormula nf lam w ds (fun _ v ↦ .succ (ρ v)) φ (BVar.cons a ys) hρ

lemma realize_substPropFormula_nil {s : FrameSort} (S : InequalitySystem s) (nf : SimpleAntNF s)
    {F : SortedFrame.{u}} (w : F.carrier s) (ds : ∀ ⦃r⦄, BVar nf.vars r → F.carrier r) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (substPropFormula nf (lambdaFormula S nf) (fun _ v ↦ v)
          (S.cons.stdTrans (α := RootVar s) (Γ := nf.vars) (.inl .root)))
        (RootVar.eval w) ds ↔
      w ∈ S.cons.evalSet (minimalModel S nf F w ds) := by
  have heq : (minimalModel S nf F w ds) = modelOfLam nf (lambdaFormula S nf) F w ds := by
    apply SortedModel.ext
    · funext j; ext z
      change z ∈ (minimalModel S nf F w ds).valAt .one j ↔
        z ∈ (modelOfLam nf (lambdaFormula S nf) F w ds).valAt .one j
      rw [minimalModel_valAt, modelOfLam_valAt]
      exact (realize_lambdaFormula S nf F w ds .one j z).symm
    · funext j; ext z
      change z ∈ (minimalModel S nf F w ds).valAt .dual j ↔
        z ∈ (modelOfLam nf (lambdaFormula S nf) F w ds).valAt .dual j
      rw [minimalModel_valAt, modelOfLam_valAt]
      exact (realize_lambdaFormula S nf F w ds .dual j z).symm
  have hsub := realize_substPropFormula nf (lambdaFormula S nf) w ds (fun _ v ↦ v)
    (S.cons.stdTrans (α := RootVar s) (Γ := nf.vars) (.inl .root)) ds (fun _ _ ↦ rfl)
  rw [hsub, SortedFormula.realize_stdTrans, ← heq]
  rfl

end SyntacticMinimalSubstitution

section LocalCorrespondentTheorem

universe u

/-- Explicit pure `frameLang` first-order local correspondent (Steps 5--6 of Section 4.2):
`∀ z₁ ... zᵣ (REL → ST_u(cons)[P := λ_P])` when `S.ant` is `⊥`-free, and `⊤` when `S.ant`
contains `⊥`. -/
def InequalitySystem.localCorrespondent {s : FrameSort} (S : InequalitySystem s) :
    frameLang.MSFormula (RootVar s) :=
  if S.ant.containsBot then ⊤
  else
    let nf := extractSimpleAntNF S.ant
    allsClosed nf.vars
      (nf.relFormula ⟹
        substPropFormula nf (lambdaFormula S nf) (fun _ v ↦ v) (S.cons.stdTrans (.inl .root)))

/-- Variable mapping turning the single free root variable into bound variable `0` of sort `s`. -/
def rootToSentenceVarMap (s : FrameSort) :
    ∀ ⦃r : FrameSort⦄, RootVar s r ⊕ BVar ([] : List FrameSort) r → Empty ⊕ BVar [s] r
  | _, .inl .root => .inr .zero
  | _, .inr v => nomatch v

/-- Quantify the single free root variable `u : RootVar s` universally to form a pure `frameLang`
first-order sentence. -/
def localFormulaToSentence {s : FrameSort} (Φ : frameLang.MSFormula (RootVar s)) :
    frameLang.MSSentence :=
  (Φ.mapVars (rootToSentenceVarMap s)).all s

theorem realize_localFormulaToSentence_iff {s : FrameSort} (Φ : frameLang.MSFormula (RootVar s))
    (F : SortedFrame.{u}) :
    @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence Φ) ↔
      ∀ w : F.carrier s,
        @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          Φ (RootVar.eval w) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [localFormulaToSentence, MSSentence.realize_iff, MSBoundedFormula.realize_all]
  refine forall_congr' fun w ↦ ?_
  rw [MSBoundedFormula.realize_mapVars, MSFormula.realize_iff]
  have hv : (fun r (a : RootVar s r) ↦ Sum.elim Empty.elim (fun u ↦ BVar.cons w BVar.elimNil u)
      (rootToSentenceVarMap s (.inl a))) = RootVar.eval w := by
    funext r a; cases a; rfl
  have hxs : (fun ⦃r⦄ (u : BVar [] r) ↦ Sum.elim Empty.elim (fun u' ↦ BVar.cons w BVar.elimNil u')
      (rootToSentenceVarMap s (.inr u))) = BVar.elimNil := by
    funext r u; exact nomatch u
  rw [hv, hxs]

/-- Local (worldwise) Step 5--6 elimination theorem: for any simple antecedent `S.ant` and positive
consequent `S.cons` (in particular any canonical `S`), guarded second-order satisfaction at `w`
across all `t-INV`-satisfying models is equivalent to realizing `S.localCorrespondent` at `w`
on **every** sorted frame `F`. -/
theorem InequalitySystem.localCorrespondent_correct_local {s : FrameSort}
    (S : InequalitySystem s) (hsimp : S.ant.IsSimpleAntecedent) (hpos : S.cons.IsPositive)
    (F : SortedFrame.{u}) (w : F.carrier s) :
    (∀ M : SortedModel F,
      (∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) →
      w ∈ S.ant.evalSet M → w ∈ S.cons.evalSet M) ↔
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
      S.localCorrespondent (RootVar.eval w) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  dsimp only [InequalitySystem.localCorrespondent]
  split_ifs with hbot
  · change _ ↔ (⊤ : frameLang.MSFormula (RootVar s)).Realize (RootVar.eval w)
    rw [MSFormula.realize_iff, MSBoundedFormula.realize_top, iff_true]
    intro M _ hmem
    have he := SortedFormula.evalSet_eq_empty_of_isSimpleAntecedent_containsBot M S.ant hsimp hbot
    rw [he] at hmem
    exact False.elim hmem
  · have hnb : S.ant.containsBot = false := Bool.eq_false_iff.mpr hbot
    let nf := extractSimpleAntNF S.ant
    rw [realize_allsClosed_iff]
    change _ ↔ ∀ ds : (∀ ⦃r⦄, BVar nf.vars r → F.carrier r),
      (nf.relFormula ⟹ substPropFormula nf (lambdaFormula S nf) (fun _ v ↦ v)
        (S.cons.stdTrans (α := RootVar s) (Γ := nf.vars) (.inl .root))).Realize
        (RootVar.eval w) ds
    simp only [MSBoundedFormula.realize_imp, nf.realize_relFormula_iff,
      realize_substPropFormula_nil]
    constructor
    · intro h ds hrels
      exact h (minimalModel S nf F w ds) (minimalModel_isGalois S nf F w ds)
        ((extractSimpleAntNF_sound (minimalModel S nf F w ds) S.ant hsimp hnb w).mp
          ⟨ds, hrels, minimalModel_atsHold S nf F w ds, minimalModel_boxedsHold S nf F w ds⟩)
    · intro h M hgal hwa
      obtain ⟨ds, hrels, hats, hboxes⟩ :=
        (extractSimpleAntNF_sound M S.ant hsimp hnb w).mpr hwa
      have hmin := h ds hrels
      have hle := minimalModel_le S nf M w ds hgal hats hboxes
      exact SortedFormula.evalSet_mono_of_isPositive hle hpos hmin

/-- Frame-wide Step 5--6 elimination theorem: for any `S.IsCanonicalSahlqvist` with
`S.WellFormedCvc` on any `F : SortedFrame`, constrained frame validity of `S`
(and `S.GuardedSOValid F`) is equivalent to first-order frame validity
`F.carrier ⊨ localFormulaToSentence S.localCorrespondent`. -/
theorem InequalitySystem.localCorrespondent_correct {s : FrameSort} (S : InequalitySystem s)
    (hcan : S.IsCanonicalSahlqvist) (hwf : S.WellFormedCvc) (F : SortedFrame.{u}) :
    (∀ M : SortedModel F, S.SatisfiesConstraints M → S.mainSequent.ValidInModel M) ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence S.localCorrespondent) := by
  rw [← S.guardedSOValid_iff_frameValid hwf F, realize_localFormulaToSentence_iff]
  have h1 : S.GuardedSOValid F ↔
      ∀ (w : F.carrier s) (M : SortedModel F),
        (∀ p, S.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) →
        w ∈ S.ant.evalSet M → w ∈ S.cons.evalSet M := by
    change (∀ M : SortedModel F, _) ↔ _
    simp only [S.realize_guardedSOFirstOrder_iff]
    exact ⟨fun h w M hgal hw ↦ h M hgal hw, fun h M hgal w hw ↦ h w M hgal hw⟩
  rw [h1]
  exact forall_congr' fun w ↦
    S.localCorrespondent_correct_local hcan.1.1 hcan.1.2 F w

private lemma AtAtom.frameOnlyRels_matchEqFormula (allowNeg allowImp : Bool)
    {s₀ : FrameSort} {Γ : List FrameSort} (t : FrameSort) (j : ℕ) (a : AtAtom s₀ Γ)
    {φ : frameLang.MSBoundedFormula (RootVar s₀) (t :: Γ)}
    (h : a.matchEqFormula t j = some φ) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) φ := by
  rcases a with ⟨sa, i, node⟩
  cases t <;> cases sa <;> simp only [AtAtom.matchEqFormula] at h
  all_goals try cases h
  · split_ifs at h
    obtain rfl := Option.some.inj h; exact frameOnlyRels_equal _ _
  · split_ifs at h
    obtain rfl := Option.some.inj h; exact frameOnlyRels_equal _ _

private lemma BoxedAtom.frameOnlyRels_matchRelFormula (allowNeg allowImp : Bool)
    {s₀ : FrameSort} {Γ : List FrameSort} (t : FrameSort) (j : ℕ) (b : BoxedAtom s₀ Γ)
    (hb : b.chain.onlyOps allowNeg = true)
    {φ : frameLang.MSBoundedFormula (RootVar s₀) (t :: Γ)}
    (h : b.matchRelFormula t j = some φ) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) φ := by
  rcases b with ⟨ss, es, c, i, node⟩
  cases t <;> cases es <;> simp only [BoxedAtom.matchRelFormula] at h
  all_goals try cases h
  · split_ifs at h
    obtain rfl := Option.some.inj h
    exact c.frameOnlyRels_relFormula allowNeg allowImp _ _ hb
  · split_ifs at h
    obtain rfl := Option.some.inj h
    exact c.frameOnlyRels_relFormula allowNeg allowImp _ _ hb

lemma frameOnlyRels_baseFormula (allowNeg allowImp : Bool) {s₀ : FrameSort}
    (nf : SimpleAntNF s₀) (hboxes : ∀ b ∈ nf.boxeds, b.chain.onlyOps allowNeg = true)
    (t : FrameSort) (j : ℕ) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (baseFormula nf t j) := by
  dsimp only [baseFormula]
  rw [frameOnlyRels_listSup]
  intro φ hφ
  rcases List.mem_append.mp hφ with ha | hb
  · rcases List.mem_filterMap.mp ha with ⟨a, _, hsome⟩
    exact a.frameOnlyRels_matchEqFormula allowNeg allowImp t j hsome
  · rcases List.mem_filterMap.mp hb with ⟨b, hbmem, hsome⟩
    exact b.frameOnlyRels_matchRelFormula allowNeg allowImp t j (hboxes b hbmem) hsome

private lemma frameOnlyRels_closureOneFormula (allowNeg allowImp : Bool)
    {s : FrameSort} {Γ : List FrameSort}
    (ψ : frameLang.MSBoundedFormula (RootVar s) (.one :: Γ))
    (hψ : FrameOnlyRels (FrameRel.allows allowNeg allowImp) ψ) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (closureOneFormula ψ) := by
  dsimp only [closureOneFormula]
  rw [frameOnlyRels_all, frameOnlyRels_imp]
  refine ⟨frameOnlyRels_relIFormula _ _, ?_⟩
  rw [frameOnlyRels_ex, frameOnlyRels_inf]
  exact ⟨frameOnlyRels_relIFormula _ _, (frameOnlyRels_mapVars _ _).mpr hψ⟩

private lemma frameOnlyRels_closureDualFormula (allowNeg allowImp : Bool)
    {s : FrameSort} {Γ : List FrameSort}
    (ψ : frameLang.MSBoundedFormula (RootVar s) (.dual :: Γ))
    (hψ : FrameOnlyRels (FrameRel.allows allowNeg allowImp) ψ) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (closureDualFormula ψ) := by
  dsimp only [closureDualFormula]
  rw [frameOnlyRels_all, frameOnlyRels_imp]
  refine ⟨frameOnlyRels_relIFormula _ _, ?_⟩
  rw [frameOnlyRels_ex, frameOnlyRels_inf]
  exact ⟨frameOnlyRels_relIFormula _ _, (frameOnlyRels_mapVars _ _).mpr hψ⟩

lemma frameOnlyRels_lambdaFormula (allowNeg allowImp : Bool) {s₀ : FrameSort}
    (S : InequalitySystem s₀) (nf : SimpleAntNF s₀)
    (hboxes : ∀ b ∈ nf.boxeds, b.chain.onlyOps allowNeg = true) (t : FrameSort) (j : ℕ) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (lambdaFormula S nf t j) := by
  dsimp only [lambdaFormula]
  split_ifs
  · cases t with
    | one =>
      exact frameOnlyRels_closureOneFormula allowNeg allowImp _
        (frameOnlyRels_baseFormula allowNeg allowImp nf hboxes .one j)
    | dual =>
      exact frameOnlyRels_closureDualFormula allowNeg allowImp _
        (frameOnlyRels_baseFormula allowNeg allowImp nf hboxes .dual j)
  · exact frameOnlyRels_baseFormula allowNeg allowImp nf hboxes t j

lemma frameOnlyRels_substPropFormula (allowNeg allowImp : Bool) {s : FrameSort}
    (nf : SimpleAntNF s)
    (lam : ∀ t, ℕ → frameLang.MSBoundedFormula (RootVar s) (t :: nf.vars))
    (hlam : ∀ t j, FrameOnlyRels (FrameRel.allows allowNeg allowImp) (lam t j)) :
    ∀ {Γ : List FrameSort} (ρ : ∀ ⦃r⦄, BVar nf.vars r → BVar Γ r)
      (φ : modelLang.MSBoundedFormula (RootVar s) Γ),
      ModelFrameOnlyRels (FrameRel.allows allowNeg allowImp) φ →
      FrameOnlyRels (FrameRel.allows allowNeg allowImp) (substPropFormula nf lam ρ φ)
  | _, _, .falsum, _ => frameOnlyRels_bot
  | _, _, .equal _ _, _ => frameOnlyRels_equal _ _
  | _, _, .rel (.inl rf) _, h => by
    dsimp only [substPropFormula]
    exact h
  | _, ρ, .rel (.inr (.prop t j)) ts, _ => by
    dsimp only [substPropFormula]
    exact (frameOnlyRels_mapVars (substVarMap ρ (termVar (ts 0))) (lam t j)).mpr (hlam t j)
  | _, ρ, .imp φ₁ φ₂, h => by
    rw [modelFrameOnlyRels_imp] at h
    dsimp only [substPropFormula]
    rw [frameOnlyRels_imp]
    exact ⟨frameOnlyRels_substPropFormula allowNeg allowImp nf lam hlam ρ φ₁ h.1,
      frameOnlyRels_substPropFormula allowNeg allowImp nf lam hlam ρ φ₂ h.2⟩
  | _, ρ, .all r φ, h => by
    rw [modelFrameOnlyRels_all] at h
    dsimp only [substPropFormula]
    rw [frameOnlyRels_all]
    exact frameOnlyRels_substPropFormula allowNeg allowImp nf lam hlam _ φ h

/-- Fragment-restriction theorem for `S.localCorrespondent`: when both sides of `S` satisfy
`onlyOps allowNeg allowImp`, the extracted local correspondent uses only relations allowed by
`FrameRel.allows allowNeg allowImp`. -/
theorem InequalitySystem.frameOnlyRels_localCorrespondent {allowNeg allowImp : Bool}
    {s : FrameSort} (S : InequalitySystem s)
    (hant : S.ant.onlyOps allowNeg allowImp = true)
    (hcons : S.cons.onlyOps allowNeg allowImp = true) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) S.localCorrespondent := by
  dsimp only [InequalitySystem.localCorrespondent]
  split_ifs
  · exact frameOnlyRels_top
  · rw [frameOnlyRels_allsClosed, frameOnlyRels_imp]
    refine ⟨frameOnlyRels_relFormula_extractSimpleAntNF allowNeg allowImp S.ant hant, ?_⟩
    apply frameOnlyRels_substPropFormula allowNeg allowImp _ _
      (fun t j ↦ frameOnlyRels_lambdaFormula allowNeg allowImp S _
        (extractSimpleAntNF_onlyOps allowNeg allowImp S.ant hant).2 t j)
    exact SortedFormula.modelFrameOnlyRels_stdTrans S.cons hcons (.inl RootVar.root)

/-- Relation restriction passes from a local correspondent `Φ` to its closed sentence
`localFormulaToSentence Φ`. -/
theorem frameOnlyRels_localFormulaToSentence {p : ∀ {n σ}, FrameRel n σ → Bool}
    {s : FrameSort} {Φ : frameLang.MSFormula (RootVar s)} (h : FrameOnlyRels p Φ) :
    FrameOnlyRels p (localFormulaToSentence Φ) := by
  dsimp only [localFormulaToSentence]
  rw [frameOnlyRels_all, frameOnlyRels_mapVars]
  exact h

end LocalCorrespondentTheorem

end Papers.arxiv_2503_12523
