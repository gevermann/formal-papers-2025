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

public import Papers.arxiv_2512_06952.SyntacticPresheaf
public import Papers.arxiv_2512_06952.GradedMetatheory

/-!
# Repaired Graded Presheaf Semantics, Semantic Soundness, and Adequacy

Formalization of the repaired syntactic presheaf term model `gSemPresheaf` in `L ⥤ Type u`
for the graded-arrow resource-bounded lambda calculus (`Papers.arxiv_2512_06952.GradedSyntax`
and `Papers.arxiv_2512_06952.GradedMetatheory`), establishing base-type, product, graded box,
and graded arrow characterizations, natural cost extraction, semantic soundness, canonical forms
via reification, and adequacy in Lean with standard axioms for Mannucci and Thuro,
*Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities*
(`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.counterexample_semantic_soundness_bool`: base-type counterexample
  showing why unguarded semantic soundness fails on the raw calculus over `ℕ` with
  `timeCostParams`.
- `Papers.arxiv_2512_06952.gSemPresheaf`, `Papers.arxiv_2512_06952.gCostNat`,
  `Papers.arxiv_2512_06952.gCostNat_naturality`: repaired graded presheaf model separating
  certified computation bounds `b ≤ r` from Kripke semantic values `GSemVal`, with natural
  cost extraction into `downsetPresheaf L`.
- `Papers.arxiv_2512_06952.gSemPresheaf_bool_iff`,
  `Papers.arxiv_2512_06952.gSemPresheaf_nat_iff`,
  `Papers.arxiv_2512_06952.gSemPresheaf_prod_iff`,
  `Papers.arxiv_2512_06952.gSemPresheaf_pair_intro`,
  `Papers.arxiv_2512_06952.GFuncInterp`,
  `Papers.arxiv_2512_06952.gSemPresheaf_arr_iff`,
  `Papers.arxiv_2512_06952.gSemPresheaf_box_iff`,
  `Papers.arxiv_2512_06952.gBoxMonotoneNat`,
  `Papers.arxiv_2512_06952.gBoxCounitNat`,
  `Papers.arxiv_2512_06952.gArrMonotoneNat`: type-constructor characterizations, grade
  monotonicity and counit natural transformations, and explicit witnesses refuting the ungraded
  Sections 4.4–4.5 failures (`gFuncInterp_higher_order_nonempty`, `gFuncInterp_lam_witness`,
  `gSemPresheaf_box_if_witness`).
- `Papers.arxiv_2512_06952.gSemanticEvalElem`,
  `Papers.arxiv_2512_06952.gSemantic_soundness`,
  `Papers.arxiv_2512_06952.gSemantic_soundness_within`,
  `Papers.arxiv_2512_06952.gReify`, `Papers.arxiv_2512_06952.gCanonical_forms`,
  `Papers.arxiv_2512_06952.gSemPresheaf_of_hasTypeWithin_val`,
  `Papers.arxiv_2512_06952.gAdequacy`,
  `Papers.arxiv_2512_06952.benchTerm_semantic_soundness`: semantic soundness, reification,
  canonical forms, adequacy, and benchmark instantiation.

## Source correspondence

Formalizes and repairs Sections 4.3–4.6 of `main.tex`
(`arXiv:2512.06952v1`) over the graded-arrow calculus:
- Section 4.3: `gSemPresheaf`, `gCostNat`, `gCostNat_naturality`.
- Section 4.4 (type constructors, Lemma 4.9):
  `gSemPresheaf_{bool,nat,prod,box,arr}_iff`, `gBoxMonotoneNat`, `gBoxCounitNat`,
  `gArrMonotoneNat`, and `GFuncInterp`.
- Section 4.5: `counterexample_semantic_soundness_bool`,
  `gSemantic_soundness`, `gSemantic_soundness_within`, and the repaired higher-order, lambda, and
  box witnesses.
- Section 4.6: `gReify`, `gCanonical_forms`, `gSemPresheaf_of_hasTypeWithin_val`, and
  `gAdequacy`.

## Formalization Notes

`counterexample_semantic_soundness_bool` records the base-type case where unguarded semantic
soundness fails on the raw calculus of `arXiv:2512.06952v1` (complementing
`counterexample_function_interp_empty`, `counterexample_function_interp_lam`, and
`counterexample_semantic_soundness_box` in `SyntacticPresheaf.lean`; see
`Papers/arxiv_2512_06952/README.md`, `## Formalization Notes`). Decoupling computation bounds
`b ≤ r` from Kripke value semantics `GSemVal` in `gSemPresheaf` restores semantic soundness,
canonical forms, and adequacy unconditionally in Lean with standard axioms.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

open CategoryTheory MonoidalCategory

universe u

section BaseCounterexample

private theorem gTimeCostParams_ifCost : timeCostParams.ifCost = 1 := rfl

private theorem gTimeCostParams_appCost : timeCostParams.appCost = 1 := rfl

/-- Base-type counterexample to unguarded semantic soundness on the raw calculus: over `ℕ` with
`timeCostParams`, `t = if tt then tt else ff` is typed within budget `1` at bound `1` and
evaluates to `tt` with cost `1`, yet `(tt, 1)` cannot inhabit `(synTypePresheaf timeCostParams
.bool).obj 1` because `HasType` forces values at `.bool` to have bound `0`. -/
theorem counterexample_semantic_soundness_bool :
    let t : Term ℕ := .ite .tt .tt .ff
    HasTypeWithin timeCostParams [] 1 1 t .bool ∧
      Eval timeCostParams t .tt 1 ∧
      ¬ (IsValue (Term.tt : Term ℕ) ∧ (1 : ℕ) ≤ 1 ∧
        HasType timeCostParams [] 1 1 .tt .bool) := by
  intro t
  have ht : HasType timeCostParams [] 1 1 t .bool := by
    simpa [t, gTimeCostParams_ifCost, nat_bot_eq_zero] using
      (HasType.ite (δ := timeCostParams) (Γ := []) (r := 1) .tt .tt .ff)
  have hev : Eval timeCostParams t .tt 1 := by
    simpa [t, gTimeCostParams_ifCost, nat_bot_eq_zero] using
      (Eval.iteT (δ := timeCostParams) (.val .tt) (.val .tt))
  refine ⟨(hasTypeWithin_iff).mpr ⟨ht, le_rfl⟩, hev, ?_⟩
  rintro ⟨_, _, htt⟩
  obtain ⟨_, hb⟩ := hasType_tt_inv htt
  rw [nat_bot_eq_zero] at hb
  cases hb

/-- Corollary of `counterexample_semantic_soundness_bool`: `(Term.tt, 1)` does not inhabit
`(synTypePresheaf timeCostParams .bool).obj 1`. -/
theorem counterexample_semantic_soundness_bool_presheaf :
    ¬ ∃ x : (synTypePresheaf timeCostParams .bool).obj 1,
      x.1 = (.tt, 1) := by
  rintro ⟨x, hx⟩
  have hmem := x.2
  rw [hx] at hmem
  exact counterexample_semantic_soundness_bool.2.2 hmem

end BaseCounterexample

section GradedPresheafModel

/-- Repaired graded type presheaf `gSemPresheaf δ A : L ⥤ Type u`, assigning to each budget
`r` pairs `(v, b)` of a closed value `v` satisfying the Kripke logical relation `GSemVal δ A r v`
and a certified computation bound `b ≤ r`. -/
def gSemPresheaf {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : GTy L) :
    L ⥤ Type u where
  obj r := { p : GTerm L × L // GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ A r p.1 }
  map {_ _} f := ↾fun x => ⟨x.1, x.2.1, x.2.2.1.trans f.le, gSemVal_mono f.le x.2.2.2⟩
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

/-- Object evaluation of `gSemPresheaf`. -/
theorem gSemPresheaf_obj {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : GTy L)
    (r : L) :
    (gSemPresheaf δ A).obj r =
      { p : GTerm L × L // GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ A r p.1 } :=
  rfl

/-- Underlying `(value, bound)` pair after applying a transition map of `gSemPresheaf`. -/
@[simp]
theorem gSemPresheaf_map_apply {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : GTy L)
    {r₁ r₂ : L} (f : r₁ ⟶ r₂) (x : (gSemPresheaf δ A).obj r₁) :
    ((gSemPresheaf δ A).map f x).1 = x.1 :=
  rfl

/-- Natural cost-extraction transformation `gCostNat δ A : gSemPresheaf δ A ⟶ downsetPresheaf L`
projecting each semantic pair `(v, b)` to its certified bound `b ≤ r`. -/
def gCostNat {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : GTy L) :
    gSemPresheaf δ A ⟶ downsetPresheaf L where
  app (r : L) := ↾fun (x : (gSemPresheaf δ A).obj r) => ⟨x.1.2, x.2.2.1⟩
  naturality _ _ _ := by
    ext x
    rfl

/-- Componentwise value of `gCostNat`. -/
@[simp]
theorem gCostNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : GTy L)
    (r : L) (x : (gSemPresheaf δ A).obj r) :
    ((gCostNat δ A).app r x).1 = x.1.2 :=
  rfl

/-- Explicit naturality square for `gCostNat` along any inequality `r₁ ≤ r₂`. -/
theorem gCostNat_naturality {L : Type u} [ResourceLattice L] (δ : CostParams L) (A : GTy L)
    {r₁ r₂ : L} (h : r₁ ≤ r₂) :
    (gSemPresheaf δ A).map (homOfLE h) ≫ (gCostNat δ A).app r₂ =
      (gCostNat δ A).app r₁ ≫ (downsetPresheaf L).map (homOfLE h) :=
  (gCostNat δ A).naturality (homOfLE h)

/-- Elementwise naturality of `gCostNat` along any inequality `r₁ ≤ r₂`. -/
theorem gCostNat_naturality_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (A : GTy L) {r₁ r₂ : L} (h : r₁ ≤ r₂) (x : (gSemPresheaf δ A).obj r₁) :
    (gCostNat δ A).app r₂ ((gSemPresheaf δ A).map (homOfLE h) x) =
      (downsetPresheaf L).map (homOfLE h) ((gCostNat δ A).app r₁ x) :=
  ConcreteCategory.congr_hom (gCostNat_naturality δ A h) x

end GradedPresheafModel

section TypeConstructorCharacterizations

/-- Characterization of `(gSemPresheaf δ .bool).obj r`: its pairs `(v, b)` are precisely
`(tt, b)` and `(ff, b)` with `b ≤ r`. -/
theorem gSemPresheaf_bool_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (p : GTerm L × L) :
    (GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ .bool r p.1) ↔
      (p.1 = .tt ∨ p.1 = .ff) ∧ p.2 ≤ r := by
  constructor
  · rintro ⟨_, hle, hsem⟩
    exact ⟨((gSemVal_bool δ r p.1).mp hsem).2, hle⟩
  · rintro ⟨htf, hle⟩
    rcases htf with hEq | hEq <;> rw [hEq]
    · exact ⟨.tt, hle, (gSemVal_bool δ r .tt).mpr ⟨.tt, Or.inl rfl⟩⟩
    · exact ⟨.ff, hle, (gSemVal_bool δ r .ff).mpr ⟨.ff, Or.inr rfl⟩⟩

/-- Characterization of `(gSemPresheaf δ .nat).obj r`: its pairs `(v, b)` are precisely
`(.natLit n, b)` for `n : ℕ` and `b ≤ r`. -/
theorem gSemPresheaf_nat_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (p : GTerm L × L) :
    (GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ .nat r p.1) ↔
      (∃ n : ℕ, p.1 = .natLit n) ∧ p.2 ≤ r := by
  constructor
  · rintro ⟨_, hle, hsem⟩
    exact ⟨((gSemVal_nat δ r p.1).mp hsem).2, hle⟩
  · rintro ⟨⟨n, hEq⟩, hle⟩
    rw [hEq]
    exact ⟨.natLit n, hle, (gSemVal_nat δ r (.natLit n)).mpr ⟨.natLit n, n, rfl⟩⟩

/-- Characterization of `(gSemPresheaf δ (.prod A B)).obj r`: its pairs `(v, b)` are precisely
pairs `(.pair x.1.1 y.1.1, b)` for `x ∈ (gSemPresheaf δ A).obj r`, `y ∈ (gSemPresheaf δ B).obj r`,
and `b ≤ r`. -/
theorem gSemPresheaf_prod_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (A B : GTy L) (p : GTerm L × L) :
    (GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ (.prod A B) r p.1) ↔
      ∃ (x : (gSemPresheaf δ A).obj r) (y : (gSemPresheaf δ B).obj r),
        p.1 = .pair x.1.1 y.1.1 ∧ p.2 ≤ r := by
  constructor
  · rintro ⟨_, hle, hsem⟩
    obtain ⟨v₁, v₂, hp, hv₁, hv₂⟩ := (gSemVal_prod δ A B r p.1).mp hsem
    refine ⟨⟨(v₁, ⊥), gSemVal_isValue hv₁, bot_le, hv₁⟩,
      ⟨(v₂, ⊥), gSemVal_isValue hv₂, bot_le, hv₂⟩, hp, hle⟩
  · rintro ⟨x, y, hp, hle⟩
    rw [hp]
    exact ⟨.pair x.2.1 y.2.1, hle,
      (gSemVal_prod δ A B r _).mpr ⟨x.1.1, y.1.1, rfl, x.2.2.2, y.2.2.2⟩⟩

/-- Exact pair characterization of `(gSemPresheaf δ (.prod A B)).obj r`: its pairs `(v, b)` are
precisely `(.pair x.1.1 y.1.1, x.1.2 + y.1.2)` for `x ∈ (gSemPresheaf δ A).obj r` and
`y ∈ (gSemPresheaf δ B).obj r` with `x.1.2 + y.1.2 ≤ r`. -/
theorem gSemPresheaf_prod_eq_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (A B : GTy L) (p : GTerm L × L) :
    (GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ (.prod A B) r p.1) ↔
      ∃ (x : (gSemPresheaf δ A).obj r) (y : (gSemPresheaf δ B).obj r),
        p = (.pair x.1.1 y.1.1, x.1.2 + y.1.2) ∧ x.1.2 + y.1.2 ≤ r := by
  constructor
  · rintro ⟨_, hle, hsem⟩
    obtain ⟨v₁, v₂, hp, hv₁, hv₂⟩ := (gSemVal_prod δ A B r p.1).mp hsem
    refine ⟨⟨(v₁, p.2), gSemVal_isValue hv₁, hle, hv₁⟩,
      ⟨(v₂, ⊥), gSemVal_isValue hv₂, bot_le, hv₂⟩, ?_, by simpa using hle⟩
    exact Prod.ext hp (add_bot p.2).symm
  · rintro ⟨x, y, rfl, hsum⟩
    exact ⟨.pair x.2.1 y.2.1, hsum,
      (gSemVal_prod δ A B r _).mpr ⟨x.1.1, y.1.1, rfl, x.2.2.2, y.2.2.2⟩⟩

/-- Pair introduction in `gSemPresheaf`: combining `(v₁, b₁) ∈ (gSemPresheaf δ A).obj r` and
`(v₂, b₂) ∈ (gSemPresheaf δ B).obj r` with `b₁ + b₂ ≤ r` constructs `(.pair v₁ v₂, b₁ + b₂)`
in `(gSemPresheaf δ (.prod A B)).obj r`. -/
def gSemPresheaf_pair_intro {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A B : GTy L} {r : L}
    (x : (gSemPresheaf δ A).obj r) (y : (gSemPresheaf δ B).obj r)
    (hsum : x.1.2 + y.1.2 ≤ r) :
    (gSemPresheaf δ (.prod A B)).obj r :=
  ⟨(.pair x.1.1 y.1.1, x.1.2 + y.1.2), .pair x.2.1 y.2.1, hsum,
    (gSemVal_prod δ A B r _).mpr ⟨x.1.1, y.1.1, rfl, x.2.2.2, y.2.2.2⟩⟩

/-- Underlying `(value, bound)` pair of `gSemPresheaf_pair_intro`. -/
@[simp]
theorem gSemPresheaf_pair_intro_val {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A B : GTy L} {r : L}
    (x : (gSemPresheaf δ A).obj r) (y : (gSemPresheaf δ B).obj r)
    (hsum : x.1.2 + y.1.2 ≤ r) :
    (gSemPresheaf_pair_intro x y hsum).1 = (.pair x.1.1 y.1.1, x.1.2 + y.1.2) :=
  rfl

/-- Graded Kripke function interpretation predicate characterizing pairs `(p.1, p.2)` in
`gSemPresheaf δ (.arr c A B)` at budget `r`. -/
def GFuncInterp {L : Type u} [ResourceLattice L] (δ : CostParams L) (r c : L)
    (A B : GTy L) (p : GTerm L × L) : Prop :=
  p.2 ≤ r ∧ GHasType δ [] r ⊥ p.1 (.arr c A B) ∧
    ∃ body, p.1 = .lam A body ∧
      ∀ r', r ≤ r' → ∀ (va : (gSemPresheaf δ A).obj r'),
        ∃ (wb : (gSemPresheaf δ B).obj r') (kb : L),
          GEval δ (gsubst0 va.1.1 body) wb.1.1 kb ∧ kb ≤ c

/-- Unfolding lemma for `GFuncInterp`. -/
theorem gFuncInterp_def {L : Type u} [ResourceLattice L] (δ : CostParams L) (r c : L)
    (A B : GTy L) (p : GTerm L × L) :
    GFuncInterp δ r c A B p =
      (p.2 ≤ r ∧ GHasType δ [] r ⊥ p.1 (.arr c A B) ∧
        ∃ body, p.1 = .lam A body ∧
          ∀ r', r ≤ r' → ∀ (va : (gSemPresheaf δ A).obj r'),
            ∃ (wb : (gSemPresheaf δ B).obj r') (kb : L),
              GEval δ (gsubst0 va.1.1 body) wb.1.1 kb ∧ kb ≤ c) :=
  rfl

/-- Characterization of `GFuncInterp`. -/
@[simp]
theorem gFuncInterp_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) (r c : L)
    (A B : GTy L) (p : GTerm L × L) :
    GFuncInterp δ r c A B p ↔
      p.2 ≤ r ∧ GHasType δ [] r ⊥ p.1 (.arr c A B) ∧
        ∃ body, p.1 = .lam A body ∧
          ∀ r', r ≤ r' → ∀ (va : (gSemPresheaf δ A).obj r'),
            ∃ (wb : (gSemPresheaf δ B).obj r') (kb : L),
              GEval δ (gsubst0 va.1.1 body) wb.1.1 kb ∧ kb ≤ c :=
  Iff.rfl

/-- Characterization of `(gSemPresheaf δ (.arr c A B)).obj r` in terms of `GFuncInterp`. -/
theorem gSemPresheaf_arr_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (c : L) (A B : GTy L) (p : GTerm L × L) :
    (GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ (.arr c A B) r p.1) ↔
      GFuncInterp δ r c A B p := by
  constructor
  · rintro ⟨_, hle, hsem⟩
    obtain ⟨hty, body, hlam, hfun⟩ := (gSemVal_arr δ c A B r p.1).mp hsem
    refine (gFuncInterp_iff δ r c A B p).mpr ⟨hle, hty, body, hlam, ?_⟩
    intro r' hr va
    obtain ⟨w, kb, hev, hkb, hw⟩ := hfun r' hr va.1.1 va.2.2.2
    exact ⟨⟨(w, ⊥), gSemVal_isValue hw, bot_le, hw⟩, kb, hev, hkb⟩
  · intro hp
    obtain ⟨hle, hty, body, hlam, hfun⟩ := (gFuncInterp_iff δ r c A B p).mp hp
    refine ⟨?_, hle, ?_⟩
    · rw [hlam]
      exact .lam A body
    · refine (gSemVal_arr δ c A B r p.1).mpr ⟨hty, body, hlam, ?_⟩
      intro r' hr u hu
      let va : (gSemPresheaf δ A).obj r' := ⟨(u, ⊥), gSemVal_isValue hu, bot_le, hu⟩
      obtain ⟨wb, kb, hev, hkb⟩ := hfun r' hr va
      exact ⟨wb.1.1, kb, hev, hkb, wb.2.2.2⟩

/-- Explicit higher-order witness showing that under the repaired graded function interpretation,
`(gSemPresheaf timeCostParams (.arr 2 (.arr 1 .bool .bool) .bool)).obj 0` is inhabited by
`(λ f : Bool →[1] Bool. f tt, 0)`. -/
theorem gFuncInterp_higher_order_nonempty :
    let v : GTerm ℕ := .lam (.arr 1 .bool .bool) (.app (.var 0) .tt)
    ∃ x : (gSemPresheaf timeCostParams (.arr 2 (.arr 1 .bool .bool) .bool)).obj 0,
      x.1 = (v, 0) := by
  intro v
  have hv : GIsValue v := .lam _ _
  have hbody :
      GHasType timeCostParams [.arr 1 .bool .bool] 0 2 (.app (.var 0) .tt) .bool := by
    have happ :
        GHasType timeCostParams [.arr 1 .bool .bool] 0
          (⊥ + ⊥ + 1 + timeCostParams.appCost) (.app (.var 0) .tt) .bool :=
      .app (.var rfl) .tt
    simpa [gTimeCostParams_appCost, nat_bot_eq_zero] using happ
  have ht :
      GHasType timeCostParams [] 0 0 v (.arr 2 (.arr 1 .bool .bool) .bool) := by
    simpa [nat_bot_eq_zero] using (GHasType.lam hbody le_rfl)
  exact ⟨⟨(v, 0), hv, le_rfl, gSemVal_of_hasType_value hv ht⟩, rfl⟩

/-- Corollary of `gFuncInterp_higher_order_nonempty`: the higher-order graded arrow presheaf is
nonempty at every budget `r : ℕ`. -/
theorem gFuncInterp_higher_order_nonempty_forall (r : ℕ) :
    Nonempty ((gSemPresheaf timeCostParams (.arr 2 (.arr 1 .bool .bool) .bool)).obj r) := by
  obtain ⟨x, _⟩ := gFuncInterp_higher_order_nonempty
  exact ⟨(gSemPresheaf timeCostParams (.arr 2 (.arr 1 .bool .bool) .bool)).map
    (homOfLE (Nat.zero_le r)) x⟩

/-- Explicit lambda witness showing that `(benchArg, 0)` inhabits
`(gSemPresheaf timeCostParams (.arr 1 .bool .bool)).obj 0` and `(benchArg, 1)` inhabits
`(gSemPresheaf timeCostParams (.arr 1 .bool .bool)).obj 1`. -/
theorem gFuncInterp_lam_witness :
    (∃ x : (gSemPresheaf timeCostParams (.arr 1 .bool .bool)).obj 0,
      x.1 = (benchArg, 0)) ∧
    (∃ y : (gSemPresheaf timeCostParams (.arr 1 .bool .bool)).obj 1,
      y.1 = (benchArg, 1)) := by
  have hv : GIsValue benchArg := .lam _ _
  have hbody :
      GHasType timeCostParams [.bool] 0 1 (.ite (.var 0) .tt .ff) .bool := by
    simpa [gTimeCostParams_ifCost, nat_bot_eq_zero] using
      (GHasType.ite (δ := timeCostParams) (Γ := [.bool]) (r := 0) (.var rfl) .tt .ff)
  have ht0_lam :
      GHasType timeCostParams [] 0 0 (.lam .bool (.ite (.var 0) .tt .ff))
        (.arr 1 .bool .bool) := by
    simpa [nat_bot_eq_zero] using (GHasType.lam hbody le_rfl)
  have ht0 : GHasType timeCostParams [] 0 0 benchArg (.arr 1 .bool .bool) := ht0_lam
  have hsem0 : GSemVal timeCostParams (.arr 1 .bool .bool) 0 benchArg :=
    gSemVal_of_hasType_value hv ht0
  have hsem1 : GSemVal timeCostParams (.arr 1 .bool .bool) 1 benchArg :=
    gSemVal_mono (Nat.zero_le 1) hsem0
  exact ⟨⟨⟨(benchArg, 0), hv, le_rfl, hsem0⟩, rfl⟩,
    ⟨⟨(benchArg, 1), hv, le_rfl, hsem1⟩, rfl⟩⟩

/-- Graded box conditional witness showing that `t = if tt then box_0(tt) else box_0(ff)` is
well-typed within budget `10` at bound `1`, evaluates to `box_0(tt)` with cost `1`, and
`(box_0(tt), 1)` inhabits `(gSemPresheaf timeCostParams (.box 0 .bool)).obj 1`. -/
theorem gSemPresheaf_box_if_witness :
    let t : GTerm ℕ := .ite .tt (.box 0 .tt) (.box 0 .ff)
    GHasTypeWithin timeCostParams [] 10 1 t (.box 0 .bool) ∧
      GEval timeCostParams t (.box 0 .tt) 1 ∧
      ∃ x : (gSemPresheaf timeCostParams (.box 0 .bool)).obj 1,
        x.1 = (.box 0 .tt, 1) := by
  intro t
  have hboxT : GHasType timeCostParams [] 10 0 (.box 0 .tt) (.box 0 .bool) := by
    simpa [nat_bot_eq_zero] using
      (GHasType.box (δ := timeCostParams) (Γ := []) (r := 10) .tt (le_refl 0))
  have hboxF : GHasType timeCostParams [] 10 0 (.box 0 .ff) (.box 0 .bool) := by
    simpa [nat_bot_eq_zero] using
      (GHasType.box (δ := timeCostParams) (Γ := []) (r := 10) .ff (le_refl 0))
  have ht : GHasType timeCostParams [] 10 1 t (.box 0 .bool) := by
    simpa [t, gTimeCostParams_ifCost, nat_bot_eq_zero] using
      (GHasType.ite (δ := timeCostParams) (Γ := []) (r := 10) .tt hboxT hboxF)
  have hev : GEval timeCostParams t (.box 0 .tt) 1 := by
    simpa [t, gTimeCostParams_ifCost, nat_bot_eq_zero] using
      (GEval.iteTrue (δ := timeCostParams) (.val .tt) (.val (.box 0 .tt)))
  have hsem : GSemVal timeCostParams (.box 0 .bool) 1 (.box 0 .tt) :=
    (gSemVal_box timeCostParams 0 .bool 1 (.box 0 .tt)).mpr
      ⟨0, .tt, le_rfl, rfl, (gSemVal_bool timeCostParams 1 .tt).mpr ⟨.tt, Or.inl rfl⟩⟩
  exact ⟨(gHasTypeWithin_iff).mpr ⟨ht, by decide⟩, hev,
    ⟨⟨(.box 0 .tt, 1), .box 0 .tt, le_rfl, hsem⟩, rfl⟩⟩

/-- Characterization of `(gSemPresheaf δ (.box s A)).obj r`: its pairs `(v, b)` are precisely
`(.box s' v', b)` with `s' ≤ s`, `b ≤ r`, `GIsValue v'`, and `GSemVal δ A r v'`. -/
theorem gSemPresheaf_box_iff {L : Type u} [ResourceLattice L] (δ : CostParams L) {r : L}
    (s : L) (A : GTy L) (p : GTerm L × L) :
    (GIsValue p.1 ∧ p.2 ≤ r ∧ GSemVal δ (.box s A) r p.1) ↔
      ∃ s' ≤ s, ∃ v', p.1 = .box s' v' ∧ p.2 ≤ r ∧ GIsValue v' ∧ GSemVal δ A r v' := by
  constructor
  · rintro ⟨_, hle, hsem⟩
    obtain ⟨s', v', hs', hp, hv'⟩ := (gSemVal_box δ s A r p.1).mp hsem
    exact ⟨s', hs', v', hp, hle, gSemVal_isValue hv', hv'⟩
  · rintro ⟨s', hs', v', hp, hle, hv', hsem'⟩
    rw [hp]
    exact ⟨.box s' hv', hle, (gSemVal_box δ s A r (.box s' v')).mpr ⟨s', v', hs', rfl, hsem'⟩⟩

/-- Grade monotonicity of the graded box modality lifted to a natural transformation on
`gSemPresheaf` whenever `s₁ ≤ s₂`. -/
def gBoxMonotoneNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {s₁ s₂ : L} (A : GTy L) (hs : s₁ ≤ s₂) :
    gSemPresheaf δ (.box s₁ A) ⟶ gSemPresheaf δ (.box s₂ A) where
  app (r : L) := ↾fun (x : (gSemPresheaf δ (.box s₁ A)).obj r) =>
    ⟨x.1, x.2.1, x.2.2.1, gSemVal_box_mono x.2.2.2 hs⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- Componentwise action of `gBoxMonotoneNat` preserves the underlying `(value, bound)` pair. -/
@[simp]
theorem gBoxMonotoneNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {s₁ s₂ : L} (A : GTy L) (hs : s₁ ≤ s₂) (r : L)
    (x : (gSemPresheaf δ (.box s₁ A)).obj r) :
    ((gBoxMonotoneNat δ A hs).app r x).1 = x.1 :=
  rfl

/-- Natural counit transformation `gBoxCounitNat δ s A : gSemPresheaf δ (.box s A) ⟶
gSemPresheaf δ A` mapping `(box s' v', b)` to `(v', b)`. -/
def gBoxCounitNat {L : Type u} [ResourceLattice L] (δ : CostParams L) (s : L) (A : GTy L) :
    gSemPresheaf δ (.box s A) ⟶ gSemPresheaf δ A where
  app _ := ↾fun x =>
    ⟨(match x.1.1 with | .box _ v' => v' | v => v, x.1.2),
      by
        rcases (gSemVal_box δ s A _ x.1.1).mp x.2.2.2 with ⟨_, v', _, hEq, hv'⟩
        rw [hEq]
        exact gSemVal_isValue hv',
      x.2.2.1,
      by
        rcases (gSemVal_box δ s A _ x.1.1).mp x.2.2.2 with ⟨_, v', _, hEq, hv'⟩
        rw [hEq]
        exact hv'⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- Componentwise action of `gBoxCounitNat` on `(.box s' v', b)` yields `(v', b)`. -/
@[simp]
theorem gBoxCounitNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r s' : L) (v' : GTerm L) (b : L)
    (hprop : GIsValue (.box s' v') ∧ b ≤ r ∧ GSemVal δ (.box s A) r (.box s' v')) :
    ((gBoxCounitNat δ s A).app r ⟨(.box s' v', b), hprop⟩).1 = (v', b) :=
  rfl

/-- Componentwise action of `gBoxCounitNat` for any element `x` whose underlying pair is
`(.box s' v', b)`. -/
theorem gBoxCounitNat_app_eq {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (x : (gSemPresheaf δ (.box s A)).obj r)
    {s' : L} {v' : GTerm L} {b : L} (hx : x.1 = (.box s' v', b)) :
    ((gBoxCounitNat δ s A).app r x).1 = (v', b) := by
  rcases x with ⟨⟨v, b₀⟩, hv, hbr, hsem⟩
  cases hx
  rfl

/-- `gBoxCounitNat` preserves the natural cost extraction `gCostNat`. -/
theorem gBoxCounitNat_cost {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) :
    gBoxCounitNat δ s A ≫ gCostNat δ A = gCostNat δ (.box s A) := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply Subtype.ext
  rfl

/-- Elementwise version of `gBoxCounitNat_cost` at budget `r`. -/
theorem gBoxCounitNat_cost_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (x : (gSemPresheaf δ (.box s A)).obj r) :
    (gCostNat δ A).app r ((gBoxCounitNat δ s A).app r x) = (gCostNat δ (.box s A)).app r x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (gBoxCounitNat_cost δ s A) r) x

/-- Grade monotonicity of the graded arrow type lifted to a natural transformation on
`gSemPresheaf` whenever `c₁ ≤ c₂`. -/
def gArrMonotoneNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {c₁ c₂ : L} (A B : GTy L) (hc : c₁ ≤ c₂) :
    gSemPresheaf δ (.arr c₁ A B) ⟶ gSemPresheaf δ (.arr c₂ A B) where
  app (r : L) := ↾fun (x : (gSemPresheaf δ (.arr c₁ A B)).obj r) =>
    ⟨x.1, x.2.1, x.2.2.1, gSemVal_arr_mono x.2.2.2 hc⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- Componentwise action of `gArrMonotoneNat` preserves the underlying `(value, bound)` pair. -/
@[simp]
theorem gArrMonotoneNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {c₁ c₂ : L} (A B : GTy L) (hc : c₁ ≤ c₂) (r : L)
    (x : (gSemPresheaf δ (.arr c₁ A B)).obj r) :
    ((gArrMonotoneNat δ A B hc).app r x).1 = x.1 :=
  rfl

end TypeConstructorCharacterizations

section SemanticSoundnessAndAdequacy

/-- Construct the semantic presheaf element `(v, b) ∈ (gSemPresheaf δ A).obj b` from a closed
typing derivation `GHasType δ [] r b t A` and big-step evaluation `GEval δ t v k`. -/
def gSemanticEvalElem {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t v : GTerm L} {A : GTy L} {k : L}
    (ht : GHasType δ [] r b t A) (he : GEval δ t v k) :
    (gSemPresheaf δ A).obj b :=
  ⟨(v, b), gEval_isValue he, le_rfl,
    by
      have ht' : GHasType δ [] b b t A := gHasType_rebudget ht
      obtain ⟨v', k', he', _, hv'⟩ := gCost_soundness ht'
      obtain ⟨rfl, _⟩ := gDeterminism he he'
      exact hv'⟩

/-- Underlying `(value, bound)` pair of `gSemanticEvalElem`. -/
@[simp]
theorem gSemanticEvalElem_val {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t v : GTerm L} {A : GTy L} {k : L}
    (ht : GHasType δ [] r b t A) (he : GEval δ t v k) :
    (gSemanticEvalElem ht he).1 = (v, b) :=
  rfl

/-- Semantic soundness in `gSemPresheaf`: if `GHasType δ [] r b t A` and `GEval δ t v k`, then
`k ≤ b` and `(v, b)` inhabits `(gSemPresheaf δ A).obj b` with extracted cost `b`. -/
theorem gSemantic_soundness {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t v : GTerm L} {A : GTy L} {k : L}
    (ht : GHasType δ [] r b t A) (he : GEval δ t v k) :
    k ≤ b ∧ ∃ x : (gSemPresheaf δ A).obj b,
      x.1 = (v, b) ∧ ((gCostNat δ A).app b x).1 = b := by
  obtain ⟨v', k', he', hk', _⟩ := gCost_soundness ht
  obtain ⟨rfl, rfl⟩ := gDeterminism he he'
  exact ⟨hk', gSemanticEvalElem ht he, rfl, rfl⟩

/-- Budget-checked semantic soundness in `gSemPresheaf`: if `GHasTypeWithin δ [] r b t A` and
`GEval δ t v k`, then `k ≤ b ≤ r` and `(v, b)` inhabits `(gSemPresheaf δ A).obj r` with
extracted cost `b`. -/
theorem gSemantic_soundness_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t v : GTerm L} {A : GTy L} {k : L}
    (ht : GHasTypeWithin δ [] r b t A) (he : GEval δ t v k) :
    k ≤ b ∧ b ≤ r ∧ ∃ x : (gSemPresheaf δ A).obj r,
      x.1 = (v, b) ∧ ((gCostNat δ A).app r x).1 = b := by
  rcases (gHasTypeWithin_iff).mp ht with ⟨ht', hbr⟩
  obtain ⟨hkb, x, hx, _⟩ := gSemantic_soundness ht' he
  refine ⟨hkb, hbr, (gSemPresheaf δ A).map (homOfLE hbr) x, ?_, ?_⟩
  · simpa only [gSemPresheaf_map_apply] using hx
  · rw [gCostNat_app_apply, gSemPresheaf_map_apply]
    exact congrArg Prod.snd hx

/-- Reification map extracting the syntactic value `v` from an element `(v, b)` of
`(gSemPresheaf δ A).obj r`. -/
def gReify {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : GTy L} {r : L}
    (x : (gSemPresheaf δ A).obj r) : GTerm L :=
  x.1.1

/-- Unfolding lemma for `gReify`. -/
theorem gReify_def {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : GTy L} {r : L}
    (x : (gSemPresheaf δ A).obj r) :
    gReify x = x.1.1 :=
  rfl

/-- Reification is invariant under transition maps of `gSemPresheaf`. -/
@[simp]
theorem gReify_map {L : Type u} [ResourceLattice L] {δ : CostParams L} {A : GTy L}
    {r₁ r₂ : L} (f : r₁ ⟶ r₂) (x : (gSemPresheaf δ A).obj r₁) :
    gReify ((gSemPresheaf δ A).map f x) = gReify x :=
  rfl

/-- Canonical forms via reification for any element `x = (v, b)` of `(gSemPresheaf δ A).obj r`:
`gReify x` is typed with immediate bound `⊥` (both `GHasType` and `GHasTypeWithin`), equals `v`,
is a value evaluating to itself with cost `⊥`, and satisfies `b ≤ r`. -/
theorem gCanonical_forms {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : GTy L} {r : L} (x : (gSemPresheaf δ A).obj r) :
    GHasType δ [] r ⊥ (gReify x) A ∧
      GHasTypeWithin δ [] r ⊥ (gReify x) A ∧
      gReify x = x.1.1 ∧
      GIsValue (gReify x) ∧
      GEval δ x.1.1 x.1.1 ⊥ ∧
      x.1.2 ≤ r :=
  ⟨gSemVal_hasType x.2.2.2, (gHasTypeWithin_iff).mpr ⟨gSemVal_hasType x.2.2.2, bot_le⟩,
    rfl, x.2.1, .val x.2.1, x.2.2.1⟩

/-- Canonical forms specialized to elements `x` with certified zero computation bound `x.1.2 = ⊥`,
recovering `GHasType δ [] r x.1.2 (gReify x) A` and `GHasTypeWithin δ [] r x.1.2 (gReify x) A`. -/
theorem gCanonical_forms_zero_cost {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : GTy L} {r : L} (x : (gSemPresheaf δ A).obj r) (hx : x.1.2 = ⊥) :
    GHasType δ [] r x.1.2 (gReify x) A ∧
      GHasTypeWithin δ [] r x.1.2 (gReify x) A ∧
      gReify x = x.1.1 ∧
      GIsValue (gReify x) ∧
      GEval δ x.1.1 x.1.1 ⊥ := by
  obtain ⟨hty, htyW, hreify, hv, hev, _⟩ := gCanonical_forms x
  rw [hx]
  exact ⟨hty, htyW, hreify, hv, hev⟩

/-- Value completeness constructor: every closed budget-checked typed value
`GHasTypeWithin δ [] r b v A` yields an element of `(gSemPresheaf δ A).obj r` with underlying
pair `(v, b)`. -/
def gSemPresheaf_of_hasTypeWithin_val {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {v : GTerm L} {A : GTy L}
    (hv : GIsValue v) (ht : GHasTypeWithin δ [] r b v A) :
    (gSemPresheaf δ A).obj r :=
  ⟨(v, b), hv, ((gHasTypeWithin_iff).mp ht).2,
    gSemVal_of_hasType_value hv ((gHasTypeWithin_iff).mp ht).1⟩

/-- Underlying `(value, bound)` pair of `gSemPresheaf_of_hasTypeWithin_val`. -/
@[simp]
theorem gSemPresheaf_of_hasTypeWithin_val_val {L : Type u} [ResourceLattice L]
    {δ : CostParams L} {r b : L} {v : GTerm L} {A : GTy L}
    (hv : GIsValue v) (ht : GHasTypeWithin δ [] r b v A) :
    (gSemPresheaf_of_hasTypeWithin_val hv ht).1 = (v, b) :=
  rfl

/-- Every closed budget-checked typed value has synthesized immediate bound `b = ⊥`. -/
theorem gSemPresheaf_of_hasTypeWithin_val_bound_eq_bot {L : Type u} [ResourceLattice L]
    {δ : CostParams L} {r b : L} {v : GTerm L} {A : GTy L}
    (hv : GIsValue v) (ht : GHasTypeWithin δ [] r b v A) :
    b = ⊥ :=
  gHasType_isValue_bound_eq_bot hv ((gHasTypeWithin_iff).mp ht).1

/-- Adequacy of the repaired graded presheaf model `gSemPresheaf` over `δ : CostParams L`:
combines semantic soundness (`gSemantic_soundness`), canonical forms via reification
(`gCanonical_forms`), and value completeness (`gSemPresheaf_of_hasTypeWithin_val`). -/
theorem gAdequacy {L : Type u} [ResourceLattice L] (δ : CostParams L) :
    (∀ {r b : L} {t v : GTerm L} {A : GTy L} {k : L},
      GHasType δ [] r b t A → GEval δ t v k →
      k ≤ b ∧ ∃ x : (gSemPresheaf δ A).obj b,
        x.1 = (v, b) ∧ ((gCostNat δ A).app b x).1 = b) ∧
    (∀ {r : L} {A : GTy L} (x : (gSemPresheaf δ A).obj r),
      GHasType δ [] r ⊥ (gReify x) A ∧
        GHasTypeWithin δ [] r ⊥ (gReify x) A ∧
        gReify x = x.1.1 ∧
        GIsValue (gReify x) ∧
        GEval δ x.1.1 x.1.1 ⊥ ∧
        x.1.2 ≤ r) ∧
    (∀ {r b : L} {v : GTerm L} {A : GTy L},
      GIsValue v → GHasTypeWithin δ [] r b v A →
      ∃ x : (gSemPresheaf δ A).obj r, x.1 = (v, b) ∧ b = ⊥) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ ht he
    exact gSemantic_soundness ht he
  · intro _ _ x
    exact gCanonical_forms x
  · intro _ _ _ _ hv ht
    exact ⟨gSemPresheaf_of_hasTypeWithin_val hv ht, rfl,
      gSemPresheaf_of_hasTypeWithin_val_bound_eq_bot hv ht⟩

/-- Semantic soundness applied to the benchmark term `benchTerm`: `(.pair .tt .tt, 5)` inhabits
`(gSemPresheaf timeCostParams (.prod .bool .bool)).obj 10` with extracted cost `5`. -/
theorem benchTerm_semantic_soundness :
    (5 : ℕ) ≤ 5 ∧ (5 : ℕ) ≤ 10 ∧
      ∃ x : (gSemPresheaf timeCostParams (.prod .bool .bool)).obj 10,
        x.1 = (.pair .tt .tt, 5) ∧
          ((gCostNat timeCostParams (.prod .bool .bool)).app 10 x).1 = 5 :=
  gSemantic_soundness_within benchTerm_hasTypeWithin benchTerm_eval

end SemanticSoundnessAndAdequacy

end Papers.arxiv_2512_06952
