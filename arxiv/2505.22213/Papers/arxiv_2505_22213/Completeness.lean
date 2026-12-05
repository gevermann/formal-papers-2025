module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22213.Rewriting

import TauCeti.ModelTheory.Term.Substitution

/-!
# Repaired Bachmair–Ganzinger Model Construction and Completeness of `RepairedPaRC`

While the literal `PaRC` calculus (Figure 1, `main.tex:278-323`) and literal term-indexed model
`I_ω` (`main.tex:477-497`) fail completeness (proved in `Counterexamples.lean`), replacing
Figure 1's `Sup` maximality conditions (5)–(6) with standard literal-ordering maximality and using
single-literal selection in `EqFac` (`RepairedPaRC` and `RepairedPaRCSep`) restores full
refutational completeness under standard Lean axioms.

This module implements the repaired clause-indexed Bachmair–Ganzinger model construction
`I'_{< C}`, `I'_C`, `I'_ω` over irredundant persistent ground clauses `S.Irredundant`, proves
convergence and agreement properties, and establishes `repaired_mainLemma` and
`repaired_completeness` for any sound inference relation extending `RepairedPaRC` (hence for both
conjunctive `RepairedPaRC` and separate-condition `RepairedPaRCSep`).

## Main definitions

- `BGProduces`: clause-indexed Bachmair–Ganzinger rule production condition.
- `bgRulesAt`, `bgRulesLt`, `bgRulesOmega`: repaired clause-indexed ground rewrite systems.

## Main results

- `bgRulesOmega_convergent`: `I'_ω` is oriented, left-reduced, and convergent.
- `repaired_mainLemma`: if `□ \ ⊥ ∉ Sᵢ` for all `i`, then `QuotModel (bgRulesOmega sel S) ⊨ B`
  for every persistent ground clause `B ∈ S.Limit` (and every `G ∈ Sᵢ*`).
- `repaired_completeness`: refutational completeness (`¬ Satisfiable S.initialClauses ↔ ∃ i,
  PartialClause.ofClause emptyClause ∈ S.stage i`) for any sound `Inf ⊇ RepairedPaRC`.
- `repairedPaRC_completeness`, `repairedPaRCSep_completeness`: specializations to conjunctive
  `RepairedPaRC` and separate-condition `RepairedPaRCSep`.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

universe u v w

/-! ### Ordering helper for maximal literals across comparable clauses -/

private lemma litLe_of_clauseLe_maximal {L : Language.{u, v}} (O : SimplificationOrder L)
    {D B : GroundClause L} {L_D L_B : GroundLiteral L}
    (hle : O.clauseLe D B) (hD : L_D ∈ D) (hB : O.IsMaximalLit L_B B) :
    O.litLe L_D L_B := by
  rcases O.litLt_trichotomous L_D L_B with rfl | hlt | hgt
  · exact Or.inr rfl
  · exact Or.inl hlt
  · exfalso
    have hDB : O.clauseGt D B := by
      refine O.clauseGt_of_mem_litGt hD fun L' hL' ↦ ?_
      rcases O.litLt_trichotomous L' L_B with rfl | hlt' | hgt'
      · exact hgt
      · exact O.litLt_trans hlt' hgt
      · exact False.elim (hB.2 L' hL' hgt')
    rcases hle with hlt_cl | rfl
    · exact O.clauseLt_asymm hlt_cl hDB
    · exact O.clauseLt_irrefl D hDB

private lemma isMaximalLit_of_strictlyMaximal {L : Language.{u, v}} (O : SimplificationOrder L)
    {lit : GroundLiteral L} {C : GroundClause L} (h : O.IsStrictlyMaximalIn lit C) :
    O.IsMaximalLit lit (lit ::ₘ C) := by
  refine ⟨Multiset.mem_cons_self _ _, fun L' hL' hgt ↦ ?_⟩
  rcases Multiset.mem_cons.mp hL' with rfl | hmem
  · exact O.litLt_irrefl _ hgt
  · exact O.litLt_asymm (h L' hmem) hgt

private lemma pos_strictlyMaximal_unique {L : Language.{u, v}} (O : SimplificationOrder L)
    {C : GroundClause L} {l₁ r₁ l₂ r₂ : GroundTerm L} {C₁ C₂ : GroundClause L}
    (h1 : C = Literal.pos l₁ r₁ ::ₘ C₁) (hgt₁ : O.gt l₁ r₁)
    (hm₁ : O.IsStrictlyMaximalIn (Literal.pos l₁ r₁) C₁)
    (h2 : C = Literal.pos l₂ r₂ ::ₘ C₂) (hgt₂ : O.gt l₂ r₂)
    (hm₂ : O.IsStrictlyMaximalIn (Literal.pos l₂ r₂) C₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ C₁ = C₂ := by
  have hmem₁ : Literal.pos l₁ r₁ ∈ Literal.pos l₂ r₂ ::ₘ C₂ := h2 ▸ h1 ▸ Multiset.mem_cons_self _ _
  have hmem₂ : Literal.pos l₂ r₂ ∈ Literal.pos l₁ r₁ ::ₘ C₁ := h1 ▸ h2 ▸ Multiset.mem_cons_self _ _
  have heq_lit : Literal.pos l₁ r₁ = Literal.pos l₂ r₂ := by
    rcases Multiset.mem_cons.mp hmem₁ with heq | hC₂
    · exact heq
    · rcases Multiset.mem_cons.mp hmem₂ with heq | hC₁
      · exact heq.symm
      · exact False.elim (O.litLt_asymm (hm₁ _ hC₁) (hm₂ _ hC₂))
  have hterms : s(l₁, r₁) = s(l₂, r₂) := congrArg Literal.terms heq_lit
  rcases Sym2.eq_iff.mp hterms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hC : C₁ = C₂ := (Multiset.cons_inj_right (Literal.pos l₁ r₁)).mp (h1.symm.trans h2)
    exact ⟨rfl, rfl, hC⟩
  · exact False.elim (O.asymm hgt₁ hgt₂)

private lemma eqvGen_mono {L : Language.{u, v}} {R₁ R₂ : GroundTRS L} (hsub : R₁ ⊆ R₂)
    {u v : GroundTerm L} (h : Relation.EqvGen (RewriteStep R₁) u v) :
    Relation.EqvGen (RewriteStep R₂) u v := by
  induction h with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (hs.mono hsub)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### Repaired clause-indexed Bachmair–Ganzinger model construction -/

/-- A witness showing `C` is realized by some partial clause `P ∈ S_ω` having no selected negative
literal. -/
@[expose] def HasNoNegSelWitness {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) : Prop :=
  ∃ (P : PartialClause L V) (ρ : V → GroundTerm L),
    P ∈ S.satUnion ∧
    Clause.subst ρ P.clause = C ∧
    ∀ lit : Literal L V, sel P.clause lit → lit.polarity = true

/-- Repaired Bachmair–Ganzinger production condition for ground clause `C` relative to `I_lt`:
`C` is irredundant persistent, `C = {l ≈ r} + C'` with `l ≻ r` and `l ≈ r` strictly maximal in `C'`,
`l` is irreducible in `I_lt`, `I_lt ⊭ C`, `I_lt ∪ {l → r} ⊭ C'`, and `C` has a witness with no
selected negative literal. -/
@[expose] def BGProduces {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    (I_lt : GroundTRS L) (C : GroundClause L) (l r : GroundTerm L) : Prop :=
  C ∈ S.Irredundant ∧
  HasNoNegSelWitness sel S C ∧
  ∃ C' : GroundClause L,
    C = Literal.pos l r ::ₘ C' ∧
    T.ord.gt l r ∧
    T.ord.IsStrictlyMaximalIn (Literal.pos l r) C' ∧
    Irreducible I_lt l ∧
    ¬ @Clause.GroundRealize L (QuotCarrier I_lt) (QuotModel I_lt) C ∧
    ¬ @Clause.GroundRealize L (QuotCarrier (insert (l, r) I_lt))
        (QuotModel (insert (l, r) I_lt)) C'

/-- Clause-indexed Bachmair–Ganzinger rewrite system `I'_C` defined by well-founded recursion on
`T.ord.clauseLt_wf`. -/
noncomputable def bgRulesAt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) : GroundClause L → GroundTRS L :=
  WellFounded.fix T.ord.clauseLt_wf fun C rec ↦
    let I_lt : GroundTRS L := ⋃ (D : GroundClause L) (hD : T.ord.clauseLt D C), rec D hD
    @dite _ (∃ p : GroundTerm L × GroundTerm L, BGProduces sel S I_lt C p.1 p.2)
      (Classical.propDecidable _)
      (fun h ↦ insert (Classical.choose h) I_lt)
      (fun _ ↦ I_lt)

/-- Strictly-preceding rewrite system `I'_{< C} = ⋃_{D ≺ C} I'_D`. -/
noncomputable def bgRulesLt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) : GroundTRS L :=
  ⋃ (D : GroundClause L) (_ : T.ord.clauseLt D C), bgRulesAt sel S D

/-- Limit Bachmair–Ganzinger rewrite system `I'_ω = ⋃_C I'_C`. -/
noncomputable def bgRulesOmega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) : GroundTRS L :=
  ⋃ C : GroundClause L, bgRulesAt sel S C

theorem bgRulesAt_unfold {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) :
    bgRulesAt sel S C =
      @dite _ (∃ p : GroundTerm L × GroundTerm L, BGProduces sel S (bgRulesLt sel S C) C p.1 p.2)
        (Classical.propDecidable _)
        (fun h ↦ insert (Classical.choose h) (bgRulesLt sel S C))
        (fun _ ↦ bgRulesLt sel S C) := by
  conv_lhs => rw [bgRulesAt, WellFounded.fix_eq]
  rfl

theorem bgRulesLt_subset_at {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) :
    bgRulesLt sel S C ⊆ bgRulesAt sel S C := by
  classical
  rw [bgRulesAt_unfold]
  split_ifs
  · exact Set.subset_insert _ _
  · exact Set.Subset.rfl

theorem bgRulesAt_subset_of_lt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {D C : GroundClause L}
    (h : T.ord.clauseLt D C) : bgRulesAt sel S D ⊆ bgRulesAt sel S C :=
  Set.Subset.trans (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨D, h, hx⟩) (bgRulesLt_subset_at sel S C)

theorem bgRulesAt_subset_lt_of_lt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {D C : GroundClause L}
    (h : T.ord.clauseLt D C) : bgRulesAt sel S D ⊆ bgRulesLt sel S C :=
  fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨D, h, hx⟩

theorem bgRulesAt_subset_omega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) :
    bgRulesAt sel S C ⊆ bgRulesOmega sel S :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨C, hx⟩

theorem bgRulesLt_subset_omega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) :
    bgRulesLt sel S C ⊆ bgRulesOmega sel S :=
  Set.Subset.trans (bgRulesLt_subset_at sel S C) (bgRulesAt_subset_omega sel S C)

/-- If `C` satisfies `BGProduces`, then `(l, r) ∈ bgRulesAt sel S C` (and `bgRulesAt sel S C =
insert (l, r) (bgRulesLt sel S C)`). -/
theorem bgRulesAt_eq_insert_of_produces {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {C : GroundClause L} {l r : GroundTerm L}
    (hprod : BGProduces sel S (bgRulesLt sel S C) C l r) :
    bgRulesAt sel S C = insert (l, r) (bgRulesLt sel S C) := by
  classical
  have hex : ∃ p : GroundTerm L × GroundTerm L, BGProduces sel S (bgRulesLt sel S C) C p.1 p.2 :=
    ⟨(l, r), hprod⟩
  rw [bgRulesAt_unfold]
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  obtain ⟨_, _, C₁, hC₁, hgt₁, hm₁, _, _, _⟩ := hprod
  obtain ⟨_, _, C₂, hC₂, hgt₂, hm₂, _, _, _⟩ := hspec
  obtain ⟨hl, hr, _⟩ := pos_strictlyMaximal_unique T.ord hC₁ hgt₁ hm₁ hC₂ hgt₂ hm₂
  have hpair : Classical.choose hex = (l, r) := Prod.ext hl.symm hr.symm
  rw [hpair]

/-- Every rule `(l, r) ∈ bgRulesAt sel S C` was produced by some `D ⪯ C`. -/
theorem exists_producer_of_mem_bgRulesAt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {C : GroundClause L} {l r : GroundTerm L}
    (hmem : (l, r) ∈ bgRulesAt sel S C) :
    ∃ D : GroundClause L, T.ord.clauseLe D C ∧ BGProduces sel S (bgRulesLt sel S D) D l r := by
  classical
  induction C using T.ord.clauseLt_wf.induction with
  | _ C ih =>
    rw [bgRulesAt_unfold] at hmem
    split_ifs at hmem with hex
    · rcases Set.mem_insert_iff.mp hmem with hpair | hlt
      · refine ⟨C, Or.inr rfl, ?_⟩
        have hspec := Classical.choose_spec hex
        have h1 : (Classical.choose hex).1 = l := (congrArg Prod.fst hpair).symm
        have h2 : (Classical.choose hex).2 = r := (congrArg Prod.snd hpair).symm
        rwa [h1, h2] at hspec
      · obtain ⟨D, hDC, hDmem⟩ := Set.mem_iUnion₂.mp hlt
        obtain ⟨E, hED, hprod⟩ := ih D hDC hDmem
        exact ⟨E, Or.inl (T.ord.clauseGt_of_gt_of_ge hDC hED), hprod⟩
    · obtain ⟨D, hDC, hDmem⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨E, hED, hprod⟩ := ih D hDC hDmem
      exact ⟨E, Or.inl (T.ord.clauseGt_of_gt_of_ge hDC hED), hprod⟩

theorem exists_producer_of_mem_bgRulesLt {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {C : GroundClause L} {l r : GroundTerm L}
    (hmem : (l, r) ∈ bgRulesLt sel S C) :
    ∃ D : GroundClause L, T.ord.clauseLt D C ∧ BGProduces sel S (bgRulesLt sel S D) D l r := by
  obtain ⟨D, hDC, hDmem⟩ := Set.mem_iUnion₂.mp hmem
  obtain ⟨E, hED, hprod⟩ := exists_producer_of_mem_bgRulesAt sel S hDmem
  exact ⟨E, T.ord.clauseGt_of_gt_of_ge hDC hED, hprod⟩

theorem exists_producer_of_mem_bgRulesOmega {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) {l r : GroundTerm L}
    (hmem : (l, r) ∈ bgRulesOmega sel S) :
    ∃ D : GroundClause L, BGProduces sel S (bgRulesLt sel S D) D l r := by
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨D, _, hprod⟩ := exists_producer_of_mem_bgRulesAt sel S hC
  exact ⟨D, hprod⟩

/-- Strict LHS monotonicity: if `D ≺ D'` produce `(l, r)` and `(l', r')`, then `l ≺ l'`. -/
theorem bg_lhs_strict_mono {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {D D' : GroundClause L} {l r l' r' : GroundTerm L}
    (hDD' : T.ord.clauseLt D D')
    (hD : BGProduces sel S (bgRulesLt sel S D) D l r)
    (hD' : BGProduces sel S (bgRulesLt sel S D') D' l' r') :
    T.ord.gt l' l := by
  have ⟨_, _, C₁, hC₁, _, _, _, _, _⟩ := hD
  have ⟨_, _, C₂, hC₂, hgt₂, hm₂, hirr₂, _, _⟩ := hD'
  have hle_lit : T.ord.litLe (Literal.pos l r) (Literal.pos l' r') :=
    litLe_of_clauseLe_maximal T.ord (Or.inl hDD')
      (hC₁ ▸ Multiset.mem_cons_self _ _) (hC₂ ▸ isMaximalLit_of_strictlyMaximal T.ord hm₂)
  have hge_l : T.ord.ge l' l :=
    T.ord.term_le_of_litLe_pos hgt₂ hle_lit (Sym2.mem_mk_left _ _)
  rcases hge_l with hgt | heq
  · exact hgt
  · subst heq
    exfalso
    have hmem : (l', r) ∈ bgRulesLt sel S D' := by
      apply bgRulesAt_subset_lt_of_lt sel S hDD'
      rw [bgRulesAt_eq_insert_of_produces sel S hD]
      exact Set.mem_insert _ _
    exact hirr₂ ⟨r, ⟨.hole, l', r, hmem, rfl, rfl⟩⟩

theorem bgRulesOmega_oriented {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) :
    IsOriented T.ord (bgRulesOmega sel S) := by
  intro l r hmem
  obtain ⟨D, _, _, C', _, hgt, _, _, _, _⟩ := exists_producer_of_mem_bgRulesOmega sel S hmem
  exact hgt

theorem bgRulesOmega_leftReduced {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) :
    IsLeftReduced (bgRulesOmega sel S) := by
  constructor
  · intro l r₁ r₂ h₁ h₂
    obtain ⟨D₁, hp₁⟩ := exists_producer_of_mem_bgRulesOmega sel S h₁
    obtain ⟨D₂, hp₂⟩ := exists_producer_of_mem_bgRulesOmega sel S h₂
    rcases T.ord.clauseLt_trichotomous D₁ D₂ with rfl | hlt | hgt
    · obtain ⟨_, _, C₁, hC₁, hgt₁, hm₁, _, _, _⟩ := hp₁
      obtain ⟨_, _, C₂, hC₂, hgt₂, hm₂, _, _, _⟩ := hp₂
      exact (pos_strictlyMaximal_unique T.ord hC₁ hgt₁ hm₁ hC₂ hgt₂ hm₂).2.1
    · exact False.elim (T.ord.irrefl l (bg_lhs_strict_mono sel S hlt hp₁ hp₂))
    · exact False.elim (T.ord.irrefl l (bg_lhs_strict_mono sel S hgt hp₂ hp₁))
  · intro l₁ r₁ l₂ r₂ h₁ h₂ hstrict
    have hgt_l : T.ord.gt l₁ l₂ := T.ord.gt_of_isStrictSubterm hstrict
    obtain ⟨D₁, hp₁⟩ := exists_producer_of_mem_bgRulesOmega sel S h₁
    obtain ⟨D₂, hp₂⟩ := exists_producer_of_mem_bgRulesOmega sel S h₂
    have hD₂_lt : T.ord.clauseLt D₂ D₁ := by
      rcases T.ord.clauseLt_trichotomous D₂ D₁ with rfl | hlt | hgt
      · obtain ⟨_, _, C₁, hC₁, hgt₁, hm₁, _, _, _⟩ := hp₁
        obtain ⟨_, _, C₂, hC₂, hgt₂, hm₂, _, _, _⟩ := hp₂
        have hl : l₁ = l₂ := (pos_strictlyMaximal_unique T.ord hC₁ hgt₁ hm₁ hC₂ hgt₂ hm₂).1
        exact False.elim (T.ord.irrefl l₁ (hl ▸ hgt_l))
      · exact hlt
      · exact False.elim (T.ord.asymm hgt_l (bg_lhs_strict_mono sel S hgt hp₁ hp₂))
    have h₂_lt : (l₂, r₂) ∈ bgRulesLt sel S D₁ := by
      apply bgRulesAt_subset_lt_of_lt sel S hD₂_lt
      rw [bgRulesAt_eq_insert_of_produces sel S hp₂]
      exact Set.mem_insert _ _
    obtain ⟨_, _, _, _, _, _, hirr₁, _, _⟩ := hp₁
    obtain ⟨ctx, _, hfill⟩ := hstrict
    exact hirr₁ ⟨ctx.fill r₂, ⟨ctx, l₂, r₂, h₂_lt, hfill, rfl⟩⟩

theorem bgRulesOmega_convergent {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) :
    Relation.Convergent (RewriteStep (bgRulesOmega sel S)) :=
  convergent_of_isOriented_isLeftReduced (bgRulesOmega_oriented sel S)
    (bgRulesOmega_leftReduced sel S)

theorem bgRulesAt_convergent {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) :
    Relation.Convergent (RewriteStep (bgRulesAt sel S C)) := by
  have hsub := bgRulesAt_subset_omega sel S C
  have hO : IsOriented T.ord (bgRulesAt sel S C) :=
    fun a b hab ↦ bgRulesOmega_oriented sel S a b (hsub hab)
  have hLR : IsLeftReduced (bgRulesAt sel S C) :=
    let hω := bgRulesOmega_leftReduced sel S
    ⟨fun a r₁ r₂ h1 h2 ↦ hω.1 a r₁ r₂ (hsub h1) (hsub h2),
     fun a r₁ b r₂ h1 h2 ↦ hω.2 a r₁ b r₂ (hsub h1) (hsub h2)⟩
  exact convergent_of_isOriented_isLeftReduced hO hLR

theorem bgRulesLt_convergent {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf) (C : GroundClause L) :
    Relation.Convergent (RewriteStep (bgRulesLt sel S C)) := by
  have hsub := bgRulesLt_subset_omega sel S C
  have hO : IsOriented T.ord (bgRulesLt sel S C) :=
    fun a b hab ↦ bgRulesOmega_oriented sel S a b (hsub hab)
  have hLR : IsLeftReduced (bgRulesLt sel S C) :=
    let hω := bgRulesOmega_leftReduced sel S
    ⟨fun a r₁ r₂ h1 h2 ↦ hω.1 a r₁ r₂ (hsub h1) (hsub h2),
     fun a r₁ b r₂ h1 h2 ↦ hω.2 a r₁ b r₂ (hsub h1) (hsub h2)⟩
  exact convergent_of_isOriented_isLeftReduced hO hLR

/-- If `D = {l ≈ r} + C₁'` produces `(l, r)`, then `I'_ω ⊭ C₁'` (stability of productive clause
remainders). -/
theorem bgModel_not_realize_tail_of_produces {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {D C₁' : GroundClause L} {l r : GroundTerm L}
    (hprod : BGProduces sel S (bgRulesLt sel S D) D l r)
    (hD : D = Literal.pos l r ::ₘ C₁') :
    ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesOmega sel S))
        (QuotModel (bgRulesOmega sel S)) C₁' := by
  have ⟨_, _, C₀, hC₀, hgt, hm₀, _, _, hnotC₀⟩ := hprod
  have hCeq : C₁' = C₀ := (Multiset.cons_inj_right (Literal.pos l r)).mp (hD.symm.trans hC₀)
  subst hCeq
  have hAt : bgRulesAt sel S D = insert (l, r) (bgRulesLt sel S D) :=
    bgRulesAt_eq_insert_of_produces sel S hprod
  have hiff := clause_realize_iff_of_rules_le
    (bgRulesOmega_oriented sel S)
    (bgRulesAt_subset_omega sel S D)
    (bgRulesAt_convergent sel S D)
    (bgRulesOmega_convergent sel S)
    (t := l)
    (fun a b hab hge ↦ by
      obtain ⟨E, hEprod⟩ := exists_producer_of_mem_bgRulesOmega sel S hab
      rcases T.ord.clauseLt_trichotomous E D with rfl | hlt | hgtE
      · rw [bgRulesAt_eq_insert_of_produces sel S hEprod]; exact Set.mem_insert _ _
      · apply bgRulesAt_subset_of_lt sel S hlt
        rw [bgRulesAt_eq_insert_of_produces sel S hEprod]; exact Set.mem_insert _ _
      · exact False.elim (T.ord.irrefl l
          (T.ord.gt_of_ge_of_gt hge (bg_lhs_strict_mono sel S hgtE hprod hEprod))))
    (C := C₁')
    (fun lit hlit u hu ↦
      T.ord.term_le_of_litLe_pos hgt (Or.inl (hm₀ lit hlit)) hu)
  rw [hiff, hAt]
  exact hnotC₀

/-- If `I'_ω ⊭ B` and `B` has maximal positive literal `s' ≈ t'` (`s' ≻ t'`), then
`I'_{< B} ⊭ B`. -/
private lemma bgModelLt_not_realize_of_omega_not_realize {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {B : GroundClause L} {s' t' : GroundTerm L}
    (hgt : T.ord.gt s' t') (hmax : T.ord.IsMaximalLit (Literal.pos s' t') B)
    (hfalse : ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesOmega sel S))
      (QuotModel (bgRulesOmega sel S)) B) :
    ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesLt sel S B))
      (QuotModel (bgRulesLt sel S B)) B := by
  rintro ⟨lit, hlit, hreal⟩
  apply hfalse
  refine ⟨lit, hlit, ?_⟩
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ u v =>
  cases pol
  · -- Negative literal `u ≉ v`: both `u ≺ s'` and `v ≺ s'`, so `I'_{< B}` and `I'_ω` agree.
    have hle_lit : T.ord.litLe (Literal.neg u v) (Literal.pos s' t') := by
      rcases T.ord.litLt_trichotomous (Literal.neg u v) (Literal.pos s' t') with heq | hlt | hgt'
      · exact Or.inr heq
      · exact Or.inl hlt
      · exact False.elim (hmax.2 _ hlit hgt')
    obtain ⟨hsu, hsv⟩ := T.ord.term_lt_of_neg_litLe_pos hgt hle_lit
    have hagree : ∀ (w : GroundTerm L), T.ord.gt s' w →
        ∀ a b, (a, b) ∈ bgRulesOmega sel S → T.ord.ge w a → (a, b) ∈ bgRulesLt sel S B := by
      intro w hw a b hab hwa
      obtain ⟨D, hDprod⟩ := exists_producer_of_mem_bgRulesOmega sel S hab
      rcases T.ord.clauseLt_trichotomous D B with rfl | hlt | hgtD
      · obtain ⟨_, _, _, hDB, hgt_a, hm_a, _, _, _⟩ := hDprod
        have hle_ba : T.ord.litLe (Literal.pos s' t') (Literal.pos a b) :=
          litLe_of_clauseLe_maximal T.ord (Or.inr rfl) hmax.1
            (hDB ▸ isMaximalLit_of_strictlyMaximal T.ord hm_a)
        have has : T.ord.ge a s' := T.ord.term_le_of_litLe_pos hgt_a hle_ba (Sym2.mem_mk_left _ _)
        exact False.elim (T.ord.irrefl s' (T.ord.gt_of_gt_of_ge hw (T.ord.ge_trans hwa has)))
      · apply bgRulesAt_subset_lt_of_lt sel S hlt
        rw [bgRulesAt_eq_insert_of_produces sel S hDprod]
        exact Set.mem_insert _ _
      · obtain ⟨_, _, _, hD, hgt_a, hm_a, _, _, _⟩ := hDprod
        have hle_ba : T.ord.litLe (Literal.pos s' t') (Literal.pos a b) :=
          litLe_of_clauseLe_maximal T.ord (Or.inl hgtD) hmax.1
            (hD ▸ isMaximalLit_of_strictlyMaximal T.ord hm_a)
        have has : T.ord.ge a s' := T.ord.term_le_of_litLe_pos hgt_a hle_ba (Sym2.mem_mk_left _ _)
        exact False.elim (T.ord.irrefl s' (T.ord.gt_of_gt_of_ge hw (T.ord.ge_trans hwa has)))
    have hnu := normalForm_eq_of_rules_le (bgRulesOmega_oriented sel S)
      (bgRulesLt_subset_omega sel S B) (bgRulesLt_convergent sel S B)
      (bgRulesOmega_convergent sel S) (hagree u hsu) (T.ord.ge_refl u)
    have hnv := normalForm_eq_of_rules_le (bgRulesOmega_oriented sel S)
      (bgRulesLt_subset_omega sel S B) (bgRulesLt_convergent sel S B)
      (bgRulesOmega_convergent sel S) (hagree v hsv) (T.ord.ge_refl v)
    change @Literal.Realize L Empty (QuotCarrier (bgRulesOmega sel S))
      (QuotModel (bgRulesOmega sel S)) Empty.elim (Literal.neg u v)
    rw [quotModel_neg_iff_normalForm_ne (bgRulesOmega_convergent sel S), hnu, hnv]
    exact (quotModel_neg_iff_normalForm_ne (bgRulesLt_convergent sel S B) u v).mp hreal
  · -- Positive literal `u ≈ v`: monotonicity of `EqvGen` from `I'_{< B} ⊆ I'_ω`.
    change @Literal.Realize L Empty (QuotCarrier (bgRulesOmega sel S))
      (QuotModel (bgRulesOmega sel S)) Empty.elim (Literal.pos u v)
    rw [quotModel_pos_iff_eqvGen]
    have heqv := (quotModel_pos_iff_eqvGen (bgRulesLt sel S B) u v).mp hreal
    exact eqvGen_mono (bgRulesLt_subset_omega sel S B) heqv

/-- If `I'_{< B}` is extended by `(s', t')` with `s' ≻ t'`, `s'` irreducible in `I'_{< B}`,
`I'_{< B} ⊭ C'`, and `s' ≈ t'` strictly maximal in `C'`, then `I'_{< B} ∪ {s' → t'} ⊨ C'` yields
`(s' ≈ v) ∈ C'` with `t' ≻ v` and `I'_{< B} ⊨ t' ≈ v`. -/
private lemma exists_eqFac_partner_of_insert_realizes {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {Inf : InferenceRel L V}
    (sel : SelectionFn L V) (S : Saturation T Inf)
    {B C' : GroundClause L} {s' t' : GroundTerm L}
    (hB : B = Literal.pos s' t' ::ₘ C')
    (hgt : T.ord.gt s' t')
    (hsm : T.ord.IsStrictlyMaximalIn (Literal.pos s' t') C')
    (hirr : Irreducible (bgRulesLt sel S B) s')
    (hnotLt : ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesLt sel S B))
      (QuotModel (bgRulesLt sel S B)) C')
    (hrealIns : @Clause.GroundRealize L (QuotCarrier (insert (s', t') (bgRulesLt sel S B)))
      (QuotModel (insert (s', t') (bgRulesLt sel S B))) C') :
    ∃ v : GroundTerm L,
      Literal.pos s' v ∈ C' ∧
      T.ord.gt t' v ∧
      @Literal.Realize L Empty (QuotCarrier (bgRulesLt sel S B))
        (QuotModel (bgRulesLt sel S B)) Empty.elim (Literal.pos t' v) := by
  set I_lt := bgRulesLt sel S B
  set I_ins := insert (s', t') I_lt
  have hO_lt : IsOriented T.ord I_lt :=
    fun a b hab ↦ bgRulesOmega_oriented sel S a b (bgRulesLt_subset_omega sel S B hab)
  have hO_ins : IsOriented T.ord I_ins := by
    intro a b hab
    rcases Set.mem_insert_iff.mp hab with hp | hlt
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hgt
    · exact hO_lt a b hlt
  have hlt_lhs_lt : ∀ a b, (a, b) ∈ I_lt → T.ord.gt s' a := by
    intro a b hab
    obtain ⟨D, hDB, hDprod⟩ := exists_producer_of_mem_bgRulesLt sel S hab
    obtain ⟨_, _, _, hD, _, _, _, _, _⟩ := hDprod
    have hle_lit : T.ord.litLe (Literal.pos a b) (Literal.pos s' t') :=
      litLe_of_clauseLe_maximal T.ord (Or.inl hDB) (hD ▸ Multiset.mem_cons_self _ _)
        (hB ▸ isMaximalLit_of_strictlyMaximal T.ord hsm)
    have hge_s : T.ord.ge s' a := T.ord.term_le_of_litLe_pos hgt hle_lit (Sym2.mem_mk_left _ _)
    rcases hge_s with hgt' | heq
    · exact hgt'
    · subst heq; exact False.elim (hirr ⟨b, ⟨.hole, s', b, hab, rfl, rfl⟩⟩)
  have hLR_ins : IsLeftReduced I_ins := by
    have hLR_lt : IsLeftReduced I_lt :=
      let hω := bgRulesOmega_leftReduced sel S
      let hsub := bgRulesLt_subset_omega sel S B
      ⟨fun a r₁ r₂ h1 h2 ↦ hω.1 a r₁ r₂ (hsub h1) (hsub h2),
       fun a r₁ b r₂ h1 h2 ↦ hω.2 a r₁ b r₂ (hsub h1) (hsub h2)⟩
    constructor
    · intro a r₁ r₂ h1 h2
      rcases Set.mem_insert_iff.mp h1 with hp1 | hl1 <;>
        rcases Set.mem_insert_iff.mp h2 with hp2 | hl2
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hp1
        obtain ⟨_, rfl⟩ := Prod.mk.inj hp2
        rfl
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hp1
        exact False.elim (T.ord.irrefl a (hlt_lhs_lt a r₂ hl2))
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hp2
        exact False.elim (T.ord.irrefl a (hlt_lhs_lt a r₁ hl1))
      · exact hLR_lt.1 a r₁ r₂ hl1 hl2
    · intro l₁ r₁ l₂ r₂ h1 h2 hstrict
      rcases Set.mem_insert_iff.mp h1 with hp1 | hl1 <;>
        rcases Set.mem_insert_iff.mp h2 with hp2 | hl2
      · obtain ⟨heq1, _⟩ := Prod.mk.inj hp1
        obtain ⟨heq2, _⟩ := Prod.mk.inj hp2
        subst heq1; subst heq2
        exact T.ord.irrefl _ (T.ord.gt_of_isStrictSubterm hstrict)
      · obtain ⟨heq1, _⟩ := Prod.mk.inj hp1
        subst heq1
        obtain ⟨ctx, _, hfill⟩ := hstrict
        exact hirr ⟨ctx.fill r₂, ⟨ctx, l₂, r₂, hl2, hfill, rfl⟩⟩
      · obtain ⟨heq2, _⟩ := Prod.mk.inj hp2
        subst heq2
        exact T.ord.asymm (hlt_lhs_lt l₁ r₁ hl1) (T.ord.gt_of_isStrictSubterm hstrict)
      · exact hLR_lt.2 l₁ r₁ l₂ r₂ hl1 hl2 hstrict
  have hconv_lt := bgRulesLt_convergent sel S B
  have hconv_ins := convergent_of_isOriented_isLeftReduced hO_ins hLR_ins
  have hnf_lt : ∀ u : GroundTerm L, T.ord.gt s' u →
      normalForm I_ins hconv_ins u = normalForm I_lt hconv_lt u := by
    intro u hu
    refine normalForm_eq_of_rules_le hO_ins (Set.subset_insert _ _) hconv_lt hconv_ins
      (t := u) (fun a b hab hua ↦ ?_) (T.ord.ge_refl u)
    rcases Set.mem_insert_iff.mp hab with hp | hlt
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hp
      exact False.elim (T.ord.irrefl a (T.ord.gt_of_gt_of_ge hu hua))
    · exact hlt
  have hnf_s' : normalForm I_ins hconv_ins s' = normalForm I_lt hconv_lt t' := by
    have hstep : RewriteStep I_ins s' t' := ⟨.hole, s', t', Set.mem_insert _ _, rfl, rfl⟩
    have heqv := normalForm_eq_of_eqvGen hconv_ins (Relation.EqvGen.rel _ _ hstep)
    rw [heqv, hnf_lt t' hgt]
  obtain ⟨lit, hlit, hreal⟩ := hrealIns
  have hnot_lit : ¬ @Literal.Realize L Empty (QuotCarrier I_lt) (QuotModel I_lt) Empty.elim lit :=
    fun h ↦ hnotLt ⟨lit, hlit, h⟩
  have hlit_lt := hsm lit hlit
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ u v =>
  cases pol
  · exfalso
    obtain ⟨hsu, hsv⟩ := T.ord.term_lt_of_neg_litLe_pos hgt (Or.inl hlit_lt)
    apply hnot_lit
    change @Literal.Realize L Empty (QuotCarrier I_lt) (QuotModel I_lt) Empty.elim (Literal.neg u v)
    rw [quotModel_neg_iff_normalForm_ne hconv_lt, ← hnf_lt u hsu, ← hnf_lt v hsv]
    exact (quotModel_neg_iff_normalForm_ne hconv_ins u v).mp hreal
  · have hge_u : T.ord.ge s' u :=
      T.ord.term_le_of_litLe_pos hgt (Or.inl hlit_lt) (Sym2.mem_mk_left _ _)
    have hge_v : T.ord.ge s' v :=
      T.ord.term_le_of_litLe_pos hgt (Or.inl hlit_lt) (Sym2.mem_mk_right _ _)
    rcases hge_u with hsu | rfl
    · rcases hge_v with hsv | rfl
      · exfalso
        apply hnot_lit
        change @Literal.Realize L Empty (QuotCarrier I_lt) (QuotModel I_lt) Empty.elim
          (Literal.pos u v)
        rw [quotModel_pos_iff_normalForm_eq hconv_lt, ← hnf_lt u hsu, ← hnf_lt v hsv]
        exact (quotModel_pos_iff_normalForm_eq hconv_ins u v).mp hreal
      · have hcomm : Literal.pos s' u = Literal.pos u s' := Literal.pos_comm s' u
        have hlit_lt' : T.ord.litLt (Literal.pos s' u) (Literal.pos s' t') := by
          change T.ord.litLt (Literal.pos u s') (Literal.pos s' t') at hlit_lt
          rwa [← hcomm] at hlit_lt
        have hlt_tv : T.ord.gt t' u := T.ord.pos_right_lt_of_litLt_pos hlit_lt'
        have hlit' : Literal.pos s' u ∈ C' := by
          change Literal.pos u s' ∈ C' at hlit
          rwa [← hcomm] at hlit
        refine ⟨u, hlit', hlt_tv, ?_⟩
        rw [quotModel_pos_iff_normalForm_eq hconv_lt]
        have hnf_eq := (quotModel_pos_iff_normalForm_eq hconv_ins u s').mp hreal
        rw [hnf_lt u hsu, hnf_s'] at hnf_eq
        exact hnf_eq.symm
    · rcases hge_v with hsv | rfl
      · have hlt_tv : T.ord.gt t' v := T.ord.pos_right_lt_of_litLt_pos hlit_lt
        refine ⟨v, hlit, hlt_tv, ?_⟩
        rw [quotModel_pos_iff_normalForm_eq hconv_lt]
        have hnf_eq := (quotModel_pos_iff_normalForm_eq hconv_ins s' v).mp hreal
        rw [hnf_s', hnf_lt v hsv] at hnf_eq
        exact hnf_eq
      · exfalso
        have hlt_ts : T.ord.gt t' s' := T.ord.pos_right_lt_of_litLt_pos hlit_lt
        exact T.ord.asymm hgt hlt_ts

/-! ### Shared superposition contradiction helper (Subcases 3.2 and 4.2) -/

private lemma sup_contra {L : Language.{u, v}} {V : Type w} [Nonempty L.Constants] [Infinite V]
    {T : RedundancyStructure L} {sel : SelectionFn L V}
    {Inf : InferenceRel L V}
    (hsup : ∀ ps cs σ conc, RepairedPaRC T sel ps cs σ conc → Inf ps cs σ conc)
    (S : Saturation T Inf) (hfair : S.IsFairAtStep)
    {B : GroundClause L} (hBirr : B ∈ S.Irredundant)
    (hBmin : ∀ E ∈ S.Irredundant, T.ord.clauseLt E B →
      @Clause.GroundRealize L (QuotCarrier (bgRulesOmega sel S))
        (QuotModel (bgRulesOmega sel S)) E)
    (hBfalse : ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesOmega sel S))
      (QuotModel (bgRulesOmega sel S)) B)
    {i₂ : ℕ} {P₂ : PartialClause L V} (hP₂ : P₂ ∈ S.stage i₂) (ρ₂ : V → GroundTerm L)
    (pol : Bool) (s t : L.Term V) (C₂ : Clause L V)
    (hP₂c : P₂.clause = Literal.mkPol pol s t ::ₘ C₂)
    (hsel₂ : sel P₂.clause (Literal.mkPol pol s t))
    (hBρ : Clause.subst ρ₂ P₂.clause = B)
    (hst : T.ord.gt (s.subst ρ₂) (t.subst ρ₂))
    (hmax₂ : pol = true → T.ord.IsMaximalLit (Literal.pos (s.subst ρ₂) (t.subst ρ₂)) B)
    (c_g : TermContext L Empty) (l' r' : GroundTerm L)
    (hcg : c_g.fill l' = s.subst ρ₂)
    {D : GroundClause L} (hDprod : BGProduces sel S (bgRulesLt sel S D) D l' r')
    {C₁' : GroundClause L} (hD : D = Literal.pos l' r' ::ₘ C₁')
    (hsel_valid : IsValidSelection T.ord sel)
    (hC₁'_lt : ∀ L₁ ∈ C₁', T.ord.litGt (Literal.mkPol pol (s.subst ρ₂) (t.subst ρ₂)) L₁) :
    False := by
  classical
  set I_ω := bgRulesOmega sel S
  have hconv_ω := bgRulesOmega_convergent sel S
  have hrule_ω : (l', r') ∈ I_ω := by
    apply bgRulesAt_subset_omega sel S D
    rw [bgRulesAt_eq_insert_of_produces sel S hDprod]
    exact Set.mem_insert _ _
  have hnotC₁' : ¬ @Clause.GroundRealize L (QuotCarrier I_ω) (QuotModel I_ω) C₁' :=
    bgModel_not_realize_tail_of_produces sel S hDprod hD
  obtain ⟨hDirr, ⟨P₁, ρ₁, hP₁ω, hDρ, hP₁_noneg⟩, C₁_tmp, hD_tmp, hlr', hsm₁, _, _, _⟩ := hDprod
  have hC₁_eq : C₁_tmp = C₁' :=
    (Multiset.cons_inj_right (Literal.pos l' r')).mp (hD_tmp.symm.trans hD)
  subst hC₁_eq
  let _ : L.Structure (QuotCarrier I_ω) := QuotModel I_ω
  rcases TermContext.groundContext_lift s ρ₂ c_g l' hcg with
    ⟨x, hx_s, cx, hcx⟩ | ⟨cs, l_sub, hnonvar, hcs_fill, hl_sub, hrep⟩
  · -- Variable subcase: reduce `ρ₂ x = cx.fill l'` to `cx.fill r'`.
    let ρ₂' : V → GroundTerm L := Function.update ρ₂ x (cx.fill r')
    have hgt_x : T.ord.gt (ρ₂ x) (ρ₂' x) := by
      simp only [ρ₂', Function.update_self]
      rw [← hcx]
      exact T.ord.context_mono cx hlr'
    have hge_all : ∀ y : V, T.ord.ge (ρ₂ y) (ρ₂' y) := by
      intro y
      by_cases hy : y = x
      · subst hy; exact Or.inl hgt_x
      · simp only [ρ₂', Function.update_of_ne hy]; exact T.ord.ge_refl _
    have hx_P₂ : x ∈ Clause.varFinset P₂.clause := by
      rw [hP₂c, Clause.mem_varFinset_iff]
      refine ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _, ?_⟩
      rw [Literal.varFinset_mkPol]
      exact Finset.mem_union_left _ hx_s
    have hlt_B' : T.ord.clauseLt (Clause.subst ρ₂' P₂.clause) B := by
      rw [← hBρ]
      exact T.ord.clauseGt_subst_of_var_lt P₂.clause hge_all hx_P₂ hgt_x
    have hstep_x : RewriteStep I_ω (ρ₂ x) (ρ₂' x) := by
      refine ⟨cx, l', r', hrule_ω, hcx, ?_⟩
      simp [ρ₂']
    have heqv_assign : ∀ y : V,
        @Term.realize L (QuotCarrier I_ω) (QuotModel I_ω) Empty Empty.elim (ρ₂ y) =
        @Term.realize L (QuotCarrier I_ω) (QuotModel I_ω) Empty Empty.elim (ρ₂' y) := by
      intro y
      by_cases hy : y = x
      · subst hy
        exact quotModel_realize_eq_of_reflTransGen (Relation.ReflTransGen.single hstep_x)
      · simp [ρ₂', Function.update_of_ne hy]
    have hnot_B' : ¬ @Clause.GroundRealize L (QuotCarrier I_ω) (QuotModel I_ω)
        (Clause.subst ρ₂' P₂.clause) := by
      intro hreal
      apply hBfalse
      rw [← hBρ]
      let _ : L.Structure (QuotCarrier I_ω) := QuotModel I_ω
      rw [Clause.groundRealize_iff_realize, Clause.realize_subst] at hreal ⊢
      have hfun : (fun y ↦ (ρ₂ y).realize (M := QuotCarrier I_ω) Empty.elim) =
          fun y ↦ (ρ₂' y).realize (M := QuotCarrier I_ω) Empty.elim := funext heqv_assign
      rwa [hfun]
    have hmem_B' : Clause.subst ρ₂' P₂.clause ∈ groundInstancesSet (S.stage i₂) :=
      ⟨P₂, hP₂, ρ₂', rfl⟩
    obtain ⟨E, hEirr, hEge, hEfalse⟩ := S.false_irredundant_of_false_ground hmem_B' hnot_B'
    exact hEfalse (hBmin E hEirr (T.ord.clauseGt_of_gt_of_ge hlt_B' hEge))
  · -- Non-variable subcase: lift to a `RepairedPaRC.sup` inference and invoke fairness.
    obtain ⟨i₁, hP₁i⟩ := Set.mem_iUnion.mp hP₁ω
    let m := max i₁ i₂
    obtain ⟨P₁', hP₁'m, hP₁'c⟩ := S.occursIn_mono (le_max_left i₁ i₂) ⟨P₁, hP₁i, rfl⟩
    obtain ⟨P₂', hP₂'m, hP₂'c⟩ := S.occursIn_mono (le_max_right i₁ i₂) ⟨P₂, hP₂, rfl⟩
    -- Decompose `P₁'.clause` using `Literal.pos l' r' ∈ D = P₁'.clause.subst ρ₁`.
    have hDρ' : Clause.subst ρ₁ P₁'.clause = D := hP₁'c.symm ▸ hDρ
    have hmem_l'r' : Literal.pos l' r' ∈ Clause.subst ρ₁ P₁'.clause := by
      rw [hDρ', hD]; exact Multiset.mem_cons_self _ _
    obtain ⟨lit₁, hlit₁_mem, hlit₁_sub⟩ := Multiset.mem_map.mp hmem_l'r'
    have hlit₁_pol : lit₁.polarity = true := by
      have := congrArg Literal.polarity hlit₁_sub
      simpa using this
    obtain ⟨l₁, r₁, hlit₁_eq, hl₁_sub, hr₁_sub⟩ :
        ∃ l₁ r₁ : L.Term V, lit₁ = Literal.pos l₁ r₁ ∧ l₁.subst ρ₁ = l' ∧ r₁.subst ρ₁ = r' := by
      rcases lit₁ with ⟨p, pol₁⟩
      simp only at hlit₁_pol; subst hlit₁_pol
      induction p using Sym2.ind with | _ a b =>
      have ht : s(a.subst ρ₁, b.subst ρ₁) = s(l', r') := by
        have := congrArg Literal.terms hlit₁_sub
        simpa using this
      rcases Sym2.eq_iff.mp ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨a, b, rfl, ha, hb⟩
      · exact ⟨b, a, Literal.pos_comm a b, hb, ha⟩
    subst hlit₁_eq
    obtain ⟨C₁, hP₁'decomp⟩ := Multiset.exists_cons_of_mem hlit₁_mem
    have hC₁_sub : Clause.subst ρ₁ C₁ = C₁_tmp := by
      have h1 := hDρ'
      rw [hP₁'decomp, Clause.subst_cons, hD] at h1
      have hlit_eq : (Literal.pos l₁ r₁).subst ρ₁ = Literal.pos l' r' := by
        simp [hl₁_sub, hr₁_sub]
      rw [hlit_eq] at h1
      exact (Multiset.cons_inj_right (Literal.pos l' r')).mp h1
    have hsel₁ : sel P₁'.clause (Literal.pos l₁ r₁) := by
      have hne : P₁'.clause ≠ 0 := by rw [hP₁'decomp]; simp
      rcases hsel_valid.wellBehaved P₁'.clause hne with ⟨lit_n, hsel_n, hpol_n⟩ | hall
      · rw [hP₁'c] at hsel_n
        have htrue := hP₁_noneg lit_n hsel_n
        rw [htrue] at hpol_n; cases hpol_n
      · refine hall ρ₁ (Literal.pos l₁ r₁) hlit₁_mem ?_
        rw [hDρ', hD]
        have hlit_eq : (Literal.pos l₁ r₁).subst ρ₁ = Literal.pos l' r' := by
          simp [hl₁_sub, hr₁_sub]
        rw [hlit_eq]
        exact isMaximalLit_of_strictlyMaximal T.ord hsm₁
    -- Standardize `P₂'` apart from `P₁'` via `exists_disjoint_perm`.
    obtain ⟨π, hdisj_fin⟩ :=
      exists_disjoint_perm (Clause.varFinset P₁'.clause) (Clause.varFinset P₂'.clause)
    have hdisj : ∀ x : V, ClauseHasVar x P₁'.clause →
        ¬ ClauseHasVar x (Clause.relabel π P₂'.clause) := by
      intro x hx1 hx2
      rw [clauseHasVar_iff_mem_varFinset] at hx1 hx2
      rw [Clause.varFinset_relabel] at hx2
      exact Finset.disjoint_left.mp hdisj_fin hx1 hx2
    -- Combine `ρ₁` and `ρ₂ ∘ π.symm` into a single ground assignment `ρ`.
    let ρ : V → GroundTerm L :=
      fun x ↦ if x ∈ Clause.varFinset P₁'.clause then ρ₁ x else ρ₂ (π.symm x)
    have hρ_on_P₁ : ∀ x ∈ Clause.varFinset P₁'.clause, ρ x = ρ₁ x := fun x hx ↦ by
      simp [ρ, hx]
    have hρ_on_P₂ : ∀ x ∈ Clause.varFinset (Clause.relabel π P₂'.clause), ρ x = ρ₂ (π.symm x) := by
      intro x hx
      rw [Clause.varFinset_relabel] at hx
      have hnot : x ∉ Clause.varFinset P₁'.clause := Finset.disjoint_right.mp hdisj_fin hx
      simp [ρ, hnot]
    -- Build finite-support unifier `τ` of `l₁` and `l_sub.relabel π`, obtain idempotent MGU `σ`.
    let Svars : Finset V :=
      Clause.varFinset P₁'.clause ∪ Clause.varFinset (Clause.relabel π P₂'.clause)
    let τ : Subst L V := Subst.ofGroundOn Svars ρ
    have hl₁_vars : l₁.varFinset ⊆ Clause.varFinset P₁'.clause := by
      intro x hx
      rw [hP₁'decomp, Clause.mem_varFinset_iff]
      exact ⟨Literal.pos l₁ r₁, Multiset.mem_cons_self _ _,
        by rw [Literal.varFinset_pos]; exact Finset.mem_union_left _ hx⟩
    have hl_sub_vars : (l_sub.relabel π).varFinset ⊆
        Clause.varFinset (Clause.relabel π P₂'.clause) := by
      intro x hx
      rw [Clause.varFinset_relabel]
      rw [term_varFinset_relabel, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      refine Finset.mem_image_of_mem π ?_
      rw [hP₂'c, hP₂c, Clause.mem_varFinset_iff]
      refine ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _, ?_⟩
      rw [Literal.varFinset_mkPol]
      exact Finset.mem_union_left _ (hcs_fill ▸ TermContext.varFinset_sub_fill cs l_sub hy)
    have hτ_on : ∀ u : L.Term V, u.varFinset ⊆ Svars → u.subst τ = ofGroundTerm (u.subst ρ) := by
      intro u hu
      rw [toGroundTerm_subst]
      apply term_subst_eq_of_eq_on_varFinset
      intro x hx
      exact Subst.ofGroundOn_apply_mem (hu hx)
    have hl₁_ρ : l₁.subst ρ = l' := by
      rw [← hl₁_sub]
      exact term_subst_eq_of_eq_on_varFinset fun x hx ↦ hρ_on_P₁ x (hl₁_vars hx)
    have hl_sub_ρ : (l_sub.relabel π).subst ρ = l' := by
      rw [Term.subst_relabel, ← hl_sub]
      apply term_subst_eq_of_eq_on_varFinset
      intro y hy
      have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
        apply hl_sub_vars
        rw [term_varFinset_relabel]
        exact Finset.mem_image_of_mem π hy
      simp only [Function.comp_apply, hρ_on_P₂ (π y) hmem, Equiv.symm_apply_apply]
    have hunif_τ : IsUnifier τ l₁ (l_sub.relabel π) := by
      rw [isUnifier_iff,
        hτ_on l₁ (Finset.Subset.trans hl₁_vars Finset.subset_union_left),
        hτ_on (l_sub.relabel π) (Finset.Subset.trans hl_sub_vars Finset.subset_union_right),
        hl₁_ρ, hl_sub_ρ]
    obtain ⟨σ, hmgu⟩ := exists_idempotentMGU_of_unifiable ⟨τ, hunif_τ⟩
    obtain ⟨η, hη⟩ := hmgu.1.2 τ hunif_τ
    let ρ₀ : V → GroundTerm L := fun x ↦ (η x).subst ρ
    let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ₀
    have hθ_eq : ∀ x ∈ Svars, θ x = ρ x := by
      intro x hx
      have h1 : θ x = ((σ.comp η) x).subst ρ := by
        simp only [θ, ρ₀, Subst.comp_apply, Term.subst_subst]
      rw [h1, hη, Subst.ofGroundOn_apply_mem hx, ofGroundTerm_subst_ground]
    have hθ_P₁ : ∀ x ∈ Clause.varFinset P₁'.clause, θ x = ρ₁ x := fun x hx ↦
      (hθ_eq x (Finset.mem_union_left _ hx)).trans (hρ_on_P₁ x hx)
    have hθ_P₂ : ∀ x ∈ Clause.varFinset (Clause.relabel π P₂'.clause), θ x = ρ₂ (π.symm x) :=
      fun x hx ↦ (hθ_eq x (Finset.mem_union_right _ hx)).trans (hρ_on_P₂ x hx)
    have hP₁'_θ : Clause.subst θ P₁'.clause = D := by
      rw [← hDρ']
      exact Clause.subst_eq_of_eq_on_varFinset hθ_P₁
    have hP₂'_θ : Clause.subst θ (Clause.relabel π P₂'.clause) = B := by
      rw [Clause.subst_relabel, ← hBρ, ← hP₂'c]
      apply Clause.subst_eq_of_eq_on_varFinset
      intro y hy
      have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
        rw [Clause.varFinset_relabel]; exact Finset.mem_image_of_mem π hy
      simp only [Function.comp_apply, hθ_P₂ (π y) hmem, Equiv.symm_apply_apply]
    -- Helper: substituting `θ` on parts of `P₁'` and `P₂'.relabel π`.
    have hl₁_θ : l₁.subst θ = l' :=
      (term_subst_eq_of_eq_on_varFinset fun x hx ↦ hθ_P₁ x (hl₁_vars hx)).trans hl₁_sub
    have hr₁_θ : r₁.subst θ = r' := by
      have hr₁_vars : r₁.varFinset ⊆ Clause.varFinset P₁'.clause := by
        intro x hx
        rw [hP₁'decomp, Clause.mem_varFinset_iff]
        exact ⟨Literal.pos l₁ r₁, Multiset.mem_cons_self _ _,
          by rw [Literal.varFinset_pos]; exact Finset.mem_union_right _ hx⟩
      exact (term_subst_eq_of_eq_on_varFinset fun x hx ↦ hθ_P₁ x (hr₁_vars hx)).trans hr₁_sub
    have hC₁_θ : Clause.subst θ C₁ = C₁_tmp := by
      have hsub : Clause.varFinset C₁ ⊆ Clause.varFinset P₁'.clause := by
        intro x hx
        rw [hP₁'decomp]
        obtain ⟨lit, hlit, hx'⟩ := Clause.mem_varFinset_iff.mp hx
        exact Clause.mem_varFinset_iff.mpr ⟨lit, Multiset.mem_cons_of_mem hlit, hx'⟩
      exact (Clause.subst_eq_of_eq_on_varFinset fun x hx ↦ hθ_P₁ x (hsub hx)).trans hC₁_sub
    have hP₂'decomp : P₂'.clause = Literal.mkPol pol (cs.fill l_sub) t ::ₘ C₂ := by
      rw [hP₂'c, hP₂c, hcs_fill]
    have hsel₂' : sel P₂'.clause (Literal.mkPol pol (cs.fill l_sub) t) := by
      rw [hP₂'c, hcs_fill]; exact hsel₂
    have hs_θ : ((cs.relabel π).fill (l_sub.relabel π)).subst θ = s.subst ρ₂ := by
      rw [← TermContext.fill_relabel, hcs_fill, Term.subst_relabel]
      apply term_subst_eq_of_eq_on_varFinset
      intro y hy
      have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
        rw [Clause.varFinset_relabel]
        refine Finset.mem_image_of_mem π ?_
        rw [hP₂'c, hP₂c, Clause.mem_varFinset_iff]
        exact ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _,
          by rw [Literal.varFinset_mkPol]; exact Finset.mem_union_left _ hy⟩
      simp only [Function.comp_apply, hθ_P₂ (π y) hmem, Equiv.symm_apply_apply]
    have ht_θ : (t.relabel π).subst θ = t.subst ρ₂ := by
      rw [Term.subst_relabel]
      apply term_subst_eq_of_eq_on_varFinset
      intro y hy
      have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
        rw [Clause.varFinset_relabel]
        refine Finset.mem_image_of_mem π ?_
        rw [hP₂'c, hP₂c, Clause.mem_varFinset_iff]
        exact ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _,
          by rw [Literal.varFinset_mkPol]; exact Finset.mem_union_right _ hy⟩
      simp only [Function.comp_apply, hθ_P₂ (π y) hmem, Equiv.symm_apply_apply]
    have hC₂_θ : Clause.subst θ (Clause.relabel π C₂) = Clause.subst ρ₂ C₂ := by
      rw [Clause.subst_relabel]
      apply Clause.subst_eq_of_eq_on_varFinset
      intro y hy
      have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
        rw [Clause.varFinset_relabel]
        refine Finset.mem_image_of_mem π ?_
        rw [hP₂'c, hP₂c]
        obtain ⟨lit, hlit, hy'⟩ := Clause.mem_varFinset_iff.mp hy
        exact Clause.mem_varFinset_iff.mpr ⟨lit, Multiset.mem_cons_of_mem hlit, hy'⟩
      simp only [Function.comp_apply, hθ_P₂ (π y) hmem, Equiv.symm_apply_apply]
    have hnotR₁ : ¬ T.GroundModels θ P₁'.formula := by
      intro hmod
      have hmod₁ : T.GroundModels ρ₁ P₁'.formula :=
        (T.groundModels_eq_of_eq_on_freeVars P₁'.formula (xs := default) fun x hx ↦
          hθ_P₁ x ((clauseHasVar_iff_mem_varFinset x P₁'.clause).mp
            (P₁'.freeVars_subset x hx))).mp hmod
      exact hDirr.2 m (hDρ' ▸ S.r_means_redundant_ground hP₁'m ρ₁ hmod₁)
    have hnotR₂ : ¬ T.GroundModels θ (P₂'.relabelPerm π).formula := by
      intro hmod
      have hmod₂ : T.GroundModels ρ₂ P₂'.formula := by
        have hrel := (T.groundModels_relabelEquiv π θ P₂'.formula).mp hmod
        refine (T.groundModels_eq_of_eq_on_freeVars P₂'.formula (xs := default) fun y hy ↦ ?_).mp
          hrel
        have hy_c : y ∈ Clause.varFinset P₂'.clause :=
          (clauseHasVar_iff_mem_varFinset y P₂'.clause).mp (P₂'.freeVars_subset y hy)
        have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
          rw [Clause.varFinset_relabel]; exact Finset.mem_image_of_mem π hy_c
        simp only [Function.comp_apply, hθ_P₂ (π y) hmem, Equiv.symm_apply_apply]
      exact hBirr.2 m ((hP₂'c.symm ▸ hBρ) ▸ S.r_means_redundant_ground hP₂'m ρ₂ hmod₂)
    have hnonvar' : ∀ x : V, l_sub.relabel π ≠ Term.var x := by
      intro x heq
      cases l_sub with
      | var y => exact hnonvar y rfl
      | func _ _ => simp [Term.relabel] at heq
    -- Apply `RepairedPaRC.sup` and Fairness!
    let conc : Clause L V := Clause.subst σ
      (Literal.mkPol pol ((cs.relabel π).fill r₁) (t.relabel π) ::ₘ (C₁ + Clause.relabel π C₂))
    have hinf_rep :
        RepairedPaRC T sel [P₁', P₂'] [P₁'.clause, Clause.relabel π P₂'.clause] σ conc := by
      refine RepairedPaRC.sup P₁' P₂' l₁ r₁ C₁ pol cs l_sub t C₂ π σ hP₁'decomp hsel₁
        hP₂'decomp hsel₂' hdisj hmgu hnonvar' ⟨ρ₀, ?_⟩
      change T.ord.gt (l₁.subst θ) (r₁.subst θ) ∧
        T.ord.gt (((cs.relabel π).fill (l_sub.relabel π)).subst θ) ((t.relabel π).subst θ) ∧
        T.ord.IsStrictlyMaximalIn ((Literal.pos l₁ r₁).subst θ) (Clause.subst θ C₁) ∧
        (pol = true →
          T.ord.IsMaximalLit
            ((Literal.pos ((cs.relabel π).fill (l_sub.relabel π)) (t.relabel π)).subst θ)
            (Clause.subst θ
              (Literal.pos ((cs.relabel π).fill (l_sub.relabel π)) (t.relabel π) ::ₘ
                Clause.relabel π C₂))) ∧
        ¬ T.GroundModels θ P₁'.formula ∧
        ¬ T.GroundModels θ (P₂'.relabelPerm π).formula
      refine ⟨?_, ?_, ?_, ?_, hnotR₁, hnotR₂⟩
      · rw [hl₁_θ, hr₁_θ]; exact hlr'
      · rw [hs_θ, ht_θ]; exact hst
      · have hpos : (Literal.pos l₁ r₁).subst θ = Literal.pos l' r' := by
          simp [hl₁_θ, hr₁_θ]
        rw [hpos, hC₁_θ]; exact hsm₁
      · intro hpol
        have hpos : (Literal.pos ((cs.relabel π).fill (l_sub.relabel π)) (t.relabel π)).subst θ =
            Literal.pos (s.subst ρ₂) (t.subst ρ₂) := by
          simp [hs_θ, ht_θ]
        have hB_eq : Clause.subst θ
            (Literal.pos ((cs.relabel π).fill (l_sub.relabel π)) (t.relabel π) ::ₘ
              Clause.relabel π C₂) = B := by
          rw [Clause.subst_cons, hpos, hC₂_θ, ← hBρ, hP₂c, hpol, Clause.subst_cons]
          simp
        rw [hpos, hB_eq]
        exact hmax₂ hpol
    obtain ⟨j, hj⟩ := hfair [P₁', P₂'] [P₁'.clause, Clause.relabel π P₂'.clause] σ conc ρ₀
      ⟨m, fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> assumption⟩
      (hsup _ _ _ _ hinf_rep)
      (fun C hC ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl
        · rw [show Clause.subst (fun x ↦ (σ x).subst ρ₀) P₁'.clause = D from hP₁'_θ]
          exact hDirr.1
        · rw [show Clause.subst (fun x ↦ (σ x).subst ρ₀) (Clause.relabel π P₂'.clause) = B
            from hP₂'_θ]
          exact hBirr.1)
    -- Analyze the ground instance `G_conc = conc.subst ρ₀ ∈ Sⱼ*`.
    have hcs_r₁ : ((cs.relabel π).fill r₁).subst θ = c_g.fill r' := by
      rw [TermContext.fill_subst, hr₁_θ, TermContext.subst_relabel, ← hrep r']
      apply TermContext.subst_eq_of_eq_on_fill_varFinset (t := l_sub)
      intro y hy
      rw [hcs_fill] at hy
      have hmem : π y ∈ Clause.varFinset (Clause.relabel π P₂'.clause) := by
        rw [Clause.varFinset_relabel]
        refine Finset.mem_image_of_mem π ?_
        rw [hP₂'c, hP₂c, Clause.mem_varFinset_iff]
        exact ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _,
          by rw [Literal.varFinset_mkPol]; exact Finset.mem_union_left _ hy⟩
      simp only [Function.comp_apply, hθ_P₂ (π y) hmem, Equiv.symm_apply_apply]
    set G_conc : GroundClause L :=
      Literal.mkPol pol (c_g.fill r') (t.subst ρ₂) ::ₘ (C₁_tmp + Clause.subst ρ₂ C₂)
    have hG_eq : Clause.subst ρ₀ conc = G_conc := by
      simp only [conc, Clause.subst_subst]
      change Clause.subst θ
          (Literal.mkPol pol ((cs.relabel π).fill r₁) (t.relabel π) ::ₘ
            (C₁ + Clause.relabel π C₂)) = G_conc
      rw [Clause.subst_cons, Clause.subst_add, hC₁_θ, hC₂_θ]
      simp [G_conc, hcs_r₁, ht_θ]
    have hG_mem : G_conc ∈ groundInstancesSet (S.stage j) :=
      ⟨PartialClause.ofClause conc, hj, ρ₀, hG_eq⟩
    have hB_decomp : B = Literal.mkPol pol (s.subst ρ₂) (t.subst ρ₂) ::ₘ Clause.subst ρ₂ C₂ := by
      rw [← hBρ, hP₂c, Clause.subst_cons]
      simp
    -- Show `I_ω ⊭ G_conc`.
    have hG_false : ¬ @Clause.GroundRealize L (QuotCarrier I_ω) (QuotModel I_ω) G_conc := by
      rw [Clause.groundRealize_cons, Clause.groundRealize_add]
      rintro (hlit_new | hC₁_real | hC₂_real)
      · apply hBfalse
        rw [hB_decomp, Clause.groundRealize_cons]
        left
        have hstep_cg : RewriteStep I_ω (s.subst ρ₂) (c_g.fill r') :=
          ⟨c_g, l', r', hrule_ω, hcg, rfl⟩
        have hnf_eq : normalForm I_ω hconv_ω (s.subst ρ₂) = normalForm I_ω hconv_ω (c_g.fill r') :=
          normalForm_eq_of_eqvGen hconv_ω (Relation.EqvGen.rel _ _ hstep_cg)
        rw [quotModel_mkPol_iff hconv_ω] at hlit_new ⊢
        rwa [hnf_eq]
      · exact hnotC₁' hC₁_real
      · apply hBfalse
        rw [hB_decomp, Clause.groundRealize_cons]
        exact Or.inr hC₂_real
    -- Show `G_conc ≺_cl B`.
    have hG_lt : T.ord.clauseLt G_conc B := by
      rw [hB_decomp]
      have hG_rew : G_conc =
          (Literal.mkPol pol (c_g.fill r') (t.subst ρ₂) ::ₘ C₁_tmp) + Clause.subst ρ₂ C₂ := by
        simp [G_conc, Multiset.cons_add]
      rw [hG_rew]
      apply T.ord.clauseGt_replace_lit
      intro L' hL'
      rcases Multiset.mem_cons.mp hL' with rfl | hL₁
      · apply T.ord.litGt_mkPol_of_gt_left
        rw [← hcg]
        exact T.ord.context_mono c_g hlr'
      · exact hC₁'_lt L' hL₁
    obtain ⟨E, hEirr, hEge, hEfalse⟩ := S.false_irredundant_of_false_ground hG_mem hG_false
    exact hEfalse (hBmin E hEirr (T.ord.clauseGt_of_gt_of_ge hG_lt hEge))

/-! ### Repaired Main Lemma and Refutational Completeness -/

/-- Repaired Main Lemma (clause-indexed Bachmair–Ganzinger repair of `mainLemma`,
`main.tex:526-528`): if `S` is a fair saturation of any sound inference relation extending
`RepairedPaRC` and `□ \ ⊥ ∉ Sᵢ` for all `i`, then `QuotModel (bgRulesOmega sel S)` satisfies
every irredundant persistent ground clause. -/
theorem repaired_mainLemma_irredundant {L : Language.{u, v}} {V : Type w}
    [Nonempty L.Constants] [Infinite V]
    {T : RedundancyStructure L} {sel : SelectionFn L V} (hsel : IsValidSelection T.ord sel)
    {Inf : InferenceRel L V}
    (hsup : ∀ ps cs σ conc, RepairedPaRC T sel ps cs σ conc → Inf ps cs σ conc)
    (S : Saturation T Inf) (hfair : S.IsFairAtStep)
    (hno_empty : ∀ i : ℕ, PartialClause.ofClause (emptyClause : Clause L V) ∉ S.stage i) :
    ∀ B ∈ S.Irredundant,
      @Clause.GroundRealize L (QuotCarrier (bgRulesOmega sel S))
        (QuotModel (bgRulesOmega sel S)) B := by
  classical
  set I_ω := bgRulesOmega sel S
  let _ : L.Structure (QuotCarrier I_ω) := QuotModel I_ω
  have hconv_ω := bgRulesOmega_convergent sel S
  have hO_ω := bgRulesOmega_oriented sel S
  intro B
  induction B using T.ord.clauseLt_wf.induction with
  | _ B ih =>
    intro hBirr
    by_contra hBfalse
    -- Extract a witness `P ∈ S_{i₀}` and `ρ` with `P.clause.subst ρ = B`.
    obtain ⟨i₀, hi₀⟩ := hBirr.1
    obtain ⟨P, hP_mem, hP_pg⟩ := hi₀ i₀ le_rfl
    rw [PartialClause.mem_partialGroundInstances_iff] at hP_pg
    obtain ⟨ρ, hPρ, hnotR⟩ := hP_pg
    -- `P.clause ≠ 0`, otherwise `ofClause emptyClause ∈ S_k` for some `k ≤ i₀`.
    have hP_ne : P.clause ≠ 0 := by
      intro hzero
      obtain ⟨k, _, hk⟩ := S.exists_ofClause_of_occursIn ⟨P, hP_mem, hzero⟩
      exact hno_empty k hk
    by_cases hneg_sel : ∃ lit, sel P.clause lit ∧ lit.polarity = false
    · -- Selected negative literal: Case 2 (`s' = t'`) or Case 3 (`s' ≠ t'`).
      obtain ⟨lit_n, hsel_n, hpol_n⟩ := hneg_sel
      obtain ⟨s, t, hlit_eq⟩ : ∃ s t : L.Term V, lit_n = Literal.neg s t := by
        rcases lit_n with ⟨p, pol⟩
        simp only at hpol_n; subst hpol_n
        induction p using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
      subst hlit_eq
      have hlit_mem : Literal.neg s t ∈ P.clause := hsel.subset P.clause _ hsel_n
      obtain ⟨C, hPc⟩ := Multiset.exists_cons_of_mem hlit_mem
      have hB_eq : B = Literal.neg (s.subst ρ) (t.subst ρ) ::ₘ Clause.subst ρ C := by
        rw [← hPρ, hPc, Clause.subst_cons]; simp
      rcases T.ord.total (s.subst ρ) (t.subst ρ) with heq_st | hst | hts
      · -- Case 2: `s' = t'` (`EqRes`).
        let Svars := Clause.varFinset P.clause
        let τ : Subst L V := Subst.ofGroundOn Svars ρ
        have hs_sub : s.varFinset ⊆ Svars := by
          intro x hx; dsimp only [Svars]; rw [hPc, Clause.mem_varFinset_iff]
          exact ⟨Literal.neg s t, Multiset.mem_cons_self _ _,
            by rw [Literal.varFinset_neg]; exact Finset.mem_union_left _ hx⟩
        have ht_sub : t.varFinset ⊆ Svars := by
          intro x hx; dsimp only [Svars]; rw [hPc, Clause.mem_varFinset_iff]
          exact ⟨Literal.neg s t, Multiset.mem_cons_self _ _,
            by rw [Literal.varFinset_neg]; exact Finset.mem_union_right _ hx⟩
        have hτ_on : ∀ u : L.Term V, u.varFinset ⊆ Svars →
            u.subst τ = ofGroundTerm (u.subst ρ) := by
          intro u hu
          rw [toGroundTerm_subst]
          exact term_subst_eq_of_eq_on_varFinset fun x hx ↦ Subst.ofGroundOn_apply_mem (hu hx)
        have hunif : IsUnifier τ s t := by
          rw [isUnifier_iff, hτ_on s hs_sub, hτ_on t ht_sub, heq_st]
        obtain ⟨σ, hmgu⟩ := exists_idempotentMGU_of_unifiable ⟨τ, hunif⟩
        obtain ⟨η, hη⟩ := hmgu.1.2 τ hunif
        let ρ₀ : V → GroundTerm L := fun x ↦ (η x).subst ρ
        let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ₀
        have hθ_eq : ∀ x ∈ Svars, θ x = ρ x := by
          intro x hx
          have h1 : θ x = ((σ.comp η) x).subst ρ := by
            simp only [θ, ρ₀, Subst.comp_apply, Term.subst_subst]
          rw [h1, hη, Subst.ofGroundOn_apply_mem hx, ofGroundTerm_subst_ground]
        have hnotσR : ¬ T.SubstModels σ P.formula := by
          rw [T.substModels_iff_groundModels]
          intro hall
          apply hnotR
          refine (T.groundModels_eq_of_eq_on_freeVars P.formula (xs := default) fun x hx ↦ ?_).mp
            (hall ρ₀)
          exact hθ_eq x ((clauseHasVar_iff_mem_varFinset x P.clause).mp (P.freeVars_subset x hx))
        have hinf_eqRes : RepairedPaRC T sel [P] [P.clause] σ (Clause.subst σ C) :=
          RepairedPaRC.eqRes P s t C σ hPc hsel_n hmgu hnotσR
        obtain ⟨j, hj⟩ := hfair [P] [P.clause] σ (Clause.subst σ C) ρ₀
          ⟨i₀, fun Q hQ ↦ by simp only [List.mem_singleton] at hQ; exact hQ ▸ hP_mem⟩
          (hsup _ _ _ _ hinf_eqRes)
          (fun D' hD' ↦ by
            simp only [List.mem_singleton] at hD'
            subst hD'
            have hsub_eq : Clause.subst θ P.clause = B :=
              (Clause.subst_eq_of_eq_on_varFinset hθ_eq).trans hPρ
            rw [show Clause.subst (fun x ↦ (σ x).subst ρ₀) P.clause = B from hsub_eq]
            exact hBirr.1)
        have hC_vars : Clause.varFinset C ⊆ Svars := by
          intro x hx
          dsimp only [Svars]; rw [hPc]
          obtain ⟨lit, hlit, hx'⟩ := Clause.mem_varFinset_iff.mp hx
          exact Clause.mem_varFinset_iff.mpr ⟨lit, Multiset.mem_cons_of_mem hlit, hx'⟩
        have hC_mem : Clause.subst ρ C ∈ groundInstancesSet (S.stage j) := by
          refine ⟨PartialClause.ofClause (Clause.subst σ C), hj, ρ₀, ?_⟩
          rw [PartialClause.clause_ofClause, Clause.subst_subst]
          exact Clause.subst_eq_of_eq_on_varFinset fun x hx ↦ hθ_eq x (hC_vars hx)
        have hC_false : ¬ @Clause.GroundRealize L (QuotCarrier I_ω) (QuotModel I_ω)
            (Clause.subst ρ C) := by
          intro hreal
          apply hBfalse
          rw [hB_eq, Clause.groundRealize_cons]
          exact Or.inr hreal
        have hC_lt : T.ord.clauseLt (Clause.subst ρ C) B := by
          rw [hB_eq]; exact T.ord.clauseGt_cons_self _ _
        obtain ⟨E, hEirr, hEge, hEfalse⟩ := S.false_irredundant_of_false_ground hC_mem hC_false
        exact hEfalse (ih E (T.ord.clauseGt_of_gt_of_ge hC_lt hEge) hEirr)
      · -- Case 3 with `sρ ≻ tρ`.
        by_cases hirr : Irreducible I_ω (s.subst ρ)
        · -- Subcase 3.1: `sρ` irreducible in `I_ω` → `I_ω ⊨ sρ ≉ tρ`.
          apply hBfalse
          rw [hB_eq, Clause.groundRealize_cons]
          exact Or.inl (irreducible_gt_neg_realize hO_ω hconv_ω hst hirr)
        · -- Subcase 3.2: `sρ` reducible in `I_ω`.
          rw [irreducible_iff, not_forall] at hirr
          obtain ⟨_, hstep⟩ := hirr
          obtain ⟨c_g, l', r', hmem_ω, hcg, _⟩ := not_not.mp hstep
          obtain ⟨D, hDprod⟩ := exists_producer_of_mem_bgRulesOmega sel S hmem_ω
          have ⟨_, _, C₁', hD, hlr', hsm₁, _, _, _⟩ := hDprod
          exact sup_contra hsup S hfair hBirr (fun E hE hlt ↦ ih E hlt hE) hBfalse hP_mem ρ
            false s t C hPc hsel_n hPρ hst (fun h ↦ by cases h) c_g l' r' hcg hDprod hD hsel
            fun L₁ hL₁ ↦
              T.ord.litLt_trans (hsm₁ L₁ hL₁)
                (T.ord.litGt_neg_pos_of_ge (T.ord.ge_of_isSubterm ⟨c_g, hcg⟩) hlr')
      · -- Case 3 symmetric with `tρ ≻ sρ`.
        have hcomm : Literal.neg s t = Literal.neg t s := Literal.neg_comm s t
        rw [hcomm] at hPc hsel_n
        have hB_eq' : B = Literal.neg (t.subst ρ) (s.subst ρ) ::ₘ Clause.subst ρ C := by
          rw [← hPρ, hPc, Clause.subst_cons]; simp
        by_cases hirr : Irreducible I_ω (t.subst ρ)
        · apply hBfalse
          rw [hB_eq', Clause.groundRealize_cons]
          exact Or.inl (irreducible_gt_neg_realize hO_ω hconv_ω hts hirr)
        · rw [irreducible_iff, not_forall] at hirr
          obtain ⟨_, hstep⟩ := hirr
          obtain ⟨c_g, l', r', hmem_ω, hcg, _⟩ := not_not.mp hstep
          obtain ⟨D, hDprod⟩ := exists_producer_of_mem_bgRulesOmega sel S hmem_ω
          have ⟨_, _, C₁', hD, hlr', hsm₁, _, _, _⟩ := hDprod
          exact sup_contra hsup S hfair hBirr (fun E hE hlt ↦ ih E hlt hE) hBfalse hP_mem ρ
            false t s C hPc hsel_n hPρ hts (fun h ↦ by cases h) c_g l' r' hcg hDprod hD hsel
            fun L₁ hL₁ ↦
              T.ord.litLt_trans (hsm₁ L₁ hL₁)
                (T.ord.litGt_neg_pos_of_ge (T.ord.ge_of_isSubterm ⟨c_g, hcg⟩) hlr')
    · -- No negative literal is selected in `P.clause`: Case 4!
      have hall_max : ∀ (ρ' : V → GroundTerm L) (lit : Literal L V),
          lit ∈ P.clause → T.ord.IsMaximalLit (lit.subst ρ') (Clause.subst ρ' P.clause) →
            sel P.clause lit := by
        rcases hsel.wellBehaved P.clause hP_ne with hneg | hall
        · exact False.elim (hneg_sel hneg)
        · exact hall
      have hP_noneg : ∀ lit : Literal L V, sel P.clause lit → lit.polarity = true := by
        intro lit hsel_l
        cases hpol : lit.polarity
        · exact False.elim (hneg_sel ⟨lit, hsel_l, hpol⟩)
        · rfl
      have hB_ne : B ≠ 0 := by
        intro hzero
        apply hP_ne
        have hcard : Multiset.card (Clause.subst ρ P.clause) = 0 := by rw [hPρ, hzero]; rfl
        rw [Clause.card_subst] at hcard
        exact Multiset.card_eq_zero.mp hcard
      obtain ⟨lit_max, hmax_B⟩ := T.ord.exists_maximalLit_of_ne_zero hB_ne
      have hmem_sub : lit_max ∈ Clause.subst ρ P.clause := hPρ ▸ hmax_B.1
      obtain ⟨lit_p, hlit_p_mem, hlit_p_sub⟩ := Multiset.mem_map.mp hmem_sub
      have hsel_p : sel P.clause lit_p :=
        hall_max ρ lit_p hlit_p_mem (by rw [hlit_p_sub, hPρ]; exact hmax_B)
      have hpol_p : lit_p.polarity = true := hP_noneg lit_p hsel_p
      obtain ⟨s, t, hlit_p_eq, hst_gt⟩ :
          ∃ s t : L.Term V, lit_p = Literal.pos s t ∧ T.ord.gt (s.subst ρ) (t.subst ρ) := by
        rcases lit_p with ⟨p, pol⟩
        simp only at hpol_p; subst hpol_p
        induction p using Sym2.ind with | _ a b =>
        rcases T.ord.total (a.subst ρ) (b.subst ρ) with heq | hgt | hlt
        · exfalso
          apply hBfalse
          refine ⟨lit_max, hmax_B.1, ?_⟩
          rw [← hlit_p_sub]
          change @Literal.Realize L Empty (QuotCarrier I_ω) (QuotModel I_ω) Empty.elim
            (Literal.pos (a.subst ρ) (b.subst ρ))
          rw [heq, quotModel_pos_iff_eqvGen]
          exact Relation.EqvGen.refl _
        · exact ⟨a, b, rfl, hgt⟩
        · exact ⟨b, a, Literal.pos_comm a b, hlt⟩
      subst hlit_p_eq
      have hlit_max_eq : lit_max = Literal.pos (s.subst ρ) (t.subst ρ) := by
        rw [← hlit_p_sub]; simp
      subst hlit_max_eq
      obtain ⟨C, hPc⟩ := Multiset.exists_cons_of_mem hlit_p_mem
      set s' := s.subst ρ
      set t' := t.subst ρ
      set C' := Clause.subst ρ C
      have hB_eq : B = Literal.pos s' t' ::ₘ C' := by
        rw [← hPρ, hPc, Clause.subst_cons]; simp [s', t', C']
      by_cases hirr_lt : Irreducible (bgRulesLt sel S B) s'
      · -- Subcase 4.1: `s'` is irreducible in `I'_{< B}`.
        have hnot_lt_B : ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesLt sel S B))
            (QuotModel (bgRulesLt sel S B)) B :=
          bgModelLt_not_realize_of_omega_not_realize sel S hst_gt hmax_B hBfalse
        have eqFac_contra : ∀ v : GroundTerm L,
            Literal.pos s' v ∈ C' → T.ord.ge t' v →
            @Literal.Realize L Empty (QuotCarrier I_ω) (QuotModel I_ω) Empty.elim
              (Literal.pos t' v) → False := by
          intro v hv_mem htv_ge htv_real
          obtain ⟨lit_q, hlit_q_mem, hlit_q_sub⟩ := Multiset.mem_map.mp hv_mem
          have hlit_q_pol : lit_q.polarity = true := by
            have := congrArg Literal.polarity hlit_q_sub
            simpa using this
          obtain ⟨s₂, t₂, hlit_q_eq, hs₂_sub, ht₂_sub⟩ :
              ∃ s₂ t₂ : L.Term V, lit_q = Literal.pos s₂ t₂ ∧
                s₂.subst ρ = s' ∧ t₂.subst ρ = v := by
            rcases lit_q with ⟨p, pol⟩
            simp only at hlit_q_pol; subst hlit_q_pol
            induction p using Sym2.ind with | _ a b =>
            have ht : s(a.subst ρ, b.subst ρ) = s(s', v) := by
              have := congrArg Literal.terms hlit_q_sub
              simpa using this
            rcases Sym2.eq_iff.mp ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨a, b, rfl, ha, hb⟩
            · exact ⟨b, a, Literal.pos_comm a b, hb, ha⟩
          subst hlit_q_eq
          obtain ⟨C_rem, hC_decomp⟩ := Multiset.exists_cons_of_mem hlit_q_mem
          have hP_decomp2 : P.clause = Literal.pos s t ::ₘ Literal.pos s₂ t₂ ::ₘ C_rem := by
            rw [hPc, hC_decomp]
          let Svars := Clause.varFinset P.clause
          let τ : Subst L V := Subst.ofGroundOn Svars ρ
          have hs_sub : s.varFinset ⊆ Svars := by
            intro x hx; dsimp only [Svars]; rw [hP_decomp2, Clause.mem_varFinset_iff]
            exact ⟨Literal.pos s t, Multiset.mem_cons_self _ _,
              by rw [Literal.varFinset_pos]; exact Finset.mem_union_left _ hx⟩
          have hs₂_vars : s₂.varFinset ⊆ Svars := by
            intro x hx; dsimp only [Svars]; rw [hP_decomp2, Clause.mem_varFinset_iff]
            exact ⟨Literal.pos s₂ t₂,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              by rw [Literal.varFinset_pos]; exact Finset.mem_union_left _ hx⟩
          have hτ_on : ∀ u : L.Term V, u.varFinset ⊆ Svars →
              u.subst τ = ofGroundTerm (u.subst ρ) := by
            intro u hu; rw [toGroundTerm_subst]
            exact term_subst_eq_of_eq_on_varFinset fun x hx ↦ Subst.ofGroundOn_apply_mem (hu hx)
          have hunif : IsUnifier τ s s₂ := by
            rw [isUnifier_iff, hτ_on s hs_sub, hτ_on s₂ hs₂_vars, hs₂_sub]
          obtain ⟨σ, hmgu⟩ := exists_idempotentMGU_of_unifiable ⟨τ, hunif⟩
          obtain ⟨η, hη⟩ := hmgu.1.2 τ hunif
          let ρ₀ : V → GroundTerm L := fun x ↦ (η x).subst ρ
          let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ₀
          have hθ_eq : ∀ x ∈ Svars, θ x = ρ x := by
            intro x hx
            have h1 : θ x = ((σ.comp η) x).subst ρ := by
              simp only [θ, ρ₀, Subst.comp_apply, Term.subst_subst]
            rw [h1, hη, Subst.ofGroundOn_apply_mem hx, ofGroundTerm_subst_ground]
          have hP_θ : Clause.subst θ P.clause = B :=
            (Clause.subst_eq_of_eq_on_varFinset hθ_eq).trans hPρ
          have hsub_term : ∀ u : L.Term V, u.varFinset ⊆ Svars → u.subst θ = u.subst ρ :=
            fun _ hu ↦ term_subst_eq_of_eq_on_varFinset fun x hx ↦ hθ_eq x (hu hx)
          have ht_vars : t.varFinset ⊆ Svars := by
            intro x hx; dsimp only [Svars]; rw [hP_decomp2, Clause.mem_varFinset_iff]
            exact ⟨Literal.pos s t, Multiset.mem_cons_self _ _,
              by rw [Literal.varFinset_pos]; exact Finset.mem_union_right _ hx⟩
          have ht₂_vars : t₂.varFinset ⊆ Svars := by
            intro x hx; dsimp only [Svars]; rw [hP_decomp2, Clause.mem_varFinset_iff]
            exact ⟨Literal.pos s₂ t₂,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              by rw [Literal.varFinset_pos]; exact Finset.mem_union_right _ hx⟩
          have hCrem_vars : Clause.varFinset C_rem ⊆ Svars := by
            intro x hx; dsimp only [Svars]; rw [hP_decomp2]
            obtain ⟨lit, hlit, hx'⟩ := Clause.mem_varFinset_iff.mp hx
            exact Clause.mem_varFinset_iff.mpr
              ⟨lit, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlit), hx'⟩
          have hnotRθ : ¬ T.GroundModels θ P.formula := by
            intro hmod; apply hnotR
            exact (T.groundModels_eq_of_eq_on_freeVars P.formula (xs := default) fun x hx ↦
              hθ_eq x ((clauseHasVar_iff_mem_varFinset x P.clause).mp
                (P.freeVars_subset x hx))).mp hmod
          let conc : Clause L V := Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t₂ ::ₘ C_rem)
          have hinf_fac : RepairedPaRC T sel [P] [P.clause] σ conc := by
            refine RepairedPaRC.eqFac P s t s₂ t₂ C_rem σ hP_decomp2 hsel_p hmgu ⟨ρ₀, ?_⟩
            change T.ord.gt (s.subst θ) (t.subst θ) ∧
              T.ord.ge (t.subst θ) (t₂.subst θ) ∧
              (∀ lit ∈ C_rem, T.ord.litGe ((Literal.pos s t).subst θ) (lit.subst θ)) ∧
              ¬ T.GroundModels θ P.formula
            refine ⟨by rw [hsub_term s hs_sub, hsub_term t ht_vars]; exact hst_gt,
              by rw [hsub_term t ht_vars, hsub_term t₂ ht₂_vars, ht₂_sub]; exact htv_ge,
              fun lit hlit ↦ ?_, hnotRθ⟩
            have hlit_θ : lit.subst θ = lit.subst ρ := by
              rcases lit with ⟨p, pol⟩
              induction p using Sym2.ind with | _ a b =>
              have ha : a.varFinset ⊆ Svars := fun x hx ↦ hCrem_vars
                (Clause.mem_varFinset_iff.mpr ⟨Literal.mkPol pol a b, hlit, by
                  rw [Literal.varFinset_mkPol]; exact Finset.mem_union_left _ hx⟩)
              have hb : b.varFinset ⊆ Svars := fun x hx ↦ hCrem_vars
                (Clause.mem_varFinset_iff.mpr ⟨Literal.mkPol pol a b, hlit, by
                  rw [Literal.varFinset_mkPol]; exact Finset.mem_union_right _ hx⟩)
              ext
              · simp [hsub_term a ha, hsub_term b hb]
              · rfl
            have hpos_θ : (Literal.pos s t).subst θ = Literal.pos s' t' := by
              simp [hsub_term s hs_sub, hsub_term t ht_vars, s', t']
            rw [hlit_θ, hpos_θ]
            have hmem_B : lit.subst ρ ∈ B := by
              rw [← hPρ, hP_decomp2]
              exact Multiset.mem_map_of_mem _
                (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlit))
            rcases T.ord.litLt_trichotomous (lit.subst ρ) (Literal.pos s' t') with heq | hlt | hgt'
            · exact Or.inr heq
            · exact Or.inl hlt
            · exact False.elim (hmax_B.2 _ hmem_B hgt')
          obtain ⟨j, hj⟩ := hfair [P] [P.clause] σ conc ρ₀
            ⟨i₀, fun Q hQ ↦ by simp only [List.mem_singleton] at hQ; exact hQ ▸ hP_mem⟩
            (hsup _ _ _ _ hinf_fac)
            (fun D' hD' ↦ by
              simp only [List.mem_singleton] at hD'; subst hD'
              rw [show Clause.subst (fun x ↦ (σ x).subst ρ₀) P.clause = B from hP_θ]
              exact hBirr.1)
          set G_fac : GroundClause L :=
            Literal.pos s' t' ::ₘ Literal.neg t' v ::ₘ Clause.subst ρ C_rem
          have hG_mem : G_fac ∈ groundInstancesSet (S.stage j) := by
            refine ⟨PartialClause.ofClause conc, hj, ρ₀, ?_⟩
            rw [PartialClause.clause_ofClause]
            simp only [conc, Clause.subst_subst]
            change Clause.subst θ (Literal.pos s t ::ₘ Literal.neg t t₂ ::ₘ C_rem) = G_fac
            rw [Clause.subst_cons, Clause.subst_cons,
              Clause.subst_eq_of_eq_on_varFinset fun x hx ↦ hθ_eq x (hCrem_vars hx)]
            simp [G_fac, hsub_term s hs_sub, hsub_term t ht_vars, hsub_term t₂ ht₂_vars,
              ht₂_sub, s', t']
          have hB_decomp2 : B =
              Literal.pos s' t' ::ₘ Literal.pos s' v ::ₘ Clause.subst ρ C_rem := by
            have hC'_eq : C' = Literal.pos s' v ::ₘ Clause.subst ρ C_rem := by
              rw [show C' = Clause.subst ρ C from rfl, hC_decomp, Clause.subst_cons]
              simp [hs₂_sub, ht₂_sub]
            rw [hB_eq, hC'_eq]
          have hG_false : ¬ @Clause.GroundRealize L (QuotCarrier I_ω) (QuotModel I_ω) G_fac := by
            rw [Clause.groundRealize_cons, Clause.groundRealize_cons]
            rintro (h1 | h2 | h3)
            · apply hBfalse; rw [hB_decomp2, Clause.groundRealize_cons]
              exact Or.inl h1
            · have hne := (quotModel_neg_iff_normalForm_ne hconv_ω t' v).mp h2
              exact hne ((quotModel_pos_iff_normalForm_eq hconv_ω t' v).mp htv_real)
            · apply hBfalse
              rw [hB_decomp2, Clause.groundRealize_cons, Clause.groundRealize_cons]
              exact Or.inr (Or.inr h3)
          have hG_lt : T.ord.clauseLt G_fac B := by
            rw [hB_decomp2, Multiset.cons_swap (Literal.pos s' t'),
              show G_fac = Literal.neg t' v ::ₘ Literal.pos s' t' ::ₘ Clause.subst ρ C_rem from
                Multiset.cons_swap _ _ _]
            exact T.ord.clauseGt_cons_of_litGt _ (T.ord.litGt_pos_neg_eqfac hst_gt htv_ge)
          obtain ⟨E, hEirr, hEge, hEfalse⟩ := S.false_irredundant_of_false_ground hG_mem hG_false
          exact hEfalse (ih E (T.ord.clauseGt_of_gt_of_ge hG_lt hEge) hEirr)
        by_cases hdup : Literal.pos s' t' ∈ C'
        · exact eqFac_contra t' hdup (T.ord.ge_refl t')
            ((quotModel_pos_iff_eqvGen I_ω t' t').mpr (Relation.EqvGen.refl _))
        · have hsm : T.ord.IsStrictlyMaximalIn (Literal.pos s' t') C' := by
            intro L' hL'
            rcases T.ord.litLt_trichotomous L' (Literal.pos s' t') with rfl | hlt | hgt'
            · exact False.elim (hdup hL')
            · exact hlt
            · exact False.elim (hmax_B.2 L' (hB_eq ▸ Multiset.mem_cons_of_mem hL') hgt')
          by_cases hins : @Clause.GroundRealize L
              (QuotCarrier (insert (s', t') (bgRulesLt sel S B)))
              (QuotModel (insert (s', t') (bgRulesLt sel S B))) C'
          · have hnotLt_C' : ¬ @Clause.GroundRealize L (QuotCarrier (bgRulesLt sel S B))
                (QuotModel (bgRulesLt sel S B)) C' := fun ⟨lit, hlit, hr⟩ ↦
              hnot_lt_B ⟨lit, hB_eq ▸ Multiset.mem_cons_of_mem hlit, hr⟩
            obtain ⟨v, hv_mem, htv_gt, htv_lt⟩ :=
              exists_eqFac_partner_of_insert_realizes sel S hB_eq hst_gt hsm hirr_lt hnotLt_C' hins
            have htv_ω : @Literal.Realize L Empty (QuotCarrier I_ω) (QuotModel I_ω) Empty.elim
                (Literal.pos t' v) := by
              rw [quotModel_pos_iff_eqvGen]
              exact eqvGen_mono (bgRulesLt_subset_omega sel S B)
                ((quotModel_pos_iff_eqvGen (bgRulesLt sel S B) t' v).mp htv_lt)
            exact eqFac_contra v hv_mem (Or.inl htv_gt) htv_ω
          · have hprodB : BGProduces sel S (bgRulesLt sel S B) B s' t' :=
              ⟨hBirr, ⟨P, ρ, Set.mem_iUnion.mpr ⟨i₀, hP_mem⟩, hPρ, hP_noneg⟩,
                C', hB_eq, hst_gt, hsm, hirr_lt, hnot_lt_B, hins⟩
            have hruleB : (s', t') ∈ I_ω := by
              apply bgRulesAt_subset_omega sel S B
              rw [bgRulesAt_eq_insert_of_produces sel S hprodB]
              exact Set.mem_insert _ _
            apply hBfalse
            rw [hB_eq, Clause.groundRealize_cons]
            left
            rw [quotModel_pos_iff_eqvGen]
            exact Relation.EqvGen.rel _ _ ⟨.hole, s', t', hruleB, rfl, rfl⟩
      · -- Subcase 4.2: `s'` is reducible in `I'_{< B}`.
        rw [irreducible_iff, not_forall] at hirr_lt
        obtain ⟨_, hstep⟩ := hirr_lt
        obtain ⟨c_g, l', r', hmem_lt, hcg, _⟩ := not_not.mp hstep
        obtain ⟨D, hDB, hDprod⟩ := exists_producer_of_mem_bgRulesLt sel S hmem_lt
        have ⟨_, _, C₁', hD, hlr', hsm₁, _, _, _⟩ := hDprod
        exact sup_contra hsup S hfair hBirr (fun E hE hlt ↦ ih E hlt hE) hBfalse hP_mem ρ
          true s t C hPc hsel_p hPρ hst_gt (fun _ ↦ hmax_B) c_g l' r' hcg hDprod hD hsel
          fun L₁ hL₁ ↦ by
            have hle_lit : T.ord.litLe (Literal.pos l' r') (Literal.pos s' t') :=
              litLe_of_clauseLe_maximal T.ord (Or.inl hDB)
                (hD ▸ Multiset.mem_cons_self _ _) hmax_B
            rcases hle_lit with hlt | heq
            · exact T.ord.litLt_trans (hsm₁ L₁ hL₁) hlt
            · change T.ord.litGt (Literal.pos s' t') L₁
              exact heq ▸ hsm₁ L₁ hL₁

/-- Repaired Main Lemma for all persistent ground clauses (`main.tex:526-528` repaired):
if `□ \ ⊥ ∉ Sᵢ` for all `i`, then `QuotModel (bgRulesOmega sel S)` satisfies every persistent
ground clause `B ∈ S.Limit`. -/
theorem repaired_mainLemma {L : Language.{u, v}} {V : Type w}
    [Nonempty L.Constants] [Infinite V]
    {T : RedundancyStructure L} {sel : SelectionFn L V} (hsel : IsValidSelection T.ord sel)
    {Inf : InferenceRel L V}
    (hsup : ∀ ps cs σ conc, RepairedPaRC T sel ps cs σ conc → Inf ps cs σ conc)
    (S : Saturation T Inf) (hfair : S.IsFairAtStep)
    (hno_empty : ∀ i : ℕ, PartialClause.ofClause (emptyClause : Clause L V) ∉ S.stage i) :
    ∀ B ∈ S.Limit,
      @Clause.GroundRealize L (QuotCarrier (bgRulesOmega sel S))
        (QuotModel (bgRulesOmega sel S)) B := by
  intro B hBlim
  obtain ⟨i, hi⟩ := hBlim
  have hBi : B ∈ groundInstancesSet (S.stage i) :=
    partialGroundInstancesSet_subset_groundInstancesSet T (S.stage i) (hi i le_rfl)
  obtain ⟨F, hF_irr, _, hF_ent⟩ := S.exists_irredundant_trace ⟨i, hBi⟩
  let _ : L.Structure (QuotCarrier (bgRulesOmega sel S)) := QuotModel (bgRulesOmega sel S)
  exact hF_ent.realize_any (QuotCarrier (bgRulesOmega sel S)) fun E hE ↦
    repaired_mainLemma_irredundant hsel hsup S hfair hno_empty E (hF_irr E hE)

/-- Repaired Refutational Completeness Theorem (repaired Theorem 1 `thm:parc:compl`,
`main.tex:380-382`): for any sound inference relation extending `RepairedPaRC` and any fair
saturation `S`, `S₀` is unsatisfiable iff `□ \ ⊥ ∈ Sᵢ` for some `i`. -/
theorem repaired_completeness {L : Language.{u, v}} {V : Type w}
    [Nonempty L.Constants] [Infinite V]
    {T : RedundancyStructure L} {sel : SelectionFn L V} (hsel : IsValidSelection T.ord sel)
    {Inf : InferenceRel L V} (hsound : IsSoundInf Inf)
    (hsup : ∀ ps cs σ conc, RepairedPaRC T sel ps cs σ conc → Inf ps cs σ conc)
    (S : Saturation T Inf) (hfair : S.IsFairAtStep) :
    ¬ Satisfiable S.initialClauses ↔
      ∃ i : ℕ, PartialClause.ofClause (emptyClause : Clause L V) ∈ S.stage i := by
  constructor
  · intro hunsat
    by_contra hno
    push Not at hno
    apply hunsat
    set I_ω := bgRulesOmega sel S
    have hne : Nonempty (QuotCarrier I_ω) :=
      ⟨Quotient.mk (rewriteSetoid I_ω) (Classical.arbitrary L.Constants).term⟩
    refine ⟨QuotCarrier I_ω, hne, QuotModel I_ω, ?_⟩
    let _ : L.Structure (QuotCarrier I_ω) := QuotModel I_ω
    rintro C ⟨P, hP0, rfl⟩ v
    let ρ : V → GroundTerm L := fun x ↦ Quotient.out (v x)
    have hv : (fun x ↦ @Term.realize L (QuotCarrier I_ω) (QuotModel I_ω) Empty Empty.elim (ρ x)) =
        v := by
      funext x
      rw [term_realize_quotModel]
      exact Quotient.out_eq (v x)
    have hG_mem : Clause.subst ρ P.clause ∈ groundInstancesSet (S.stage 0) := ⟨P, hP0, ρ, rfl⟩
    obtain ⟨F, hF_irr, _, hF_ent⟩ := S.exists_irredundant_trace ⟨0, hG_mem⟩
    have hG_real : Clause.GroundRealize (QuotCarrier I_ω) (Clause.subst ρ P.clause) :=
      hF_ent.realize_any (QuotCarrier I_ω) fun E hE ↦
        repaired_mainLemma_irredundant hsel hsup S hfair hno E (hF_irr E hE)
    rw [Clause.groundRealize_iff_realize, Clause.realize_subst, hv] at hG_real
    exact hG_real
  · exact S.unsat_of_emptyClause_mem hsound

/-- Refutational completeness of conjunctive `RepairedPaRC`. -/
theorem repairedPaRC_completeness {L : Language.{u, v}} {V : Type w}
    [Nonempty L.Constants] [Infinite V]
    {T : RedundancyStructure L} {sel : SelectionFn L V} (hsel : IsValidSelection T.ord sel)
    (S : Saturation T (RepairedPaRC T sel)) (hfair : S.IsFairAtStep) :
    ¬ Satisfiable S.initialClauses ↔
      ∃ i : ℕ, PartialClause.ofClause (emptyClause : Clause L V) ∈ S.stage i :=
  repaired_completeness hsel (RepairedPaRC.sound T sel) (fun _ _ _ _ h ↦ h) S hfair

/-- Refutational completeness of separate-condition `RepairedPaRCSep`. -/
theorem repairedPaRCSep_completeness {L : Language.{u, v}} {V : Type w}
    [Nonempty L.Constants] [Infinite V]
    {T : RedundancyStructure L} {sel : SelectionFn L V} (hsel : IsValidSelection T.ord sel)
    (S : Saturation T (RepairedPaRCSep T sel)) (hfair : S.IsFairAtStep) :
    ¬ Satisfiable S.initialClauses ↔
      ∃ i : ℕ, PartialClause.ofClause (emptyClause : Clause L V) ∈ S.stage i :=
  repaired_completeness hsel (RepairedPaRCSep.sound T sel) (fun _ _ _ _ h ↦ h.toSep) S hfair

end Papers.arxiv_2505_22213

end
