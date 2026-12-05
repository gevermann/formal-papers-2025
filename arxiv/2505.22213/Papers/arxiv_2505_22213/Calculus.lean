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

public import Papers.arxiv_2505_22213.Formulas
public import Papers.arxiv_2505_22213.Unification

import TauCeti.ModelTheory.Term.Substitution

/-!
# The Partial Redundancy Calculus (`PaRC`), Saturations, and Soundness/Redundancy Lemmas

This module formalizes:
- Literal selection functions (`main.tex:274`).
- The literal `PaRC` inference calculus of Figure 1 (`main.tex:278-323`) as `LiteralPaRC`, together
  with the single-underlined `EqFac` variant `LiteralPaRCSingleEqFac` (`main.tex:607`).
- The repaired calculi `RepairedPaRC` (conjunctive ground-witness side conditions with standard
  literal-ordering maximality) and `RepairedPaRCSep` (separate side conditions), proving soundness
  of all variants and `RepairedPaRC ⊆ RepairedPaRCSep`.
- Redundancy (`main.tex:331-335`), saturations (`main.tex:338-346`), limit and persistent clauses
  (`main.tex:357-359`), fairness (`main.tex:363-371`), and clause occurrence `C \dotin S`
  (`main.tex:392-394`).
- The sound lemmas of Sections 5–6, proved generically for any sound inference system:
  - Soundness (`main.tex:396-399`) and refutation soundness;
  - `r_means_redundant` (`lem:R:means:redundant`, `main.tex:445-447`);
  - `redundancy_persistent` and `isRedundant_iff_partialGround` (`lem:redundancy`,
    `main.tex:409-419`);
  - `exists_trace` and `exists_irredundant_trace` (`lem:trace`, `main.tex:421-429`);
  - `false_persistent_of_false_ground` (`lem:false:persistent`, `main.tex:512-514`);
  - `demodulation_admissible` (`lem:demodulation`, `main.tex:650-672`);
  - `trivial_joinability_admissible` (`lem:trivial-joinability`, `main.tex:950-952`).

## Main definitions

- `SelectionFn`, `IsValidSelection`: standard literal selection functions compatible with `≻`.
- `InferenceRel`: signature of an inference relation on partial clauses.
- `LiteralPaRC`, `LiteralPaRCSingleEqFac`, `RepairedPaRC`, `RepairedPaRCSep`: literal and repaired
  `PaRC` inference systems.
- `IsRedundant`, `groundInstancesSet`, `partialGroundInstancesSet`, `OccursIn`, `IsAdmissible`.
- `Saturation`, `satUnion`, `Limit`, `Irredundant`, `IsFairAtStep`, `IsFairUnion`, `IsTrace`.

## Main results

- `LiteralPaRC.sound`, `RepairedPaRC.sound`, `RepairedPaRCSep.sound`: soundness of all rules.
- `Saturation.soundness`, `Saturation.unsat_of_emptyClause_occurs`: Section 5 Soundness lemma.
- `Saturation.r_means_redundant`: Lemma `lem:R:means:redundant`.
- `Saturation.redundancy_persistent`, `Saturation.isRedundant_iff_partialGround`: Lemma
  `lem:redundancy` and its corollary.
- `Saturation.exists_trace`, `Saturation.exists_irredundant_trace`: Lemma `lem:trace` and its
  irredundant-persistent refinement.
- `Saturation.false_persistent_of_false_ground`: Lemma `lem:false:persistent`.
- `demodulation_admissible`: Lemma `lem:demodulation`.
- `trivial_joinability_admissible`: Lemma `lem:trivial-joinability`.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

universe u v w

/-! ### Literal selection functions (`main.tex:274`) -/

/-- A literal selection function assigning selected literals to each clause. -/
abbrev SelectionFn (L : Language.{u, v}) (V : Type w) := Clause L V → Literal L V → Prop

/-- A literal selection function satisfies the standard condition with respect to `O`: every
selected literal belongs to the clause, and for every non-empty clause either some negative literal
is selected or every literal maximal in some ground instance is selected (`main.tex:274`). -/
structure IsValidSelection {L : Language.{u, v}} {V : Type w} (O : SimplificationOrder L)
    (sel : SelectionFn L V) : Prop where
  /-- Every selected literal occurs in the clause. -/
  subset : ∀ C lit, sel C lit → lit ∈ C
  /-- Either a negative literal is selected, or all maximal literals in ground instances are. -/
  wellBehaved : ∀ C : Clause L V, C ≠ 0 →
    (∃ lit, sel C lit ∧ lit.polarity = false) ∨
    (∀ (ρ : V → GroundTerm L) (lit : Literal L V),
      lit ∈ C → O.IsMaximalLit (lit.subst ρ) (Clause.subst ρ C) → sel C lit)

/-- The canonical maximal-literal selection function (selecting all literals that are maximal in
some ground instance of `C`, with no negative literals forced). -/
@[expose] def maximalSelection {L : Language.{u, v}} {V : Type w} (O : SimplificationOrder L) :
    SelectionFn L V :=
  fun C lit ↦ lit ∈ C ∧ ∃ ρ : V → GroundTerm L, O.IsMaximalLit (lit.subst ρ) (Clause.subst ρ C)

theorem isValidSelection_maximalSelection {L : Language.{u, v}} {V : Type w}
    (O : SimplificationOrder L) : IsValidSelection O (maximalSelection (V := V) O) where
  subset _ _ h := h.1
  wellBehaved _ _ := Or.inr fun ρ _ hmem hmax ↦ ⟨hmem, ρ, hmax⟩

/-! ### Inference relations and `PaRC` rules -/

/-- An inference relation relates a list of raw partial-clause premises, their standardized-apart
underlying clauses, the unifying substitution `σ`, and the conclusion clause `Cσ`. -/
abbrev InferenceRel (L : Language.{u, v}) (V : Type w) :=
  List (PartialClause L V) → List (Clause L V) → Subst L V → Clause L V → Prop

/-- An inference relation is sound if every inference conclusion is entailed by its premises. -/
@[expose] def IsSoundInf {L : Language.{u, v}} {V : Type w} (Inf : InferenceRel L V) : Prop :=
  ∀ ps cs σ conc, Inf ps cs σ conc → Entails {C : Clause L V | ∃ P ∈ ps, P.clause = C} conc

/-- The literal `PaRC` calculus from Figure 1 of `arXiv:2505.22213` (`main.tex:278-323`).
Binary `Sup` standardizes premises apart via a variable permutation `π : Equiv.Perm V`, and
checks the eight separate side conditions (1)–(8) of Figure 1 verbatim; `EqFac` underlines both
positive literals as in `main.tex:308`. -/
inductive LiteralPaRC {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) : InferenceRel L V
  | sup
      (P₁ P₂ : PartialClause L V)
      (l r : L.Term V) (C₁ : Clause L V)
      (pol : Bool) (ctx : TermContext L V) (l' t : L.Term V) (C₂ : Clause L V)
      (π : Equiv.Perm V) (σ : Subst L V)
      (hP₁ : P₁.clause = Literal.pos l r ::ₘ C₁)
      (hsel₁ : sel P₁.clause (Literal.pos l r))
      (hP₂ : P₂.clause = Literal.mkPol pol (ctx.fill l') t ::ₘ C₂)
      (hsel₂ : sel P₂.clause (Literal.mkPol pol (ctx.fill l') t))
      (hdisj : ∀ x : V, ClauseHasVar x P₁.clause → ¬ ClauseHasVar x (Clause.relabel π P₂.clause))
      (hmgu : IsIdempotentMGU σ l (l'.relabel π))
      (hnonvar : ∀ x : V, l'.relabel π ≠ Term.var x)
      (hc3 : ¬ T.SubstModels σ (T.geFormula r l))
      (hc4 : ¬ T.SubstModels σ (T.geFormula (t.relabel π) ((ctx.relabel π).fill (l'.relabel π))))
      (hc5 : ¬ T.SubstModels σ (T.clauseGeFormula C₁ l))
      (hc6 : pol = true →
        ¬ T.SubstModels σ
          (T.clauseGeFormula (Clause.relabel π C₂) ((ctx.relabel π).fill (l'.relabel π))))
      (hc7 : ¬ T.SubstModels σ P₁.formula)
      (hc8 : ¬ T.SubstModels σ (P₂.relabelPerm π).formula) :
      LiteralPaRC T sel [P₁, P₂] [P₁.clause, Clause.relabel π P₂.clause] σ
        (Clause.subst σ
          (Literal.mkPol pol ((ctx.relabel π).fill r) (t.relabel π) ::ₘ
            (C₁ + Clause.relabel π C₂)))
  | eqRes
      (P : PartialClause L V) (s t : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.neg s t ::ₘ C)
      (hsel : sel P.clause (Literal.neg s t))
      (hmgu : IsIdempotentMGU σ s t)
      (hc2 : ¬ T.SubstModels σ P.formula) :
      LiteralPaRC T sel [P] [P.clause] σ (Clause.subst σ C)
  | eqFac
      (P : PartialClause L V) (s t s' t' : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C)
      (hsel₁ : sel P.clause (Literal.pos s t))
      (hsel₂ : sel P.clause (Literal.pos s' t'))
      (hmgu : IsIdempotentMGU σ s s')
      (hc2 : ¬ T.SubstModels σ (T.geFormula t s))
      (hc3 : ¬ T.SubstModels σ (T.gtFormula t' t))
      (hc4 : ¬ T.SubstModels σ (T.clauseGtFormula C s))
      (hc5 : ¬ T.SubstModels σ P.formula) :
      LiteralPaRC T sel [P] [P.clause] σ
        (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C))

/-- Variant of literal `PaRC` where `EqFac` underlines only the first positive literal `s ≈ t`
(matching `main.tex:607` while keeping Figure 1's `Sup` conditions (5)–(6)). -/
inductive LiteralPaRCSingleEqFac {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) : InferenceRel L V
  | ofLiteral {ps cs σ conc} (h : LiteralPaRC T sel ps cs σ conc) :
      LiteralPaRCSingleEqFac T sel ps cs σ conc
  | eqFacSingle
      (P : PartialClause L V) (s t s' t' : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C)
      (hsel₁ : sel P.clause (Literal.pos s t))
      (hmgu : IsIdempotentMGU σ s s')
      (hc2 : ¬ T.SubstModels σ (T.geFormula t s))
      (hc3 : ¬ T.SubstModels σ (T.gtFormula t' t))
      (hc4 : ¬ T.SubstModels σ (T.clauseGtFormula C s))
      (hc5 : ¬ T.SubstModels σ P.formula) :
      LiteralPaRCSingleEqFac T sel [P] [P.clause] σ
        (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C))

/-- The repaired `PaRC` calculus with conjunctive ground-witness side conditions, standard
literal-ordering maximality in `Sup` (replacing Figure 1's `C₁ ⪰ l` and `C₂ ⪰ s[l']`), and
single-literal selection in `EqFac` (matching `main.tex:607`). -/
inductive RepairedPaRC {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) : InferenceRel L V
  | sup
      (P₁ P₂ : PartialClause L V)
      (l r : L.Term V) (C₁ : Clause L V)
      (pol : Bool) (ctx : TermContext L V) (l' t : L.Term V) (C₂ : Clause L V)
      (π : Equiv.Perm V) (σ : Subst L V)
      (hP₁ : P₁.clause = Literal.pos l r ::ₘ C₁)
      (hsel₁ : sel P₁.clause (Literal.pos l r))
      (hP₂ : P₂.clause = Literal.mkPol pol (ctx.fill l') t ::ₘ C₂)
      (hsel₂ : sel P₂.clause (Literal.mkPol pol (ctx.fill l') t))
      (hdisj : ∀ x : V, ClauseHasVar x P₁.clause → ¬ ClauseHasVar x (Clause.relabel π P₂.clause))
      (hmgu : IsIdempotentMGU σ l (l'.relabel π))
      (hnonvar : ∀ x : V, l'.relabel π ≠ Term.var x)
      (hwit : ∃ ρ : V → GroundTerm L,
        let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ
        T.ord.gt (l.subst θ) (r.subst θ) ∧
        T.ord.gt (((ctx.relabel π).fill (l'.relabel π)).subst θ) ((t.relabel π).subst θ) ∧
        T.ord.IsStrictlyMaximalIn ((Literal.pos l r).subst θ) (Clause.subst θ C₁) ∧
        (pol = true →
          T.ord.IsMaximalLit
            ((Literal.pos ((ctx.relabel π).fill (l'.relabel π)) (t.relabel π)).subst θ)
            (Clause.subst θ
              (Literal.pos ((ctx.relabel π).fill (l'.relabel π)) (t.relabel π) ::ₘ
                Clause.relabel π C₂))) ∧
        ¬ T.GroundModels θ P₁.formula ∧
        ¬ T.GroundModels θ (P₂.relabelPerm π).formula) :
      RepairedPaRC T sel [P₁, P₂] [P₁.clause, Clause.relabel π P₂.clause] σ
        (Clause.subst σ
          (Literal.mkPol pol ((ctx.relabel π).fill r) (t.relabel π) ::ₘ
            (C₁ + Clause.relabel π C₂)))
  | eqRes
      (P : PartialClause L V) (s t : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.neg s t ::ₘ C)
      (hsel : sel P.clause (Literal.neg s t))
      (hmgu : IsIdempotentMGU σ s t)
      (hc2 : ¬ T.SubstModels σ P.formula) :
      RepairedPaRC T sel [P] [P.clause] σ (Clause.subst σ C)
  | eqFac
      (P : PartialClause L V) (s t s' t' : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C)
      (hsel₁ : sel P.clause (Literal.pos s t))
      (hmgu : IsIdempotentMGU σ s s')
      (hwit : ∃ ρ : V → GroundTerm L,
        let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ
        T.ord.gt (s.subst θ) (t.subst θ) ∧
        T.ord.ge (t.subst θ) (t'.subst θ) ∧
        (∀ lit ∈ C, T.ord.litGe ((Literal.pos s t).subst θ) (lit.subst θ)) ∧
        ¬ T.GroundModels θ P.formula) :
      RepairedPaRC T sel [P] [P.clause] σ
        (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C))

/-- Separate-condition variant of `RepairedPaRC` (each ordering and redundancy side condition
checked independently, matching Figure 1's separate-check style while fixing maximality and
`EqFac` selection). -/
inductive RepairedPaRCSep {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) : InferenceRel L V
  | sup
      (P₁ P₂ : PartialClause L V)
      (l r : L.Term V) (C₁ : Clause L V)
      (pol : Bool) (ctx : TermContext L V) (l' t : L.Term V) (C₂ : Clause L V)
      (π : Equiv.Perm V) (σ : Subst L V)
      (hP₁ : P₁.clause = Literal.pos l r ::ₘ C₁)
      (hsel₁ : sel P₁.clause (Literal.pos l r))
      (hP₂ : P₂.clause = Literal.mkPol pol (ctx.fill l') t ::ₘ C₂)
      (hsel₂ : sel P₂.clause (Literal.mkPol pol (ctx.fill l') t))
      (hdisj : ∀ x : V, ClauseHasVar x P₁.clause → ¬ ClauseHasVar x (Clause.relabel π P₂.clause))
      (hmgu : IsIdempotentMGU σ l (l'.relabel π))
      (hnonvar : ∀ x : V, l'.relabel π ≠ Term.var x)
      (hc3 : ¬ T.SubstModels σ (T.geFormula r l))
      (hc4 : ¬ T.SubstModels σ (T.geFormula (t.relabel π) ((ctx.relabel π).fill (l'.relabel π))))
      (hc5 : ∃ ρ : V → GroundTerm L,
        let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ
        T.ord.IsStrictlyMaximalIn ((Literal.pos l r).subst θ) (Clause.subst θ C₁))
      (hc6 : pol = true → ∃ ρ : V → GroundTerm L,
        let θ : V → GroundTerm L := fun x ↦ (σ x).subst ρ
        T.ord.IsMaximalLit
          ((Literal.pos ((ctx.relabel π).fill (l'.relabel π)) (t.relabel π)).subst θ)
          (Clause.subst θ
            (Literal.pos ((ctx.relabel π).fill (l'.relabel π)) (t.relabel π) ::ₘ
              Clause.relabel π C₂)))
      (hc7 : ¬ T.SubstModels σ P₁.formula)
      (hc8 : ¬ T.SubstModels σ (P₂.relabelPerm π).formula) :
      RepairedPaRCSep T sel [P₁, P₂] [P₁.clause, Clause.relabel π P₂.clause] σ
        (Clause.subst σ
          (Literal.mkPol pol ((ctx.relabel π).fill r) (t.relabel π) ::ₘ
            (C₁ + Clause.relabel π C₂)))
  | eqRes
      (P : PartialClause L V) (s t : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.neg s t ::ₘ C)
      (hsel : sel P.clause (Literal.neg s t))
      (hmgu : IsIdempotentMGU σ s t)
      (hc2 : ¬ T.SubstModels σ P.formula) :
      RepairedPaRCSep T sel [P] [P.clause] σ (Clause.subst σ C)
  | eqFac
      (P : PartialClause L V) (s t s' t' : L.Term V) (C : Clause L V) (σ : Subst L V)
      (hP : P.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C)
      (hsel₁ : sel P.clause (Literal.pos s t))
      (hmgu : IsIdempotentMGU σ s s')
      (hc2 : ¬ T.SubstModels σ (T.geFormula t s))
      (hc3 : ¬ T.SubstModels σ (T.gtFormula t' t))
      (hc4 : ¬ T.SubstModels σ (T.clauseGtFormula C s))
      (hc5 : ¬ T.SubstModels σ P.formula) :
      RepairedPaRCSep T sel [P] [P.clause] σ
        (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C))

/-- Every conjunctive `RepairedPaRC` inference is also a separate-condition `RepairedPaRCSep`
inference. -/
theorem RepairedPaRC.toSep {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {sel : SelectionFn L V} {ps cs σ conc}
    (h : RepairedPaRC T sel ps cs σ conc) : RepairedPaRCSep T sel ps cs σ conc := by
  cases h with
  | sup P₁ P₂ l r C₁ pol ctx l' t C₂ π σ hP₁ hsel₁ hP₂ hsel₂ hdisj hmgu hnonvar hwit =>
    obtain ⟨ρ, h3, h4, h5, h6, h7, h8⟩ := hwit
    refine RepairedPaRCSep.sup P₁ P₂ l r C₁ pol ctx l' t C₂ π σ hP₁ hsel₁ hP₂ hsel₂ hdisj
      hmgu hnonvar ?_ ?_ ⟨ρ, h5⟩ (fun hpol ↦ ⟨ρ, h6 hpol⟩) ?_ ?_
    · rw [T.substModels_iff_groundModels]
      intro hall
      have hge := (T.groundModels_geFormula _ r l).mp (hall ρ)
      rcases hge with hgt | heq
      · exact T.ord.asymm h3 hgt
      · exact T.ord.irrefl _ (heq ▸ h3)
    · rw [T.substModels_iff_groundModels]
      intro hall
      have hge := (T.groundModels_geFormula _ (t.relabel π)
        ((ctx.relabel π).fill (l'.relabel π))).mp (hall ρ)
      rcases hge with hgt | heq
      · exact T.ord.asymm h4 hgt
      · exact T.ord.irrefl _ (heq ▸ h4)
    · rw [T.substModels_iff_groundModels]
      intro hall
      exact h7 (hall ρ)
    · rw [T.substModels_iff_groundModels]
      intro hall
      exact h8 (hall ρ)
  | eqRes P s t C σ hP hsel hmgu hc2 =>
    exact RepairedPaRCSep.eqRes P s t C σ hP hsel hmgu hc2
  | eqFac P s t s' t' C σ hP hsel₁ hmgu hwit =>
    obtain ⟨ρ, h2, h3, h4, h5⟩ := hwit
    refine RepairedPaRCSep.eqFac P s t s' t' C σ hP hsel₁ hmgu ?_ ?_ ?_ ?_
    · rw [T.substModels_iff_groundModels]
      intro hall
      have hge := (T.groundModels_geFormula _ t s).mp (hall ρ)
      rcases hge with hgt | heq
      · exact T.ord.asymm h2 hgt
      · exact T.ord.irrefl _ (heq ▸ h2)
    · rw [T.substModels_iff_groundModels]
      intro hall
      have hgt := (T.groundModels_gtFormula _ t' t).mp (hall ρ)
      rcases h3 with h3' | heq
      · exact T.ord.asymm h3' hgt
      · exact T.ord.irrefl _ (heq ▸ hgt)
    · rw [T.substModels_iff_groundModels]
      intro hall
      obtain ⟨lit, hlit, u, hu, hgt⟩ := (T.groundModels_clauseGtFormula _ C s).mp (hall ρ)
      have hge_lit := h4 lit hlit
      have hgt_lit : T.ord.litGt (lit.subst (fun x ↦ (σ x).subst ρ))
          ((Literal.pos s t).subst (fun x ↦ (σ x).subst ρ)) := by
        have hgt_t : T.ord.gt (u.subst (fun x ↦ (σ x).subst ρ))
            (t.subst (fun x ↦ (σ x).subst ρ)) := T.ord.trans hgt h2
        have hmem_sub : u.subst (fun x ↦ (σ x).subst ρ) ∈
            (lit.subst (fun x ↦ (σ x).subst ρ)).terms :=
          Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        refine T.ord.litGt_of_mem_gt_all hmem_sub ?_
        intro w hw
        simp only [Literal.subst_terms] at hw
        obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
        simp only [Literal.pos_terms, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hgt
        · exact hgt_t
      rcases hge_lit with hlt | heq
      · exact T.ord.litLt_asymm hgt_lit hlt
      · exact T.ord.litLt_irrefl _ (heq ▸ hgt_lit)
    · rw [T.substModels_iff_groundModels]
      intro hall
      exact h5 (hall ρ)

/-! ### Soundness of superposition, equality resolution, and equality factoring -/

private lemma sound_sup {L : Language.{u, v}} {V : Type w}
    {P₁ P₂ : PartialClause L V} {l r : L.Term V} {C₁ : Clause L V}
    {pol : Bool} {ctx : TermContext L V} {l' t : L.Term V} {C₂ : Clause L V}
    {π : Equiv.Perm V} {σ : Subst L V}
    (hP₁ : P₁.clause = Literal.pos l r ::ₘ C₁)
    (hP₂ : P₂.clause = Literal.mkPol pol (ctx.fill l') t ::ₘ C₂)
    (hunif : IsUnifier σ l (l'.relabel π)) :
    Entails {C : Clause L V | ∃ P ∈ ([P₁, P₂] : List (PartialClause L V)), P.clause = C}
      (Clause.subst σ
        (Literal.mkPol pol ((ctx.relabel π).fill r) (t.relabel π) ::ₘ
          (C₁ + Clause.relabel π C₂))) := by
  intro M _ _ hM v
  have h1 : Clause.ValidIn M P₁.clause := hM P₁.clause ⟨P₁, by simp, rfl⟩
  have h2 : Clause.ValidIn M P₂.clause := hM P₂.clause ⟨P₂, by simp, rfl⟩
  rw [Clause.realize_subst, Clause.realize_cons, Clause.realize_add]
  let v₁ : V → M := fun x ↦ (σ x).realize v
  have hv1 := h1 v₁
  rw [hP₁, Clause.realize_cons] at hv1
  rcases hv1 with hlr | hC₁
  · have hv2 := h2 (v₁ ∘ π)
    rw [hP₂, Clause.realize_cons] at hv2
    rcases hv2 with hlit₂ | hC₂
    · left
      have hlr_eq : l.realize v₁ = r.realize v₁ := by
        simpa using hlr
      have hl_unif : l.realize v₁ = (l'.relabel π).realize v₁ := by
        have hsub : (l.subst σ).realize v = ((l'.relabel π).subst σ).realize v :=
          congrArg (Term.realize v) hunif
        rw [Term.realize_subst, Term.realize_subst] at hsub
        exact hsub
      have hcongr : ((ctx.relabel π).fill (l'.relabel π)).realize v₁ =
          ((ctx.relabel π).fill r).realize v₁ :=
        TermContext.realize_fill_congr (ctx.relabel π) (hl_unif.symm.trans hlr_eq)
      have hlit₂' : (Literal.mkPol pol ((ctx.relabel π).fill (l'.relabel π)) (t.relabel π)).Realize
          M v₁ := by
        have hrel := (Literal.mkPol pol (ctx.fill l') t).realize_relabel v₁ π
        have hctx : (Literal.mkPol pol (ctx.fill l') t).relabel π =
            Literal.mkPol pol ((ctx.relabel π).fill (l'.relabel π)) (t.relabel π) := by
          simp [TermContext.fill_relabel]
        rw [← hctx]
        exact hrel.mpr hlit₂
      cases pol <;> simpa [hcongr] using hlit₂'
    · right; right
      exact (Clause.realize_relabel v₁ π C₂).mpr hC₂
  · right; left
    exact hC₁

private lemma sound_eqRes {L : Language.{u, v}} {V : Type w}
    {P : PartialClause L V} {s t : L.Term V} {C : Clause L V} {σ : Subst L V}
    (hP : P.clause = Literal.neg s t ::ₘ C) (hunif : IsUnifier σ s t) :
    Entails {D : Clause L V | ∃ Q ∈ ([P] : List (PartialClause L V)), Q.clause = D}
      (Clause.subst σ C) := by
  intro M _ _ hM v
  have h1 : Clause.ValidIn M P.clause := hM P.clause ⟨P, by simp, rfl⟩
  rw [Clause.realize_subst]
  let v₁ : V → M := fun x ↦ (σ x).realize v
  have hv1 := h1 v₁
  rw [hP, Clause.realize_cons] at hv1
  rcases hv1 with hneg | hC
  · exfalso
    have hst : s.realize v₁ = t.realize v₁ := by
      have hsub : (s.subst σ).realize v = (t.subst σ).realize v := congrArg (Term.realize v) hunif
      simpa [Term.realize_subst, v₁] using hsub
    have hne : s.realize v₁ ≠ t.realize v₁ := by
      simpa using hneg
    exact hne hst
  · exact hC

private lemma sound_eqFac {L : Language.{u, v}} {V : Type w}
    {P : PartialClause L V} {s t s' t' : L.Term V} {C : Clause L V} {σ : Subst L V}
    (hP : P.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C)
    (hunif : IsUnifier σ s s') :
    Entails {D : Clause L V | ∃ Q ∈ ([P] : List (PartialClause L V)), Q.clause = D}
      (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C)) := by
  intro M _ _ hM v
  have h1 : Clause.ValidIn M P.clause := hM P.clause ⟨P, by simp, rfl⟩
  rw [Clause.realize_subst, Clause.realize_cons, Clause.realize_cons]
  let v₁ : V → M := fun x ↦ (σ x).realize v
  have hv1 := h1 v₁
  rw [hP, Clause.realize_cons, Clause.realize_cons] at hv1
  rcases hv1 with hst | hs't' | hC
  · exact Or.inl hst
  · have hss' : s.realize v₁ = s'.realize v₁ := by
      have hsub : (s.subst σ).realize v = (s'.subst σ).realize v := congrArg (Term.realize v) hunif
      simpa [Term.realize_subst, v₁] using hsub
    have hs't'_eq : s'.realize v₁ = t'.realize v₁ := by
      simpa using hs't'
    by_cases htt' : t.realize v₁ = t'.realize v₁
    · left
      simpa using hss'.trans (hs't'_eq.trans htt'.symm)
    · right; left
      simpa using htt'
  · exact Or.inr (Or.inr hC)

/-- Every rule of `LiteralPaRC` is sound. -/
theorem LiteralPaRC.sound {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) :
    IsSoundInf (LiteralPaRC T sel) := by
  intro ps cs σ conc h
  cases h with
  | sup _ _ _ _ _ _ _ _ _ _ _ _ hP₁ _ hP₂ _ _ hmgu =>
    exact sound_sup hP₁ hP₂ hmgu.1.1
  | eqRes _ _ _ _ _ hP _ hmgu =>
    exact sound_eqRes hP hmgu.1.1
  | eqFac _ _ _ _ _ _ _ hP _ _ hmgu =>
    exact sound_eqFac hP hmgu.1.1

/-- Every rule of `LiteralPaRCSingleEqFac` is sound. -/
theorem LiteralPaRCSingleEqFac.sound {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) :
    IsSoundInf (LiteralPaRCSingleEqFac T sel) := by
  intro ps cs σ conc h
  cases h with
  | ofLiteral hlit => exact LiteralPaRC.sound T sel ps cs σ conc hlit
  | eqFacSingle _ _ _ _ _ _ _ hP _ hmgu => exact sound_eqFac hP hmgu.1.1

/-- Every rule of `RepairedPaRCSep` is sound. -/
theorem RepairedPaRCSep.sound {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) :
    IsSoundInf (RepairedPaRCSep T sel) := by
  intro ps cs σ conc h
  cases h with
  | sup _ _ _ _ _ _ _ _ _ _ _ _ hP₁ _ hP₂ _ _ hmgu =>
    exact sound_sup hP₁ hP₂ hmgu.1.1
  | eqRes _ _ _ _ _ hP _ hmgu =>
    exact sound_eqRes hP hmgu.1.1
  | eqFac _ _ _ _ _ _ _ hP _ hmgu =>
    exact sound_eqFac hP hmgu.1.1

/-- Every rule of `RepairedPaRC` is sound. -/
theorem RepairedPaRC.sound {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (sel : SelectionFn L V) :
    IsSoundInf (RepairedPaRC T sel) :=
  fun ps cs σ conc h ↦ RepairedPaRCSep.sound T sel ps cs σ conc h.toSep

/-! ### Redundancy, groundings, occurrence, and admissibility -/

/-- A ground clause `D` is redundant with respect to a set `S` of ground clauses if finitely many
strictly smaller clauses in `S` entail `D` (Definition 2, `main.tex:331-335`). -/
@[expose] def IsRedundant {L : Language.{u, v}} (O : SimplificationOrder L)
    (D : GroundClause L) (S : Set (GroundClause L)) : Prop :=
  ∃ F : Finset (GroundClause L),
    (∀ C ∈ F, C ∈ S) ∧ (∀ C ∈ F, O.clauseGt D C) ∧ GroundEntails (F : Set (GroundClause L)) D

theorem IsRedundant.mono {L : Language.{u, v}} {O : SimplificationOrder L}
    {D : GroundClause L} {S₁ S₂ : Set (GroundClause L)} (h : IsRedundant O D S₁)
    (hsub : S₁ ⊆ S₂) : IsRedundant O D S₂ :=
  let ⟨F, hmem, hlt, hent⟩ := h
  ⟨F, fun C hC ↦ hsub (hmem C hC), hlt, hent⟩

/-- Any ground clause containing a reflexive positive equality `s ≈ s` is redundant with respect
to every set of ground clauses (via `F = ∅`). -/
theorem isRedundant_of_mem_pos_refl {L : Language.{u, v}} (O : SimplificationOrder L)
    {D : GroundClause L} {s : GroundTerm L} (hmem : Literal.pos s s ∈ D)
    (S : Set (GroundClause L)) : IsRedundant O D S := by
  refine ⟨∅, by simp, by simp, fun M _ _ _ ↦ ?_⟩
  exact ⟨Literal.pos s s, hmem, by simp⟩

/-- All ground instances `S*` of the underlying clauses of a set `S` of partial clauses
(`main.tex:336`). -/
@[expose] def groundInstancesSet {L : Language.{u, v}} {V : Type w} (S : Set (PartialClause L V)) :
    Set (GroundClause L) :=
  {G : GroundClause L | ∃ P ∈ S, G ∈ Clause.groundInstances P.clause}

/-- Non-redundant ground instances `S^⊛` of a set `S` of partial clauses (`main.tex:353`). -/
@[expose] def partialGroundInstancesSet {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (S : Set (PartialClause L V)) : Set (GroundClause L) :=
  {G : GroundClause L | ∃ P ∈ S, G ∈ P.partialGroundInstances T}

theorem partialGroundInstancesSet_subset_groundInstancesSet {L : Language.{u, v}} {V : Type w}
    [Nonempty L.Constants] (T : RedundancyStructure L) (S : Set (PartialClause L V)) :
    partialGroundInstancesSet T S ⊆ groundInstancesSet S := by
  rintro G ⟨P, hP, hG⟩
  rw [PartialClause.mem_partialGroundInstances_iff] at hG
  obtain ⟨ρ, rfl, _⟩ := hG
  exact ⟨P, hP, ρ, rfl⟩

/-- `C \dotin S`: a clause `C` occurs in a set `S` of partial clauses (`main.tex:392-394`). -/
@[expose] def OccursIn {L : Language.{u, v}} {V : Type w} (C : Clause L V)
    (S : Set (PartialClause L V)) : Prop :=
  ∃ P ∈ S, P.clause = C

theorem occursIn_iff {L : Language.{u, v}} {V : Type w} {C : Clause L V}
    {S : Set (PartialClause L V)} :
    OccursIn C S ↔ ∃ P ∈ S, P.clause = C :=
  Iff.rfl

/-- Admissibility of a redundancy formula `R` for `S` and `C` (Definition, `main.tex:650-652`):
for every substitution `θ` grounding for `C`, if `θ ⊨ R` then `Cθ` is redundant w.r.t. `S*`. -/
@[expose] def IsAdmissible {L : Language.{u, v}} {V : Type w} (T : RedundancyStructure L)
    (S : Set (PartialClause L V)) (C : Clause L V) (R : RedundancyFormula L V) : Prop :=
  ∀ (θ : Subst L V) (hθ : Clause.IsGroundingFor θ C),
    T.SubstModels θ R → IsRedundant T.ord (Clause.toGround (Clause.subst θ C) hθ)
      (groundInstancesSet S)

/-- Strengthening a redundancy formula preserves admissibility: if `R₂` implies `R₁` under every
ground assignment and `R₁` is admissible for `S` and `C`, then so is `R₂`. -/
theorem IsAdmissible.of_groundImp {L : Language.{u, v}} {V : Type w}
    {T : RedundancyStructure L} {S : Set (PartialClause L V)} {C : Clause L V}
    {R₁ R₂ : RedundancyFormula L V}
    (hadm : IsAdmissible T S C R₁)
    (himp : ∀ ρ : V → GroundTerm L, T.GroundModels ρ R₂ → T.GroundModels ρ R₁) :
    IsAdmissible T S C R₂ := by
  intro θ hθ hmod
  refine hadm θ hθ ?_
  rw [T.substModels_iff_groundModels] at hmod ⊢
  exact fun ρ ↦ himp _ (hmod ρ)

/-! ### Saturations, limit, persistence, and fairness (`main.tex:338-371`) -/

/-- A single saturation step `S → S'` relative to `T` and an inference relation `Inf`
(Definition, `main.tex:338-346`). -/
@[expose] def SaturationStep {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (Inf : InferenceRel L V)
    (S S' : Set (PartialClause L V)) : Prop :=
  (∃ ps cs σ conc,
    (∀ P ∈ ps, P ∈ S) ∧ Inf ps cs σ conc ∧ S' = insert (PartialClause.ofClause conc) S) ∨
  (∃ (P : PartialClause L V) (R₂ : RedundancyFormula L V)
      (hR₂ : ∀ x, HasFreeVar x R₂ → ClauseHasVar x P.clause),
    P ∈ S ∧ IsAdmissible T S P.clause R₂ ∧ S' = insert (P.orFormula R₂ hR₂) (S \ {P}))

/-- A saturation `S₀, S₁, ...` (Definition, `main.tex:338-346`). -/
structure Saturation {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (Inf : InferenceRel L V) where
  /-- The sequence `i ↦ Sᵢ` of sets of partial clauses. -/
  stage : ℕ → Set (PartialClause L V)
  /-- Every initial partial clause has the trivial redundancy formula `⊥`. -/
  init_bot : ∀ P ∈ stage 0, P.formula = ⊥
  /-- Each transition `Sᵢ → Sᵢ₊₁` is either an inference step or a redundancy step. -/
  step : ∀ i : ℕ, SaturationStep T Inf (stage i) (stage (i + 1))

namespace Saturation

variable {L : Language.{u, v}} {V : Type w}
variable {T : RedundancyStructure L} {Inf : InferenceRel L V}

/-- The set of initial underlying clauses `{ C | C \ ⊥ ∈ S₀ }`. -/
@[expose] def initialClauses (S : Saturation T Inf) : Set (Clause L V) :=
  {C : Clause L V | OccursIn C (S.stage 0)}

theorem mem_initialClauses (S : Saturation T Inf) {C : Clause L V} :
    C ∈ S.initialClauses ↔ OccursIn C (S.stage 0) :=
  Iff.rfl

/-- The union `S_ω = ⋃_{i ≥ 0} Sᵢ` (`main.tex:348`). -/
@[expose] def satUnion (S : Saturation T Inf) : Set (PartialClause L V) :=
  ⋃ i : ℕ, S.stage i

/-- The limit of a saturation `⋃_{i ≥ 0} ⋂_{j ≥ i} Sⱼ^⊛`, i.e., the persistent ground clauses
(Definition, `main.tex:357-359`). -/
@[expose] def Limit (S : Saturation T Inf) : Set (GroundClause L) :=
  {G : GroundClause L | ∃ i : ℕ, ∀ j ≥ i, G ∈ partialGroundInstancesSet T (S.stage j)}

/-- Irredundant persistent ground clauses: persistent clauses that are not redundant with respect
to any stage `Sᵢ*`. -/
@[expose] def Irredundant (S : Saturation T Inf) : Set (GroundClause L) :=
  {G : GroundClause L |
    G ∈ S.Limit ∧ ∀ i : ℕ, ¬ IsRedundant T.ord G (groundInstancesSet (S.stage i))}

/-- Fairness requiring every inference whose premises occur simultaneously at some stage `Sₘ`
and whose instantiated premises are persistent to have its conclusion in some `Sⱼ`. -/
@[expose] def IsFairAtStep (S : Saturation T Inf) : Prop :=
  ∀ (ps : List (PartialClause L V)) (cs : List (Clause L V))
    (σ : Subst L V) (conc : Clause L V) (ρ : V → GroundTerm L),
    (∃ m : ℕ, ∀ P ∈ ps, P ∈ S.stage m) →
    Inf ps cs σ conc →
    (∀ C ∈ cs, Clause.subst (fun x ↦ (σ x).subst ρ) C ∈ S.Limit) →
    ∃ j : ℕ, PartialClause.ofClause conc ∈ S.stage j

/-- Stronger fairness quantifying over inferences whose premises occur anywhere in `S_ω`. -/
@[expose] def IsFairUnion (S : Saturation T Inf) : Prop :=
  ∀ (ps : List (PartialClause L V)) (cs : List (Clause L V))
    (σ : Subst L V) (conc : Clause L V) (ρ : V → GroundTerm L),
    (∀ P ∈ ps, P ∈ S.satUnion) →
    Inf ps cs σ conc →
    (∀ C ∈ cs, Clause.subst (fun x ↦ (σ x).subst ρ) C ∈ S.Limit) →
    ∃ j : ℕ, PartialClause.ofClause conc ∈ S.stage j

theorem isFairAtStep_of_isFairUnion {S : Saturation T Inf} (h : S.IsFairUnion) :
    S.IsFairAtStep := by
  intro ps cs σ conc ρ ⟨m, hm⟩ hinf hlim
  exact h ps cs σ conc ρ (fun P hP ↦ Set.mem_iUnion.mpr ⟨m, hm P hP⟩) hinf hlim

/-! ### Monotonicity of `OccursIn` and `Sᵢ*` -/

theorem occursIn_step (S : Saturation T Inf) (i : ℕ) {C : Clause L V}
    (h : OccursIn C (S.stage i)) : OccursIn C (S.stage (i + 1)) := by
  obtain ⟨P, hP, rfl⟩ := h
  rcases S.step i with ⟨ps, cs, σ, conc, _, _, hnext⟩ | ⟨Q, R₂, hR₂, _, _, hnext⟩
  · rw [hnext]
    exact ⟨P, Set.mem_insert_of_mem _ hP, rfl⟩
  · rw [hnext]
    by_cases hPQ : P = Q
    · subst hPQ
      exact ⟨P.orFormula R₂ hR₂, Set.mem_insert _ _, rfl⟩
    · exact ⟨P, Set.mem_insert_of_mem _ ⟨hP, hPQ⟩, rfl⟩

theorem occursIn_mono (S : Saturation T Inf) {i j : ℕ} (hij : i ≤ j) {C : Clause L V}
    (h : OccursIn C (S.stage i)) : OccursIn C (S.stage j) := by
  induction hij with
  | refl => exact h
  | step _ ih => exact S.occursIn_step _ ih

theorem groundInstancesSet_mono (S : Saturation T Inf) {i j : ℕ} (hij : i ≤ j) :
    groundInstancesSet (S.stage i) ⊆ groundInstancesSet (S.stage j) := by
  rintro G ⟨P, hP, hG⟩
  obtain ⟨Q, hQ, hPQ⟩ := S.occursIn_mono hij ⟨P, hP, rfl⟩
  exact ⟨Q, hQ, hPQ.symm ▸ hG⟩

theorem exists_ofClause_of_occursIn (S : Saturation T Inf) {i : ℕ} {C : Clause L V}
    (h : OccursIn C (S.stage i)) : ∃ k ≤ i, PartialClause.ofClause C ∈ S.stage k := by
  induction i with
  | zero =>
    obtain ⟨P, hP, rfl⟩ := h
    have hbot : P.formula = ⊥ := S.init_bot P hP
    have hPeq : P = PartialClause.ofClause P.clause := by
      ext <;> simp [hbot]
    exact ⟨0, le_rfl, hPeq ▸ hP⟩
  | succ i ih =>
    obtain ⟨P, hP, rfl⟩ := h
    rcases S.step i with ⟨ps, cs, σ, conc, _, _, hnext⟩ | ⟨Q, R₂, hR₂, hQ, _, hnext⟩
    · rw [hnext] at hP
      rcases Set.mem_insert_iff.mp hP with rfl | hP'
      · exact ⟨i + 1, le_rfl, by rw [hnext]; exact Set.mem_insert _ _⟩
      · obtain ⟨k, hk, hmem⟩ := ih ⟨P, hP', rfl⟩
        exact ⟨k, Nat.le_succ_of_le hk, hmem⟩
    · rw [hnext] at hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨hP', _⟩
      · obtain ⟨k, hk, hmem⟩ := ih ⟨Q, hQ, rfl⟩
        exact ⟨k, Nat.le_succ_of_le hk, hmem⟩
      · obtain ⟨k, hk, hmem⟩ := ih ⟨P, hP', rfl⟩
        exact ⟨k, Nat.le_succ_of_le hk, hmem⟩

/-! ### Section 5 Soundness lemma (`main.tex:396-399`) -/

/-- Soundness lemma (`main.tex:396-399`): every clause occurring in `S_ω` is entailed by the
initial clauses `S₀`. -/
theorem soundness (S : Saturation T Inf) (hsound : IsSoundInf Inf) {C : Clause L V}
    (hC : OccursIn C S.satUnion) : Entails S.initialClauses C := by
  obtain ⟨P, hP, rfl⟩ := hC
  obtain ⟨i, hPi⟩ := Set.mem_iUnion.mp hP
  suffices ∀ n : ℕ, ∀ Q ∈ S.stage n, Entails S.initialClauses Q.clause from this i P hPi
  intro n
  induction n with
  | zero =>
    intro Q hQ M _ _ hM
    exact hM Q.clause ⟨Q, hQ, rfl⟩
  | succ n ih =>
    intro Q hQ
    rcases S.step n with ⟨ps, cs, σ, conc, hps, hinf, hnext⟩ | ⟨R, R₂, hR₂, hR, _, hnext⟩
    · rw [hnext] at hQ
      rcases Set.mem_insert_iff.mp hQ with rfl | hQ'
      · intro M _ _ hM
        apply hsound ps cs σ conc hinf M
        rintro D ⟨R, hR, rfl⟩
        exact ih R (hps R hR) M hM
      · exact ih Q hQ'
    · rw [hnext] at hQ
      rcases Set.mem_insert_iff.mp hQ with rfl | ⟨hQ', _⟩
      · exact ih R hR
      · exact ih Q hQ'

/-- Soundness direction of completeness (`main.tex:398`): if `□ \dotin S_ω`, then `S₀` is
unsatisfiable. -/
theorem unsat_of_emptyClause_occurs (S : Saturation T Inf) (hsound : IsSoundInf Inf)
    (h : OccursIn (emptyClause : Clause L V) S.satUnion) : ¬ Satisfiable S.initialClauses := by
  rintro ⟨M, hne, hstr, hM⟩
  have hval := S.soundness hsound h M hM
  exact Clause.not_validIn_empty hval

/-- Soundness direction of Theorem 1 (`main.tex:381`): if `□ \ ⊥ ∈ Sᵢ` for some `i`, then `S₀` is
unsatisfiable. -/
theorem unsat_of_emptyClause_mem (S : Saturation T Inf) (hsound : IsSoundInf Inf)
    (h : ∃ i, PartialClause.ofClause (emptyClause : Clause L V) ∈ S.stage i) :
    ¬ Satisfiable S.initialClauses := by
  obtain ⟨i, hi⟩ := h
  exact S.unsat_of_emptyClause_occurs hsound
    ⟨PartialClause.ofClause emptyClause, Set.mem_iUnion.mpr ⟨i, hi⟩, rfl⟩

/-! ### Lemma `lem:R:means:redundant` (`main.tex:445-447`) -/

/-- Lemma `lem:R:means:redundant` (`main.tex:445-447`): if `(C \ R) ∈ Sᵢ`, `θ` is grounding for `C`,
and `θ ⊨ R`, then `Cθ` is redundant with respect to `Sᵢ*`. -/
theorem r_means_redundant [Nonempty L.Constants] (S : Saturation T Inf) {i : ℕ}
    {P : PartialClause L V} (hP : P ∈ S.stage i)
    (θ : Subst L V) (hθ : Clause.IsGroundingFor θ P.clause)
    (hmod : T.SubstModels θ P.formula) :
    IsRedundant T.ord (Clause.toGround (Clause.subst θ P.clause) hθ)
      (groundInstancesSet (S.stage i)) := by
  induction i generalizing P with
  | zero =>
    have hbot := S.init_bot P hP
    rw [hbot] at hmod
    exact False.elim (T.not_substModels_bot θ hmod)
  | succ i ih =>
    have hmono := S.groundInstancesSet_mono (Nat.le_succ i)
    rcases S.step i with ⟨ps, cs, σ, conc, _, _, hnext⟩ | ⟨Q, R₂, hR₂, hQ, hadm, hnext⟩
    · rw [hnext] at hP
      rcases Set.mem_insert_iff.mp hP with rfl | hP'
      · exact False.elim (T.not_substModels_bot θ hmod)
      · exact (ih hP' hθ hmod).mono hmono
    · rw [hnext] at hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨hP', _⟩
      · have hgr₁ : ∀ x, HasFreeVar x Q.formula → IsGroundTerm (θ x) := fun x hx ↦ by
          classical
          exact (Clause.isGroundingFor_iff_varFinset θ Q.clause).mp hθ x
            ((clauseHasVar_iff_mem_varFinset x Q.clause).mp (Q.freeVars_subset x hx))
        have hgr₂ : ∀ x, HasFreeVar x R₂ → IsGroundTerm (θ x) := fun x hx ↦ by
          classical
          exact (Clause.isGroundingFor_iff_varFinset θ Q.clause).mp hθ x
            ((clauseHasVar_iff_mem_varFinset x Q.clause).mp (hR₂ x hx))
        rcases (T.substModels_sup_iff_of_ground hgr₁ hgr₂).mp hmod with h1 | h2
        · exact (ih hQ hθ h1).mono hmono
        · exact (hadm θ hθ h2).mono hmono
      · exact (ih hP' hθ hmod).mono hmono

/-- Ground-assignment version of `r_means_redundant`. -/
theorem r_means_redundant_ground [Nonempty L.Constants] (S : Saturation T Inf) {i : ℕ}
    {P : PartialClause L V} (hP : P ∈ S.stage i) (ρ : V → GroundTerm L)
    (hmod : T.GroundModels ρ P.formula) :
    IsRedundant T.ord (Clause.subst ρ P.clause) (groundInstancesSet (S.stage i)) := by
  classical
  let θ := Subst.ofGroundOn (Clause.varFinset P.clause) ρ
  have hθ : Clause.IsGroundingFor θ P.clause := by
    rw [Clause.isGroundingFor_iff_varFinset]
    intro x hx
    exact ⟨ρ x, (Subst.ofGroundOn_apply_mem hx).symm⟩
  have hgr : ∀ x, HasFreeVar x P.formula → IsGroundTerm (θ x) := fun x hx ↦
    (Clause.isGroundingFor_iff_varFinset θ P.clause).mp hθ x
      ((clauseHasVar_iff_mem_varFinset x P.clause).mp (P.freeVars_subset x hx))
  have hsub : T.SubstModels θ P.formula := by
    rw [T.substModels_iff_of_ground hgr]
    refine (T.groundModels_eq_of_eq_on_freeVars P.formula (xs := default) ?_).mpr hmod
    intro x hx
    have hxc : x ∈ Clause.varFinset P.clause :=
      (clauseHasVar_iff_mem_varFinset x P.clause).mp (P.freeVars_subset x hx)
    have h1 : ofGroundTerm (α := V) (θ.toGroundAssign x) = θ x :=
      Subst.ofGroundTerm_toGroundAssign_of_isGround θ (hgr x hx)
    rw [Subst.ofGroundOn_apply_mem hxc] at h1
    exact ofGroundTerm_injective h1
  have hred := S.r_means_redundant hP θ hθ hsub
  have heq : Clause.toGround (Clause.subst θ P.clause) hθ = Clause.subst ρ P.clause := by
    apply Clause.ofGround_injective (α := V)
    rw [Clause.ofGround_toGround, Clause.ofGround_groundSubst]
    apply Clause.subst_eq_of_eq_on_varFinset
    intro x hx
    exact Subst.ofGroundOn_apply_mem hx
  rwa [heq] at hred

/-! ### Lemma `lem:redundancy` (`main.tex:409-419`) -/

private lemma groundEntails_attach_biUnion [DecidableEq (GroundClause L)]
    {M : Finset (GroundClause L)} {G : GroundClause L}
    {F : ∀ D : GroundClause L, D ∈ M → Finset (GroundClause L)}
    (hM_ent : GroundEntails (M : Set (GroundClause L)) G)
    (hF_ent : ∀ D (hD : D ∈ M), GroundEntails ((F D hD : Finset (GroundClause L)) : Set _) D) :
    GroundEntails ((M.attach.biUnion (fun d ↦ F d.1 d.2) : Finset (GroundClause L)) : Set _) G := by
  intro Mod _ _ hMod
  apply hM_ent Mod
  intro D hD
  apply hF_ent D hD Mod
  intro C hC
  apply hMod C
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨D, hD, hC⟩

private lemma exists_partialGround_cover [Nonempty L.Constants] (S : Saturation T Inf) (j : ℕ)
    (G : GroundClause L) (hG : G ∈ groundInstancesSet (S.stage j)) :
    ∃ F : Finset (GroundClause L),
      (∀ C ∈ F, C ∈ partialGroundInstancesSet T (S.stage j)) ∧
      (∀ C ∈ F, T.ord.clauseGe G C) ∧
      GroundEntails (F : Set (GroundClause L)) G := by
  classical
  induction G using T.ord.clauseLt_wf.induction with
  | _ G ih =>
    by_cases hmem : G ∈ partialGroundInstancesSet T (S.stage j)
    · refine ⟨{G}, by simpa using hmem, by simpa using T.ord.clauseGe_refl G, ?_⟩
      intro M _ _ hM
      exact hM G (by simp)
    · obtain ⟨P, hP, ρ, rfl⟩ := hG
      have hmod : T.GroundModels ρ P.formula := by
        by_contra hnot
        exact hmem ⟨P, hP, (PartialClause.mem_partialGroundInstances_iff T P).mpr ⟨ρ, rfl, hnot⟩⟩
      obtain ⟨M, hM_mem, hM_lt, hM_ent⟩ := S.r_means_redundant_ground hP ρ hmod
      have hcov : ∀ D : GroundClause L, D ∈ M →
          ∃ F : Finset (GroundClause L),
            (∀ C ∈ F, C ∈ partialGroundInstancesSet T (S.stage j)) ∧
            (∀ C ∈ F, T.ord.clauseGe D C) ∧
            GroundEntails (F : Set (GroundClause L)) D :=
        fun D hD ↦ ih D (hM_lt D hD) (hM_mem D hD)
      choose F hF_mem hF_le hF_ent using hcov
      refine ⟨M.attach.biUnion (fun d ↦ F d.1 d.2), ?_, ?_,
        groundEntails_attach_biUnion hM_ent hF_ent⟩
      · intro C hC
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hC
        obtain ⟨D, hD, hCF⟩ := hC
        exact hF_mem D hD C hCF
      · intro C hC
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hC
        obtain ⟨D, hD, hCF⟩ := hC
        exact Or.inl (T.ord.clauseGt_of_gt_of_ge (hM_lt D hD) (hF_le D hD C hCF))

/-- Lemma `lem:redundancy` (`main.tex:409-411`): if `G` is redundant with respect to `Sᵢ*` and
`i ≤ j`, then `G` is redundant with respect to `Sⱼ*` and also with respect to `Sⱼ^⊛`. -/
theorem redundancy_persistent [Nonempty L.Constants] (S : Saturation T Inf)
    {i j : ℕ} (hij : i ≤ j) {G : GroundClause L}
    (hred : IsRedundant T.ord G (groundInstancesSet (S.stage i))) :
    IsRedundant T.ord G (groundInstancesSet (S.stage j)) ∧
    IsRedundant T.ord G (partialGroundInstancesSet T (S.stage j)) := by
  classical
  have hSj : IsRedundant T.ord G (groundInstancesSet (S.stage j)) :=
    hred.mono (S.groundInstancesSet_mono hij)
  refine ⟨hSj, ?_⟩
  obtain ⟨M, hM_mem, hM_lt, hM_ent⟩ := hSj
  choose F hF_mem hF_le hF_ent using fun (D : GroundClause L) (hD : D ∈ M) ↦
    S.exists_partialGround_cover j D (hM_mem D hD)
  refine ⟨M.attach.biUnion (fun d ↦ F d.1 d.2), ?_, ?_,
    groundEntails_attach_biUnion hM_ent hF_ent⟩
  · intro C hC
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hC
    obtain ⟨D, hD, hCF⟩ := hC
    exact hF_mem D hD C hCF
  · intro C hC
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hC
    obtain ⟨D, hD, hCF⟩ := hC
    exact T.ord.clauseGt_of_gt_of_ge (hM_lt D hD) (hF_le D hD C hCF)

/-- Corollary of Lemma `lem:redundancy` (`main.tex:419`): a ground clause is redundant with respect
to `Sⱼ*` if and only if it is redundant with respect to `Sⱼ^⊛`. -/
theorem isRedundant_iff_partialGround [Nonempty L.Constants] (S : Saturation T Inf)
    (j : ℕ) (G : GroundClause L) :
    IsRedundant T.ord G (groundInstancesSet (S.stage j)) ↔
      IsRedundant T.ord G (partialGroundInstancesSet T (S.stage j)) :=
  ⟨fun h ↦ (S.redundancy_persistent le_rfl h).2,
   fun h ↦ h.mono (partialGroundInstancesSet_subset_groundInstancesSet T (S.stage j))⟩

/-! ### Traces, Lemma `lem:trace`, and Lemma `lem:false:persistent` (`main.tex:421-429, 512-514`) -/

/-- A finite trace of a ground clause `G` (Definition, `main.tex:421-423`): a finite set `F` of
persistent clauses with `G ⪰ C` for all `C ∈ F` and `F ⊨ G`. -/
@[expose] def IsTrace (S : Saturation T Inf) (G : GroundClause L)
    (F : Finset (GroundClause L)) : Prop :=
  (∀ C ∈ F, C ∈ S.Limit) ∧ (∀ C ∈ F, T.ord.clauseGe G C) ∧
    GroundEntails (F : Set (GroundClause L)) G

/-- Strengthened trace lemma: every ground instance `G ∈ Sᵢ*` is entailed by a finite set of
irredundant persistent clauses `≤ G`, and strictly `< G` if `G` is ever redundant. -/
theorem exists_irredundant_trace [Nonempty L.Constants] (S : Saturation T Inf)
    {G : GroundClause L} (hG : ∃ i, G ∈ groundInstancesSet (S.stage i)) :
    ∃ F : Finset (GroundClause L),
      (∀ C ∈ F, C ∈ S.Irredundant) ∧
      (∀ C ∈ F, T.ord.clauseGe G C) ∧
      GroundEntails (F : Set (GroundClause L)) G := by
  classical
  induction G using T.ord.clauseLt_wf.induction with
  | _ G ih =>
    by_cases hred : ∃ k, IsRedundant T.ord G (groundInstancesSet (S.stage k))
    · obtain ⟨k, M, hM_mem, hM_lt, hM_ent⟩ := hred
      choose F hF_irr hF_le hF_ent using fun (D : GroundClause L) (hD : D ∈ M) ↦
        ih D (hM_lt D hD) ⟨k, hM_mem D hD⟩
      refine ⟨M.attach.biUnion (fun d ↦ F d.1 d.2), ?_, ?_,
        groundEntails_attach_biUnion hM_ent hF_ent⟩
      · intro C hC
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hC
        obtain ⟨D, hD, hCF⟩ := hC
        exact hF_irr D hD C hCF
      · intro C hC
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hC
        obtain ⟨D, hD, hCF⟩ := hC
        exact Or.inl (T.ord.clauseGt_of_gt_of_ge (hM_lt D hD) (hF_le D hD C hCF))
    · push Not at hred
      obtain ⟨i, hi⟩ := hG
      have hlim : G ∈ S.Limit := by
        refine ⟨i, fun j hij ↦ ?_⟩
        have hGj := S.groundInstancesSet_mono hij hi
        by_contra hnot
        obtain ⟨P, hP, ρ, rfl⟩ := hGj
        have hmod : T.GroundModels ρ P.formula := by
          by_contra hnm
          exact hnot ⟨P, hP, (PartialClause.mem_partialGroundInstances_iff T P).mpr ⟨ρ, rfl, hnm⟩⟩
        exact hred j (S.r_means_redundant_ground hP ρ hmod)
      refine ⟨{G}, by simpa [Irredundant] using ⟨hlim, hred⟩,
        by simpa using T.ord.clauseGe_refl G, ?_⟩
      intro Mod _ _ hMod
      exact hMod G (by simp)

/-- Lemma `lem:trace` (`main.tex:427-429`): every ground instance of every clause occurring in
`S_ω` has a finite trace of persistent clauses. -/
theorem exists_trace [Nonempty L.Constants] (S : Saturation T Inf)
    {C : Clause L V} (hC : OccursIn C S.satUnion)
    (θ : Subst L V) (hθ : Clause.IsGroundingFor θ C) :
    ∃ F : Finset (GroundClause L), S.IsTrace (Clause.toGround (Clause.subst θ C) hθ) F := by
  obtain ⟨P, hP, rfl⟩ := hC
  obtain ⟨i, hPi⟩ := Set.mem_iUnion.mp hP
  have hmem : Clause.toGround (Clause.subst θ P.clause) hθ ∈ groundInstancesSet (S.stage i) :=
    ⟨P, hPi, Clause.mem_groundInstances_iff_subst.mpr ⟨θ, hθ, rfl⟩⟩
  obtain ⟨F, hF_irr, hF_le, hF_ent⟩ := S.exists_irredundant_trace ⟨i, hmem⟩
  exact ⟨F, fun D hD ↦ (hF_irr D hD).1, hF_le, hF_ent⟩

/-- Strengthened Lemma `lem:false:persistent` (`main.tex:512-514`): any ground clause in `Sᵢ*`
falsified by a structure `M` has an irredundant persistent clause `D ⪯ G` falsified by `M`. -/
theorem false_irredundant_of_false_ground [Nonempty L.Constants] (S : Saturation T Inf)
    {M : Type*} [L.Structure M] {i : ℕ} {G : GroundClause L}
    (hG : G ∈ groundInstancesSet (S.stage i)) (hfalse : ¬ Clause.GroundRealize M G) :
    ∃ D ∈ S.Irredundant, T.ord.clauseGe G D ∧ ¬ Clause.GroundRealize M D := by
  obtain ⟨F, hF_irr, hF_le, hF_ent⟩ := S.exists_irredundant_trace ⟨i, hG⟩
  by_contra hall
  push Not at hall
  apply hfalse
  exact hF_ent.realize_any M fun D hD ↦ hall D (hF_irr D hD) (hF_le D hD)

/-- Lemma `lem:false:persistent` (`main.tex:512-514`): if `G ∈ Sᵢ*` and `M ⊭ G`, then there exists
a persistent ground clause `D` with `G ⪰ D` and `M ⊭ D`. -/
theorem false_persistent_of_false_ground [Nonempty L.Constants] (S : Saturation T Inf)
    {M : Type*} [L.Structure M] {i : ℕ} {G : GroundClause L}
    (hG : G ∈ groundInstancesSet (S.stage i)) (hfalse : ¬ Clause.GroundRealize M G) :
    ∃ D ∈ S.Limit, T.ord.clauseGe G D ∧ ¬ Clause.GroundRealize M D := by
  obtain ⟨D, hDirr, hle, hf⟩ := S.false_irredundant_of_false_ground hG hfalse
  exact ⟨D, hDirr.1, hle, hf⟩

end Saturation

/-! ### Section 6 Admissibility Lemmas (`lem:demodulation` and `lem:trivial-joinability`) -/

/-- The demodulation redundancy formula `∃ ȳ. (l = l' ∧ l ≻ r ∧ C[l'] ≻ l)` from Lemma
`lem:demodulation` (`main.tex:669`). -/
noncomputable def demodulationFormula {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (l r l' : L.Term V) (C : Clause L V) (ys : List V) :
    RedundancyFormula L V :=
  existsVars ys (eqFormula l l' ⊓ (T.gtFormula l r ⊓ T.clauseGtFormula C l))

/-- Ground semantics of `demodulationFormula`. -/
theorem groundModels_demodulationFormula {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (ρ : V → GroundTerm L)
    (l r l' : L.Term V) (C : Clause L V) (ys : List V) :
    T.GroundModels ρ (demodulationFormula T l r l' C ys) ↔
      ∃ ρ' : V → GroundTerm L, (∀ x, x ∉ ys → ρ' x = ρ x) ∧
        l.subst ρ' = l'.subst ρ' ∧
        T.ord.gt (l.subst ρ') (r.subst ρ') ∧
        ∃ lit ∈ C, ∃ u ∈ lit.terms, T.ord.gt (u.subst ρ') (l.subst ρ') := by
  rw [demodulationFormula, T.groundModels_existsVars]
  constructor
  · rintro ⟨ρ', hagree, hbody⟩
    let _ : L.Structure (GroundTerm L) := T.struct
    have h1 := Formula.realize_inf.mp hbody
    have h2 := Formula.realize_inf.mp h1.2
    exact ⟨ρ', hagree, (T.groundModels_eqFormula ρ' l l').mp h1.1,
      (T.groundModels_gtFormula ρ' l r).mp h2.1,
      (T.groundModels_clauseGtFormula ρ' C l).mp h2.2⟩
  · rintro ⟨ρ', hagree, heq, hgt, hcl⟩
    refine ⟨ρ', hagree, ?_⟩
    let _ : L.Structure (GroundTerm L) := T.struct
    exact Formula.realize_inf.mpr ⟨(T.groundModels_eqFormula ρ' l l').mpr heq,
      Formula.realize_inf.mpr ⟨(T.groundModels_gtFormula ρ' l r).mpr hgt,
        (T.groundModels_clauseGtFormula ρ' C l).mpr hcl⟩⟩

theorem hasFreeVar_demodulationFormula {L : Language.{u, v}} {V : Type w}
    (T : RedundancyStructure L) (l r l' : L.Term V) (C : Clause L V) (ys : List V)
    (hys : ∀ y : V, (HasFreeVarTerm y l ∨ HasFreeVarTerm y r) → ¬ ClauseHasVar y C → y ∈ ys)
    (hl' : ∀ x : V, HasFreeVarTerm x l' → ClauseHasVar x C) :
    ∀ x : V, HasFreeVar x (demodulationFormula T l r l' C ys) → ClauseHasVar x C := by
  intro x hx
  rw [demodulationFormula, RedundancyStructure.hasFreeVar_existsVars] at hx
  obtain ⟨hxnot, hxbody⟩ := hx
  have hinf_body : HasFreeVar x (eqFormula l l') ∨ HasFreeVar x (T.gtFormula l r) ∨
      HasFreeVar x (T.clauseGtFormula C l) := by
    change HasFreeVar x (((eqFormula l l').imp
      (((T.gtFormula l r).imp (T.clauseGtFormula C l).not).not).not).not) at hxbody
    simp only [BoundedFormula.not, hasFreeVar_imp_iff] at hxbody
    tauto
  rcases hinf_body with h1 | h2 | h3
  · rw [RedundancyStructure.hasFreeVar_eqFormula] at h1
    rcases h1 with hl | hl'_x
    · by_contra hnc; exact hxnot (hys x (Or.inl hl) hnc)
    · exact hl' x hl'_x
  · rw [T.hasFreeVar_gtFormula] at h2
    by_contra hnc; exact hxnot (hys x h2 hnc)
  · rcases T.hasFreeVar_clauseGtFormula x C l h3 with hC | hl
    · exact hC
    · by_contra hnc; exact hxnot (hys x (Or.inl hl) hnc)

/-- Generalized demodulation admissibility: if `l ≈ r` and `C[r]σ` occur in `S`
(with `σ = mgu(l, l')`), then `R = ∃ ȳ. (l = l' ∧ l ≻ r ∧ C[l'] ≻ l)` is admissible for `S`
and `C[l']`. -/
theorem demodulation_admissible_of_occurs {L : Language.{u, v}} {V : Type w} [Nonempty L.Constants]
    (T : RedundancyStructure L) (S : Set (PartialClause L V))
    (l r : L.Term V) (pol : Bool) (ctx : TermContext L V) (l' t : L.Term V) (C_rest : Clause L V)
    (σ : Subst L V) (ys : List V)
    (hmgu : IsMGU σ l l')
    (hunit : OccursIn ({Literal.pos l r} : Clause L V) S)
    (hconc : OccursIn (Clause.subst σ (Literal.mkPol pol (ctx.fill r) t ::ₘ C_rest)) S)
    (hys_disj : ∀ y ∈ ys, ¬ ClauseHasVar y (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest))
    (hys_cover : ∀ y : V, (HasFreeVarTerm y l ∨ HasFreeVarTerm y r) →
      ¬ ClauseHasVar y (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest) → y ∈ ys) :
    IsAdmissible T S (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest)
      (demodulationFormula T l r l' (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest) ys) := by
  classical
  set Cl' : Clause L V := Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest
  set Cr : Clause L V := Literal.mkPol pol (ctx.fill r) t ::ₘ C_rest
  have hl'_vars : ∀ x : V, HasFreeVarTerm x l' → ClauseHasVar x Cl' := by
    intro x hx
    refine ⟨Literal.mkPol pol (ctx.fill l') t, Multiset.mem_cons_self _ _, ctx.fill l',
      Sym2.mem_mk_left _ _, ?_⟩
    rw [hasFreeVarTerm_iff_mem_varFinset] at hx ⊢
    exact TermContext.varFinset_sub_fill ctx l' hx
  have hfree : ∀ x : V, HasFreeVar x (demodulationFormula T l r l' Cl' ys) → ClauseHasVar x Cl' :=
    hasFreeVar_demodulationFormula T l r l' Cl' ys hys_cover hl'_vars
  intro θ hθ hmod
  have hgr : ∀ x, HasFreeVar x (demodulationFormula T l r l' Cl' ys) → IsGroundTerm (θ x) :=
    fun x hx ↦ (Clause.isGroundingFor_iff_varFinset θ Cl').mp hθ x
      ((clauseHasVar_iff_mem_varFinset x Cl').mp (hfree x hx))
  rw [T.substModels_iff_of_ground hgr, demodulationFormula, T.groundModels_existsVars] at hmod
  obtain ⟨ρ', hρ'_agree, hbody⟩ := hmod
  have hconj : T.GroundModels ρ' (eqFormula l l') ∧
      T.GroundModels ρ' (T.gtFormula l r) ∧
      T.GroundModels ρ' (T.clauseGtFormula Cl' l) := by
    let _ : L.Structure (GroundTerm L) := T.struct
    have h1 := Formula.realize_inf.mp hbody
    have h2 := Formula.realize_inf.mp h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  have heq_ll' : l.subst ρ' = l'.subst ρ' := (T.groundModels_eqFormula ρ' l l').mp hconj.1
  have hgt_lr : T.ord.gt (l.subst ρ') (r.subst ρ') := (T.groundModels_gtFormula ρ' l r).mp hconj.2.1
  obtain ⟨lit_m, hlit_m, u_m, hu_m, hgt_ul⟩ :=
    (T.groundModels_clauseGtFormula ρ' Cl' l).mp hconj.2.2
  have hCl'_eq : Clause.toGround (Clause.subst θ Cl') hθ = Clause.subst ρ' Cl' := by
    rw [Clause.toGround_subst_eq_groundSubst]
    apply Clause.subst_eq_of_eq_on_varFinset
    intro x hx
    have hnx : x ∉ ys := fun hxy ↦ hys_disj x hxy ((clauseHasVar_iff_mem_varFinset x Cl').mpr hx)
    exact (hρ'_agree x hnx).symm
  -- Build a finite-support unifier τ agreeing with ρ' on vars(l) ∪ vars(r) ∪ vars(Cl').
  let Svars : Finset V := l.varFinset ∪ r.varFinset ∪ Clause.varFinset Cl'
  let τ : Subst L V := Subst.ofGroundOn Svars ρ'
  have hτ_term : ∀ u : L.Term V, u.varFinset ⊆ Svars → u.subst τ = ofGroundTerm (u.subst ρ') := by
    intro u hu
    rw [toGroundTerm_subst]
    apply term_subst_eq_of_eq_on_varFinset
    intro x hx
    exact Subst.ofGroundOn_apply_mem (hu hx)
  have hunif_τ : IsUnifier τ l l' := by
    have hl_sub : l.varFinset ⊆ Svars :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hl'_sub : l'.varFinset ⊆ Svars := by
      intro x hx
      apply Finset.mem_union_right
      exact (clauseHasVar_iff_mem_varFinset x Cl').mp
        (hl'_vars x ((hasFreeVarTerm_iff_mem_varFinset x l').mpr hx))
    rw [isUnifier_iff, hτ_term l hl_sub, hτ_term l' hl'_sub, heq_ll']
  obtain ⟨η, hη⟩ := hmgu.2 τ hunif_τ
  let ρ'' : V → GroundTerm L := fun x ↦ (η x).subst ρ'
  have hcomp_ρ'' : ∀ x ∈ Svars, (σ x).subst ρ'' = ρ' x := by
    intro x hx
    have h1 : (σ x).subst ρ'' = ((σ.comp η) x).subst ρ' := by
      rw [Subst.comp_apply, Term.subst_subst]
    rw [h1, hη, Subst.ofGroundOn_apply_mem hx, ofGroundTerm_subst_ground]
  have hCr_vars : Clause.varFinset Cr ⊆ Svars := by
    intro x hx
    obtain ⟨lit, hlit, hxlit⟩ := Clause.mem_varFinset_iff.mp hx
    rcases Multiset.mem_cons.mp hlit with rfl | hrest
    · rw [Literal.varFinset_mkPol, Finset.mem_union] at hxlit
      rcases hxlit with hfill | ht
      · have hfill_sub : ∀ c : TermContext L V,
            (c.fill r).varFinset ⊆ r.varFinset ∪ (c.fill l').varFinset := by
          intro c
          induction c with
          | hole => exact Finset.subset_union_left
          | func f i args c ih =>
            intro z hz
            simp only [TermContext.fill_func, Term.varFinset, Finset.mem_biUnion,
              Finset.mem_univ, true_and] at hz
            obtain ⟨j, hj⟩ := hz
            split_ifs at hj with hji
            · rcases Finset.mem_union.mp (ih hj) with hr | hl'c
              · exact Finset.mem_union_left _ hr
              · refine Finset.mem_union_right _ ?_
                simp only [TermContext.fill_func, Term.varFinset, Finset.mem_biUnion,
                  Finset.mem_univ, true_and]
                exact ⟨j, by simpa [hji] using hl'c⟩
            · refine Finset.mem_union_right _ ?_
              simp only [TermContext.fill_func, Term.varFinset, Finset.mem_biUnion,
                Finset.mem_univ, true_and]
              exact ⟨j, by simpa [hji] using hj⟩
        rcases Finset.mem_union.mp (hfill_sub ctx hfill) with hr | hl'c
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
        · exact Finset.mem_union_right _
            (Clause.mem_varFinset_iff.mpr ⟨Literal.mkPol pol (ctx.fill l') t,
              Multiset.mem_cons_self _ _,
              by rw [Literal.varFinset_mkPol]; exact Finset.mem_union_left _ hl'c⟩)
      · exact Finset.mem_union_right _
          (Clause.mem_varFinset_iff.mpr ⟨Literal.mkPol pol (ctx.fill l') t,
            Multiset.mem_cons_self _ _,
            by rw [Literal.varFinset_mkPol]; exact Finset.mem_union_right _ ht⟩)
    · exact Finset.mem_union_right _
        (Clause.mem_varFinset_iff.mpr ⟨lit, Multiset.mem_cons_of_mem hrest, hxlit⟩)
  have hCrσ_eq : Clause.subst ρ'' (Clause.subst σ Cr) = Clause.subst ρ' Cr := by
    rw [Clause.subst_subst]
    apply Clause.subst_eq_of_eq_on_varFinset
    intro x hx
    exact hcomp_ρ'' x (hCr_vars hx)
  set G₁ : GroundClause L := {Literal.pos (l.subst ρ') (r.subst ρ')}
  set G₂ : GroundClause L := Clause.subst ρ' Cr
  have hG₁_mem : G₁ ∈ groundInstancesSet S := by
    obtain ⟨P₁, hP₁, hP₁c⟩ := hunit
    refine ⟨P₁, hP₁, ρ', ?_⟩
    rw [hP₁c]
    simp [G₁]
  have hG₂_mem : G₂ ∈ groundInstancesSet S := by
    obtain ⟨P₂, hP₂, hP₂c⟩ := hconc
    refine ⟨P₂, hP₂, ρ'', ?_⟩
    rw [hP₂c]
    exact hCrσ_eq
  have hgt_G₁ : T.ord.clauseGt (Clause.subst ρ' Cl') G₁ := by
    have hlit_mem : lit_m.subst ρ' ∈ Clause.subst ρ' Cl' :=
      Multiset.mem_map_of_mem (Literal.subst ρ') hlit_m
    have hlit_gt : T.ord.litGt (lit_m.subst ρ') (Literal.pos (l.subst ρ') (r.subst ρ')) := by
      have hu_mem : u_m.subst ρ' ∈ (lit_m.subst ρ').terms :=
        Sym2.mem_map.mpr ⟨u_m, hu_m, rfl⟩
      refine T.ord.litGt_of_mem_gt_all hu_mem ?_
      intro w hw
      simp only [Literal.pos_terms, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hgt_ul
      · exact T.ord.trans hgt_ul hgt_lr
    refine T.ord.clauseGt_of_mem_litGt hlit_mem ?_
    intro L' hL'
    simp only [G₁, Multiset.mem_singleton] at hL'
    exact hL' ▸ hlit_gt
  have hgt_G₂ : T.ord.clauseGt (Clause.subst ρ' Cl') G₂ := by
    simp only [Cl', Cr, G₂, Clause.subst_cons]
    apply T.ord.clauseGt_cons_of_litGt
    change T.ord.litGt (Literal.mkPol pol ((ctx.fill l').subst ρ') (t.subst ρ'))
      (Literal.mkPol pol ((ctx.fill r).subst ρ') (t.subst ρ'))
    apply T.ord.litGt_mkPol_of_gt_left
    rw [TermContext.fill_subst, TermContext.fill_subst, ← heq_ll']
    exact T.ord.context_mono (ctx.subst ρ') hgt_lr
  rw [hCl'_eq]
  refine ⟨{G₁, G₂}, ?_, ?_, ?_⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> assumption
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> assumption
  · intro M _ _ hM
    have hM₁ : Clause.GroundRealize M G₁ := hM G₁ (by simp)
    have hM₂ : Clause.GroundRealize M G₂ := hM G₂ (by simp)
    have hlr_M : (l.subst ρ').realize (M := M) Empty.elim =
        (r.subst ρ').realize (M := M) Empty.elim := by
      obtain ⟨lit, hlit, hreal⟩ := hM₁
      simp only [G₁, Multiset.mem_singleton] at hlit
      subst hlit
      simpa using hreal
    have hcongr_M : ((ctx.fill l').subst ρ').realize (M := M) Empty.elim =
        ((ctx.fill r).subst ρ').realize (M := M) Empty.elim := by
      rw [TermContext.fill_subst, TermContext.fill_subst, ← heq_ll']
      exact TermContext.realize_fill_congr (ctx.subst ρ') hlr_M
    simp only [Cl', Cr, G₂, Clause.groundRealize_iff_realize, Clause.subst_cons,
      Clause.realize_cons] at hM₂ ⊢
    rcases hM₂ with hlit | hrest
    · left
      cases pol <;> simpa [hcongr_M] using hlit
    · exact Or.inr hrest

/-- Lemma `lem:demodulation` (`main.tex:658-672`) stated for a saturation `S` at stage `i`:
if `l ≈ r` and `C[r]σ` occur in `Sᵢ` (for instance right after applying a demodulating superposition
inference), then `∃ ȳ. (l = l' ∧ l ≻ r ∧ C[l'] ≻ l)` is admissible for `Sᵢ` and `C[l']`. -/
theorem demodulation_admissible {L : Language.{u, v}} {V : Type w} [Nonempty L.Constants]
    {T : RedundancyStructure L} {Inf : InferenceRel L V} (S : Saturation T Inf) (i : ℕ)
    (l r : L.Term V) (pol : Bool) (ctx : TermContext L V) (l' t : L.Term V) (C_rest : Clause L V)
    (σ : Subst L V) (ys : List V)
    (hmgu : IsMGU σ l l')
    (hunit : OccursIn ({Literal.pos l r} : Clause L V) (S.stage i))
    (hconc : OccursIn (Clause.subst σ (Literal.mkPol pol (ctx.fill r) t ::ₘ C_rest)) (S.stage i))
    (hys_disj : ∀ y ∈ ys, ¬ ClauseHasVar y (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest))
    (hys_cover : ∀ y : V, (HasFreeVarTerm y l ∨ HasFreeVarTerm y r) →
      ¬ ClauseHasVar y (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest) → y ∈ ys) :
    IsAdmissible T (S.stage i) (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest)
      (demodulationFormula T l r l' (Literal.mkPol pol (ctx.fill l') t ::ₘ C_rest) ys) :=
  demodulation_admissible_of_occurs T (S.stage i) l r pol ctx l' t C_rest σ ys hmgu hunit hconc
    hys_disj hys_cover

/-- Lemma `lem:trivial-joinability` (`main.tex:950-952`): if `P ∈ Sᵢ` and for every substitution `θ`
grounding for `P.clause`, either `θ ⊨ P.formula` or `θ ⊨ s = t` for some positive equation
`s ≈ t ∈ P.clause`, then `⊤` is admissible for `Sᵢ` and `P.clause`. -/
theorem trivial_joinability_admissible {L : Language.{u, v}} {V : Type w} [Nonempty L.Constants]
    {T : RedundancyStructure L} {Inf : InferenceRel L V} (S : Saturation T Inf) {i : ℕ}
    {P : PartialClause L V} (hP : P ∈ S.stage i)
    (hjoin : ∀ (θ : Subst L V), Clause.IsGroundingFor θ P.clause →
      T.SubstModels θ P.formula ∨
        ∃ s t : L.Term V, Literal.pos s t ∈ P.clause ∧ T.SubstModels θ (eqFormula s t)) :
    IsAdmissible T (S.stage i) P.clause ⊤ := by
  intro θ hθ _
  rcases hjoin θ hθ with hmod | ⟨s, t, hmem, heq⟩
  · exact S.r_means_redundant hP θ hθ hmod
  · rw [Clause.toGround_subst_eq_groundSubst]
    have heq_ground : s.subst θ.toGroundAssign = t.subst θ.toGroundAssign := by
      classical
      have hgr_lit : ∀ x, HasFreeVar x (eqFormula s t) → IsGroundTerm (θ x) := by
        intro x hx
        rw [RedundancyStructure.hasFreeVar_eqFormula] at hx
        refine (Clause.isGroundingFor_iff_varFinset θ P.clause).mp hθ x ?_
        apply (clauseHasVar_iff_mem_varFinset x P.clause).mp
        rcases hx with hs | ht
        · exact ⟨Literal.pos s t, hmem, s, Sym2.mem_mk_left _ _, hs⟩
        · exact ⟨Literal.pos s t, hmem, t, Sym2.mem_mk_right _ _, ht⟩
      exact (T.groundModels_eqFormula θ.toGroundAssign s t).mp
        ((T.substModels_iff_of_ground hgr_lit).mp heq)
    have hmem_ground : Literal.pos (s.subst θ.toGroundAssign) (s.subst θ.toGroundAssign) ∈
        Clause.subst θ.toGroundAssign P.clause := by
      have h1 : (Literal.pos s t).subst θ.toGroundAssign ∈
          Clause.subst θ.toGroundAssign P.clause :=
        Multiset.mem_map_of_mem (Literal.subst θ.toGroundAssign) hmem
      simpa [heq_ground] using h1
    exact isRedundant_of_mem_pos_refl T.ord hmem_ground _

end Papers.arxiv_2505_22213

end
