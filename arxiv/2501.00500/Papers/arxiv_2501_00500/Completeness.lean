module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitoshi Omori, Jonas R. B. Arenhart, "A
   note on Grigoriev and Zaitsev's system CNL$^2_4$", arXiv:2501.00500,
   https://arxiv.org/abs/2501.00500, DOI: https://doi.org/10.4204/EPTCS.415.20. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00500.ProofSystem
public import Papers.arxiv_2501_00500.Interpretations

import Mathlib.Tactic.FinCases

/-!
# Functional, Definitional, and Post Completeness of $\mathrm{CNL}^2_4$ and Ruet's $\mathbf{dCP}$

This module formalizes the functional completeness, definitional completeness, Post completeness,
and definitional equivalence results for Grigoriev and Zaitsev's logic $\mathrm{CNL}^2_4$,
following Section 3.2 and Section 4.1 of Omori and Arenhart (`arXiv:2501.00500`):

1. **Słupecki and bounded-algebra criteria**: instantiations of Słupecki's criterion on `Val4`
   (`slupecki_val4_iff`, `cnlMatrix_isFunctionallyComplete_iff_slupecki`) and the bounded-algebra
   $\delta_a$/$\mathsf{C}_a$ functional completeness characterization for expansions of
   $\langle \mathrm{Val4}, \land, \lor \rangle$ (`val4Expansion_isFunctionallyComplete_iff`).
2. **Functional completeness of $\mathrm{CNL}^2_4$**: the explicit unary formulas `cnlDeltaTerm`
   ($\delta_a$) and `cnlConstTerm` ($\mathsf{C}_a$) built using `cnlClassicalNegTerm`, their
   evaluation theorems, functional completeness of `cnlLang` on `Val4` and of `cnlMatrix`, and
   transfer across all four Carnapian interpretations `O1`–`O4`.
3. **Definitional completeness and Post completeness**: definitional completeness of `cnlSemEntails`
   and `NDeriv`, Post completeness of `NDeriv` via Tokarz's theorem, the inductive schema extension
   calculus `NDerivExt` matching `extendAxiom NDeriv`, explosion under any non-theorem, and a
   concrete `ℕ` Post-explosion witness.
4. **Definitional equivalence with Ruet's $\mathbf{dCP}$**: the signature `ruetLang` and matrix
   `ruetMatrix` over `FDEVal` combining Belnap–Dunn conjunction, disjunction, De Morgan negation,
   and Ruet's cyclic connective, extraction of an internal De Morgan negation `cnlFdeNegTerm` in
   `cnlLang`, mutual translations `cnlToRuet` and `ruetToCnl`, exact semantic and syntactic
   consequence equivalences, round-trip interderivability, and functional completeness of
   `ruetMatrix`.

## Main declarations

- `Papers.arxiv_2501_00500.slupecki_val4_iff`,
  `Papers.arxiv_2501_00500.cnlMatrix_isFunctionallyComplete_iff_slupecki`,
  `Papers.arxiv_2501_00500.val4Expansion_isFunctionallyComplete_iff`.
- `Papers.arxiv_2501_00500.cnlDeltaTerm`, `Papers.arxiv_2501_00500.cnlConstTerm`,
  `Papers.arxiv_2501_00500.cnlAlgebra_isFunctionallyComplete`,
  `Papers.arxiv_2501_00500.cnlMatrix_isFunctionallyComplete`,
  `Papers.arxiv_2501_00500.option1_isFunctionallyComplete`,
  `Papers.arxiv_2501_00500.option2_isFunctionallyComplete`,
  `Papers.arxiv_2501_00500.option3_isFunctionallyComplete`,
  `Papers.arxiv_2501_00500.option4_isFunctionallyComplete`.
- `Papers.arxiv_2501_00500.cnlSemEntails_isDefinitionallyComplete`,
  `Papers.arxiv_2501_00500.nDeriv_isDefinitionallyComplete`,
  `Papers.arxiv_2501_00500.nDeriv_isPostComplete`,
  `Papers.arxiv_2501_00500.nDeriv_isPostComplete_ctx`,
  `Papers.arxiv_2501_00500.NDerivExt`,
  `Papers.arxiv_2501_00500.nDerivExt_iff_extendAxiom`,
  `Papers.arxiv_2501_00500.nDerivExt_trivial_of_not_nDeriv`.
- `Papers.arxiv_2501_00500.ruetLang`, `Papers.arxiv_2501_00500.ruetMatrix`,
  `Papers.arxiv_2501_00500.ruetSemEntails`, `Papers.arxiv_2501_00500.cnlFdeNegTerm`,
  `Papers.arxiv_2501_00500.cnlToRuet`, `Papers.arxiv_2501_00500.ruetToCnl`,
  `Papers.arxiv_2501_00500.cnlSemEntails_iff_ruetSemEntails`,
  `Papers.arxiv_2501_00500.ruetSemEntails_iff_cnlSemEntails`,
  `Papers.arxiv_2501_00500.nDeriv_iff_ruetSemEntails`,
  `Papers.arxiv_2501_00500.ruetSemEntails_iff_nDeriv`,
  `Papers.arxiv_2501_00500.ruetMatrix_isFunctionallyComplete`.

## Source correspondence

- `final_paper19_.tex` (`arXiv:2501.00500`):
  - Section 3.2: Słupecki's criterion, bounded-algebra functional
    completeness criterion, explicit $\delta_a$/$\mathsf{C}_a$ formulas and
    definitional completeness, Tokarz's theorem,
    and Post completeness corollary.
  - Section 4.1: footnotes on the definitional equivalence of
    $\mathrm{CNL}^2_4$ and Ruet's system $\mathbf{dCP}$ via definability of Belnap–Dunn De Morgan
    negation.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2501_00500

/-! ### Słupecki and Bounded-Algebra Functional Completeness Criteria -/

section SlupeckiAndBounded

/-- Słupecki's functional completeness criterion instantiated on the four-valued carrier `Val4`
for any algebraic language `L` interpreting `Val4`. -/
theorem slupecki_val4_iff (L : Language.{u, v}) [L.Structure Val4] :
    IsFunctionallyComplete L Val4 ↔
      (∀ g : Val4 → Val4, IsUnaryDefinable L Val4 g) ∧
        ∃ f : Val4 → Val4 → Val4,
          IsBinaryDefinable L Val4 f ∧ Function.Surjective (Function.uncurry f) ∧
            IsEssentiallyBinary L Val4 f :=
  slupecki_isFunctionallyComplete_iff (L := L) (A := Val4) (by rw [card_val4]; decide)

/-- Słupecki's functional completeness criterion specialized to the $\mathrm{CNL}^2_4$ logical
matrix `cnlMatrix`. -/
theorem cnlMatrix_isFunctionallyComplete_iff_slupecki :
    cnlMatrix.IsFunctionallyComplete ↔
      (∀ g : Val4 → Val4, IsUnaryDefinable cnlLang Val4 g) ∧
        ∃ f : Val4 → Val4 → Val4,
          IsBinaryDefinable cnlLang Val4 f ∧ Function.Surjective (Function.uncurry f) ∧
            IsEssentiallyBinary cnlLang Val4 f :=
  cnlMatrix.isFunctionallyComplete_iff_slupecki (by rw [card_val4]; decide)

/-- Any expansion `(L, Val4)` defining the diamond-lattice conjunction `val4Conj` and disjunction
`val4Disj` is functionally complete iff every characteristic indicator $\delta_a$ and every
constant function $\mathsf{C}_a$ is unary definable. -/
theorem val4Expansion_isFunctionallyComplete_iff (L : Language.{u, v}) [L.Structure Val4]
    (hand : IsBinaryDefinable L Val4 val4Conj) (hor : IsBinaryDefinable L Val4 val4Disj) :
    IsFunctionallyComplete L Val4 ↔
      (∀ a : Val4, IsUnaryDefinable L Val4 (fun b ↦ if a = b then .v1 else .v0)) ∧
        (∀ a : Val4, IsUnaryDefinable L Val4 (fun _ ↦ a)) :=
  isFunctionallyComplete_iff_delta_const (L := L) .v1 .v0 val4Conj val4Disj hand hor
    (fun x ↦ ⟨val4Conj_v1_right x, val4Conj_v1_left x⟩)
    (fun x ↦ ⟨val4Conj_v0_right x, val4Conj_v0_left x⟩)
    (fun x ↦ ⟨val4Disj_v0_right x, val4Disj_v0_left x⟩)

end SlupeckiAndBounded

/-! ### Explicit $\delta_a$ and $\mathsf{C}_a$ Formulas and Functional Completeness -/

section FunctionalCompleteness

/-- Explicit unary formula $\delta_a(x)$ in `cnlLang.Term Unit` built from `cnlClassicalNegTerm`
and the primitive connectives of $\mathrm{CNL}^2_4$, evaluating to `.v1` at `a` and `.v0` elsewhere.
-/
def cnlDeltaTerm (a : Val4) : cnlLang.Term Unit :=
  let x : cnlLang.Term Unit := Term.var ()
  let neg2x := cnlNeg (cnlNeg x)
  let neg3x := cnlNeg neg2x
  match a with
  | .v1 => cnlClassicalNegTerm.applyUnary (cnlDisj neg2x neg3x)
  | .vi => cnlClassicalNegTerm.applyUnary (cnlDisj neg2x (cnlClassicalNegTerm.applyUnary neg3x))
  | .vj =>
      cnlClassicalNegTerm.applyUnary
        (cnlDisj neg3x (cnlClassicalNegTerm.applyUnary (cnlClassicalNegTerm.applyUnary x)))
  | .v0 => cnlClassicalNegTerm.applyUnary (cnlClassicalNegTerm.applyUnary (cnlConj neg2x neg3x))

/-- Definitional expansion of `cnlDeltaTerm`. -/
theorem cnlDeltaTerm_def (a : Val4) :
    cnlDeltaTerm a =
      let x : cnlLang.Term Unit := Term.var ()
      let neg2x := cnlNeg (cnlNeg x)
      let neg3x := cnlNeg neg2x
      match a with
      | .v1 => cnlClassicalNegTerm.applyUnary (cnlDisj neg2x neg3x)
      | .vi => cnlClassicalNegTerm.applyUnary (cnlDisj neg2x (cnlClassicalNegTerm.applyUnary neg3x))
      | .vj =>
          cnlClassicalNegTerm.applyUnary
            (cnlDisj neg3x (cnlClassicalNegTerm.applyUnary (cnlClassicalNegTerm.applyUnary x)))
      | .v0 =>
          cnlClassicalNegTerm.applyUnary (cnlClassicalNegTerm.applyUnary (cnlConj neg2x neg3x)) :=
  rfl

/-- Evaluation of `cnlDeltaTerm a` on `Val4`: equals `.v1` when `a = b` and `.v0` otherwise. -/
@[simp]
theorem realize_cnlDeltaTerm (a b : Val4) :
    (cnlDeltaTerm a).realize (fun _ ↦ b) = if a = b then .v1 else .v0 := by
  cases a <;> cases b <;>
    simp [cnlDeltaTerm_def, Term.realize_applyUnary, realize_cnlClassicalNegTerm]

/-- Every indicator $\delta_a$ (`fun b ↦ if a = b then .v1 else .v0`) is unary definable in
`(cnlLang, Val4)`. -/
theorem cnlDeltaTerm_isUnaryDefinable (a : Val4) :
    IsUnaryDefinable cnlLang Val4 (fun b ↦ if a = b then .v1 else .v0) :=
  ⟨cnlDeltaTerm a, fun b ↦ realize_cnlDeltaTerm a b⟩

/-- Explicit unary constant-generating formula $\mathsf{C}_a(x)$ in `cnlLang.Term Unit`
evaluating identically to `a`. -/
def cnlConstTerm (a : Val4) : cnlLang.Term Unit :=
  let x : cnlLang.Term Unit := Term.var ()
  let neg2x := cnlNeg (cnlNeg x)
  match a with
  | .v1 => cnlDisj x neg2x
  | .vi => cnlNeg (cnlDisj x neg2x)
  | .vj => cnlNeg (cnlConj x neg2x)
  | .v0 => cnlConj x neg2x

/-- Definitional expansion of `cnlConstTerm`. -/
theorem cnlConstTerm_def (a : Val4) :
    cnlConstTerm a =
      let x : cnlLang.Term Unit := Term.var ()
      let neg2x := cnlNeg (cnlNeg x)
      match a with
      | .v1 => cnlDisj x neg2x
      | .vi => cnlNeg (cnlDisj x neg2x)
      | .vj => cnlNeg (cnlConj x neg2x)
      | .v0 => cnlConj x neg2x :=
  rfl

/-- Evaluation of `cnlConstTerm a` on `Val4` is identically `a`. -/
@[simp]
theorem realize_cnlConstTerm (a b : Val4) :
    (cnlConstTerm a).realize (fun _ ↦ b) = a := by
  cases a <;> cases b <;> simp [cnlConstTerm_def]

/-- Every constant unary operation `fun _ ↦ a` is unary definable in `(cnlLang, Val4)`. -/
theorem cnlConstTerm_isUnaryDefinable (a : Val4) :
    IsUnaryDefinable cnlLang Val4 (fun _ ↦ a) :=
  ⟨cnlConstTerm a, fun b ↦ realize_cnlConstTerm a b⟩

/-- The primitive conjunction `val4Conj` is binary definable in `(cnlLang, Val4)`. -/
theorem val4Conj_isBinaryDefinable : IsBinaryDefinable cnlLang Val4 val4Conj :=
  ⟨cnlConj (Term.var 0) (Term.var 1), fun a b ↦ by simp⟩

/-- The primitive disjunction `val4Disj` is binary definable in `(cnlLang, Val4)`. -/
theorem val4Disj_isBinaryDefinable : IsBinaryDefinable cnlLang Val4 val4Disj :=
  ⟨cnlDisj (Term.var 0) (Term.var 1), fun a b ↦ by simp⟩

/-- The four-valued algebra `(cnlLang, Val4)` of $\mathrm{CNL}^2_4$ is functionally complete. -/
theorem cnlAlgebra_isFunctionallyComplete : IsFunctionallyComplete cnlLang Val4 :=
  (val4Expansion_isFunctionallyComplete_iff cnlLang
    val4Conj_isBinaryDefinable val4Disj_isBinaryDefinable).mpr
    ⟨cnlDeltaTerm_isUnaryDefinable, cnlConstTerm_isUnaryDefinable⟩

/-- The logical matrix `cnlMatrix` of $\mathrm{CNL}^2_4$ is functionally complete. -/
theorem cnlMatrix_isFunctionallyComplete : cnlMatrix.IsFunctionallyComplete :=
  (cnlMatrix.isFunctionallyComplete_def).mpr cnlAlgebra_isFunctionallyComplete

/-- The first Carnapian interpretation `option1Struct` on `FDEVal` is functionally complete. -/
theorem option1_isFunctionallyComplete :
    @IsFunctionallyComplete cnlLang FDEVal option1Struct :=
  option1_isFunctionallyComplete_iff.mp cnlAlgebra_isFunctionallyComplete

/-- The second Carnapian interpretation `option2Struct` on `FDEVal` is functionally complete. -/
theorem option2_isFunctionallyComplete :
    @IsFunctionallyComplete cnlLang FDEVal option2Struct :=
  option2_isFunctionallyComplete_iff.mp cnlAlgebra_isFunctionallyComplete

/-- The third Carnapian interpretation `option3Struct` on `FDEVal` is functionally complete. -/
theorem option3_isFunctionallyComplete :
    @IsFunctionallyComplete cnlLang FDEVal option3Struct :=
  option3_isFunctionallyComplete_iff.mp cnlAlgebra_isFunctionallyComplete

/-- The fourth Carnapian interpretation `option4Struct` on `FDEVal` is functionally complete. -/
theorem option4_isFunctionallyComplete :
    @IsFunctionallyComplete cnlLang FDEVal option4Struct :=
  option4_isFunctionallyComplete_iff.mp cnlAlgebra_isFunctionallyComplete

end FunctionalCompleteness

/-! ### Definitional Completeness and Post Completeness -/

section DefinitionalAndPostCompleteness

/-- Semantic consequence `cnlSemEntails` is definitionally complete, witnessed by the functionally
complete matrix `cnlMatrix`. -/
theorem cnlSemEntails_isDefinitionallyComplete {P : Type w} :
    IsDefinitionallyComplete.{0, 0, w, 0} (cnlSemEntails (P := P)) :=
  ⟨Val4, instStructureVal4CnlLang, instNonemptyVal4, cnlMatrix, cnlMatrix_isFunctionallyComplete,
    fun Γ φ ↦ cnlSemEntails_def Γ φ⟩

/-- The natural deduction calculus `NDeriv` for $\mathrm{CNL}^2_4$ is definitionally complete. -/
theorem nDeriv_isDefinitionallyComplete {P : Type w} :
    IsDefinitionallyComplete.{0, 0, w, 0} (NDeriv (P := P)) :=
  ⟨Val4, instStructureVal4CnlLang, instNonemptyVal4, cnlMatrix, cnlMatrix_isFunctionallyComplete,
    fun Γ φ ↦ by rw [nDeriv_eq_cnlMatrix_setFmlaRel P]⟩

/-- By Tokarz's theorem, the natural deduction calculus `NDeriv` for $\mathrm{CNL}^2_4$ is Post
complete. -/
theorem nDeriv_isPostComplete {P : Type*} : IsPostComplete (NDeriv (P := P)) :=
  (nDeriv_isDefinitionallyComplete (P := P)).isPostComplete

/-- Contextual Post-explosion for `NDeriv`: adjoining any non-theorem `A` yields every formula `B`
from any context `Γ` in `extendAxiom NDeriv A`. -/
theorem nDeriv_isPostComplete_ctx {P : Type*} {A : cnlLang.Term P} (hnot : ¬ NDeriv ∅ A)
    (Γ : Set (cnlLang.Term P)) (B : cnlLang.Term P) :
    extendAxiom NDeriv A Γ B :=
  (nDeriv_isDefinitionallyComplete (P := P)).isPostComplete_ctx A hnot Γ B

/-- Natural deduction derivability `NDerivExt A Γ B` ($\Gamma \vdash_{\mathrm{CNL}^2_4 \cup \{A\}}
B$) extending `NDeriv` with every substitution instance `A.subst σ` of an additional schema `A`. -/
inductive NDerivExt {P : Type*} (A : cnlLang.Term P) :
    Set (cnlLang.Term P) → cnlLang.Term P → Prop
  /-- Hypothesis rule: any assumption `B ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ : Set (cnlLang.Term P)} {B : cnlLang.Term P} : B ∈ Γ → NDerivExt A Γ B
  /-- Additional axiom schema rule: any substitution instance `A.subst σ` is derivable. -/
  | schema {Γ : Set (cnlLang.Term P)} (σ : P → cnlLang.Term P) : NDerivExt A Γ (A.subst σ)
  /-- Conjunction introduction: from `B` and `C`, infer `B ∧ C`. -/
  | conjIntro {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ B → NDerivExt A Γ C → NDerivExt A Γ (cnlConj B C)
  /-- Left conjunction elimination: from `B ∧ C`, infer `B`. -/
  | conjElimLeft {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlConj B C) → NDerivExt A Γ B
  /-- Right conjunction elimination: from `B ∧ C`, infer `C`. -/
  | conjElimRight {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlConj B C) → NDerivExt A Γ C
  /-- Left disjunction introduction: from `B`, infer `B ∨ C`. -/
  | disjIntroLeft {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ B → NDerivExt A Γ (cnlDisj B C)
  /-- Right disjunction introduction: from `C`, infer `B ∨ C`. -/
  | disjIntroRight {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ C → NDerivExt A Γ (cnlDisj B C)
  /-- Disjunction elimination: from `B ∨ C`, `Γ, B ⊢ D`, and `Γ, C ⊢ D`, infer `D`. -/
  | disjElim {Γ : Set (cnlLang.Term P)} {B C D : cnlLang.Term P} :
      NDerivExt A Γ (cnlDisj B C) → NDerivExt A (insert B Γ) D → NDerivExt A (insert C Γ) D →
        NDerivExt A Γ D
  /-- Double-negation explosion rule: from `B` and `~~B`, infer any formula `C`. -/
  | dneExpl {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ B → NDerivExt A Γ (cnlNeg (cnlNeg B)) → NDerivExt A Γ C
  /-- Double-negation excluded middle axiom: infer `B ∨ ~~B` from any premises. -/
  | lemDouble {Γ : Set (cnlLang.Term P)} (B : cnlLang.Term P) :
      NDerivExt A Γ (cnlDisj B (cnlNeg (cnlNeg B)))
  /-- Negated conjunction introduction: from `~B` and `~C`, infer `~(B ∧ C)`. -/
  | negConjIntro {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlNeg B) → NDerivExt A Γ (cnlNeg C) → NDerivExt A Γ (cnlNeg (cnlConj B C))
  /-- Left negated conjunction elimination: from `~(B ∧ C)`, infer `~B`. -/
  | negConjElimLeft {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlNeg (cnlConj B C)) → NDerivExt A Γ (cnlNeg B)
  /-- Right negated conjunction elimination: from `~(B ∧ C)`, infer `~C`. -/
  | negConjElimRight {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlNeg (cnlConj B C)) → NDerivExt A Γ (cnlNeg C)
  /-- Left negated disjunction introduction: from `~B`, infer `~(B ∨ C)`. -/
  | negDisjIntroLeft {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlNeg B) → NDerivExt A Γ (cnlNeg (cnlDisj B C))
  /-- Right negated disjunction introduction: from `~C`, infer `~(B ∨ C)`. -/
  | negDisjIntroRight {Γ : Set (cnlLang.Term P)} {B C : cnlLang.Term P} :
      NDerivExt A Γ (cnlNeg C) → NDerivExt A Γ (cnlNeg (cnlDisj B C))
  /-- Negated disjunction elimination: from `~(B ∨ C)`, `Γ, ~B ⊢ D`, and `Γ, ~C ⊢ D`, infer `D`.
  -/
  | negDisjElim {Γ : Set (cnlLang.Term P)} {B C D : cnlLang.Term P} :
      NDerivExt A Γ (cnlNeg (cnlDisj B C)) → NDerivExt A (insert (cnlNeg B) Γ) D →
        NDerivExt A (insert (cnlNeg C) Γ) D → NDerivExt A Γ D

/-- Monotonicity of `NDerivExt A`. -/
theorem NDerivExt.mono {P : Type*} {A : cnlLang.Term P} {Γ Δ : Set (cnlLang.Term P)}
    {B : cnlLang.Term P} (hd : NDerivExt A Γ B) (hsub : Γ ⊆ Δ) : NDerivExt A Δ B := by
  induction hd generalizing Δ with
  | hyp h => exact .hyp (hsub h)
  | schema σ => exact .schema σ
  | conjIntro _ _ ih1 ih2 => exact .conjIntro (ih1 hsub) (ih2 hsub)
  | conjElimLeft _ ih => exact .conjElimLeft (ih hsub)
  | conjElimRight _ ih => exact .conjElimRight (ih hsub)
  | disjIntroLeft _ ih => exact .disjIntroLeft (ih hsub)
  | disjIntroRight _ ih => exact .disjIntroRight (ih hsub)
  | disjElim _ _ _ ih0 ih1 ih2 =>
    exact .disjElim (ih0 hsub) (ih1 (Set.insert_subset_insert hsub))
      (ih2 (Set.insert_subset_insert hsub))
  | dneExpl _ _ ih1 ih2 => exact .dneExpl (ih1 hsub) (ih2 hsub)
  | lemDouble B₁ => exact .lemDouble B₁
  | negConjIntro _ _ ih1 ih2 => exact .negConjIntro (ih1 hsub) (ih2 hsub)
  | negConjElimLeft _ ih => exact .negConjElimLeft (ih hsub)
  | negConjElimRight _ ih => exact .negConjElimRight (ih hsub)
  | negDisjIntroLeft _ ih => exact .negDisjIntroLeft (ih hsub)
  | negDisjIntroRight _ ih => exact .negDisjIntroRight (ih hsub)
  | negDisjElim _ _ _ ih0 ih1 ih2 =>
    exact .negDisjElim (ih0 hsub) (ih1 (Set.insert_subset_insert hsub))
      (ih2 (Set.insert_subset_insert hsub))

/-- Every `NDeriv` derivation embeds into `NDerivExt A`. -/
theorem NDerivExt.of_nDeriv {P : Type*} (A : cnlLang.Term P) {Γ : Set (cnlLang.Term P)}
    {B : cnlLang.Term P} (hd : NDeriv Γ B) : NDerivExt A Γ B := by
  induction hd with
  | hyp h => exact .hyp h
  | conjIntro _ _ ih1 ih2 => exact .conjIntro ih1 ih2
  | conjElimLeft _ ih => exact .conjElimLeft ih
  | conjElimRight _ ih => exact .conjElimRight ih
  | disjIntroLeft _ ih => exact .disjIntroLeft ih
  | disjIntroRight _ ih => exact .disjIntroRight ih
  | disjElim _ _ _ ih0 ih1 ih2 => exact .disjElim ih0 ih1 ih2
  | dneExpl _ _ ih1 ih2 => exact .dneExpl ih1 ih2
  | lemDouble B₁ => exact .lemDouble B₁
  | negConjIntro _ _ ih1 ih2 => exact .negConjIntro ih1 ih2
  | negConjElimLeft _ ih => exact .negConjElimLeft ih
  | negConjElimRight _ ih => exact .negConjElimRight ih
  | negDisjIntroLeft _ ih => exact .negDisjIntroLeft ih
  | negDisjIntroRight _ ih => exact .negDisjIntroRight ih
  | negDisjElim _ _ _ ih0 ih1 ih2 => exact .negDisjElim ih0 ih1 ih2

/-- Cut (transitivity) for `NDerivExt A`. -/
theorem NDerivExt.cut {P : Type*} {A : cnlLang.Term P} {Γ Δ : Set (cnlLang.Term P)}
    {B : cnlLang.Term P} (hd : NDerivExt A Δ B) (hΓ : ∀ C ∈ Δ, NDerivExt A Γ C) :
    NDerivExt A Γ B := by
  induction hd generalizing Γ with
  | hyp h => exact hΓ _ h
  | schema σ => exact .schema σ
  | conjIntro _ _ ih1 ih2 => exact .conjIntro (ih1 hΓ) (ih2 hΓ)
  | conjElimLeft _ ih => exact .conjElimLeft (ih hΓ)
  | conjElimRight _ ih => exact .conjElimRight (ih hΓ)
  | disjIntroLeft _ ih => exact .disjIntroLeft (ih hΓ)
  | disjIntroRight _ ih => exact .disjIntroRight (ih hΓ)
  | disjElim _ _ _ ih0 ih1 ih2 =>
    refine .disjElim (ih0 hΓ) (ih1 fun X hX ↦ ?_) (ih2 fun X hX ↦ ?_)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)
  | dneExpl _ _ ih1 ih2 => exact .dneExpl (ih1 hΓ) (ih2 hΓ)
  | lemDouble B₁ => exact .lemDouble B₁
  | negConjIntro _ _ ih1 ih2 => exact .negConjIntro (ih1 hΓ) (ih2 hΓ)
  | negConjElimLeft _ ih => exact .negConjElimLeft (ih hΓ)
  | negConjElimRight _ ih => exact .negConjElimRight (ih hΓ)
  | negDisjIntroLeft _ ih => exact .negDisjIntroLeft (ih hΓ)
  | negDisjIntroRight _ ih => exact .negDisjIntroRight (ih hΓ)
  | negDisjElim _ _ _ ih0 ih1 ih2 =>
    refine .negDisjElim (ih0 hΓ) (ih1 fun X hX ↦ ?_) (ih2 fun X hX ↦ ?_)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)

private theorem nDerivExt_to_nDeriv {P : Type*} {A : cnlLang.Term P} {Γ : Set (cnlLang.Term P)}
    {B : cnlLang.Term P} (hd : NDerivExt A Γ B) : NDeriv (Γ ∪ Set.range A.subst) B := by
  induction hd with
  | hyp h => exact .hyp (Or.inl h)
  | schema σ => exact .hyp (Or.inr ⟨σ, rfl⟩)
  | conjIntro _ _ ih1 ih2 => exact .conjIntro ih1 ih2
  | conjElimLeft _ ih => exact .conjElimLeft ih
  | conjElimRight _ ih => exact .conjElimRight ih
  | disjIntroLeft _ ih => exact .disjIntroLeft ih
  | disjIntroRight _ ih => exact .disjIntroRight ih
  | disjElim _ _ _ ih0 ih1 ih2 =>
    rw [Set.insert_union] at ih1 ih2
    exact .disjElim ih0 ih1 ih2
  | dneExpl _ _ ih1 ih2 => exact .dneExpl ih1 ih2
  | lemDouble B₁ => exact .lemDouble B₁
  | negConjIntro _ _ ih1 ih2 => exact .negConjIntro ih1 ih2
  | negConjElimLeft _ ih => exact .negConjElimLeft ih
  | negConjElimRight _ ih => exact .negConjElimRight ih
  | negDisjIntroLeft _ ih => exact .negDisjIntroLeft ih
  | negDisjIntroRight _ ih => exact .negDisjIntroRight ih
  | negDisjElim _ _ _ ih0 ih1 ih2 =>
    rw [Set.insert_union] at ih1 ih2
    exact .negDisjElim ih0 ih1 ih2

/-- Exact equivalence between the inductive extended natural deduction calculus `NDerivExt A` and
the structural extension `extendAxiom NDeriv A`. -/
theorem nDerivExt_iff_extendAxiom {P : Type*} (A : cnlLang.Term P) (Γ : Set (cnlLang.Term P))
    (B : cnlLang.Term P) :
    NDerivExt A Γ B ↔ extendAxiom NDeriv A Γ B := by
  rw [extendAxiom_iff]
  constructor
  · exact nDerivExt_to_nDeriv
  · intro hd
    refine (NDerivExt.of_nDeriv A hd).cut fun X hX ↦ ?_
    rcases hX with hXΓ | ⟨σ, rfl⟩
    · exact .hyp hXΓ
    · exact .schema σ

/-- Equality of the relations `NDerivExt A` and `extendAxiom NDeriv A`. -/
theorem nDerivExt_eq_extendAxiom {P : Type*} (A : cnlLang.Term P) :
    NDerivExt A = extendAxiom NDeriv A := by
  funext Γ B
  exact propext (nDerivExt_iff_extendAxiom A Γ B)

/-- `NDerivExt A` forms a finitary Tarskian $\textsc{Set-Fmla}$ consequence relation. -/
instance instIsSetFmlaLogicNDerivExt {P : Type*} (A : cnlLang.Term P) :
    IsSetFmlaLogic (NDerivExt A) := by
  rw [nDerivExt_eq_extendAxiom A]
  exact isSetFmlaLogic_extendAxiom NDeriv A

/-- Post explosion for the extended natural deduction calculus: if `¬ NDeriv ∅ A`, then
`NDerivExt A Γ B` holds for every premise set `Γ` and conclusion `B`. -/
theorem nDerivExt_trivial_of_not_nDeriv {P : Type*} {A : cnlLang.Term P}
    (hnot : ¬ NDeriv ∅ A) (Γ : Set (cnlLang.Term P)) (B : cnlLang.Term P) :
    NDerivExt A Γ B :=
  (nDerivExt_iff_extendAxiom A Γ B).mpr (nDeriv_isPostComplete_ctx hnot Γ B)

/-- Concrete `ℕ` Post-explosion witness: adjoining `Term.var (0 : ℕ)` renders `NDerivExt` trivial.
-/
theorem nDerivExt_var_nat_trivial (Γ : Set (cnlLang.Term ℕ)) (B : cnlLang.Term ℕ) :
    NDerivExt (Term.var (0 : ℕ)) Γ B :=
  nDerivExt_trivial_of_not_nDeriv not_nDeriv_empty_var_nat Γ B

/-- Concrete `ℕ` Post-explosion witness for `extendAxiom`: `Term.var (1 : ℕ)` follows from `∅` in
`extendAxiom NDeriv (Term.var (0 : ℕ))`. -/
theorem extendAxiom_nDeriv_var_nat :
    extendAxiom NDeriv (Term.var (0 : ℕ)) ∅ (Term.var (1 : ℕ)) :=
  (nDerivExt_iff_extendAxiom _ _ _).mp (nDerivExt_var_nat_trivial ∅ (Term.var 1))

end DefinitionalAndPostCompleteness

/-! ### Definitional Equivalence with Ruet's $\mathbf{dCP}$ -/

section RuetEquivalence

/-- Algebraic propositional signature for Ruet's system $\mathbf{dCP}$, adding the cyclic unary
operator (`true`) on top of Belnap–Dunn De Morgan negation (`false`), conjunction (`false`), and
disjunction (`true`). -/
def ruetLang : Language.{0, 0} where
  Functions
    | 1 => Bool
    | 2 => Bool
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality for function symbols of `ruetLang`. -/
instance instDecidableEqRuetLangFunctions (n : ℕ) : DecidableEq (ruetLang.Functions n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq Bool)
  | 2 => inferInstanceAs (DecidableEq Bool)
  | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Belnap–Dunn De Morgan negation constructor in `ruetLang`. -/
def ruetDeMorgan {P : Type*} (a : ruetLang.Term P) : ruetLang.Term P :=
  Term.func (l := 1) false (fun _ ↦ a)

/-- Ruet's cyclic unary operator constructor in `ruetLang`. -/
def ruetCyclic {P : Type*} (a : ruetLang.Term P) : ruetLang.Term P :=
  Term.func (l := 1) true (fun _ ↦ a)

/-- Binary conjunction constructor in `ruetLang`. -/
def ruetConj {P : Type*} (a b : ruetLang.Term P) : ruetLang.Term P :=
  Term.func (l := 2) false ![a, b]

/-- Binary disjunction constructor in `ruetLang`. -/
def ruetDisj {P : Type*} (a b : ruetLang.Term P) : ruetLang.Term P :=
  Term.func (l := 2) true ![a, b]

/-- Definitional expansion of `ruetDeMorgan`. -/
theorem ruetDeMorgan_def {P : Type*} (a : ruetLang.Term P) :
    ruetDeMorgan a = Term.func (l := 1) false (fun _ ↦ a) := rfl

/-- Definitional expansion of `ruetCyclic`. -/
theorem ruetCyclic_def {P : Type*} (a : ruetLang.Term P) :
    ruetCyclic a = Term.func (l := 1) true (fun _ ↦ a) := rfl

/-- Definitional expansion of `ruetConj`. -/
theorem ruetConj_def {P : Type*} (a b : ruetLang.Term P) :
    ruetConj a b = Term.func (l := 2) false ![a, b] := rfl

/-- Definitional expansion of `ruetDisj`. -/
theorem ruetDisj_def {P : Type*} (a b : ruetLang.Term P) :
    ruetDisj a b = Term.func (l := 2) true ![a, b] := rfl

/-- Substitution distributes through `ruetDeMorgan`. -/
@[simp, grind =]
theorem subst_ruetDeMorgan {P Q : Type*} (σ : P → ruetLang.Term Q) (a : ruetLang.Term P) :
    (ruetDeMorgan a).subst σ = ruetDeMorgan (a.subst σ) := rfl

/-- Substitution distributes through `ruetCyclic`. -/
@[simp, grind =]
theorem subst_ruetCyclic {P Q : Type*} (σ : P → ruetLang.Term Q) (a : ruetLang.Term P) :
    (ruetCyclic a).subst σ = ruetCyclic (a.subst σ) := rfl

/-- Substitution distributes through `ruetConj`. -/
@[simp, grind =]
theorem subst_ruetConj {P Q : Type*} (σ : P → ruetLang.Term Q) (a b : ruetLang.Term P) :
    (ruetConj a b).subst σ = ruetConj (a.subst σ) (b.subst σ) := by
  simp only [ruetConj_def, Term.subst]
  refine congrArg (Term.func (L := ruetLang) (l := 2) (false : ruetLang.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Substitution distributes through `ruetDisj`. -/
@[simp, grind =]
theorem subst_ruetDisj {P Q : Type*} (σ : P → ruetLang.Term Q) (a b : ruetLang.Term P) :
    (ruetDisj a b).subst σ = ruetDisj (a.subst σ) (b.subst σ) := by
  simp only [ruetDisj_def, Term.subst]
  refine congrArg (Term.func (L := ruetLang) (l := 2) (true : ruetLang.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Structural induction principle for formulas `ruetLang.Term P`. -/
@[elab_as_elim]
theorem ruetTerm_ind {P : Type*} {motive : ruetLang.Term P → Prop}
    (var : ∀ p : P, motive (Term.var p))
    (deMorgan : ∀ a : ruetLang.Term P, motive a → motive (ruetDeMorgan a))
    (cyclic : ∀ a : ruetLang.Term P, motive a → motive (ruetCyclic a))
    (conj : ∀ a b : ruetLang.Term P, motive a → motive b → motive (ruetConj a b))
    (disj : ∀ a b : ruetLang.Term P, motive a → motive b → motive (ruetDisj a b))
    (t : ruetLang.Term P) : motive t := by
  induction t with
  | var p => exact var p
  | @func l f ts ih =>
    rcases l with _ | _ | _ | l
    · exact Empty.elim f
    · have hts : ts = fun _ ↦ ts 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hts]
      cases f
      · exact deMorgan (ts 0) (ih 0)
      · exact cyclic (ts 0) (ih 0)
    · have hts : ts = ![ts 0, ts 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hts]
      cases f
      · exact conj (ts 0) (ts 1) (ih 0) (ih 1)
      · exact disj (ts 0) (ts 1) (ih 0) (ih 1)
    · exact Empty.elim f

/-- `ruetLang.Structure` instance on `FDEVal` interpreting Belnap–Dunn De Morgan negation `fdeNeg`,
Ruet's cyclic unary connective `ruetNeg`, `fdeTruthConj`, and `fdeTruthDisj`. -/
instance instStructureFDEValRuetLang : ruetLang.Structure FDEVal where
  funMap {n} f x :=
    match n, f, x with
    | 0, f, _ => Empty.elim f
    | 1, false, x => fdeNeg (x 0)
    | 1, true, x => ruetNeg (x 0)
    | 2, false, x => fdeTruthConj (x 0) (x 1)
    | 2, true, x => fdeTruthDisj (x 0) (x 1)
    | _ + 3, f, _ => Empty.elim f
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the De Morgan negation symbol of `ruetLang` in `FDEVal`. -/
@[simp, grind =]
theorem funMap_ruetDeMorgan (x : Fin 1 → FDEVal) :
    Structure.funMap (L := ruetLang) (M := FDEVal) (n := 1) false x = fdeNeg (x 0) := rfl

/-- Evaluation of the cyclic unary symbol of `ruetLang` in `FDEVal`. -/
@[simp, grind =]
theorem funMap_ruetCyclic (x : Fin 1 → FDEVal) :
    Structure.funMap (L := ruetLang) (M := FDEVal) (n := 1) true x = ruetNeg (x 0) := rfl

/-- Evaluation of the conjunction symbol of `ruetLang` in `FDEVal`. -/
@[simp, grind =]
theorem funMap_ruetConj (x : Fin 2 → FDEVal) :
    Structure.funMap (L := ruetLang) (M := FDEVal) (n := 2) false x = fdeTruthConj (x 0) (x 1) :=
  rfl

/-- Evaluation of the disjunction symbol of `ruetLang` in `FDEVal`. -/
@[simp, grind =]
theorem funMap_ruetDisj (x : Fin 2 → FDEVal) :
    Structure.funMap (L := ruetLang) (M := FDEVal) (n := 2) true x = fdeTruthDisj (x 0) (x 1) :=
  rfl

/-- Realization of `ruetDeMorgan a` under a valuation `v : P → FDEVal`. -/
@[simp, grind =]
theorem realize_ruetDeMorgan {P : Type*} (a : ruetLang.Term P) (v : P → FDEVal) :
    (ruetDeMorgan a).realize v = fdeNeg (a.realize v) := rfl

/-- Realization of `ruetCyclic a` under a valuation `v : P → FDEVal`. -/
@[simp, grind =]
theorem realize_ruetCyclic {P : Type*} (a : ruetLang.Term P) (v : P → FDEVal) :
    (ruetCyclic a).realize v = ruetNeg (a.realize v) := rfl

/-- Realization of `ruetConj a b` under a valuation `v : P → FDEVal`. -/
@[simp, grind =]
theorem realize_ruetConj {P : Type*} (a b : ruetLang.Term P) (v : P → FDEVal) :
    (ruetConj a b).realize v = fdeTruthConj (a.realize v) (b.realize v) := rfl

/-- Realization of `ruetDisj a b` under a valuation `v : P → FDEVal`. -/
@[simp, grind =]
theorem realize_ruetDisj {P : Type*} (a b : ruetLang.Term P) (v : P → FDEVal) :
    (ruetDisj a b).realize v = fdeTruthDisj (a.realize v) (b.realize v) := rfl

/-- Designated truth-value set `{vt, vb}` (`option1Designated`) for Ruet's $\mathbf{dCP}$. -/
def ruetDesignated : Set FDEVal := option1Designated

/-- Definitional expansion of `ruetDesignated`. -/
theorem ruetDesignated_def : ruetDesignated = option1Designated := rfl

/-- Membership characterization for `ruetDesignated`. -/
@[simp, grind =]
theorem mem_ruetDesignated_iff (v : FDEVal) : v ∈ ruetDesignated ↔ v.oneMem :=
  mem_option1Designated_iff v

/-- Four-valued logical matrix for Ruet's system $\mathbf{dCP}$. -/
def ruetMatrix : LogicalMatrix ruetLang FDEVal := ⟨ruetDesignated⟩

/-- Definitional expansion of `ruetMatrix`. -/
theorem ruetMatrix_def : ruetMatrix = ⟨ruetDesignated⟩ := rfl

/-- Designated set of `ruetMatrix`. -/
@[simp, grind =]
theorem ruetMatrix_designated : ruetMatrix.designated = ruetDesignated := rfl

/-- Semantic $\textsc{Set-Fmla}$ consequence relation $\models_{\mathbf{dCP}}$ of `ruetMatrix`. -/
def ruetSemEntails {P : Type*} (Γ : Set (ruetLang.Term P)) (A : ruetLang.Term P) : Prop :=
  ruetMatrix.setFmlaRel P Γ A

/-- Definitional expansion of `ruetSemEntails`. -/
theorem ruetSemEntails_def {P : Type*} (Γ : Set (ruetLang.Term P)) (A : ruetLang.Term P) :
    ruetSemEntails Γ A ↔ ruetMatrix.setFmlaRel P Γ A :=
  Iff.rfl

/-- Valuation characterization of semantic consequence `ruetSemEntails`. -/
@[simp, grind =]
theorem ruetSemEntails_iff {P : Type*} (Γ : Set (ruetLang.Term P)) (A : ruetLang.Term P) :
    ruetSemEntails Γ A ↔
      ∀ v : P → FDEVal, (∀ B ∈ Γ, B.realize v ∈ ruetDesignated) →
        A.realize v ∈ ruetDesignated := by
  simp only [ruetSemEntails_def, LogicalMatrix.setFmlaRel_iff, ruetMatrix_designated]

/-- `ruetSemEntails` is a finitary Tarskian $\textsc{Set-Fmla}$ consequence relation. -/
instance instIsSetFmlaLogicRuetSemEntails {P : Type*} :
    IsSetFmlaLogic (ruetSemEntails (P := P)) :=
  ruetMatrix.isSetFmlaLogic_setFmlaRel

/-- Unary formula in `cnlLang.Term Unit` defining Belnap–Dunn De Morgan negation `fdeNeg` under
`option1Struct`, extracted from functional completeness of `option1Struct`. -/
noncomputable def cnlFdeNegTerm : cnlLang.Term Unit :=
  Classical.choose
    (@IsFunctionallyComplete.isUnaryDefinable cnlLang FDEVal option1Struct
      option1_isFunctionallyComplete fdeNeg)

/-- Specification lemma: `cnlFdeNegTerm` evaluates to `fdeNeg` under `option1Struct`. -/
theorem realize_cnlFdeNegTerm_option1 (a : FDEVal) :
    @Term.realize cnlLang FDEVal option1Struct Unit (fun _ ↦ a) cnlFdeNegTerm = fdeNeg a :=
  Classical.choose_spec
    (@IsFunctionallyComplete.isUnaryDefinable cnlLang FDEVal option1Struct
      option1_isFunctionallyComplete fdeNeg) a

/-- Instantiating `cnlFdeNegTerm` at any `cnlLang.Term P` realizes `fdeNeg` under `option1Struct`.
-/
theorem realize_applyUnary_cnlFdeNegTerm_option1 {P : Type*} (t : cnlLang.Term P)
    (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal option1Struct P v (cnlFdeNegTerm.applyUnary t) =
      fdeNeg (@Term.realize cnlLang FDEVal option1Struct P v t) := by
  let _ : cnlLang.Structure FDEVal := option1Struct
  rw [Term.realize_applyUnary]
  exact realize_cnlFdeNegTerm_option1 _

/-- Dunn truth condition for the internal De Morgan negation `cnlFdeNegTerm` under `option1Struct`.
-/
theorem oneMem_realize_cnlFdeNegTerm_option1_iff {P : Type*} (t : cnlLang.Term P)
    (v : P → FDEVal) :
    (@Term.realize cnlLang FDEVal option1Struct P v (cnlFdeNegTerm.applyUnary t)).oneMem ↔
      (@Term.realize cnlLang FDEVal option1Struct P v t).zeroMem := by
  rw [realize_applyUnary_cnlFdeNegTerm_option1, oneMem_fdeNeg_iff]

/-- Dunn falsity condition for the internal De Morgan negation `cnlFdeNegTerm` under
`option1Struct`. -/
theorem zeroMem_realize_cnlFdeNegTerm_option1_iff {P : Type*} (t : cnlLang.Term P)
    (v : P → FDEVal) :
    (@Term.realize cnlLang FDEVal option1Struct P v (cnlFdeNegTerm.applyUnary t)).zeroMem ↔
      (@Term.realize cnlLang FDEVal option1Struct P v t).oneMem := by
  rw [realize_applyUnary_cnlFdeNegTerm_option1, zeroMem_fdeNeg_iff]

/-- Syntactic translation from `cnlLang.Term P` to `ruetLang.Term P`, viewing `cnlLang` as a
fragment of `ruetLang`. -/
def cnlToRuet {P : Type*} : cnlLang.Term P → ruetLang.Term P
  | .var p => Term.var p
  | .func (l := 1) () ts => ruetCyclic (cnlToRuet (ts 0))
  | .func (l := 2) false ts => ruetConj (cnlToRuet (ts 0)) (cnlToRuet (ts 1))
  | .func (l := 2) true ts => ruetDisj (cnlToRuet (ts 0)) (cnlToRuet (ts 1))
  | .func (l := 0) f _ => Empty.elim f
  | .func (l := _ + 3) f _ => Empty.elim f

/-- `cnlToRuet` maps variables identically. -/
@[simp, grind =]
theorem cnlToRuet_var {P : Type*} (p : P) :
    cnlToRuet (Term.var p : cnlLang.Term P) = Term.var p := rfl

/-- `cnlToRuet` translates `cnlNeg` to `ruetCyclic`. -/
@[simp, grind =]
theorem cnlToRuet_cnlNeg {P : Type*} (a : cnlLang.Term P) :
    cnlToRuet (cnlNeg a) = ruetCyclic (cnlToRuet a) := by
  rw [cnlNeg_def]; rfl

/-- `cnlToRuet` translates `cnlConj` to `ruetConj`. -/
@[simp, grind =]
theorem cnlToRuet_cnlConj {P : Type*} (a b : cnlLang.Term P) :
    cnlToRuet (cnlConj a b) = ruetConj (cnlToRuet a) (cnlToRuet b) := by
  rw [cnlConj_def]; rfl

/-- `cnlToRuet` translates `cnlDisj` to `ruetDisj`. -/
@[simp, grind =]
theorem cnlToRuet_cnlDisj {P : Type*} (a b : cnlLang.Term P) :
    cnlToRuet (cnlDisj a b) = ruetDisj (cnlToRuet a) (cnlToRuet b) := by
  rw [cnlDisj_def]; rfl

/-- `cnlToRuet` commutes with substitution. -/
@[simp, grind =]
theorem subst_cnlToRuet {P Q : Type*} (σ : P → cnlLang.Term Q) (a : cnlLang.Term P) :
    cnlToRuet (a.subst σ) = (cnlToRuet a).subst (fun p ↦ cnlToRuet (σ p)) := by
  induction a using cnlTerm_ind with
  | var p => rfl
  | neg a ih => simp [ih]
  | conj a b iha ihb => simp [iha, ihb]
  | disj a b iha ihb => simp [iha, ihb]

/-- Syntactic translation from `ruetLang.Term P` to `cnlLang.Term P`, translating `ruetDeMorgan`
using `cnlFdeNegTerm` and the remaining connectives directly. -/
noncomputable def ruetToCnl {P : Type*} : ruetLang.Term P → cnlLang.Term P
  | .var p => Term.var p
  | .func (l := 1) false ts => cnlFdeNegTerm.applyUnary (ruetToCnl (ts 0))
  | .func (l := 1) true ts => cnlNeg (ruetToCnl (ts 0))
  | .func (l := 2) false ts => cnlConj (ruetToCnl (ts 0)) (ruetToCnl (ts 1))
  | .func (l := 2) true ts => cnlDisj (ruetToCnl (ts 0)) (ruetToCnl (ts 1))
  | .func (l := 0) f _ => Empty.elim f
  | .func (l := _ + 3) f _ => Empty.elim f

/-- `ruetToCnl` maps variables identically. -/
@[simp, grind =]
theorem ruetToCnl_var {P : Type*} (p : P) :
    ruetToCnl (Term.var p : ruetLang.Term P) = Term.var p := rfl

/-- `ruetToCnl` translates `ruetDeMorgan` to `cnlFdeNegTerm.applyUnary`. -/
@[simp, grind =]
theorem ruetToCnl_ruetDeMorgan {P : Type*} (a : ruetLang.Term P) :
    ruetToCnl (ruetDeMorgan a) = cnlFdeNegTerm.applyUnary (ruetToCnl a) := by
  rw [ruetDeMorgan_def]; rfl

/-- `ruetToCnl` translates `ruetCyclic` to `cnlNeg`. -/
@[simp, grind =]
theorem ruetToCnl_ruetCyclic {P : Type*} (a : ruetLang.Term P) :
    ruetToCnl (ruetCyclic a) = cnlNeg (ruetToCnl a) := by
  rw [ruetCyclic_def]; rfl

/-- `ruetToCnl` translates `ruetConj` to `cnlConj`. -/
@[simp, grind =]
theorem ruetToCnl_ruetConj {P : Type*} (a b : ruetLang.Term P) :
    ruetToCnl (ruetConj a b) = cnlConj (ruetToCnl a) (ruetToCnl b) := by
  rw [ruetConj_def]; rfl

/-- `ruetToCnl` translates `ruetDisj` to `cnlDisj`. -/
@[simp, grind =]
theorem ruetToCnl_ruetDisj {P : Type*} (a b : ruetLang.Term P) :
    ruetToCnl (ruetDisj a b) = cnlDisj (ruetToCnl a) (ruetToCnl b) := by
  rw [ruetDisj_def]; rfl

/-- `ruetToCnl` commutes with substitution. -/
@[simp, grind =]
theorem subst_ruetToCnl {P Q : Type*} (σ : P → ruetLang.Term Q) (a : ruetLang.Term P) :
    ruetToCnl (a.subst σ) = (ruetToCnl a).subst (fun p ↦ ruetToCnl (σ p)) := by
  induction a using ruetTerm_ind with
  | var p => rfl
  | deMorgan a ih => simp [ih]
  | cyclic a ih => simp [ih]
  | conj a b iha ihb => simp [iha, ihb]
  | disj a b iha ihb => simp [iha, ihb]

/-- Semantic preservation for `cnlToRuet` between `option1Struct` and `ruetLang.Structure FDEVal`.
-/
theorem realize_cnlToRuet {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    (cnlToRuet A).realize v = @Term.realize cnlLang FDEVal option1Struct P v A := by
  induction A using cnlTerm_ind with
  | var p => rfl
  | neg a ih =>
    rw [cnlToRuet_cnlNeg, realize_ruetCyclic, ih, option1Struct_def, realize_cnlNeg_of,
      ← option1Struct_def]
  | conj a b iha ihb =>
    rw [cnlToRuet_cnlConj, realize_ruetConj, iha, ihb, option1Struct_def, realize_cnlConj_of,
      ← option1Struct_def]
  | disj a b iha ihb =>
    rw [cnlToRuet_cnlDisj, realize_ruetDisj, iha, ihb, option1Struct_def, realize_cnlDisj_of,
      ← option1Struct_def]

/-- Semantic preservation for `ruetToCnl` between `ruetLang.Structure FDEVal` and `option1Struct`.
-/
theorem realize_ruetToCnl_option1 {P : Type*} (A : ruetLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal option1Struct P v (ruetToCnl A) = A.realize v := by
  induction A using ruetTerm_ind with
  | var p => rfl
  | deMorgan a ih =>
    rw [ruetToCnl_ruetDeMorgan, realize_applyUnary_cnlFdeNegTerm_option1, ih, realize_ruetDeMorgan]
  | cyclic a ih =>
    rw [ruetToCnl_ruetCyclic, option1Struct_def, realize_cnlNeg_of, ← option1Struct_def, ih,
      realize_ruetCyclic]
  | conj a b iha ihb =>
    rw [ruetToCnl_ruetConj, option1Struct_def, realize_cnlConj_of, ← option1Struct_def, iha, ihb,
      realize_ruetConj]
  | disj a b iha ihb =>
    rw [ruetToCnl_ruetDisj, option1Struct_def, realize_cnlDisj_of, ← option1Struct_def, iha, ihb,
      realize_ruetDisj]

/-- Semantic round-trip invariance for `ruetToCnl ∘ cnlToRuet` under `option1Struct`. -/
theorem realize_ruetToCnl_cnlToRuet_option1 {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal option1Struct P v (ruetToCnl (cnlToRuet A)) =
      @Term.realize cnlLang FDEVal option1Struct P v A :=
  (realize_ruetToCnl_option1 (cnlToRuet A) v).trans (realize_cnlToRuet A v)

/-- Semantic round-trip invariance for `ruetToCnl ∘ cnlToRuet` directly on `Val4`. -/
theorem realize_ruetToCnl_cnlToRuet_val4 {P : Type*} (A : cnlLang.Term P) (v : P → Val4) :
    (ruetToCnl (cnlToRuet A)).realize v = A.realize v := by
  let _ : cnlLang.Structure FDEVal := option1Struct
  apply option1Equiv.injective
  rw [← HomClass.realize_term option1Equiv, ← HomClass.realize_term option1Equiv]
  exact realize_ruetToCnl_cnlToRuet_option1 A (option1Equiv ∘ v)

/-- Semantic round-trip invariance for `cnlToRuet ∘ ruetToCnl` in `ruetLang.Structure FDEVal`. -/
theorem realize_cnlToRuet_ruetToCnl {P : Type*} (A : ruetLang.Term P) (v : P → FDEVal) :
    (cnlToRuet (ruetToCnl A)).realize v = A.realize v :=
  (realize_cnlToRuet (ruetToCnl A) v).trans (realize_ruetToCnl_option1 A v)

private theorem cnlSemEntails_iff_option1 {P : Type*} (Γ : Set (cnlLang.Term P))
    (A : cnlLang.Term P) :
    cnlSemEntails Γ A ↔
      ∀ v : P → FDEVal,
        (∀ B ∈ Γ, @Term.realize cnlLang FDEVal option1Struct P v B ∈ option1Designated) →
        @Term.realize cnlLang FDEVal option1Struct P v A ∈ option1Designated := by
  have hrel := congrFun (congrFun (option1Matrix_setFmlaRel_eq P) Γ) A
  rw [cnlSemEntails_def, ← hrel,
    @LogicalMatrix.setFmlaRel_iff cnlLang FDEVal option1Struct _ P option1Matrix,
    option1Matrix_designated]

/-- Consequence preservation and reflection from $\mathrm{CNL}^2_4$ to Ruet's $\mathbf{dCP}$.
-/
theorem cnlSemEntails_iff_ruetSemEntails {P : Type*} (Γ : Set (cnlLang.Term P))
    (A : cnlLang.Term P) :
    cnlSemEntails Γ A ↔ ruetSemEntails (cnlToRuet '' Γ) (cnlToRuet A) := by
  rw [cnlSemEntails_iff_option1, ruetSemEntails_iff, ruetDesignated_def]
  constructor
  · intro h v hv
    rw [realize_cnlToRuet]
    exact h v fun B hB ↦ by
      rw [← realize_cnlToRuet B v]
      exact hv (cnlToRuet B) ⟨B, hB, rfl⟩
  · intro h v hv
    rw [← realize_cnlToRuet A v]
    refine h v ?_
    rintro _ ⟨B, hB, rfl⟩
    rw [realize_cnlToRuet]
    exact hv B hB

/-- Consequence preservation and reflection from Ruet's $\mathbf{dCP}$ to $\mathrm{CNL}^2_4$.
-/
theorem ruetSemEntails_iff_cnlSemEntails {P : Type*} (Γ : Set (ruetLang.Term P))
    (A : ruetLang.Term P) :
    ruetSemEntails Γ A ↔ cnlSemEntails (ruetToCnl '' Γ) (ruetToCnl A) := by
  rw [ruetSemEntails_iff, cnlSemEntails_iff_option1, ruetDesignated_def]
  constructor
  · intro h v hv
    rw [realize_ruetToCnl_option1]
    exact h v fun B hB ↦ by
      rw [← realize_ruetToCnl_option1 B v]
      exact hv (ruetToCnl B) ⟨B, hB, rfl⟩
  · intro h v hv
    rw [← realize_ruetToCnl_option1 A v]
    refine h v ?_
    rintro _ ⟨B, hB, rfl⟩
    rw [realize_ruetToCnl_option1]
    exact hv B hB

/-- Equivalence between `NDeriv` derivability in $\mathrm{CNL}^2_4$ and semantic consequence in
Ruet's $\mathbf{dCP}$. -/
theorem nDeriv_iff_ruetSemEntails {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    NDeriv Γ A ↔ ruetSemEntails (cnlToRuet '' Γ) (cnlToRuet A) :=
  (nDeriv_iff_cnlSemEntails Γ A).trans (cnlSemEntails_iff_ruetSemEntails Γ A)

/-- Equivalence between semantic consequence in Ruet's $\mathbf{dCP}$ and translated `NDeriv`
derivability in $\mathrm{CNL}^2_4$. -/
theorem ruetSemEntails_iff_nDeriv {P : Type*} (Γ : Set (ruetLang.Term P)) (A : ruetLang.Term P) :
    ruetSemEntails Γ A ↔ NDeriv (ruetToCnl '' Γ) (ruetToCnl A) :=
  (ruetSemEntails_iff_cnlSemEntails Γ A).trans (nDeriv_iff_cnlSemEntails _ _).symm

/-- Round-trip interderivability in `NDeriv`: `A ⊢ ruetToCnl (cnlToRuet A)`. -/
theorem nDeriv_roundtrip_left {P : Type*} (A : cnlLang.Term P) :
    NDeriv {A} (ruetToCnl (cnlToRuet A)) := by
  rw [nDeriv_iff_cnlSemEntails, cnlSemEntails_iff]
  intro v hv
  rw [realize_ruetToCnl_cnlToRuet_val4]
  exact hv A (Set.mem_singleton A)

/-- Round-trip interderivability in `NDeriv`: `ruetToCnl (cnlToRuet A) ⊢ A`. -/
theorem nDeriv_roundtrip_right {P : Type*} (A : cnlLang.Term P) :
    NDeriv {ruetToCnl (cnlToRuet A)} A := by
  rw [nDeriv_iff_cnlSemEntails, cnlSemEntails_iff]
  intro v hv
  have h := hv _ (Set.mem_singleton _)
  rwa [realize_ruetToCnl_cnlToRuet_val4] at h

/-- Round-trip semantic equivalence in `ruetSemEntails`: `A ⊨ cnlToRuet (ruetToCnl A)`. -/
theorem ruetSemEntails_roundtrip_left {P : Type*} (A : ruetLang.Term P) :
    ruetSemEntails {A} (cnlToRuet (ruetToCnl A)) := by
  rw [ruetSemEntails_iff]
  intro v hv
  rw [realize_cnlToRuet_ruetToCnl]
  exact hv A (Set.mem_singleton A)

/-- Round-trip semantic equivalence in `ruetSemEntails`: `cnlToRuet (ruetToCnl A) ⊨ A`. -/
theorem ruetSemEntails_roundtrip_right {P : Type*} (A : ruetLang.Term P) :
    ruetSemEntails {cnlToRuet (ruetToCnl A)} A := by
  rw [ruetSemEntails_iff]
  intro v hv
  have h := hv _ (Set.mem_singleton _)
  rwa [realize_cnlToRuet_ruetToCnl] at h

/-- The underlying algebra `(ruetLang, FDEVal)` of Ruet's $\mathbf{dCP}$ is functionally complete.
-/
theorem ruetAlgebra_isFunctionallyComplete : IsFunctionallyComplete ruetLang FDEVal := by
  intro m hm f
  obtain ⟨t, ht⟩ := option1_isFunctionallyComplete m hm f
  exact ⟨cnlToRuet t, fun v ↦ (realize_cnlToRuet t v).trans (ht v)⟩

/-- Ruet's logical matrix `ruetMatrix` is functionally complete. -/
theorem ruetMatrix_isFunctionallyComplete : ruetMatrix.IsFunctionallyComplete :=
  (ruetMatrix.isFunctionallyComplete_def).mpr ruetAlgebra_isFunctionallyComplete

end RuetEquivalence

end Papers.arxiv_2501_00500
