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

public import Papers.arxiv_2501_00500.Basic
import Mathlib.Order.Zorn

/-!
# Natural Deduction Calculus, Soundness, and Completeness for $\mathrm{CNL}^2_4$

This module formalizes the natural deduction calculus $\mathcal{R}_{\mathbf{CNL}^2_4}$, its
soundness and completeness with respect to the four-valued matrix `cnlMatrix`, and syntactic
corollaries for Grigoriev and Zaitsev's logic $\mathrm{CNL}^2_4$, following Section 3.1 and the
Appendix of Omori and Arenhart (`arXiv:2501.00500`):

1. **Natural deduction calculus**: the inductive derivation relation `NDeriv`, the explicit
   finite-subset formulation `nProvable`, structural rules (`NDeriv.mono`, `NDeriv.finitary`,
   `NDeriv.cut`, `NDeriv.cut_one`, `NDeriv.subst`), equivalence `nProvable_iff_nDeriv`, and the
   Tarskian $\textsc{Set-Fmla}$ logic instance `instIsSetFmlaLogicNDeriv`.
2. **Soundness**: semantic soundness `nDeriv_sound` and `nProvable_sound` with respect to
   `cnlSemEntails`.
3. **Theories, prime theories, and Lindenbaum's lemma**: `IsTheory`, `IsPrime`, `IsPrimeTheory`,
   and the Zorn extension lemma `exists_primeTheory_superset_not_nDeriv`.
4. **Canonical valuation and truth lemma**: `canonicalInterp`, the counterexample
   `not_canonicalValuation_trivialTheory` to the unguarded prime-theory claim, and the sharp
   repaired truth lemma `canonicalValuation_iff_of_consistent` assuming consistency
   `∃ C, ¬ NDeriv Σ C`.
5. **Completeness and syntactic inferences**: strong completeness `nDeriv_complete`, exact
   equivalence `nDeriv_iff_cnlSemEntails`, relation equality `nDeriv_eq_cnlMatrix_setFmlaRel`,
   non-triviality `not_nDeriv_empty_var`, and syntactic validity/invalidity corollaries.

## Main declarations

- `Papers.arxiv_2501_00500.NDeriv`, `Papers.arxiv_2501_00500.nProvable`,
  `Papers.arxiv_2501_00500.nProvable_iff_nDeriv`,
  `Papers.arxiv_2501_00500.instIsSetFmlaLogicNDeriv`.
- `Papers.arxiv_2501_00500.nDeriv_sound`, `Papers.arxiv_2501_00500.nProvable_sound`.
- `Papers.arxiv_2501_00500.IsTheory`, `Papers.arxiv_2501_00500.IsPrime`,
  `Papers.arxiv_2501_00500.IsPrimeTheory`,
  `Papers.arxiv_2501_00500.exists_primeTheory_superset_not_nDeriv`.
- `Papers.arxiv_2501_00500.canonicalInterp`,
  `Papers.arxiv_2501_00500.trivialTheory_isPrimeTheory`,
  `Papers.arxiv_2501_00500.not_canonicalValuation_trivialTheory`,
  `Papers.arxiv_2501_00500.canonicalValuation_iff_of_consistent`,
  `Papers.arxiv_2501_00500.realize_canonicalInterp_mem_cnlDesignated_iff`.
- `Papers.arxiv_2501_00500.nDeriv_complete`,
  `Papers.arxiv_2501_00500.nDeriv_iff_cnlSemEntails`,
  `Papers.arxiv_2501_00500.nDeriv_eq_cnlMatrix_setFmlaRel`,
  `Papers.arxiv_2501_00500.not_nDeriv_empty_var`.

## Source correspondence

- `final_paper19_.tex` (`arXiv:2501.00500`):
  - Section 3.1: natural deduction calculus $\mathcal{R}_{\mathbf{CNL}^2_4}$ and $\vdash$,
    Soundness theorem, theory and prime theory definitions, Lindenbaum's lemma, canonical valuation,
    truth lemma, and Completeness theorem.
  - Appendix: inductive proof of `\label{lem:canonical-valuation1}`.

## Formalization Notes

- In `final_paper19_.tex` (`arXiv:2501.00500`), Lemma 2
  (`\label{lem:canonical-valuation1}`, Section 3.1) states the truth equivalence for the canonical
  valuation $v_\Sigma$ assuming only that $\Sigma$ is a prime theory, omitting the hypothesis that
  $\Sigma$ is consistent (non-trivial, i.e., $\exists C,\, \Sigma \not\vdash C$). Under the paper's
  definition of prime theory, the trivial set $\Sigma = \mathsf{Form}$ (`Set.univ`) is a prime
  theory (`trivialTheory_isPrimeTheory`), yet $v_\Sigma(p) = \mathbf{1}$ for all $p$ and hence
  $v_\Sigma(\mathord{\sim} p) = \mathbf{i} \neq \mathbf{1}$ even though both
  $\Sigma \vdash \mathord{\sim} p$ and $\Sigma \vdash \mathord{\sim}\mathord{\sim} p$
  (`not_canonicalValuation_trivialTheory`). In the Appendix proof, the
  $(\mathord{\sim}\mathord{\sim} 1)$ direction from $\Sigma \vdash \mathord{\sim} B$ and
  $\Sigma \vdash \mathord{\sim}\mathord{\sim} B$ to $\Sigma \not\vdash B$ likewise requires
  non-triviality of $\Sigma$. Adding `∃ C, ¬ NDeriv Γ C` yields the sharp repaired statement
  `canonicalValuation_iff_of_consistent`, and Completeness (`nDeriv_complete`) still follows because
  Lindenbaum's lemma supplies a prime theory with `¬ NDeriv Δ A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2501_00500

/-! ### Natural Deduction Calculus -/

section NaturalDeduction

/-- Natural deduction derivability `NDeriv Γ A` ($\Gamma \vdash A$) in the calculus
$\mathcal{R}_{\mathrm{CNL}^2_4}$ over `cnlLang.Term P`. -/
inductive NDeriv {P : Type*} : Set (cnlLang.Term P) → cnlLang.Term P → Prop
  /-- Hypothesis rule: any assumption `A ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P} : A ∈ Γ → NDeriv Γ A
  /-- Conjunction introduction: from `A` and `B`, infer `A ∧ B`. -/
  | conjIntro {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ A → NDeriv Γ B → NDeriv Γ (cnlConj A B)
  /-- Left conjunction elimination: from `A ∧ B`, infer `A`. -/
  | conjElimLeft {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlConj A B) → NDeriv Γ A
  /-- Right conjunction elimination: from `A ∧ B`, infer `B`. -/
  | conjElimRight {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlConj A B) → NDeriv Γ B
  /-- Left disjunction introduction: from `A`, infer `A ∨ B`. -/
  | disjIntroLeft {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ A → NDeriv Γ (cnlDisj A B)
  /-- Right disjunction introduction: from `B`, infer `A ∨ B`. -/
  | disjIntroRight {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ B → NDeriv Γ (cnlDisj A B)
  /-- Disjunction elimination: from `A ∨ B`, `Γ, A ⊢ C`, and `Γ, B ⊢ C`, infer `C`. -/
  | disjElim {Γ : Set (cnlLang.Term P)} {A B C : cnlLang.Term P} :
      NDeriv Γ (cnlDisj A B) → NDeriv (insert A Γ) C → NDeriv (insert B Γ) C → NDeriv Γ C
  /-- Double-negation explosion rule: from `A` and `~~A`, infer any formula `B`. -/
  | dneExpl {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ A → NDeriv Γ (cnlNeg (cnlNeg A)) → NDeriv Γ B
  /-- Double-negation excluded middle axiom: infer `A ∨ ~~A` from any premises. -/
  | lemDouble {Γ : Set (cnlLang.Term P)} (A : cnlLang.Term P) :
      NDeriv Γ (cnlDisj A (cnlNeg (cnlNeg A)))
  /-- Negated conjunction introduction: from `~A` and `~B`, infer `~(A ∧ B)`. -/
  | negConjIntro {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlNeg A) → NDeriv Γ (cnlNeg B) → NDeriv Γ (cnlNeg (cnlConj A B))
  /-- Left negated conjunction elimination: from `~(A ∧ B)`, infer `~A`. -/
  | negConjElimLeft {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlNeg (cnlConj A B)) → NDeriv Γ (cnlNeg A)
  /-- Right negated conjunction elimination: from `~(A ∧ B)`, infer `~B`. -/
  | negConjElimRight {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlNeg (cnlConj A B)) → NDeriv Γ (cnlNeg B)
  /-- Left negated disjunction introduction: from `~A`, infer `~(A ∨ B)`. -/
  | negDisjIntroLeft {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlNeg A) → NDeriv Γ (cnlNeg (cnlDisj A B))
  /-- Right negated disjunction introduction: from `~B`, infer `~(A ∨ B)`. -/
  | negDisjIntroRight {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P} :
      NDeriv Γ (cnlNeg B) → NDeriv Γ (cnlNeg (cnlDisj A B))
  /-- Negated disjunction elimination: from `~(A ∨ B)`, `Γ, ~A ⊢ C`, and `Γ, ~B ⊢ C`, infer `C`. -/
  | negDisjElim {Γ : Set (cnlLang.Term P)} {A B C : cnlLang.Term P} :
      NDeriv Γ (cnlNeg (cnlDisj A B)) → NDeriv (insert (cnlNeg A) Γ) C →
        NDeriv (insert (cnlNeg B) Γ) C → NDeriv Γ C

/-- Finite-premise provability `nProvable Γ A`: there exists a finite subset `Γ₀ ⊆ Γ` from which
`A` is derivable in `NDeriv`. -/
def nProvable {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) : Prop :=
  ∃ Γ₀ : Finset (cnlLang.Term P), ↑Γ₀ ⊆ Γ ∧ NDeriv (↑Γ₀) A

/-- Definitional expansion of `nProvable`. -/
theorem nProvable_def {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    nProvable Γ A ↔ ∃ Γ₀ : Finset (cnlLang.Term P), ↑Γ₀ ⊆ Γ ∧ NDeriv (↑Γ₀) A :=
  Iff.rfl

/-- Characterization of `nProvable` via finite premise subsets. -/
@[simp, grind =]
theorem nProvable_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    nProvable Γ A ↔ ∃ Γ₀ : Finset (cnlLang.Term P), ↑Γ₀ ⊆ Γ ∧ NDeriv (↑Γ₀) A :=
  Iff.rfl

/-- Monotonicity of natural deduction derivability `NDeriv`. -/
theorem NDeriv.mono {P : Type*} {Γ Δ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hd : NDeriv Γ A) (hsub : Γ ⊆ Δ) : NDeriv Δ A := by
  induction hd generalizing Δ with
  | hyp h => exact .hyp (hsub h)
  | conjIntro _ _ ih1 ih2 => exact .conjIntro (ih1 hsub) (ih2 hsub)
  | conjElimLeft _ ih => exact .conjElimLeft (ih hsub)
  | conjElimRight _ ih => exact .conjElimRight (ih hsub)
  | disjIntroLeft _ ih => exact .disjIntroLeft (ih hsub)
  | disjIntroRight _ ih => exact .disjIntroRight (ih hsub)
  | disjElim _ _ _ ih0 ih1 ih2 =>
    exact .disjElim (ih0 hsub) (ih1 (Set.insert_subset_insert hsub))
      (ih2 (Set.insert_subset_insert hsub))
  | dneExpl _ _ ih1 ih2 => exact .dneExpl (ih1 hsub) (ih2 hsub)
  | lemDouble A₁ => exact .lemDouble A₁
  | negConjIntro _ _ ih1 ih2 => exact .negConjIntro (ih1 hsub) (ih2 hsub)
  | negConjElimLeft _ ih => exact .negConjElimLeft (ih hsub)
  | negConjElimRight _ ih => exact .negConjElimRight (ih hsub)
  | negDisjIntroLeft _ ih => exact .negDisjIntroLeft (ih hsub)
  | negDisjIntroRight _ ih => exact .negDisjIntroRight (ih hsub)
  | negDisjElim _ _ _ ih0 ih1 ih2 =>
    exact .negDisjElim (ih0 hsub) (ih1 (Set.insert_subset_insert hsub))
      (ih2 (Set.insert_subset_insert hsub))

private theorem coe_erase_subset_of_coe_subset_insert {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} {Γ : Set α} (h : (↑s : Set α) ⊆ insert a Γ) :
    (↑(s.erase a) : Set α) ⊆ Γ := by
  intro x hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx
  rcases Set.mem_insert_iff.mp (h hx.2) with rfl | hxΓ
  · exact absurd rfl hx.1
  · exact hxΓ

private theorem coe_subset_insert_erase {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} {Γ : Set α} (hsub : (↑(s.erase a) : Set α) ⊆ Γ) :
    (↑s : Set α) ⊆ insert a Γ := by
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem a (hsub (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxa, hx⟩)))

/-- Finitariness of natural deduction derivability `NDeriv`. -/
theorem NDeriv.finitary {P : Type*} {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hd : NDeriv Γ A) : ∃ Γ₀ : Finset (cnlLang.Term P), ↑Γ₀ ⊆ Γ ∧ NDeriv (↑Γ₀) A := by
  classical
  induction hd with
  | @hyp _ A h =>
    exact ⟨{A}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using h,
      .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self A))⟩
  | conjIntro _ _ ih1 ih2 =>
    rcases ih1 with ⟨Γ₁, h1, hd1⟩
    rcases ih2 with ⟨Γ₂, h2, hd2⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .conjIntro (hd1.mono ?_) (hd2.mono ?_)⟩
    · rw [Finset.coe_union]
      exact Set.union_subset h1 h2
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  | conjElimLeft _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .conjElimLeft hd0⟩
  | conjElimRight _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .conjElimRight hd0⟩
  | disjIntroLeft _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .disjIntroLeft hd0⟩
  | disjIntroRight _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .disjIntroRight hd0⟩
  | @disjElim _ A₁ B₁ _ _ _ _ ih0 ih1 ih2 =>
    rcases ih0 with ⟨Γ₀, h0, hd0⟩
    rcases ih1 with ⟨Γ₁, h1, hd1⟩
    rcases ih2 with ⟨Γ₂, h2, hd2⟩
    let Δ : Finset (cnlLang.Term P) := Γ₀ ∪ (Γ₁.erase A₁ ∪ Γ₂.erase B₁)
    refine ⟨Δ, ?_, .disjElim (hd0.mono ?_) (hd1.mono ?_) (hd2.mono ?_)⟩
    · simp only [Δ, Finset.coe_union]
      exact Set.union_subset h0
        (Set.union_subset (coe_erase_subset_of_coe_subset_insert h1)
          (coe_erase_subset_of_coe_subset_insert h2))
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact coe_subset_insert_erase (Finset.coe_subset.mpr
        (Finset.subset_union_left.trans Finset.subset_union_right))
    · exact coe_subset_insert_erase (Finset.coe_subset.mpr
        (Finset.subset_union_right.trans Finset.subset_union_right))
  | dneExpl _ _ ih1 ih2 =>
    rcases ih1 with ⟨Γ₁, h1, hd1⟩
    rcases ih2 with ⟨Γ₂, h2, hd2⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .dneExpl (hd1.mono ?_) (hd2.mono ?_)⟩
    · rw [Finset.coe_union]
      exact Set.union_subset h1 h2
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  | lemDouble A₁ =>
    exact ⟨∅, by simp only [Finset.coe_empty, Set.empty_subset], .lemDouble A₁⟩
  | negConjIntro _ _ ih1 ih2 =>
    rcases ih1 with ⟨Γ₁, h1, hd1⟩
    rcases ih2 with ⟨Γ₂, h2, hd2⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .negConjIntro (hd1.mono ?_) (hd2.mono ?_)⟩
    · rw [Finset.coe_union]
      exact Set.union_subset h1 h2
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  | negConjElimLeft _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .negConjElimLeft hd0⟩
  | negConjElimRight _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .negConjElimRight hd0⟩
  | negDisjIntroLeft _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .negDisjIntroLeft hd0⟩
  | negDisjIntroRight _ ih =>
    rcases ih with ⟨Γ₀, h0, hd0⟩
    exact ⟨Γ₀, h0, .negDisjIntroRight hd0⟩
  | @negDisjElim _ A₁ B₁ _ _ _ _ ih0 ih1 ih2 =>
    rcases ih0 with ⟨Γ₀, h0, hd0⟩
    rcases ih1 with ⟨Γ₁, h1, hd1⟩
    rcases ih2 with ⟨Γ₂, h2, hd2⟩
    let Δ : Finset (cnlLang.Term P) := Γ₀ ∪ (Γ₁.erase (cnlNeg A₁) ∪ Γ₂.erase (cnlNeg B₁))
    refine ⟨Δ, ?_, .negDisjElim (hd0.mono ?_) (hd1.mono ?_) (hd2.mono ?_)⟩
    · simp only [Δ, Finset.coe_union]
      exact Set.union_subset h0
        (Set.union_subset (coe_erase_subset_of_coe_subset_insert h1)
          (coe_erase_subset_of_coe_subset_insert h2))
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact coe_subset_insert_erase (Finset.coe_subset.mpr
        (Finset.subset_union_left.trans Finset.subset_union_right))
    · exact coe_subset_insert_erase (Finset.coe_subset.mpr
        (Finset.subset_union_right.trans Finset.subset_union_right))

/-- Equivalence between finite-premise provability `nProvable` and `NDeriv`. -/
theorem nProvable_iff_nDeriv {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    nProvable Γ A ↔ NDeriv Γ A :=
  ⟨fun ⟨_, hsub, hd⟩ ↦ hd.mono hsub, fun hd ↦ hd.finitary⟩

/-- General Cut (transitivity) for `NDeriv`. -/
theorem NDeriv.cut {P : Type*} {Γ Δ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hd : NDeriv Δ A) (hΓ : ∀ B ∈ Δ, NDeriv Γ B) : NDeriv Γ A := by
  induction hd generalizing Γ with
  | hyp h => exact hΓ _ h
  | conjIntro _ _ ih1 ih2 => exact .conjIntro (ih1 hΓ) (ih2 hΓ)
  | conjElimLeft _ ih => exact .conjElimLeft (ih hΓ)
  | conjElimRight _ ih => exact .conjElimRight (ih hΓ)
  | disjIntroLeft _ ih => exact .disjIntroLeft (ih hΓ)
  | disjIntroRight _ ih => exact .disjIntroRight (ih hΓ)
  | @disjElim _ A₁ B₁ _ _ _ _ ih0 ih1 ih2 =>
    refine .disjElim (ih0 hΓ) (ih1 fun X hX ↦ ?_) (ih2 fun X hX ↦ ?_)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)
  | dneExpl _ _ ih1 ih2 => exact .dneExpl (ih1 hΓ) (ih2 hΓ)
  | lemDouble A₁ => exact .lemDouble A₁
  | negConjIntro _ _ ih1 ih2 => exact .negConjIntro (ih1 hΓ) (ih2 hΓ)
  | negConjElimLeft _ ih => exact .negConjElimLeft (ih hΓ)
  | negConjElimRight _ ih => exact .negConjElimRight (ih hΓ)
  | negDisjIntroLeft _ ih => exact .negDisjIntroLeft (ih hΓ)
  | negDisjIntroRight _ ih => exact .negDisjIntroRight (ih hΓ)
  | @negDisjElim _ A₁ B₁ _ _ _ _ ih0 ih1 ih2 =>
    refine .negDisjElim (ih0 hΓ) (ih1 fun X hX ↦ ?_) (ih2 fun X hX ↦ ?_)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)
    · rcases Set.mem_insert_iff.mp hX with rfl | hXΔ
      · exact .hyp (Set.mem_insert _ _)
      · exact (hΓ X hXΔ).mono (Set.subset_insert _ _)

/-- Single-formula Cut for `NDeriv`. -/
theorem NDeriv.cut_one {P : Type*} {Γ : Set (cnlLang.Term P)} {A B : cnlLang.Term P}
    (hA : NDeriv Γ A) (hB : NDeriv (insert A Γ) B) : NDeriv Γ B :=
  hB.cut fun C hC ↦ by
    rcases Set.mem_insert_iff.mp hC with rfl | hCΓ
    · exact hA
    · exact .hyp hCΓ

/-- Substitution-invariance for `NDeriv`. -/
theorem NDeriv.subst {P Q : Type*} {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hd : NDeriv Γ A) (σ : P → cnlLang.Term Q) :
    NDeriv ((fun B ↦ B.subst σ) '' Γ) (A.subst σ) := by
  induction hd with
  | hyp h => exact .hyp ⟨_, h, rfl⟩
  | conjIntro _ _ ih1 ih2 =>
    rw [subst_cnlConj]
    exact .conjIntro ih1 ih2
  | conjElimLeft _ ih =>
    rw [subst_cnlConj] at ih
    exact .conjElimLeft ih
  | conjElimRight _ ih =>
    rw [subst_cnlConj] at ih
    exact .conjElimRight ih
  | disjIntroLeft _ ih =>
    rw [subst_cnlDisj]
    exact .disjIntroLeft ih
  | disjIntroRight _ ih =>
    rw [subst_cnlDisj]
    exact .disjIntroRight ih
  | disjElim _ _ _ ih0 ih1 ih2 =>
    rw [subst_cnlDisj] at ih0
    rw [Set.image_insert_eq] at ih1 ih2
    exact .disjElim ih0 ih1 ih2
  | dneExpl _ _ ih1 ih2 =>
    simp only [subst_cnlNeg] at ih2
    exact .dneExpl ih1 ih2
  | lemDouble A₁ =>
    simp only [subst_cnlDisj, subst_cnlNeg]
    exact .lemDouble (A₁.subst σ)
  | negConjIntro _ _ ih1 ih2 =>
    simp only [subst_cnlNeg] at ih1 ih2
    simp only [subst_cnlNeg, subst_cnlConj]
    exact .negConjIntro ih1 ih2
  | negConjElimLeft _ ih =>
    simp only [subst_cnlNeg, subst_cnlConj] at ih
    rw [subst_cnlNeg]
    exact .negConjElimLeft ih
  | negConjElimRight _ ih =>
    simp only [subst_cnlNeg, subst_cnlConj] at ih
    rw [subst_cnlNeg]
    exact .negConjElimRight ih
  | negDisjIntroLeft _ ih =>
    rw [subst_cnlNeg] at ih
    simp only [subst_cnlNeg, subst_cnlDisj]
    exact .negDisjIntroLeft ih
  | negDisjIntroRight _ ih =>
    rw [subst_cnlNeg] at ih
    simp only [subst_cnlNeg, subst_cnlDisj]
    exact .negDisjIntroRight ih
  | negDisjElim _ _ _ ih0 ih1 ih2 =>
    simp only [subst_cnlNeg, subst_cnlDisj] at ih0
    simp only [Set.image_insert_eq, subst_cnlNeg] at ih1 ih2
    exact .negDisjElim ih0 ih1 ih2

/-- `NDeriv` forms a finitary Tarskian $\textsc{Set-Fmla}$ consequence relation. -/
instance instIsSetFmlaLogicNDeriv {P : Type*} : IsSetFmlaLogic (NDeriv (P := P)) where
  refl _ _ h := .hyp h
  mono _ _ _ hd hsub := hd.mono hsub
  trans _ _ _ hd hΓ := hd.cut hΓ
  subst_invariance _ _ σ hd := hd.subst σ
  finitary _ _ hd := hd.finitary

end NaturalDeduction

/-! ### Soundness -/

section Soundness

/-- Soundness of the natural deduction calculus `NDeriv` with respect to `cnlSemEntails`. -/
theorem nDeriv_sound {P : Type*} {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hd : NDeriv Γ A) : cnlSemEntails Γ A := by
  rw [cnlSemEntails_iff]
  induction hd with
  | hyp h => exact fun v hv ↦ hv _ h
  | conjIntro _ _ ih1 ih2 =>
    intro v hv
    rw [realize_cnlConj, mem_cnlDesignated_val4Conj_iff]
    exact ⟨ih1 v hv, ih2 v hv⟩
  | conjElimLeft _ ih =>
    intro v hv
    have h := ih v hv
    rw [realize_cnlConj, mem_cnlDesignated_val4Conj_iff] at h
    exact h.1
  | conjElimRight _ ih =>
    intro v hv
    have h := ih v hv
    rw [realize_cnlConj, mem_cnlDesignated_val4Conj_iff] at h
    exact h.2
  | disjIntroLeft _ ih =>
    intro v hv
    rw [realize_cnlDisj, mem_cnlDesignated_val4Disj_iff]
    exact Or.inl (ih v hv)
  | disjIntroRight _ ih =>
    intro v hv
    rw [realize_cnlDisj, mem_cnlDesignated_val4Disj_iff]
    exact Or.inr (ih v hv)
  | disjElim _ _ _ ih0 ih1 ih2 =>
    intro v hv
    have h0 := ih0 v hv
    rw [realize_cnlDisj, mem_cnlDesignated_val4Disj_iff] at h0
    rcases h0 with hA | hB
    · refine ih1 v fun X hX ↦ ?_
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · exact hA
      · exact hv X hXΓ
    · refine ih2 v fun X hX ↦ ?_
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · exact hB
      · exact hv X hXΓ
  | dneExpl _ _ ih1 ih2 =>
    intro v hv
    have h1 := ih1 v hv
    have h2 := ih2 v hv
    simp only [realize_cnlNeg] at h2
    exact absurd ⟨h1, h2⟩ (not_mem_cnlDesignated_both_dneg _)
  | lemDouble A₁ =>
    intro v _
    rw [realize_cnlDisj, realize_cnlNeg, realize_cnlNeg, val4Disj_dneg_eq_v1]
    exact v1_mem_cnlDesignated
  | negConjIntro _ _ ih1 ih2 =>
    intro v hv
    have h1 := ih1 v hv
    have h2 := ih2 v hv
    simp only [realize_cnlNeg] at h1 h2 ⊢
    rw [realize_cnlConj, mem_cnlDesignated_val4Neg_val4Conj_iff]
    exact ⟨h1, h2⟩
  | negConjElimLeft _ ih =>
    intro v hv
    have h := ih v hv
    simp only [realize_cnlNeg, realize_cnlConj, mem_cnlDesignated_val4Neg_val4Conj_iff] at h
    exact h.1
  | negConjElimRight _ ih =>
    intro v hv
    have h := ih v hv
    simp only [realize_cnlNeg, realize_cnlConj, mem_cnlDesignated_val4Neg_val4Conj_iff] at h
    exact h.2
  | negDisjIntroLeft _ ih =>
    intro v hv
    have h := ih v hv
    simp only [realize_cnlNeg] at h ⊢
    rw [realize_cnlDisj, mem_cnlDesignated_val4Neg_val4Disj_iff]
    exact Or.inl h
  | negDisjIntroRight _ ih =>
    intro v hv
    have h := ih v hv
    simp only [realize_cnlNeg] at h ⊢
    rw [realize_cnlDisj, mem_cnlDesignated_val4Neg_val4Disj_iff]
    exact Or.inr h
  | negDisjElim _ _ _ ih0 ih1 ih2 =>
    intro v hv
    have h0 := ih0 v hv
    simp only [realize_cnlNeg, realize_cnlDisj, mem_cnlDesignated_val4Neg_val4Disj_iff] at h0
    rcases h0 with hA | hB
    · refine ih1 v fun X hX ↦ ?_
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · exact hA
      · exact hv X hXΓ
    · refine ih2 v fun X hX ↦ ?_
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · exact hB
      · exact hv X hXΓ

/-- Soundness of finite-premise provability `nProvable` with respect to `cnlSemEntails`. -/
theorem nProvable_sound {P : Type*} {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hp : nProvable Γ A) : cnlSemEntails Γ A :=
  nDeriv_sound ((nProvable_iff_nDeriv Γ A).mp hp)

end Soundness

/-! ### Theories, Prime Theories, and Lindenbaum's Lemma -/

section Lindenbaum

/-- A set of formulas `Γ` is a theory if it is closed under `NDeriv`-deduction. -/
def IsTheory {P : Type*} (Γ : Set (cnlLang.Term P)) : Prop :=
  ∀ A, NDeriv Γ A → A ∈ Γ

/-- Definitional expansion of `IsTheory`. -/
theorem isTheory_def {P : Type*} (Γ : Set (cnlLang.Term P)) :
    IsTheory Γ ↔ ∀ A, NDeriv Γ A → A ∈ Γ :=
  Iff.rfl

/-- Characterization of `IsTheory`. -/
@[simp, grind =]
theorem isTheory_iff {P : Type*} (Γ : Set (cnlLang.Term P)) :
    IsTheory Γ ↔ ∀ A, NDeriv Γ A → A ∈ Γ :=
  Iff.rfl

/-- Any formula derivable from a theory belongs to it. -/
theorem IsTheory.mem_of_nDeriv {P : Type*} {Γ : Set (cnlLang.Term P)} (hΓ : IsTheory Γ)
    {A : cnlLang.Term P} (hd : NDeriv Γ A) : A ∈ Γ :=
  hΓ A hd

/-- In a theory `Γ`, derivability coincides with membership. -/
theorem IsTheory.nDeriv_iff_mem {P : Type*} {Γ : Set (cnlLang.Term P)} (hΓ : IsTheory Γ)
    (A : cnlLang.Term P) : NDeriv Γ A ↔ A ∈ Γ :=
  ⟨fun hd ↦ hΓ A hd, fun hmem ↦ .hyp hmem⟩

/-- A set of formulas `Γ` is prime if `A ∨ B ∈ Γ` implies `A ∈ Γ` or `B ∈ Γ`. -/
def IsPrime {P : Type*} (Γ : Set (cnlLang.Term P)) : Prop :=
  ∀ A B, cnlDisj A B ∈ Γ → A ∈ Γ ∨ B ∈ Γ

/-- Definitional expansion of `IsPrime`. -/
theorem isPrime_def {P : Type*} (Γ : Set (cnlLang.Term P)) :
    IsPrime Γ ↔ ∀ A B, cnlDisj A B ∈ Γ → A ∈ Γ ∨ B ∈ Γ :=
  Iff.rfl

/-- Characterization of `IsPrime`. -/
@[simp, grind =]
theorem isPrime_iff {P : Type*} (Γ : Set (cnlLang.Term P)) :
    IsPrime Γ ↔ ∀ A B, cnlDisj A B ∈ Γ → A ∈ Γ ∨ B ∈ Γ :=
  Iff.rfl

/-- A set of formulas `Γ` is a prime theory if it is both a theory and prime. -/
def IsPrimeTheory {P : Type*} (Γ : Set (cnlLang.Term P)) : Prop :=
  IsTheory Γ ∧ IsPrime Γ

/-- Definitional expansion of `IsPrimeTheory`. -/
theorem isPrimeTheory_def {P : Type*} (Γ : Set (cnlLang.Term P)) :
    IsPrimeTheory Γ ↔ IsTheory Γ ∧ IsPrime Γ :=
  Iff.rfl

/-- Characterization of `IsPrimeTheory`. -/
@[simp, grind =]
theorem isPrimeTheory_iff {P : Type*} (Γ : Set (cnlLang.Term P)) :
    IsPrimeTheory Γ ↔ IsTheory Γ ∧ IsPrime Γ :=
  Iff.rfl

private theorem finset_subset_mem_of_subset_sUnion_chain {α : Type*}
    {c : Set (Set α)} (hc_chain : IsChain (· ⊆ ·) c) (hc_ne : c.Nonempty) :
    ∀ s : Finset α, (↑s : Set α) ⊆ ⋃₀ c → ∃ t ∈ c, (↑s : Set α) ⊆ t := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht⟩ := hc_ne
    exact ⟨t, ht, by simp only [Finset.coe_empty, Set.empty_subset]⟩
  | @insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨t₁, ht₁, hst₁⟩ := ih hs.2
    obtain ⟨t₂, ht₂, hat₂⟩ := Set.mem_sUnion.mp hs.1
    rcases hc_chain.total ht₁ ht₂ with h12 | h21
    · refine ⟨t₂, ht₂, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hat₂, hst₁.trans h12⟩
    · refine ⟨t₁, ht₁, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨h21 hat₂, hst₁⟩

/-- Lindenbaum's lemma: every set `Γ` not deriving `A` extends to a prime theory `Δ` not
deriving `A`. -/
theorem exists_primeTheory_superset_not_nDeriv {P : Type*} {Γ : Set (cnlLang.Term P)}
    {A : cnlLang.Term P} (hnot : ¬ NDeriv Γ A) :
    ∃ Δ : Set (cnlLang.Term P), Γ ⊆ Δ ∧ ¬ NDeriv Δ A ∧ IsPrimeTheory Δ := by
  let S : Set (Set (cnlLang.Term P)) := {Δ | Γ ⊆ Δ ∧ ¬ NDeriv Δ A}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcs hc_chain hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hc_ne
      exact (hcs hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · intro hd
      rcases hd.finitary with ⟨Γ₀, hΓ₀, hdΓ₀⟩
      obtain ⟨t, ht, hΓ₀t⟩ := finset_subset_mem_of_subset_sUnion_chain hc_chain hc_ne Γ₀ hΓ₀
      exact (hcs ht).2 (hdΓ₀.mono hΓ₀t)
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hnot⟩
  have hΔS : Δ ∈ S := hmax.prop
  have hnot_Δ : ¬ NDeriv Δ A := hΔS.2
  have hth : IsTheory Δ := by
    intro B hdB
    have hnot_ins : ¬ NDeriv (insert B Δ) A := fun hA ↦ hnot_Δ (NDeriv.cut_one hdB hA)
    have hins_S : insert B Δ ∈ S := ⟨hΔS.1.trans (Set.subset_insert _ _), hnot_ins⟩
    exact (hmax.eq_of_subset hins_S (Set.subset_insert B Δ)).symm ▸ Set.mem_insert B Δ
  have hpr : IsPrime Δ := by
    intro B C hdisj
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hB, hC⟩
    have hderB : NDeriv (insert B Δ) A := by
      by_contra hnotB
      have hins_S : insert B Δ ∈ S := ⟨hΔS.1.trans (Set.subset_insert _ _), hnotB⟩
      have heq := hmax.eq_of_subset hins_S (Set.subset_insert B Δ)
      exact hB (heq ▸ Set.mem_insert B Δ)
    have hderC : NDeriv (insert C Δ) A := by
      by_contra hnotC
      have hins_S : insert C Δ ∈ S := ⟨hΔS.1.trans (Set.subset_insert _ _), hnotC⟩
      have heq := hmax.eq_of_subset hins_S (Set.subset_insert C Δ)
      exact hC (heq ▸ Set.mem_insert C Δ)
    exact hnot_Δ (.disjElim (.hyp hdisj) hderB hderC)
  exact ⟨Δ, hΓΔ, hnot_Δ, ⟨hth, hpr⟩⟩

end Lindenbaum

/-! ### Canonical Valuation, Source Counterexample, and Repaired Truth Lemma -/

section CanonicalValuation

/-- Canonical valuation `canonicalInterp Γ : P → Val4` associated to a formula set `Γ`. -/
noncomputable def canonicalInterp {P : Type*} (Γ : Set (cnlLang.Term P)) : P → Val4 :=
  fun p ↦ by
    classical
    exact
      if NDeriv Γ (Term.var p) then
        if NDeriv Γ (cnlNeg (Term.var p)) then .v1 else .vi
      else
        if NDeriv Γ (cnlNeg (Term.var p)) then .vj else .v0

/-- Characterization of `canonicalInterp Γ p = .v1`. -/
theorem canonicalInterp_eq_v1_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (p : P) :
    canonicalInterp Γ p = .v1 ↔ NDeriv Γ (Term.var p) ∧ NDeriv Γ (cnlNeg (Term.var p)) := by
  classical
  dsimp [canonicalInterp]
  split_ifs <;> simp_all

/-- Characterization of `canonicalInterp Γ p = .vi`. -/
theorem canonicalInterp_eq_vi_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (p : P) :
    canonicalInterp Γ p = .vi ↔ NDeriv Γ (Term.var p) ∧ ¬ NDeriv Γ (cnlNeg (Term.var p)) := by
  classical
  dsimp [canonicalInterp]
  split_ifs <;> simp_all

/-- Characterization of `canonicalInterp Γ p = .vj`. -/
theorem canonicalInterp_eq_vj_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (p : P) :
    canonicalInterp Γ p = .vj ↔ ¬ NDeriv Γ (Term.var p) ∧ NDeriv Γ (cnlNeg (Term.var p)) := by
  classical
  dsimp [canonicalInterp]
  split_ifs <;> simp_all

/-- Characterization of `canonicalInterp Γ p = .v0`. -/
theorem canonicalInterp_eq_v0_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (p : P) :
    canonicalInterp Γ p = .v0 ↔ ¬ NDeriv Γ (Term.var p) ∧ ¬ NDeriv Γ (cnlNeg (Term.var p)) := by
  classical
  dsimp [canonicalInterp]
  split_ifs <;> simp_all

/-- Under `canonicalInterp Γ`, a propositional variable is designated iff it is derivable from
`Γ`. -/
theorem canonicalInterp_mem_cnlDesignated_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (p : P) :
    canonicalInterp Γ p ∈ cnlDesignated ↔ NDeriv Γ (Term.var p) := by
  classical
  dsimp [canonicalInterp]
  split_ifs <;> simp_all

/-- The trivial set `Set.univ` of all formulas is a prime theory. -/
theorem trivialTheory_isPrimeTheory {P : Type*} :
    IsPrimeTheory (Set.univ : Set (cnlLang.Term P)) := by
  refine ⟨fun A _ ↦ Set.mem_univ A, fun A _ _ ↦ Or.inl (Set.mem_univ A)⟩

/-- Counterexample showing that the unguarded canonical valuation equivalence fails for the trivial
prime theory `Set.univ`: `~p` evaluates to `Val4.vi ≠ Val4.v1` despite both `~p` and `~~p` being
derivable from `Set.univ`. -/
theorem not_canonicalValuation_trivialTheory {P : Type*} (p : P) :
    (cnlNeg (Term.var p)).realize (canonicalInterp (Set.univ : Set (cnlLang.Term P))) = Val4.vi ∧
      NDeriv Set.univ (cnlNeg (Term.var p)) ∧
      NDeriv Set.univ (cnlNeg (cnlNeg (Term.var p))) := by
  have hp : canonicalInterp (Set.univ : Set (cnlLang.Term P)) p = .v1 :=
    (canonicalInterp_eq_v1_iff Set.univ p).mpr
      ⟨.hyp (Set.mem_univ _), .hyp (Set.mem_univ _)⟩
  refine ⟨?_, .hyp (Set.mem_univ _), .hyp (Set.mem_univ _)⟩
  simp only [realize_cnlNeg, Term.realize_var, hp, val4Neg_v1]

/-- Concrete `ℕ` counterexample for the trivial prime theory at variable `0 : ℕ`. -/
theorem not_canonicalValuation_trivialTheory_nat :
    (cnlNeg (Term.var (0 : ℕ))).realize (canonicalInterp (Set.univ : Set (cnlLang.Term ℕ))) =
        Val4.vi ∧
      NDeriv Set.univ (cnlNeg (Term.var (0 : ℕ))) ∧
      NDeriv Set.univ (cnlNeg (cnlNeg (Term.var (0 : ℕ)))) :=
  not_canonicalValuation_trivialTheory (0 : ℕ)

private theorem nDeriv_dneg_iff_not_nDeriv {P : Type*} {Γ : Set (cnlLang.Term P)}
    (hprime : IsPrimeTheory Γ) (hcons : ∃ C : cnlLang.Term P, ¬ NDeriv Γ C)
    (B : cnlLang.Term P) :
    NDeriv Γ (cnlNeg (cnlNeg B)) ↔ ¬ NDeriv Γ B := by
  constructor
  · intro hdnn hd
    obtain ⟨C, hnotC⟩ := hcons
    exact hnotC (.dneExpl hd hdnn)
  · intro hnot
    have hdisj : cnlDisj B (cnlNeg (cnlNeg B)) ∈ Γ := hprime.1 _ (.lemDouble B)
    rcases hprime.2 _ _ hdisj with hB | hnnB
    · exact absurd (.hyp hB) hnot
    · exact .hyp hnnB

private theorem nDeriv_conj_iff {P : Type*} {Γ : Set (cnlLang.Term P)} (B C : cnlLang.Term P) :
    NDeriv Γ (cnlConj B C) ↔ NDeriv Γ B ∧ NDeriv Γ C :=
  ⟨fun h ↦ ⟨.conjElimLeft h, .conjElimRight h⟩, fun ⟨h1, h2⟩ ↦ .conjIntro h1 h2⟩

private theorem nDeriv_neg_conj_iff {P : Type*} {Γ : Set (cnlLang.Term P)}
    (B C : cnlLang.Term P) :
    NDeriv Γ (cnlNeg (cnlConj B C)) ↔ NDeriv Γ (cnlNeg B) ∧ NDeriv Γ (cnlNeg C) :=
  ⟨fun h ↦ ⟨.negConjElimLeft h, .negConjElimRight h⟩, fun ⟨h1, h2⟩ ↦ .negConjIntro h1 h2⟩

private theorem nDeriv_disj_iff {P : Type*} {Γ : Set (cnlLang.Term P)} (hprime : IsPrimeTheory Γ)
    (B C : cnlLang.Term P) :
    NDeriv Γ (cnlDisj B C) ↔ NDeriv Γ B ∨ NDeriv Γ C := by
  constructor
  · intro h
    rcases hprime.2 _ _ (hprime.1 _ h) with hB | hC
    · exact Or.inl (.hyp hB)
    · exact Or.inr (.hyp hC)
  · rintro (hB | hC)
    · exact .disjIntroLeft hB
    · exact .disjIntroRight hC

private theorem nDeriv_neg_disj_iff {P : Type*} {Γ : Set (cnlLang.Term P)}
    (hprime : IsPrimeTheory Γ) (B C : cnlLang.Term P) :
    NDeriv Γ (cnlNeg (cnlDisj B C)) ↔ NDeriv Γ (cnlNeg B) ∨ NDeriv Γ (cnlNeg C) := by
  constructor
  · intro h
    have hdisj : NDeriv Γ (cnlDisj (cnlNeg B) (cnlNeg C)) :=
      .negDisjElim h (.disjIntroLeft (.hyp (Set.mem_insert _ _)))
        (.disjIntroRight (.hyp (Set.mem_insert _ _)))
    exact (nDeriv_disj_iff hprime (cnlNeg B) (cnlNeg C)).mp hdisj
  · rintro (hB | hC)
    · exact .negDisjIntroLeft hB
    · exact .negDisjIntroRight hC

private theorem realize_canonicalInterp_pair_iff {P : Type*} {Γ : Set (cnlLang.Term P)}
    (hprime : IsPrimeTheory Γ) (hcons : ∃ C : cnlLang.Term P, ¬ NDeriv Γ C)
    (B : cnlLang.Term P) :
    (B.realize (canonicalInterp Γ) ∈ cnlDesignated ↔ NDeriv Γ B) ∧
      ((cnlNeg B).realize (canonicalInterp Γ) ∈ cnlDesignated ↔ NDeriv Γ (cnlNeg B)) := by
  induction B using cnlTerm_ind with
  | var p =>
    refine ⟨?_, ?_⟩
    · simpa only [Term.realize_var] using canonicalInterp_mem_cnlDesignated_iff Γ p
    · rw [realize_cnlNeg, Term.realize_var, mem_cnlDesignated_val4Neg_iff,
        canonicalInterp_eq_v1_iff, canonicalInterp_eq_vj_iff]
      tauto
  | neg B ih =>
    refine ⟨ih.2, ?_⟩
    rw [realize_cnlNeg, realize_cnlNeg, mem_cnlDesignated_dneg_iff, ih.1,
      nDeriv_dneg_iff_not_nDeriv hprime hcons B]
  | conj B C ihB ihC =>
    refine ⟨?_, ?_⟩
    · rw [realize_cnlConj, mem_cnlDesignated_val4Conj_iff, ihB.1, ihC.1, nDeriv_conj_iff]
    · simp only [realize_cnlNeg] at ihB ihC ⊢
      rw [realize_cnlConj, mem_cnlDesignated_val4Neg_val4Conj_iff, ihB.2, ihC.2,
        nDeriv_neg_conj_iff]
  | disj B C ihB ihC =>
    refine ⟨?_, ?_⟩
    · rw [realize_cnlDisj, mem_cnlDesignated_val4Disj_iff, ihB.1, ihC.1, nDeriv_disj_iff hprime]
    · simp only [realize_cnlNeg] at ihB ihC ⊢
      rw [realize_cnlDisj, mem_cnlDesignated_val4Neg_val4Disj_iff, ihB.2, ihC.2,
        nDeriv_neg_disj_iff hprime]

/-- Sharp repaired canonical valuation truth lemma for consistent prime theories. -/
theorem canonicalValuation_iff_of_consistent {P : Type*} {Γ : Set (cnlLang.Term P)}
    (hprime : IsPrimeTheory Γ) (hcons : ∃ C : cnlLang.Term P, ¬ NDeriv Γ C)
    (B : cnlLang.Term P) :
    (B.realize (canonicalInterp Γ) = .v1 ↔ NDeriv Γ B ∧ NDeriv Γ (cnlNeg B)) ∧
      (B.realize (canonicalInterp Γ) = .vi ↔ NDeriv Γ B ∧ ¬ NDeriv Γ (cnlNeg B)) ∧
      (B.realize (canonicalInterp Γ) = .vj ↔ ¬ NDeriv Γ B ∧ NDeriv Γ (cnlNeg B)) ∧
      (B.realize (canonicalInterp Γ) = .v0 ↔ ¬ NDeriv Γ B ∧ ¬ NDeriv Γ (cnlNeg B)) := by
  have hpair := realize_canonicalInterp_pair_iff hprime hcons B
  rw [realize_cnlNeg] at hpair
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_v1_iff_mem_cnlDesignated, hpair.1, hpair.2]
  · rw [eq_vi_iff_mem_cnlDesignated, hpair.1, hpair.2]
  · rw [eq_vj_iff_mem_cnlDesignated, hpair.1, hpair.2]
  · rw [eq_v0_iff_mem_cnlDesignated, hpair.1, hpair.2]

/-- Designation characterization for the canonical valuation of a consistent prime theory. -/
theorem realize_canonicalInterp_mem_cnlDesignated_iff {P : Type*} {Γ : Set (cnlLang.Term P)}
    (hprime : IsPrimeTheory Γ) (hcons : ∃ C : cnlLang.Term P, ¬ NDeriv Γ C)
    (B : cnlLang.Term P) :
    B.realize (canonicalInterp Γ) ∈ cnlDesignated ↔ NDeriv Γ B :=
  (realize_canonicalInterp_pair_iff hprime hcons B).1

end CanonicalValuation

/-! ### Completeness and Syntactic Corollaries -/

section Completeness

/-- Strong completeness of `NDeriv` with respect to `cnlSemEntails`. -/
theorem nDeriv_complete {P : Type*} {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hsem : cnlSemEntails Γ A) : NDeriv Γ A := by
  by_contra hnot
  obtain ⟨Δ, hΓΔ, hnotΔ, hprime⟩ := exists_primeTheory_superset_not_nDeriv hnot
  have hcons : ∃ C : cnlLang.Term P, ¬ NDeriv Δ C := ⟨A, hnotΔ⟩
  rw [cnlSemEntails_iff] at hsem
  have hA : A.realize (canonicalInterp Δ) ∈ cnlDesignated :=
    hsem (canonicalInterp Δ) fun B hB ↦
      (realize_canonicalInterp_mem_cnlDesignated_iff hprime hcons B).mpr (.hyp (hΓΔ hB))
  exact hnotΔ ((realize_canonicalInterp_mem_cnlDesignated_iff hprime hcons A).mp hA)

/-- Strong completeness of finite-premise provability `nProvable` with respect to
`cnlSemEntails`. -/
theorem nProvable_complete {P : Type*} {Γ : Set (cnlLang.Term P)} {A : cnlLang.Term P}
    (hsem : cnlSemEntails Γ A) : nProvable Γ A :=
  (nProvable_iff_nDeriv Γ A).mpr (nDeriv_complete hsem)

/-- Exact equivalence between syntactic derivability `NDeriv` and semantic consequence
`cnlSemEntails`. -/
theorem nDeriv_iff_cnlSemEntails {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    NDeriv Γ A ↔ cnlSemEntails Γ A :=
  ⟨nDeriv_sound, nDeriv_complete⟩

/-- Equality of the `NDeriv` consequence relation and `cnlMatrix.setFmlaRel`. -/
theorem nDeriv_eq_cnlMatrix_setFmlaRel (P : Type*) :
    (NDeriv (P := P)) = cnlMatrix.setFmlaRel P := by
  funext Γ A
  exact propext ((nDeriv_iff_cnlSemEntails Γ A).trans (by
    rw [cnlSemEntails_iff, LogicalMatrix.setFmlaRel_iff, cnlMatrix_designated]))

/-- Non-triviality of `NDeriv`: no propositional variable is derivable from the empty context. -/
theorem not_nDeriv_empty_var {P : Type*} (p : P) : ¬ NDeriv ∅ (Term.var p) := by
  intro hd
  have hsem := (cnlSemEntails_iff ∅ (Term.var p)).mp (nDeriv_sound hd) (fun _ ↦ Val4.v0)
    (fun _ hB ↦ False.elim (Set.notMem_empty _ hB))
  rw [Term.realize_var] at hsem
  exact v0_notMem_cnlDesignated hsem

/-- Concrete `ℕ` non-triviality witness: `Term.var 0` is not derivable from `∅`. -/
theorem not_nDeriv_empty_var_nat : ¬ NDeriv ∅ (Term.var (0 : ℕ)) :=
  not_nDeriv_empty_var (0 : ℕ)

/-- Syntactic validity $B \vdash A \lor \mathord{\sim}\mathord{\sim} A$. -/
theorem nDeriv_disj_dneg {P : Type*} (A B : cnlLang.Term P) :
    NDeriv {B} (cnlDisj A (cnlNeg (cnlNeg A))) :=
  (nDeriv_iff_cnlSemEntails _ _).mpr (cnlSemEntails_disj_dneg A B)

/-- Syntactic validity $B \vdash \mathord{\sim}(A \lor \mathord{\sim}\mathord{\sim} A)$. -/
theorem nDeriv_neg_disj_dneg {P : Type*} (A B : cnlLang.Term P) :
    NDeriv {B} (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))) :=
  (nDeriv_iff_cnlSemEntails _ _).mpr (cnlSemEntails_neg_disj_dneg A B)

/-- Syntactic explosive validity $A \land \mathord{\sim}\mathord{\sim} A \vdash B$. -/
theorem nDeriv_conj_dneg {P : Type*} (A B : cnlLang.Term P) :
    NDeriv {cnlConj A (cnlNeg (cnlNeg A))} B :=
  (nDeriv_iff_cnlSemEntails _ _).mpr (cnlSemEntails_conj_dneg A B)

/-- Syntactic explosive validity
$\mathord{\sim}(A \land \mathord{\sim}\mathord{\sim} A) \vdash B$. -/
theorem nDeriv_neg_conj_dneg {P : Type*} (A B : cnlLang.Term P) :
    NDeriv {cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))} B :=
  (nDeriv_iff_cnlSemEntails _ _).mpr (cnlSemEntails_neg_conj_dneg A B)

/-- Syntactic failure of excluded middle: $q \not\vdash p \lor \mathord{\sim} p$ for `p ≠ q`. -/
theorem not_nDeriv_disj_neg {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ NDeriv {Term.var q} (cnlDisj (Term.var p) (cnlNeg (Term.var p))) :=
  fun h ↦ not_cnlSemEntails_disj_neg hpq ((nDeriv_iff_cnlSemEntails _ _).mp h)

/-- Syntactic failure of explosion for single negation: $p \land \mathord{\sim} p \not\vdash q$
for `p ≠ q`. -/
theorem not_nDeriv_conj_neg {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ NDeriv {cnlConj (Term.var p) (cnlNeg (Term.var p))} (Term.var q) :=
  fun h ↦ not_cnlSemEntails_conj_neg hpq ((nDeriv_iff_cnlSemEntails _ _).mp h)

/-- Syntactic failure of double negation elimination: $\mathord{\sim}\mathord{\sim} p \not\vdash p$.
-/
theorem not_nDeriv_dneg_elim {P : Type*} (p : P) :
    ¬ NDeriv {cnlNeg (cnlNeg (Term.var p))} (Term.var p) :=
  fun h ↦ not_cnlSemEntails_dneg_elim p ((nDeriv_iff_cnlSemEntails _ _).mp h)

/-- Syntactic failure of double negation introduction:
$p \not\vdash \mathord{\sim}\mathord{\sim} p$. -/
theorem not_nDeriv_dneg_intro {P : Type*} (p : P) :
    ¬ NDeriv {Term.var p} (cnlNeg (cnlNeg (Term.var p))) :=
  fun h ↦ not_cnlSemEntails_dneg_intro p ((nDeriv_iff_cnlSemEntails _ _).mp h)

/-- Concrete `ℕ` syntactic counterexample to $1 \vdash 0 \lor \mathord{\sim} 0$. -/
theorem not_nDeriv_disj_neg_nat :
    ¬ NDeriv {Term.var (1 : ℕ)} (cnlDisj (Term.var 0) (cnlNeg (Term.var 0))) :=
  not_nDeriv_disj_neg (by decide : (0 : ℕ) ≠ 1)

/-- Concrete `ℕ` syntactic counterexample to $0 \land \mathord{\sim} 0 \vdash 1$. -/
theorem not_nDeriv_conj_neg_nat :
    ¬ NDeriv {cnlConj (Term.var (0 : ℕ)) (cnlNeg (Term.var 0))} (Term.var 1) :=
  not_nDeriv_conj_neg (by decide : (0 : ℕ) ≠ 1)

/-- Concrete `ℕ` syntactic counterexample to $\mathord{\sim}\mathord{\sim} 0 \vdash 0$. -/
theorem not_nDeriv_dneg_elim_nat :
    ¬ NDeriv {cnlNeg (cnlNeg (Term.var (0 : ℕ)))} (Term.var 0) :=
  not_nDeriv_dneg_elim (0 : ℕ)

/-- Concrete `ℕ` syntactic counterexample to $0 \vdash \mathord{\sim}\mathord{\sim} 0$. -/
theorem not_nDeriv_dneg_intro_nat :
    ¬ NDeriv {Term.var (0 : ℕ)} (cnlNeg (cnlNeg (Term.var 0))) :=
  not_nDeriv_dneg_intro (0 : ℕ)

end Completeness

end Papers.arxiv_2501_00500
