module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander V. Gheorghiu, "On an inferential semantics for intuitionistic sentential logic",
arXiv:2503.05360, https://arxiv.org/abs/2503.05360 (Journal of Logic and Computation, 2025).
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_05360.Correspondence

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2503.05360`

Compiling counterexamples on canonical carriers (`IntFormula ℕ`, `BaseExtension.Base ℕ`, `Bool`)
satisfying every standing and local hypothesis of Alexander V. Gheorghiu, *On an inferential
semantics for intuitionistic sentential logic* (`main.tex`),
demonstrating why the three repaired statements documented in `README.md#formalization-notes`
require modification.

## Main declarations

- `IntFormula.substBot`, `IntFormula.BotOnlyImpConsequent`: syntactic `⊥`-replacement `φ[r/⊥]`
  (`main.tex:223`) and the implication-consequent `⊥` restriction (`main.tex:202`).
- `PaperErrata.printedImpClauses`, `PaperErrata.printedMintsComplexClauses`,
  `PaperErrata.printedMintsClauses`, `PaperErrata.printedModMintsClauses`: literal printed clause
  definitions from `main.tex:210, 215–218, 253`.
- `PaperErrata.erratum1_printed_mints_counterexample`,
  `PaperErrata.erratum1_printed_modMints_counterexample`,
  `PaperErrata.erratum1_printed_reductions_imp_counterexample`,
  `PaperErrata.erratum1_printed_correspondence_counterexample`: refutations on `φ = 0 → 0`
  showing that the printed implication clauses of `main.tex:210` fail Lemma 2 (`main.tex:221–227`),
  Lemma 4 (`main.tex:256–261`), Lemma 5 (`main.tex:273–282`, item 3), and Lemma 6
  (`main.tex:318–323`).
- `PaperErrata.erratum2_mints_botSubst_counterexample`,
  `PaperErrata.exists_erratum2_mints_botSubst_counterexample`: counterexample
  `φ = (0 → ⊥) → (0 → 1)` satisfying `BotOnlyImpConsequent` (`main.tex:202`) where repaired
  `M_X ⊢ ♭φ` holds while `⊢ φ[♭⊥/⊥]` (`main.tex:225`) fails.
- `PaperErrata.erratum3_correspondence_compound_counterexample`,
  `PaperErrata.exists_erratum3_correspondence_compound_counterexample`,
  `PaperErrata.erratum3_correspondence_bot_counterexample`,
  `PaperErrata.exists_erratum3_correspondence_bot_counterexample`: counterexamples for Lemma 6
  (`main.tex:318–323`) when an unrestricted base `B` asserts `♭(0 ∧ 1)` or `♭⊥`.

## Source correspondence

- `main.tex`:
  - Line 210 (`printedImpClauses`): `PaperErrata.erratum1_*`.
  - Lines 202 and 223–225 (Lemma 2): `IntFormula.substBot`,
    `IntFormula.BotOnlyImpConsequent`, `PaperErrata.erratum2_*`.
  - Lines 318–323 (Lemma 6): `PaperErrata.erratum3_*`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2503_05360

namespace IntFormula

open _root_.IntFormula

section BotSubstitution

variable {P : Type u}

/-- Syntactic replacement `φ[r/⊥]` substituting basic sentence `var r` for every occurrence of
`⊥` in `φ`. -/
@[expose] def substBot (r : P) : IntFormula P → IntFormula P
  | .var p => .var p
  | .bot => .var r
  | .and φ ψ => (substBot r φ).and (substBot r ψ)
  | .or φ ψ => (substBot r φ).or (substBot r ψ)
  | .imp φ ψ => (substBot r φ).imp (substBot r ψ)

/-- Atomic variables are fixed by `IntFormula.substBot`. -/
@[simp, grind =] lemma substBot_var (r p : P) : substBot r (var p) = var p := rfl

/-- Falsum `bot` is mapped to `var r` by `IntFormula.substBot r`. -/
@[simp, grind =] lemma substBot_bot (r : P) : substBot r (bot : IntFormula P) = var r := rfl

/-- `IntFormula.substBot` commutes with conjunction. -/
@[simp, grind =] lemma substBot_and (r : P) (φ ψ : IntFormula P) :
    substBot r (φ.and ψ) = (substBot r φ).and (substBot r ψ) := rfl

/-- `IntFormula.substBot` commutes with disjunction. -/
@[simp, grind =] lemma substBot_or (r : P) (φ ψ : IntFormula P) :
    substBot r (φ.or ψ) = (substBot r φ).or (substBot r ψ) := rfl

/-- `IntFormula.substBot` commutes with implication. -/
@[simp, grind =] lemma substBot_imp (r : P) (φ ψ : IntFormula P) :
    substBot r (φ.imp ψ) = (substBot r φ).imp (substBot r ψ) := rfl

/-- Syntactic negation `φ.neg` under `substBot r` becomes `(substBot r φ).imp (.var r)`. -/
@[simp, grind =] lemma substBot_neg (r : P) (φ : IntFormula P) :
    substBot r φ.neg = (substBot r φ).imp (var r) := rfl

/-- Syntactic condition that `⊥` occurs in `φ` only as the consequent of an implication
`χ → ⊥`. -/
@[expose] def BotOnlyImpConsequent : IntFormula P → Prop
  | .var _ => True
  | .bot => False
  | .and φ ψ => BotOnlyImpConsequent φ ∧ BotOnlyImpConsequent ψ
  | .or φ ψ => BotOnlyImpConsequent φ ∧ BotOnlyImpConsequent ψ
  | .imp φ .bot => BotOnlyImpConsequent φ
  | .imp φ ψ => BotOnlyImpConsequent φ ∧ BotOnlyImpConsequent ψ

/-- Definitional unfolding of `IntFormula.BotOnlyImpConsequent`. -/
lemma botOnlyImpConsequent_def (φ : IntFormula P) :
    BotOnlyImpConsequent φ =
      match φ with
      | .var _ => True
      | .bot => False
      | .and a b => BotOnlyImpConsequent a ∧ BotOnlyImpConsequent b
      | .or a b => BotOnlyImpConsequent a ∧ BotOnlyImpConsequent b
      | .imp a .bot => BotOnlyImpConsequent a
      | .imp a b => BotOnlyImpConsequent a ∧ BotOnlyImpConsequent b := by
  cases φ with
  | imp a b => cases b <;> rfl
  | _ => rfl

/-- Atomic variables satisfy `BotOnlyImpConsequent`. -/
@[simp] lemma botOnlyImpConsequent_var (p : P) : BotOnlyImpConsequent (var p) := trivial

/-- Falsum `⊥` does not satisfy `BotOnlyImpConsequent`. -/
@[simp] lemma botOnlyImpConsequent_bot : ¬ BotOnlyImpConsequent (bot : IntFormula P) := False.elim

/-- Conjunction `φ.and ψ` satisfies `BotOnlyImpConsequent` iff both conjuncts do. -/
@[simp] lemma botOnlyImpConsequent_and (φ ψ : IntFormula P) :
    BotOnlyImpConsequent (φ.and ψ) ↔ BotOnlyImpConsequent φ ∧ BotOnlyImpConsequent ψ := by
  rw [botOnlyImpConsequent_def]

/-- Disjunction `φ.or ψ` satisfies `BotOnlyImpConsequent` iff both disjuncts do. -/
@[simp] lemma botOnlyImpConsequent_or (φ ψ : IntFormula P) :
    BotOnlyImpConsequent (φ.or ψ) ↔ BotOnlyImpConsequent φ ∧ BotOnlyImpConsequent ψ := by
  rw [botOnlyImpConsequent_def]

/-- Implication `φ.imp .bot` satisfies `BotOnlyImpConsequent` iff `φ` does. -/
@[simp] lemma botOnlyImpConsequent_imp_bot (φ : IntFormula P) :
    BotOnlyImpConsequent (φ.imp .bot) ↔ BotOnlyImpConsequent φ := by
  rw [botOnlyImpConsequent_def]

/-- Implication `φ.imp (var p)` satisfies `BotOnlyImpConsequent` iff `φ` does. -/
@[simp] lemma botOnlyImpConsequent_imp_var (φ : IntFormula P) (p : P) :
    BotOnlyImpConsequent (φ.imp (var p)) ↔ BotOnlyImpConsequent φ := by
  rw [botOnlyImpConsequent_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

/-- Characterization of `BotOnlyImpConsequent` on implications with non-falsum consequent. -/
lemma botOnlyImpConsequent_imp_of_ne_bot {φ ψ : IntFormula P} (hψ : ψ ≠ .bot) :
    BotOnlyImpConsequent (φ.imp ψ) ↔ BotOnlyImpConsequent φ ∧ BotOnlyImpConsequent ψ := by
  cases ψ with
  | bot => exact (hψ rfl).elim
  | var _ | and _ _ | or _ _ | imp _ _ => exact Iff.rfl

/-- Definitional unfolding of `IntFormula.BotOnlyImpConsequent` on negation `φ.neg`. -/
@[simp] lemma botOnlyImpConsequent_neg (φ : IntFormula P) :
    BotOnlyImpConsequent φ.neg ↔ BotOnlyImpConsequent φ := by
  simp [neg_def]

end BotSubstitution

end IntFormula

namespace PaperErrata

section PrintedDefinitions

variable {P : Type u}

/-- Unamended printed implication clauses `{ (♭φ₁ ∧ ♭φ₂) → ♭φ₂, ♭φ₁ → ♭φ₂ }`. -/
@[expose] def printedImpClauses (flat : IntFormula P → P) (φ₁ φ₂ : IntFormula P) :
    Set (IntFormula P) :=
  { ((IntFormula.var (flat φ₁)).and (.var (flat φ₂))).imp (.var (flat φ₂)),
    (IntFormula.var (flat φ₁)).imp (.var (flat φ₂)) }

/-- Definitional unfolding of `printedImpClauses`. -/
lemma printedImpClauses_def (flat : IntFormula P → P) (φ₁ φ₂ : IntFormula P) :
    printedImpClauses flat φ₁ φ₂ =
      { ((IntFormula.var (flat φ₁)).and (.var (flat φ₂))).imp (.var (flat φ₂)),
        (IntFormula.var (flat φ₁)).imp (.var (flat φ₂)) } := rfl

/-- Complex-subformula clause set using the unamended implication clauses
`printedImpClauses`. -/
@[expose] def printedMintsComplexClauses (flat : IntFormula P → P) (X : Set P) :
    IntFormula P → Set (IntFormula P)
  | .var _ | .bot => ∅
  | .imp φ₁ φ₂ => printedImpClauses flat φ₁ φ₂
  | χ => ClausalTranslation.mintsComplexClauses flat X χ

/-- Definitional unfolding of `printedMintsComplexClauses`. -/
lemma printedMintsComplexClauses_def (flat : IntFormula P → P) (X : Set P) (χ : IntFormula P) :
    printedMintsComplexClauses flat X χ =
      match χ with
      | .var _ | .bot => ∅
      | .imp φ₁ φ₂ => printedImpClauses flat φ₁ φ₂
      | a => ClausalTranslation.mintsComplexClauses flat X a := by
  cases χ <;> rfl

/-- Unamended complex-subformula clauses for an atomic variable are empty. -/
@[simp] lemma printedMintsComplexClauses_var (flat : IntFormula P → P) (X : Set P) (p : P) :
    printedMintsComplexClauses flat X (.var p) = ∅ := rfl

/-- Unamended complex-subformula clauses for falsum `⊥` are empty. -/
@[simp] lemma printedMintsComplexClauses_bot (flat : IntFormula P → P) (X : Set P) :
    printedMintsComplexClauses flat X .bot = ∅ := rfl

/-- Unamended complex-subformula clauses on conjunctions agree with `mintsComplexClauses`. -/
lemma printedMintsComplexClauses_and (flat : IntFormula P → P) (X : Set P)
    (φ₁ φ₂ : IntFormula P) :
    printedMintsComplexClauses flat X (φ₁.and φ₂) =
      ClausalTranslation.mintsComplexClauses flat X (φ₁.and φ₂) := rfl

/-- Unamended complex-subformula clauses on disjunctions agree with `mintsComplexClauses`. -/
lemma printedMintsComplexClauses_or (flat : IntFormula P → P) (X : Set P)
    (φ₁ φ₂ : IntFormula P) :
    printedMintsComplexClauses flat X (φ₁.or φ₂) =
      ClausalTranslation.mintsComplexClauses flat X (φ₁.or φ₂) := rfl

/-- Definitional unfolding of `printedMintsComplexClauses` on implications. -/
lemma printedMintsComplexClauses_imp (flat : IntFormula P → P) (X : Set P)
    (φ₁ φ₂ : IntFormula P) :
    printedMintsComplexClauses flat X (φ₁.imp φ₂) = printedImpClauses flat φ₁ φ₂ := rfl

/-- Full Mints clausal system `M_X` using the unamended implication clauses
`printedImpClauses`. -/
@[expose] def printedMintsClauses (flat : IntFormula P → P) (Ξ : List (IntFormula P)) (y : P) :
    Set (IntFormula P) :=
  (⋃ χ ∈ Ξ, printedMintsComplexClauses flat {x | ∃ ψ ∈ Ξ, flat ψ = x} χ) ∪
    { ((IntFormula.conjFormulas (Ξ.map (fun ψ ↦ IntFormula.var (flat ψ)))).and (.var y)).imp
        (.var (flat .bot)),
      (IntFormula.var (flat .bot)).imp (.var y) } ∪
    { θ | ∃ ψ ∈ Ξ, θ = (IntFormula.var (flat .bot)).imp (.var (flat ψ)) }

/-- Definitional unfolding of `printedMintsClauses`. -/
lemma printedMintsClauses_def (flat : IntFormula P → P) (Ξ : List (IntFormula P)) (y : P) :
    printedMintsClauses flat Ξ y =
      (⋃ χ ∈ Ξ, printedMintsComplexClauses flat {x | ∃ ψ ∈ Ξ, flat ψ = x} χ) ∪
        { ((IntFormula.conjFormulas (Ξ.map (fun ψ ↦ IntFormula.var (flat ψ)))).and
            (.var y)).imp (.var (flat .bot)),
          (IntFormula.var (flat .bot)).imp (.var y) } ∪
        { θ | ∃ ψ ∈ Ξ, θ = (IntFormula.var (flat .bot)).imp (.var (flat ψ)) } := rfl

/-- Modified Mints clausal system `N` using the unamended implication clauses
`printedImpClauses`. -/
@[expose] def printedModMintsClauses (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) :
    Set (IntFormula P) :=
  (⋃ χ ∈ Ξ, printedMintsComplexClauses flat Set.univ χ) ∪
    { θ | ∃ x : P, θ = (IntFormula.var (flat .bot)).imp (.var x) }

/-- Definitional unfolding of `printedModMintsClauses`. -/
lemma printedModMintsClauses_def (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) :
    printedModMintsClauses flat Ξ =
      (⋃ χ ∈ Ξ, printedMintsComplexClauses flat Set.univ χ) ∪
        { θ | ∃ x : P, θ = (IntFormula.var (flat .bot)).imp (.var x) } := rfl

end PrintedDefinitions

section Helpers

private lemma conjFormulas_eval_le_of_mem {P H : Type*} [HeytingAlgebra H] (v : P → H)
    {l : List (IntFormula P)} {θ : IntFormula P} (hmem : θ ∈ l) :
    (IntFormula.conjFormulas l).eval v ≤ θ.eval v := by
  match l with
  | [] => exact (List.not_mem_nil hmem).elim
  | [α] =>
    rcases List.mem_singleton.mp hmem with rfl
    rw [IntFormula.conjFormulas_singleton]
  | α :: β :: rest =>
    rw [IntFormula.conjFormulas_cons_cons, IntFormula.eval_and]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact inf_le_left
    · exact inf_le_right.trans (conjFormulas_eval_le_of_mem v hmem')

private lemma isSubformula_imp_var_zero {χ : IntFormula ℕ}
    (h : IntFormula.IsSubformula χ ((IntFormula.var 0).imp (.var 0))) :
    χ = (IntFormula.var 0).imp (.var 0) ∨ χ = .var 0 := by
  rw [IntFormula.isSubformula_iff] at h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, hb, hstep⟩
  · exact Or.inl rfl
  · rw [IntFormula.immediateSubformula_imp] at hstep
    have hb0 : b = .var 0 := hstep.elim id id
    rw [hb0] at hb
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨c, _, hc⟩
    · exact Or.inr rfl
    · rw [IntFormula.immediateSubformula_var] at hc
      exact hc.elim

private lemma erratum1_flat_ne_zero {flat : IntFormula ℕ → ℕ}
    (hflatVar : ∀ p : ℕ, flat (.var p) = p)
    (hinj : Set.InjOn flat
      (insert .bot {χ | χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0))})) :
    flat ((IntFormula.var 0).imp (.var 0)) ≠ 0 ∧ flat .bot ≠ 0 := by
  have hvar0 : IntFormula.var 0 ∈ insert (.bot : IntFormula ℕ)
      {χ | χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0))} :=
    Set.mem_insert_of_mem _ (IntFormula.mem_subformulaList_iff.mpr (.imp_left (.var 0) (.refl _)))
  have hφ : ((IntFormula.var 0).imp (.var 0)) ∈ insert (.bot : IntFormula ℕ)
      {χ | χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0))} :=
    Set.mem_insert_of_mem _ (IntFormula.self_mem_subformulaList _)
  have hbot : (.bot : IntFormula ℕ) ∈ insert (.bot : IntFormula ℕ)
      {χ | χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0))} :=
    Set.mem_insert _ _
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hEq := hinj hφ hvar0 (heq.trans (hflatVar 0).symm)
    cases hEq
  · have hEq := hinj hbot hvar0 (heq.trans (hflatVar 0).symm)
    cases hEq

private lemma erratum1_eval_complex {flat : IntFormula ℕ → ℕ}
    {X : Set ℕ} {χ θ : IntFormula ℕ}
    (hχ : χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0)))
    (hθ : θ ∈ printedMintsComplexClauses flat X χ) :
    θ.eval (fun a : ℕ ↦ decide (a = 0)) = true := by
  have hsub := isSubformula_imp_var_zero (IntFormula.mem_subformulaList_iff.mp hχ)
  rcases hsub with rfl | rfl
  · rw [printedMintsComplexClauses_imp, printedImpClauses_def] at hθ
    change θ.eval (fun a : ℕ ↦ decide (a = 0)) = (⊤ : Bool)
    rcases hθ with rfl | rfl
    · rw [IntFormula.eval_imp, IntFormula.eval_and, himp_eq_top_iff]
      exact inf_le_right
    · rw [IntFormula.eval_imp, himp_eq_top_iff]
  · exact hθ.elim

private lemma mem_of_baseDerives_singleton_nullary {P : Type u} {c : P} {Q : Set P} {p : P}
    (h : BaseExtension.BaseDerives {BaseExtension.AtomicRule.nullary c} Q p) :
    p ∈ Q ∨ p = c := by
  induction h with
  | hyp hp => exact Or.inl hp
  | nullary hc =>
    exact Or.inr (BaseExtension.AtomicRule.nullary_injective (Set.mem_singleton_iff.mp hc))
  | rule hr _ =>
    rcases Set.mem_singleton_iff.mp hr with rfl
    exact Or.inr rfl

end Helpers

/-! ### Unamended Printed Implication Clauses -/

section Erratum1

private lemma erratum1_eval_bot_imp {flat : IntFormula ℕ → ℕ} (hbot0 : flat .bot ≠ 0) (a : ℕ) :
    ((IntFormula.var (flat .bot)).imp (.var a)).eval (fun k : ℕ ↦ decide (k = 0)) = true := by
  have hvbot : decide (flat .bot = 0) = false := decide_eq_false hbot0
  rw [IntFormula.eval_imp, IntFormula.eval_var, IntFormula.eval_var]
  change decide (flat .bot = 0) ⇨ decide (a = 0) = (⊤ : Bool)
  rw [hvbot]
  exact @bot_himp Bool _ (decide (a = 0))

private lemma erratum1_printed_modMints_not_provable {flat : IntFormula ℕ → ℕ}
    (hflatVar : ∀ p : ℕ, flat (.var p) = p)
    (hinj : Set.InjOn flat
      (insert .bot {χ | χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0))})) :
    ¬ IntProvable
        (printedModMintsClauses flat
          {χ | χ ∈ IntFormula.subformulaList ((IntFormula.var 0).imp (.var 0))})
        (.var (flat ((IntFormula.var 0).imp (.var 0)))) := by
  let φ : IntFormula ℕ := (IntFormula.var 0).imp (.var 0)
  let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList φ}
  intro hprov
  let v : ℕ → Bool := fun a ↦ decide (a = 0)
  obtain ⟨hφ0, hbot0⟩ := erratum1_flat_ne_zero hflatVar hinj
  have hvMod : IntFormula.ModelsTheory v (printedModMintsClauses flat Ξ) := by
    intro θ hθ
    rw [printedModMintsClauses_def] at hθ
    rcases hθ with hcomplex | ⟨x, rfl⟩
    · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, hχ, hθ'⟩
      exact erratum1_eval_complex hχ hθ'
    · exact erratum1_eval_bot_imp hbot0 x
  have heval := hprov.eval_eq_top hvMod
  rw [IntFormula.eval_var] at heval
  change decide (flat φ = 0) = true at heval
  exact hφ0 (decide_eq_true_iff.mp heval)

/-- Counterexample showing that under the unamended implication clauses `printedImpClauses`,
`φ = 0 → 0` satisfies `φ.BotOnlyImpConsequent`, `⊢ φ[♭⊥/⊥]`, and `⊢ φ`, yet
`printedMintsClauses flat φ.subformulaList y ⊬ ♭φ`. -/
theorem erratum1_printed_mints_counterexample :
    ∃ (φ : IntFormula ℕ) (flat : IntFormula ℕ → ℕ) (y : ℕ),
      IntFormula.BotOnlyImpConsequent φ ∧
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot {χ | χ ∈ IntFormula.subformulaList φ}) ∧
      y ∉ flat '' insert .bot {χ | χ ∈ IntFormula.subformulaList φ} ∧
      IntProvable (∅ : Set (IntFormula ℕ)) (IntFormula.substBot (flat .bot) φ) ∧
      IntProvable (∅ : Set (IntFormula ℕ)) φ ∧
      ¬ IntProvable (printedMintsClauses flat (IntFormula.subformulaList φ) y)
          (.var (flat φ)) := by
  classical
  let φ : IntFormula ℕ := (IntFormula.var 0).imp (.var 0)
  let Ξlist : List (IntFormula ℕ) := IntFormula.subformulaList φ
  let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ Ξlist}
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ((IntFormula.bot :: Ξlist).toFinset.image flat)
  have hyFresh : y ∉ flat '' insert .bot Ξ := by
    rintro ⟨χ, hχ, rfl⟩
    refine hy (Finset.mem_image.mpr ⟨χ, List.mem_toFinset.mpr ?_, rfl⟩)
    exact List.mem_cons.mpr (by simpa [Ξ, Ξlist] using hχ)
  refine ⟨φ, flat, y, ⟨trivial, trivial⟩, hflatVar, hinj, hyFresh, IntProvable.imp_refl (.var 0),
    IntProvable.imp_refl (.var 0), fun hprov ↦ ?_⟩
  let v : ℕ → Bool := fun a ↦ decide (a = 0)
  obtain ⟨hφ0, hbot0⟩ := erratum1_flat_ne_zero hflatVar hinj
  have hvMod : IntFormula.ModelsTheory v (printedMintsClauses flat Ξlist y) := by
    intro θ hθ
    rw [printedMintsClauses_def] at hθ
    rcases hθ with (hcomplex | (rfl | rfl)) | ⟨ψ, _, rfl⟩
    · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, hχ, hθ'⟩
      exact erratum1_eval_complex hχ hθ'
    · have hle : (IntFormula.conjFormulas (Ξlist.map (fun ψ ↦ IntFormula.var (flat ψ)))).eval v ≤
          (IntFormula.var (flat φ)).eval v :=
        conjFormulas_eval_le_of_mem v
          (List.mem_map.mpr ⟨φ, IntFormula.self_mem_subformulaList φ, rfl⟩)
      have hvφ : (IntFormula.var (flat φ)).eval v = false := by
        rw [IntFormula.eval_var]
        exact decide_eq_false hφ0
      have hconj : (IntFormula.conjFormulas
          (Ξlist.map (fun ψ ↦ IntFormula.var (flat ψ)))).eval v = false := by
        rw [hvφ] at hle
        exact Bool.eq_false_of_le_false hle
      rw [IntFormula.eval_imp, IntFormula.eval_and, hconj, himp_eq_top_iff]
      exact inf_le_left.trans bot_le
    · exact erratum1_eval_bot_imp hbot0 y
    · exact erratum1_eval_bot_imp hbot0 (flat ψ)
  have heval := hprov.eval_eq_top hvMod
  rw [IntFormula.eval_var] at heval
  change decide (flat φ = 0) = true at heval
  exact hφ0 (decide_eq_true_iff.mp heval)

/-- Counterexample showing that under the unamended implication clauses `printedImpClauses`,
`⊢ φ` holds for `φ = 0 → 0` while `printedModMintsClauses flat Ξ ⊬ ♭φ`. -/
theorem erratum1_printed_modMints_counterexample :
    ∃ (φ : IntFormula ℕ) (flat : IntFormula ℕ → ℕ),
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot {χ | χ ∈ IntFormula.subformulaList φ}) ∧
      IntProvable (∅ : Set (IntFormula ℕ)) φ ∧
      ¬ IntProvable (printedModMintsClauses flat {χ | χ ∈ IntFormula.subformulaList φ})
          (.var (flat φ)) := by
  let φ : IntFormula ℕ := (IntFormula.var 0).imp (.var 0)
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  exact ⟨φ, flat, hflatVar, hinj, IntProvable.imp_refl (.var 0),
    erratum1_printed_modMints_not_provable hflatVar hinj⟩

/-- Counterexample showing that under the unamended implication clauses `printedImpClauses`,
`♭0, ∅, N_printed ⊢ ♭0` holds while `∅, N_printed ⊬ ♭(0 → 0)`. -/
theorem erratum1_printed_reductions_imp_counterexample :
    ∃ (flat : IntFormula ℕ → ℕ),
      let φ : IntFormula ℕ := (IntFormula.var 0).imp (.var 0)
      let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList φ}
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot Ξ) ∧
      IntProvable (insert (.var (flat (.var 0))) (∅ ∪ printedModMintsClauses flat Ξ))
        (.var (flat (.var 0))) ∧
      ¬ IntProvable (∅ ∪ printedModMintsClauses flat Ξ) (.var (flat φ)) := by
  let φ : IntFormula ℕ := (IntFormula.var 0).imp (.var 0)
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  refine ⟨flat, hflatVar, hinj, .hyp (Set.mem_insert _ _), ?_⟩
  simpa only [Set.empty_union] using erratum1_printed_modMints_not_provable hflatVar hinj

/-- Counterexample showing that under the unamended implication clauses `printedImpClauses`,
`⊩_∅ (0 → 0)` holds while `[∅], N_printed ⊬ ♭(0 → 0)`. -/
theorem erratum1_printed_correspondence_counterexample :
    ∃ (φ : IntFormula ℕ) (flat : IntFormula ℕ → ℕ),
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot {χ | χ ∈ IntFormula.subformulaList φ}) ∧
      BaseExtension.suppEmpty (∅ : BaseExtension.Base ℕ) φ ∧
      ¬ IntProvable (BaseExtension.baseToClauses (∅ : BaseExtension.Base ℕ) ∪
          printedModMintsClauses flat {χ | χ ∈ IntFormula.subformulaList φ}) (.var (flat φ)) := by
  let φ : IntFormula ℕ := (IntFormula.var 0).imp (.var 0)
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  refine ⟨φ, flat, hflatVar, hinj, (BaseExtension.suppEmpty_imp _ _ _).mpr fun _ _ h ↦ h, ?_⟩
  simpa only [BaseExtension.baseToClauses_empty, Set.empty_union] using
    erratum1_printed_modMints_not_provable hflatVar hinj

end Erratum1

/-! ### Unsubstituted Falsum Replacement -/

section Erratum2

/-- Counterexample showing that for `φ = (0 → ⊥) → (0 → 1)` (which satisfies
`BotOnlyImpConsequent`), every valid flattening `(flat, y)` satisfies
`mintsClauses flat φ.subformulaList y ⊢ ♭φ`, whereas `⊢ φ[♭⊥/⊥]` fails in Boolean valuation
semantics. -/
theorem erratum2_mints_botSubst_counterexample :
    let φ : IntFormula ℕ := (IntFormula.var 0).neg.imp ((IntFormula.var 0).imp (.var 1))
    IntFormula.BotOnlyImpConsequent φ ∧
    ∀ (flat : IntFormula ℕ → ℕ) (y : ℕ),
      (∀ p : ℕ, flat (.var p) = p) →
      Set.InjOn flat (insert .bot {χ | χ ∈ IntFormula.subformulaList φ}) →
      y ∉ flat '' insert .bot {χ | χ ∈ IntFormula.subformulaList φ} →
      IntProvable (ClausalTranslation.mintsClauses flat (IntFormula.subformulaList φ) y)
        (.var (flat φ)) ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) (IntFormula.substBot (flat .bot) φ) := by
  dsimp only
  let φ : IntFormula ℕ := (IntFormula.var 0).neg.imp ((IntFormula.var 0).imp (.var 1))
  have hcond : IntFormula.BotOnlyImpConsequent φ := ⟨trivial, trivial, trivial⟩
  have hprov : IntProvable (∅ : Set (IntFormula ℕ)) φ := by
    dsimp only [φ]
    rw [IntFormula.neg_def, ← IntProvable.insert_iff, ← IntProvable.insert_iff]
    exact .mp (.axEFQ (.var 1))
      (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))
  refine ⟨hcond, fun flat y hflatVar hinj hy ↦ ⟨?_, fun hsubst ↦ ?_⟩⟩
  · exact (ClausalTranslation.intProvable_mints_iff
      (IntFormula.isSubformulaClosed_subformulaList φ)
      (IntFormula.self_mem_subformulaList φ) hinj hy).mp hprov
  · have hbotMem : (.bot : IntFormula ℕ) ∈
        insert (.bot : IntFormula ℕ) {χ | χ ∈ IntFormula.subformulaList φ} :=
      Set.mem_insert _ _
    have hvar1Mem : IntFormula.var 1 ∈
        insert (.bot : IntFormula ℕ) {χ | χ ∈ IntFormula.subformulaList φ} :=
      Set.mem_insert_of_mem _ (IntFormula.mem_subformulaList_iff.mpr
        (.imp_right _ (.imp_right _ (.refl (.var 1)))))
    have hbotNeOne : flat .bot ≠ 1 := fun heq ↦ by
      have hEq := hinj hbotMem hvar1Mem (heq.trans (hflatVar 1).symm)
      cases hEq
    let v : ℕ → Bool := fun a ↦ decide (a = 0 ∨ a = flat .bot)
    have heval := hsubst.eval_eq_top (v := v) (IntFormula.modelsTheory_empty v)
    simp only [IntFormula.substBot_imp, IntFormula.substBot_neg, IntFormula.substBot_var,
      IntFormula.eval_imp, IntFormula.eval_var] at heval
    have hv0 : v 0 = true := by simp [v]
    have hvbot : v (flat .bot) = true := by simp [v]
    have hv1 : v 1 = false := by simp [v, hbotNeOne.symm]
    rw [hv0, hvbot, hv1] at heval
    simp at heval

/-- Concrete existential witness showing the hypotheses of `erratum2_mints_botSubst_counterexample`
are jointly inhabited over `ℕ`. -/
theorem exists_erratum2_mints_botSubst_counterexample :
    ∃ (φ : IntFormula ℕ) (flat : IntFormula ℕ → ℕ) (y : ℕ),
      IntFormula.BotOnlyImpConsequent φ ∧
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot {χ | χ ∈ IntFormula.subformulaList φ}) ∧
      y ∉ flat '' insert .bot {χ | χ ∈ IntFormula.subformulaList φ} ∧
      IntProvable (ClausalTranslation.mintsClauses flat (IntFormula.subformulaList φ) y)
        (.var (flat φ)) ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) (IntFormula.substBot (flat .bot) φ) := by
  classical
  let φ : IntFormula ℕ := (IntFormula.var 0).neg.imp ((IntFormula.var 0).imp (.var 1))
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    ((IntFormula.bot :: IntFormula.subformulaList φ).toFinset.image flat)
  have hyFresh : y ∉ flat '' insert .bot {χ | χ ∈ IntFormula.subformulaList φ} := by
    rintro ⟨χ, hχ, rfl⟩
    refine hy (Finset.mem_image.mpr ⟨χ, List.mem_toFinset.mpr ?_, rfl⟩)
    exact List.mem_cons.mpr (by simpa using hχ)
  have herr := erratum2_mints_botSubst_counterexample
  exact ⟨φ, flat, y, herr.1, hflatVar, hinj, hyFresh, herr.2 flat y hflatVar hinj hyFresh⟩

end Erratum2

/-! ### Unrestricted Bases in Base-Clause Correspondence -/

section Erratum3

/-- Compound-formula counterexample showing that without forbidding auxiliary flattening atoms from
appearing in `B`, `φ = 0 ∧ 1` fails the forward correspondence implication for
`B = { ε ⇒ ♭(0 ∧ 1) }`. -/
theorem erratum3_correspondence_compound_counterexample :
    let φ : IntFormula ℕ := (IntFormula.var 0).and (.var 1)
    let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList φ}
    ∀ (flat : IntFormula ℕ → ℕ),
      (∀ p : ℕ, flat (.var p) = p) →
      Set.InjOn flat (insert .bot Ξ) →
      let B : BaseExtension.Base ℕ := {BaseExtension.AtomicRule.nullary (flat φ)}
      IntProvable (BaseExtension.baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
        (.var (flat φ)) ∧
      ¬ BaseExtension.suppEmpty B φ := by
  dsimp only
  let φ : IntFormula ℕ := (IntFormula.var 0).and (.var 1)
  let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList φ}
  intro flat hflatVar hinj
  let B : BaseExtension.Base ℕ := {BaseExtension.AtomicRule.nullary (flat φ)}
  refine ⟨.hyp (Set.mem_union_left _ ⟨_, Set.mem_singleton _,
    BaseExtension.ruleToFormula_nullary (flat φ)⟩), fun hsupp ↦ ?_⟩
  rw [BaseExtension.suppEmpty_and, BaseExtension.suppEmpty_var] at hsupp
  have hmem := mem_of_baseDerives_singleton_nullary hsupp.1
  rcases hmem with hfalse | heq
  · exact hfalse
  · have hvar0 : IntFormula.var 0 ∈ insert (.bot : IntFormula ℕ) Ξ :=
      Set.mem_insert_of_mem _ (IntFormula.mem_subformulaList_iff.mpr (.and_left (.var 1) (.refl _)))
    have hφ : φ ∈ insert (.bot : IntFormula ℕ) Ξ :=
      Set.mem_insert_of_mem _ (IntFormula.self_mem_subformulaList φ)
    have hEq := hinj hvar0 hφ ((hflatVar 0).trans heq)
    dsimp only [φ] at hEq
    cases hEq

/-- Concrete existential witness of `erratum3_correspondence_compound_counterexample` over `ℕ`. -/
theorem exists_erratum3_correspondence_compound_counterexample :
    ∃ (φ : IntFormula ℕ) (flat : IntFormula ℕ → ℕ) (B : BaseExtension.Base ℕ),
      let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList φ}
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot Ξ) ∧
      IntProvable (BaseExtension.baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
        (.var (flat φ)) ∧
      ¬ BaseExtension.suppEmpty B φ := by
  let φ : IntFormula ℕ := (IntFormula.var 0).and (.var 1)
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  have herr := erratum3_correspondence_compound_counterexample flat hflatVar hinj
  exact ⟨φ, flat, {BaseExtension.AtomicRule.nullary (flat φ)}, hflatVar, hinj, herr⟩

/-- Falsum counterexample showing that without forbidding `flat ⊥` from appearing in `B`, `φ = ⊥`
fails the forward correspondence implication for `B = { ε ⇒ ♭⊥ }`. -/
theorem erratum3_correspondence_bot_counterexample :
    let φ : IntFormula ℕ := .bot
    let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList φ}
    ∀ (flat : IntFormula ℕ → ℕ),
      let B : BaseExtension.Base ℕ := {BaseExtension.AtomicRule.nullary (flat .bot)}
      IntProvable (BaseExtension.baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
        (.var (flat φ)) ∧
      ¬ BaseExtension.suppEmpty B φ := by
  dsimp only
  intro flat
  let B : BaseExtension.Base ℕ := {BaseExtension.AtomicRule.nullary (flat .bot)}
  refine ⟨.hyp (Set.mem_union_left _ ⟨_, Set.mem_singleton _,
    BaseExtension.ruleToFormula_nullary (flat .bot)⟩), fun hsupp ↦ ?_⟩
  rw [BaseExtension.suppEmpty_bot] at hsupp
  have hmem := mem_of_baseDerives_singleton_nullary
    ((BaseExtension.suppEmpty_var B (flat .bot + 1)).mp (hsupp (flat .bot + 1)))
  rcases hmem with hfalse | heq
  · exact hfalse
  · omega

/-- Concrete existential witness of `erratum3_correspondence_bot_counterexample` over `ℕ`. -/
theorem exists_erratum3_correspondence_bot_counterexample :
    ∃ (flat : IntFormula ℕ → ℕ) (B : BaseExtension.Base ℕ),
      let Ξ : Set (IntFormula ℕ) :=
        {χ | χ ∈ IntFormula.subformulaList (IntFormula.bot : IntFormula ℕ)}
      (∀ p : ℕ, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot Ξ) ∧
      IntProvable (BaseExtension.baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
        (.var (flat .bot)) ∧
      ¬ BaseExtension.suppEmpty B .bot := by
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn (.bot : IntFormula ℕ)
  have herr := erratum3_correspondence_bot_counterexample flat
  exact ⟨flat, {BaseExtension.AtomicRule.nullary (flat .bot)}, hflatVar, hinj, herr⟩

end Erratum3

end PaperErrata

end Papers.arxiv_2503_05360
