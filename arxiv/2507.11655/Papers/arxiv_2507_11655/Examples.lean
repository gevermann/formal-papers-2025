module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Supratik Chakraborty,
   Kuldeep S Meel, "Counting Answer Sets of Disjunctive Answer Set Programs", arXiv:2507.11655,
   https://arxiv.org/abs/2507.11655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11655.Counting

/-!
# Running Example and Non-Vacuity Witnesses (Example 1 & Appendix A)

This module formalizes the running disjunctive non-tight logic program from Example 1
(`main.tex` L356–365) and its four continuations in Appendix A (`main.tex` L896–941), and uses it
to establish joint non-vacuity of Propositions 1–2, Lemmas 1–4, and Theorem 1 on a concrete
non-degenerate disjunctive program with both answer sets and non-answer-set completion models.

## Main definitions

* `ExampleAtom`: the five atoms `{p₀, p₁, q₀, q₁, w}` of Example 1.
* `exampleProgram`: the seven-rule disjunctive program `P = {r₁, …, r₇}`.
* `exampleM1`, `exampleM2`: the two Clark completion models `{p₀, w, q₀, q₁}` and
  `{p₁, w, q₀, q₁}`.

## Main results

* `exampleProgram_isDisjunctive`, `exampleProgram_not_isTight`, `exampleProgram_loopAtoms`:
  `P` is disjunctive, non-tight, and has `LA(P) = {q₁, w}`.
* `exampleM1_isAnswerSet`, `exampleM1_copyCheckCNF_unsat`, `exampleM2_not_isAnswerSet`,
  `exampleM2_copyCheckCNF_sat`: verification of all claims in Appendix A.
* `exampleProgram_counts`: `#φ₁ = 2`, `#∃ X φ₂ = 1`, and `|AS(P)| = 1`.
* `main_theorems_nonvacuous`: simultaneous non-degenerate inhabitation of all main theorems.
-/

public section

namespace Papers.arxiv_2507_11655

open Cslib.Logic.PL

/-- The five propositional atoms `{p₀, p₁, q₀, q₁, w}` of Example 1 (`main.tex` L356–365). -/
inductive ExampleAtom where
  /-- Atom `p₀`. -/
  | p0
  /-- Atom `p₁`. -/
  | p1
  /-- Atom `q₀`. -/
  | q0
  /-- Atom `q₁`. -/
  | q1
  /-- Atom `w`. -/
  | w
  deriving DecidableEq, Repr

/-- The running disjunctive logic program `P = {r₁, …, r₇}` from Example 1 (`main.tex` L357–358).
-/
@[expose] def exampleProgram : Program ExampleAtom :=
  ⟨[ ⟨[.p0, .p1], [], []⟩,
     ⟨[.q0, .q1], [], []⟩,
     ⟨[.q0], [.w], []⟩,
     ⟨[.q1], [.w], []⟩,
     ⟨[.w], [.p0], []⟩,
     ⟨[.w], [.p1, .q1], []⟩,
     ⟨[], [], [.w]⟩ ]⟩

/-- Interpretation `M₁ = {p₀, w, q₀, q₁}` from Appendix A (`main.tex` L902, L915, L936). -/
@[expose] def exampleM1 : Finset ExampleAtom := {.p0, .w, .q0, .q1}

/-- Interpretation `M₂ = {p₁, w, q₀, q₁}` from Appendix A (`main.tex` L903, L916, L938). -/
@[expose] def exampleM2 : Finset ExampleAtom := {.p1, .w, .q0, .q1}

/-- The proper reduct submodel `{p₁, q₀} ⊂ M₂` witnessing non-justification of `q₁` and `w`
(Appendix A, `main.tex` L905–906). -/
@[expose] def exampleM2Sub : Finset ExampleAtom := {.p1, .q0}

/-- `at(P) = {p₀, p₁, q₀, q₁, w}` for Example 1. -/
theorem exampleProgram_atoms :
    exampleProgram.atoms = {.p0, .p1, .q0, .q1, .w} := by
  decide

/-- Example 1 is a disjunctive logic program (`|Head(r₁)| = 2 ≥ 2`). -/
theorem exampleProgram_isDisjunctive : exampleProgram.IsDisjunctive := by
  refine ⟨⟨[.p0, .p1], [], []⟩, List.mem_cons_self, ?_⟩
  decide

/-- The loop atoms of Example 1 are exactly `{q₁, w}` (`main.tex` L364, L926). -/
theorem exampleProgram_loopAtoms : exampleProgram.loopAtoms = {.q1, .w} := by
  decide

/-- Example 1 is non-tight (`LA(P) ≠ ∅`). -/
theorem exampleProgram_not_isTight : ¬ exampleProgram.IsTight := by
  rw [Program.isTight_iff_loopAtoms_eq_empty, exampleProgram_loopAtoms]
  decide

/-- `M₁ ⊆ at(P)`. -/
theorem exampleM1_subset_atoms : exampleM1 ⊆ exampleProgram.atoms := by
  decide

/-- `M₂ ⊆ at(P)`. -/
theorem exampleM2_subset_atoms : exampleM2 ⊆ exampleProgram.atoms := by
  decide

/-- `M₁` satisfies Clark completion `Comp(P)`. -/
theorem exampleM1_models_clarkCompletion :
    exampleProgram.clarkCompletion.eval (tauOf exampleM1) = true := by
  decide

/-- `M₂` satisfies Clark completion `Comp(P)` (Appendix A, `main.tex` L903). -/
theorem exampleM2_models_clarkCompletion :
    exampleProgram.clarkCompletion.eval (tauOf exampleM2) = true := by
  decide

/-- `{p₁, q₀} ⊂ M₂` satisfies the reduct `P^{M₂}` (Appendix A, `main.tex` L905). -/
theorem exampleM2Sub_ssubset_and_models_reduct :
    exampleM2Sub ⊂ exampleM2 ∧ (exampleProgram.reduct exampleM2).IsModel exampleM2Sub := by
  refine ⟨by decide, ?_⟩
  rw [Program.isModel_reduct_iff]
  intro r hr hneg hpos
  simp only [exampleProgram, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.p1, by decide, by decide⟩
  · exact ⟨.q0, by decide, by decide⟩
  · exfalso; exact absurd (hpos .w List.mem_cons_self) (by decide)
  · exfalso; exact absurd (hpos .w List.mem_cons_self) (by decide)
  · exfalso; exact absurd (hpos .p0 List.mem_cons_self) (by decide)
  · exfalso; exact absurd (hpos .q1 (by decide)) (by decide)
  · exfalso; exact hneg .w List.mem_cons_self (by decide)

/-- Atoms `q₁` and `w` are not justified in `M₂` (Appendix A, `main.tex` L906, L918–919). -/
theorem exampleM2_q1_w_not_justified :
    exampleProgram.IsNotJustified exampleM2 .q1 ∧
      exampleProgram.IsNotJustified exampleM2 .w := by
  obtain ⟨hss, hmod⟩ := exampleM2Sub_ssubset_and_models_reduct
  exact ⟨⟨by decide, exampleM2Sub, hss, hmod, by decide⟩,
    ⟨by decide, exampleM2Sub, hss, hmod, by decide⟩⟩

/-- `M₂` is not an answer set of `P` (Appendix A, `main.tex` L916). -/
theorem exampleM2_not_isAnswerSet : ¬ exampleProgram.IsAnswerSet exampleM2 := by
  intro hAS
  obtain ⟨hss, hmod⟩ := exampleM2Sub_ssubset_and_models_reduct
  exact hAS.2.2 exampleM2Sub hss hmod

/-- `Copy(P)|_{τ_{M₂}} ∧ (¬q₁' ∨ ¬w')` is satisfiable (Appendix A, `main.tex` L939). -/
theorem exampleM2_copyCheckCNF_sat :
    (exampleProgram.copyCheckCNF exampleM2).Satisfiable := by
  by_contra hunsat
  exact exampleM2_not_isAnswerSet
    ((Program.lemma_alternative_answer_set_def exampleProgram exampleM2_subset_atoms
      exampleM2_models_clarkCompletion).mpr hunsat)

/-- `M₁` is an answer set of `P` (Appendix A, `main.tex` L915, L936). -/
theorem exampleM1_isAnswerSet : exampleProgram.IsAnswerSet exampleM1 := by
  refine ⟨exampleM1_subset_atoms,
    Program.isModel_of_eval_clarkCompletion exampleM1_models_clarkCompletion, fun M' hss hmod => ?_⟩
  rw [Program.isModel_reduct_iff] at hmod
  have hp0 : ExampleAtom.p0 ∈ M' := by
    obtain ⟨a, ha, haM'⟩ := hmod ⟨[.p0, .p1], [], []⟩ (by simp [exampleProgram])
      (fun _ hc => absurd hc List.not_mem_nil) (fun _ hb => absurd hb List.not_mem_nil)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact haM'
    · exact absurd (hss.subset haM') (by decide)
  have hw : ExampleAtom.w ∈ M' := by
    obtain ⟨a, ha, haM'⟩ := hmod ⟨[.w], [.p0], []⟩ (by simp [exampleProgram])
      (fun _ hc => absurd hc List.not_mem_nil)
      (fun b hb => by simp only [List.mem_singleton] at hb; exact hb ▸ hp0)
    simp only [List.mem_singleton] at ha
    exact ha ▸ haM'
  have hq0 : ExampleAtom.q0 ∈ M' := by
    obtain ⟨a, ha, haM'⟩ := hmod ⟨[.q0], [.w], []⟩ (by simp [exampleProgram])
      (fun _ hc => absurd hc List.not_mem_nil)
      (fun b hb => by simp only [List.mem_singleton] at hb; exact hb ▸ hw)
    simp only [List.mem_singleton] at ha
    exact ha ▸ haM'
  have hq1 : ExampleAtom.q1 ∈ M' := by
    obtain ⟨a, ha, haM'⟩ := hmod ⟨[.q1], [.w], []⟩ (by simp [exampleProgram])
      (fun _ hc => absurd hc List.not_mem_nil)
      (fun b hb => by simp only [List.mem_singleton] at hb; exact hb ▸ hw)
    simp only [List.mem_singleton] at ha
    exact ha ▸ haM'
  have hsub : exampleM1 ⊆ M' := by
    intro x hx
    simp only [exampleM1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hp0
    · exact hw
    · exact hq0
    · exact hq1
  exact hss.not_subset hsub

/-- Every atom of `M₁` is justified in `M₁` (Appendix A, `main.tex` L902). -/
theorem exampleM1_all_justified :
    ∀ x ∈ exampleM1, exampleProgram.IsJustified exampleM1 x :=
  (Program.isAnswerSet_iff_forall_isJustified.mp exampleM1_isAnswerSet).2.2

/-- `Copy(P)|_{τ_{M₁}} ∧ (¬q₁' ∨ ¬w')` is unsatisfiable (Appendix A, `main.tex` L937). -/
theorem exampleM1_copyCheckCNF_unsat :
    ¬ (exampleProgram.copyCheckCNF exampleM1).Satisfiable :=
  (Program.lemma_alternative_answer_set_def exampleProgram exampleM1_subset_atoms
    exampleM1_models_clarkCompletion).mp exampleM1_isAnswerSet

/-- The Clark completion `φ₁ = Comp(P)` of Example 1 has exactly two models: `M₁` and `M₂`. -/
theorem exampleProgram_phi1_models :
    propModelsOn exampleProgram.phi1 exampleProgram.atoms = {exampleM1, exampleM2} := by
  ext M
  simp only [mem_propModelsOn, Program.eval_phi1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcomp⟩
    obtain ⟨hmod, hsup⟩ := (Program.eval_clarkCompletion_tauOf_iff exampleProgram hsub).mp hcomp
    have hw : ExampleAtom.w ∈ M := by
      by_contra hnw
      have hr7 := (Rule.satisfies_iff_imp M ⟨[], [], [.w]⟩).mp (hmod _ (by simp [exampleProgram]))
        (fun _ hb => absurd hb List.not_mem_nil)
        (fun c hc => by simp only [List.mem_singleton] at hc; exact hc ▸ hnw)
      obtain ⟨a, ha, _⟩ := hr7
      exact List.not_mem_nil ha
    have hq0 : ExampleAtom.q0 ∈ M := by
      obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_imp M ⟨[.q0], [.w], []⟩).mp
        (hmod _ (by simp [exampleProgram]))
        (fun b hb => by simp only [List.mem_singleton] at hb; exact hb ▸ hw)
        (fun _ hc => absurd hc List.not_mem_nil)
      simp only [List.mem_singleton] at ha
      exact ha ▸ haM
    have hq1 : ExampleAtom.q1 ∈ M := by
      obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_imp M ⟨[.q1], [.w], []⟩).mp
        (hmod _ (by simp [exampleProgram]))
        (fun b hb => by simp only [List.mem_singleton] at hb; exact hb ▸ hw)
        (fun _ hc => absurd hc List.not_mem_nil)
      simp only [List.mem_singleton] at ha
      exact ha ▸ haM
    have hp01 : ExampleAtom.p0 ∈ M ∨ ExampleAtom.p1 ∈ M := by
      obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_imp M ⟨[.p0, .p1], [], []⟩).mp
        (hmod _ (by simp [exampleProgram]))
        (fun _ hb => absurd hb List.not_mem_nil) (fun _ hc => absurd hc List.not_mem_nil)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl haM
      · exact Or.inr haM
    have hpNotBoth : ¬ (ExampleAtom.p0 ∈ M ∧ ExampleAtom.p1 ∈ M) := by
      rintro ⟨hp0, hp1⟩
      obtain ⟨r, hr, hp0r, _, _, hoth⟩ := hsup .p0 hp0
      simp only [exampleProgram, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hoth .p1 (by decide) (by decide) hp1
      all_goals simp at hp0r
    rcases hp01 with hp0 | hp1
    · left
      have hnp1 : ExampleAtom.p1 ∉ M := fun hp1 => hpNotBoth ⟨hp0, hp1⟩
      ext x
      cases x <;> simp [exampleM1, hp0, hnp1, hq0, hq1, hw]
    · right
      have hnp0 : ExampleAtom.p0 ∉ M := fun hp0 => hpNotBoth ⟨hp0, hp1⟩
      ext x
      cases x <;> simp [exampleM2, hnp0, hp1, hq0, hq1, hw]
  · rintro (rfl | rfl)
    · exact ⟨exampleM1_subset_atoms, exampleM1_models_clarkCompletion⟩
    · exact ⟨exampleM2_subset_atoms, exampleM2_models_clarkCompletion⟩

/-- Exact answer set set of Example 1: `AS(P) = {M₁}`. -/
theorem exampleProgram_answerSets : exampleProgram.answerSets = {exampleM1} := by
  ext M
  rw [Program.mem_answerSets, Finset.mem_singleton]
  constructor
  · intro hAS
    have hmem : M ∈ propModelsOn exampleProgram.phi1 exampleProgram.atoms :=
      mem_propModelsOn.mpr ⟨hAS.1, Program.eval_clarkCompletion_of_isAnswerSet hAS⟩
    rw [exampleProgram_phi1_models, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exact absurd hAS exampleM2_not_isAnswerSet
  · rintro rfl
    exact exampleM1_isAnswerSet

/-- Exact counts on Example 1: `#φ₁ = 2`, `#∃ X φ₂ = 1`, and `|AS(P)| = 1 = 2 - 1`. -/
theorem exampleProgram_counts :
    propModelCount exampleProgram.phi1 = 2 ∧
      projectedModelCount exampleProgram.phi2 exampleProgram.projectionSet = 1 ∧
      exampleProgram.answerSets.card = 1 := by
  have h1 : propModelCount exampleProgram.phi1 = 2 := by
    rw [propModelCount_eq_card, Program.propVarsFinset_phi1, exampleProgram_phi1_models]
    decide
  have hAS : exampleProgram.answerSets.card = 1 := by
    rw [exampleProgram_answerSets]
    decide
  have hadd := Program.theorem_answer_set_counting_add exampleProgram
  exact ⟨h1, by omega, hAS⟩

/-- Joint non-vacuity witness: there exists a disjunctive, non-tight answer set program `P`
together with two Clark completion models `M₁, M₂ ⊆ at(P)` such that `M₁` is an answer set
(`Copy(P)|_{τ_{M₁}} ∧ …` UNSAT), `M₂` is not an answer set (both all-atom and loop-atom
minimality-check formulas and `Copy(P)|_{τ_{M₂}} ∧ …` are SAT), and `#φ₁ = 2`, `#∃ X φ₂ = 1`,
`|AS(P)| = 1`. -/
theorem main_theorems_nonvacuous :
    ∃ (P : Program ExampleAtom) (M₁ M₂ : Finset ExampleAtom),
      P.IsDisjunctive ∧ ¬ P.IsTight ∧
      M₁ ⊆ P.atoms ∧ M₂ ⊆ P.atoms ∧
      P.clarkCompletion.eval (tauOf M₁) = true ∧
      P.clarkCompletion.eval (tauOf M₂) = true ∧
      P.IsAnswerSet M₁ ∧ ¬ P.IsAnswerSet M₂ ∧
      (P.allAtomCheckCNF M₂).Satisfiable ∧
      (P.loopAtomCheckCNF M₂).Satisfiable ∧
      (P.copyCheckCNF M₂).Satisfiable ∧
      ¬ (P.copyCheckCNF M₁).Satisfiable ∧
      propModelCount P.phi1 = 2 ∧
      projectedModelCount P.phi2 P.projectionSet = 1 ∧
      P.answerSets.card = 1 := by
  have hsatCopy : (exampleProgram.copyCheckCNF exampleM2).Satisfiable := exampleM2_copyCheckCNF_sat
  have hsatLoop : (exampleProgram.loopAtomCheckCNF exampleM2).Satisfiable :=
    (Program.lemma_copy_reduct_are_equal_part1 exampleProgram exampleM2_subset_atoms
      exampleM2_models_clarkCompletion).mp hsatCopy
  have hsatAll : (exampleProgram.allAtomCheckCNF exampleM2).Satisfiable :=
    (Program.lemma_copy_reduct_are_equal_part2 exampleProgram exampleM2_subset_atoms
      exampleM2_models_clarkCompletion).mp hsatCopy
  obtain ⟨h1, h2, h3⟩ := exampleProgram_counts
  exact ⟨exampleProgram, exampleM1, exampleM2, exampleProgram_isDisjunctive,
    exampleProgram_not_isTight, exampleM1_subset_atoms, exampleM2_subset_atoms,
    exampleM1_models_clarkCompletion, exampleM2_models_clarkCompletion,
    exampleM1_isAnswerSet, exampleM2_not_isAnswerSet, hsatAll, hsatLoop, hsatCopy,
    exampleM1_copyCheckCNF_unsat, h1, h2, h3⟩

end Papers.arxiv_2507_11655
