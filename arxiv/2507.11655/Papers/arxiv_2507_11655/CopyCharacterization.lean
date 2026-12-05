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

public import Papers.arxiv_2507_11655.Justification

/-!
# Copy Operation and Alternative Answer Set Characterization (Section 3.2)

This module proves the main structural results of Section 3.2 of Kabir, Chakraborty, and Meel,
*Counting Answer Sets of Disjunctive Answer Set Programs* (`arXiv:2507.11655`):

* `satisfiable_copyCheckCNF_iff`: semantic characterization of satisfiability of
  `Copy(P)|_{τ_M} ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x'`.
* `lemma_copy_reduct_are_equal_part1`, `lemma_copy_reduct_are_equal_part2`,
  `lemma_copy_reduct_are_equal` (**Lemma 2**, `lemma:copy_reduct_are_equal`, `main.tex` L560–567):
  equivalence between the unit-propagated copy formula and both loop-atom and all-atom
  reduct justification formulas under `τ_M ⊨ Comp(P)`.
* `lemma_alternative_answer_set_def` (**Lemma 3**, `prop:definition`, `main.tex` L571–575):
  alternative characterization of answer sets for disjunctive logic programs via `Copy(P)`.
-/

public section

namespace Papers.arxiv_2507_11655

open Cslib.Logic.PL

namespace Program

variable {V : Type*}

/-- Semantic characterization of satisfiability of `P.copyCheckCNF M`. -/
theorem satisfiable_copyCheckCNF_iff [DecidableEq V] (P : Program V) (M : Finset V) :
    (P.copyCheckCNF M).Satisfiable ↔
      ∃ σ : CopyVar V → Bool,
        (∀ x ∈ P.atoms, σ (.orig x) = tauOf M x) ∧
        P.copyCNF.eval σ = true ∧
        ∃ x ∈ P.loopAtomList, x ∈ M ∧ σ (.copy x) = false := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hres, x, hxLA, hxM, hxσ⟩ := (eval_copyCheckCNF_eq_true_iff P M σ).mp hσ
    let σ' : CopyVar V → Bool := fun v => (P.tauPartial M v).getD (σ v)
    have hσ'part : ∀ v b, P.tauPartial M v = some b → σ' v = b := by
      intro v b hb
      simp [σ', hb]
    have hσ'orig : ∀ a ∈ P.atoms, σ' (.orig a) = tauOf M a := fun a ha =>
      hσ'part (.orig a) (tauOf M a) (tauPartial_orig_of_mem ha)
    have hσ'eval : P.copyCNF.eval σ' = true := by
      rw [← CNF.eval_restrictBy hσ'part]
      have hcongr : (P.copyCNF.restrictBy (P.tauPartial M)).eval σ' =
          (P.copyCNF.restrictBy (P.tauPartial M)).eval σ := by
        apply CNF.eval_congr
        intro v hv
        have hnone := (CNF.vars_restrictBy_subset P.copyCNF (P.tauPartial M) v hv).2
        simp [σ', hnone]
      exact hcongr.trans hres
    refine ⟨σ', hσ'orig, hσ'eval, x, hxLA, hxM, ?_⟩
    simpa [σ'] using hxσ
  · rintro ⟨σ, horig, heval, x, hxLA, hxM, hxfalse⟩
    refine ⟨σ, (eval_copyCheckCNF_eq_true_iff P M σ).mpr ?_⟩
    have hpart : ∀ v b, P.tauPartial M v = some b → σ v = b := by
      intro v b hb
      obtain ⟨a, ha, rfl, rfl⟩ := (tauPartial_eq_some_iff P M v b).mp hb
      exact horig a ha
    exact ⟨(CNF.eval_restrictBy hpart).trans heval, x, hxLA, hxM, hxfalse⟩

/-- **Lemma 2, Part 1** (`lemma:copy_reduct_are_equal`, `main.tex` L560–564):
for any program `P` and interpretation `M ⊆ at(P)` with `τ_M ⊨ Comp(P)`,
`Copy(P)|_{τ_M} ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x'` is satisfiable iff
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋀_{x ∈ τ_M⁺ \ LA(P)} x ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x` is satisfiable. -/
theorem lemma_copy_reduct_are_equal_part1 [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hcomp : P.clarkCompletion.eval (tauOf M) = true) :
    (P.copyCheckCNF M).Satisfiable ↔ (P.loopAtomCheckCNF M).Satisfiable := by
  have hmod : P.IsModel M := isModel_of_eval_clarkCompletion hcomp
  rw [satisfiable_copyCheckCNF_iff, satisfiable_loopAtomCheckCNF_iff P hsub]
  constructor
  · rintro ⟨σ, horig, heval, x₀, hx₀LA, hx₀M, hx₀f⟩
    obtain ⟨ht1, ht2⟩ := (eval_copyCNF_eq_true_iff P σ).mp heval
    have hcopy_sub : ∀ x ∈ P.loopAtoms, σ (.copy x) = true → x ∈ M := by
      intro x hxLA hxTrue
      have hxList : x ∈ P.loopAtomList := mem_loopAtoms_iff_mem_loopAtomList.mp hxLA
      have hcl := ht1 x hxList hxTrue
      rw [horig x (P.loopAtoms_subset_atoms hxLA)] at hcl
      exact (tauOf_eq_true_iff M x).mp hcl
    let M' : Finset V := (M \ P.loopAtoms) ∪ (P.loopAtoms.filter fun x => σ (.copy x) = true)
    have hM'sub : M' ⊆ M := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact (Finset.mem_sdiff.mp hv1).1
      · obtain ⟨hvLA, hvTrue⟩ := Finset.mem_filter.mp hv2
        exact hcopy_sub v hvLA hvTrue
    have hpsi : ∀ v ∈ P.atoms, σ (P.psiVar v) = tauOf M' v := by
      intro v hvAt
      by_cases hvLA : v ∈ P.loopAtomList
      · rw [psiVar_of_mem hvLA]
        have hvLA' : v ∈ P.loopAtoms := mem_loopAtoms_iff_mem_loopAtomList.mpr hvLA
        cases hσv : σ (.copy v)
        · symm
          rw [tauOf_eq_false_iff]
          intro hvM'
          rcases Finset.mem_union.mp hvM' with hv1 | hv2
          · exact (Finset.mem_sdiff.mp hv1).2 hvLA'
          · have hvt := (Finset.mem_filter.mp hv2).2
            simp [hσv] at hvt
        · symm
          rw [tauOf_eq_true_iff]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvLA', hσv⟩)
      · rw [psiVar_of_notMem hvLA, horig v hvAt]
        have hvNotLA : v ∉ P.loopAtoms := fun h => hvLA (mem_loopAtoms_iff_mem_loopAtomList.mp h)
        rw [Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff]
        exact ⟨fun hvM => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvM, hvNotLA⟩),
          fun hvM' => hM'sub hvM'⟩
    refine ⟨M', hM'sub, fun y hyM hyNotLA => ?_,
      ⟨x₀, hx₀M, mem_loopAtomList_iff.mp hx₀LA, ?_⟩, ?_⟩
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hyM, fun h => hyNotLA (mem_loopAtoms_iff.mp h)⟩)
    · intro hx₀M'
      rcases Finset.mem_union.mp hx₀M' with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (mem_loopAtoms_iff_mem_loopAtomList.mpr hx₀LA)
      · have ht := (Finset.mem_filter.mp h2).2
        simp [hx₀f] at ht
    · rw [isModel_reduct_iff]
      intro r hr hneg hpos
      by_cases hheadLA : ∃ a ∈ r.head, a ∈ P.loopAtomList
      · have hposσ : ∀ b ∈ r.posBody, σ (P.psiVar b) = true := by
          intro b hb
          rw [hpsi b (mem_atoms.mpr ⟨r, hr, Or.inr (Or.inl hb)⟩)]
          exact (tauOf_eq_true_iff M' b).mpr (hpos b hb)
        have hnegσ : ∀ c ∈ r.negBody, σ (.orig c) = false := by
          intro c hc
          rw [horig c (mem_atoms.mpr ⟨r, hr, Or.inr (Or.inr hc)⟩)]
          exact (tauOf_eq_false_iff M c).mpr (hneg c hc)
        obtain ⟨a, ha, haσ⟩ := ht2 r hr hheadLA hposσ hnegσ
        rw [hpsi a (mem_atoms.mpr ⟨r, hr, Or.inl ha⟩), tauOf_eq_true_iff] at haσ
        exact ⟨a, ha, haσ⟩
      · push Not at hheadLA
        have hposM : ∀ b ∈ r.posBody, b ∈ M := fun b hb => hM'sub (hpos b hb)
        obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_imp M r).mp (hmod r hr) hposM hneg
        have haNotLA : a ∉ P.loopAtoms := fun h =>
          hheadLA a ha (mem_loopAtoms_iff_mem_loopAtomList.mp h)
        exact ⟨a, ha, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haM, haNotLA⟩)⟩
  · rintro ⟨M', hM'sub, hkeep, ⟨x₀, hx₀M, hx₀LA, hx₀M'⟩, hM'mod⟩
    let σ : CopyVar V → Bool := fun v =>
      match v with
      | .orig x => tauOf M x
      | .copy x => tauOf M' x
    have hpsi : ∀ v, σ (P.psiVar v) = tauOf M' v := by
      intro v
      by_cases hvLA : v ∈ P.loopAtomList
      · rw [psiVar_of_mem hvLA]
      · rw [psiVar_of_notMem hvLA]
        change tauOf M v = tauOf M' v
        rw [Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff]
        exact ⟨fun hvM => hkeep v hvM (fun h => hvLA (mem_loopAtomList_iff.mpr h)),
          fun hvM' => hM'sub hvM'⟩
    refine ⟨σ, fun _ _ => rfl, (eval_copyCNF_eq_true_iff P σ).mpr ⟨?_, ?_⟩,
      x₀, mem_loopAtomList_iff.mpr hx₀LA, hx₀M, (tauOf_eq_false_iff M' x₀).mpr hx₀M'⟩
    · intro x _ hxTrue
      exact (tauOf_eq_true_iff M x).mpr (hM'sub ((tauOf_eq_true_iff M' x).mp hxTrue))
    · intro r hr _ hposσ hnegσ
      have hpos : ∀ b ∈ r.posBody, b ∈ M' := fun b hb =>
        (tauOf_eq_true_iff M' b).mp (hpsi b ▸ hposσ b hb)
      have hneg : ∀ c ∈ r.negBody, c ∉ M := fun c hc =>
        (tauOf_eq_false_iff M c).mp (hnegσ c hc)
      obtain ⟨a, ha, haM'⟩ := (isModel_reduct_iff P M M').mp hM'mod r hr hneg hpos
      exact ⟨a, ha, by rw [hpsi a]; exact (tauOf_eq_true_iff M' a).mpr haM'⟩

/-- **Lemma 2, Part 2** (`lemma:copy_reduct_are_equal`, `main.tex` L560–566):
for any program `P` and interpretation `M ⊆ at(P)` with `τ_M ⊨ Comp(P)`,
`Copy(P)|_{τ_M} ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x'` is satisfiable iff
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋁_{x ∈ τ_M⁺} ¬x` is satisfiable. -/
theorem lemma_copy_reduct_are_equal_part2 [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hcomp : P.clarkCompletion.eval (tauOf M) = true) :
    (P.copyCheckCNF M).Satisfiable ↔ (P.allAtomCheckCNF M).Satisfiable := by
  rw [lemma_copy_reduct_are_equal_part1 P hsub hcomp]
  constructor
  · intro hsat
    obtain ⟨M', hM'sub, _, ⟨x, hxM, _, hxM'⟩, hM'mod⟩ :=
      (satisfiable_loopAtomCheckCNF_iff P hsub).mp hsat
    have hss : M' ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hM'sub, fun heq => hxM' (heq ▸ hxM)⟩
    exact (satisfiable_allAtomCheckCNF_iff P hsub).mpr ⟨M', hss, hM'mod⟩
  · exact lemma_cyclic_atom_suffices P hsub hcomp

/-- **Lemma 2** (`lemma:copy_reduct_are_equal`, `main.tex` L560–567): combined statement of Parts 1
and 2. -/
theorem lemma_copy_reduct_are_equal [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hcomp : P.clarkCompletion.eval (tauOf M) = true) :
    ((P.copyCheckCNF M).Satisfiable ↔ (P.loopAtomCheckCNF M).Satisfiable) ∧
      ((P.copyCheckCNF M).Satisfiable ↔ (P.allAtomCheckCNF M).Satisfiable) :=
  ⟨lemma_copy_reduct_are_equal_part1 P hsub hcomp, lemma_copy_reduct_are_equal_part2 P hsub hcomp⟩

/-- **Lemma 3** (`prop:definition`, `main.tex` L571–575):
for a program `P` and any interpretation `M ⊆ at(P)` with `τ_M ⊨ Comp(P)`, `M` is an answer set
of `P` iff `Copy(P)|_{τ_M} ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x'` is unsatisfiable. -/
theorem lemma_alternative_answer_set_def [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hcomp : P.clarkCompletion.eval (tauOf M) = true) :
    P.IsAnswerSet M ↔ ¬ (P.copyCheckCNF M).Satisfiable := by
  rw [lemma_copy_reduct_are_equal_part2 P hsub hcomp, satisfiable_allAtomCheckCNF_iff P hsub]
  have hmod : P.IsModel M := isModel_of_eval_clarkCompletion hcomp
  constructor
  · rintro ⟨_, _, hmin⟩ ⟨M', hss, hM'mod⟩
    exact hmin M' hss hM'mod
  · intro hunsat
    exact ⟨hsub, hmod, fun M' hss hM'mod => hunsat ⟨M', hss, hM'mod⟩⟩

end Program

end Papers.arxiv_2507_11655
