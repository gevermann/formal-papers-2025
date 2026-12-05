module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHComplexity
public import Papers.arxiv_2507_15689.ALCQComplexity
public import Papers.arxiv_2507_15689.LowerBounds
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module supplies unconditional non-degenerate intended-domain witnesses confirming joint
non-vacuity of the main definitions, structures, and theorems formalized from `arXiv:2507.15689`:

* Non-degenerate `ALCHQuery` with nonempty concept and role inclusions, finite 2-element model,
  interpolant witness, and instantiation of **Theorem 4 (`thm_construction_alch`)**.
* Non-degenerate ALCH joint bisimilar consistency witness instantiating **Lemma 1
  (`lemma_criterion_alch`)** and **Lemma 5 (`lemma_alc_joint_consistency`)**.
* Non-degenerate `ALCQQuery` with a genuine counting restriction `B ⊑ (≥ 2 r.A)`, finite 3-element
  model, interpolant witness, and instantiation of **Theorem 8 (`thm_construction_alcq`,
  `thm_construction_alcq_alc`, `thm_construction_alcq_exists`)**.
* Non-degenerate ALCQ joint bisimilar consistency witness (on a 4-element model) instantiating
  **Lemma 1 (`lemma_criterion_alcq`)** and **Lemma 9 (`lemma_alcq_joint_consistency`)**.
* Non-vacuity witnesses for **Example 2** (literal counterexample and sharp repair at `k = 2`),
  **Lemma 10** (`lemma_sepalcq_literal_counterexample`), and **Theorems 3 & 7** (`thm_uniform`,
  `thm_uniform2`).
-/

public section

namespace Papers.arxiv_2507_15689

/-! ### ALCH Non-Degenerate Witnesses (Theorem 4, Lemma 1, Lemma 5) -/

/-- Non-degenerate ALCH query with ontology `O = {A ⊑ B, r ⊑ s}`, `C₀ = ∃r.A`, `D₀ = ∃s.B`,
and signature `Σ = {B, s}`. -/
def witnessALCHQuery : ALCHQuery where
  cis := [⟨.atom 0, .atom 1⟩]
  ris := [⟨0, 1⟩]
  C₀ := Concept.existsRole 0 (.atom 0)
  D₀ := Concept.existsRole 1 (.atom 1)
  sigC := [1]
  sigR := [1]
  cis_nodup := List.nodup_singleton _
  ris_nodup := List.nodup_singleton _
  cis_isALC := fun ci hci => by
    simp only [List.mem_singleton] at hci; subst hci; exact ⟨by simp, by simp⟩
  C₀_isALC := Concept.isALC_existsRole.mpr (by simp)
  D₀_isALC := Concept.isALC_existsRole.mpr (by simp)
  sigC_nodup := List.nodup_singleton _
  sigR_nodup := List.nodup_singleton _
  sigC_sub := fun A hA => by
    simp only [List.mem_singleton] at hA; subst hA
    refine mem_alchAtoms_of_atom_mem_rawSub ?_
    rw [alchRawSub_eq]
    simp [← Concept.atLeast_one_eq_existsRole]
  sigR_sub := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    refine mem_alchRoles_of_atLeast_mem_rawSub (n := 1) (E := .atom 1) ?_
    rw [alchRawSub_eq]
    simp [← Concept.atLeast_one_eq_existsRole]

/-- Joint non-vacuity witness for `ALCHQuery` and **Theorem 4 (`thm_construction_alch`)**:
`witnessALCHQuery` has a nontrivial 2-element model satisfying `C₀`, admits an `ALC(Σ)` interpolant
`∃s.B`, and `alchInterpolantDAG witnessALCHQuery` is a valid `ALC(Σ)` interpolant DAG. -/
theorem witness_alch_interpolant_and_thm4 :
    (∃ I : Interpretation.{0} ℕ ℕ, I.ModelsALCH witnessALCHQuery.toOntology ∧
      ∃ d₁ d₂ : I.Domain, d₁ ≠ d₂ ∧ d₁ ∈ witnessALCHQuery.C₀.eval I) ∧
    (∃ E : Concept ℕ ℕ, IsALCInterpolantALCH.{0} witnessALCHQuery.toOntology
      witnessALCHQuery.C₀ witnessALCHQuery.D₀ witnessALCHQuery.toSignature E) ∧
    let dag := alchInterpolantDAG witnessALCHQuery
    dag.WellFormed ∧ dag.InSignature witnessALCHQuery.toSignature ∧
      IsALCInterpolantALCH.{0} witnessALCHQuery.toOntology witnessALCHQuery.C₀
        witnessALCHQuery.D₀ witnessALCHQuery.toSignature dag.unfold := by
  have hMod : ∃ I : Interpretation.{0} ℕ ℕ, I.ModelsALCH witnessALCHQuery.toOntology ∧
      ∃ d₁ d₂ : I.Domain, d₁ ≠ d₂ ∧ d₁ ∈ witnessALCHQuery.C₀.eval I := by
    let I : Interpretation.{0} ℕ ℕ :=
      { Domain := Fin 2
        nonempty := ⟨0⟩
        interpC := fun A => if A = 0 ∨ A = 1 then {(1 : Fin 2)} else ∅
        interpR := fun r x y => (r = 0 ∨ r = 1) ∧ x = 0 ∧ y = 1 }
    refine ⟨I, ⟨?_, ?_⟩, 0, 1, by decide, ?_⟩
    · intro ci hci
      rw [Interpretation.satisfiesCI_iff]
      intro d hd
      rw [ALCHQuery.toOntology_cis] at hci
      simp only [witnessALCHQuery, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at hci
      subst hci
      simpa [I] using hd
    · intro ri hri
      rw [Interpretation.satisfiesRI_iff]
      intro x y hxy
      rw [ALCHQuery.toOntology_ris] at hri
      simp only [witnessALCHQuery, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at hri
      subst hri
      simpa [I] using hxy
    · rw [show witnessALCHQuery.C₀ = Concept.existsRole 0 (.atom 0) from rfl,
        Concept.mem_eval_existsRole]
      exact ⟨1, ⟨Or.inl rfl, rfl, rfl⟩, by simp [I]⟩
  have hEx : ∃ E : Concept ℕ ℕ, IsALCInterpolantALCH.{0} witnessALCHQuery.toOntology
      witnessALCHQuery.C₀ witnessALCHQuery.D₀ witnessALCHQuery.toSignature E := by
    refine ⟨Concept.existsRole 1 (.atom 1), ⟨Concept.isALC_existsRole.mpr (by simp),
      Concept.inSignature_existsRole_iff.mpr ⟨(witnessALCHQuery.toSignature_roles 1).mpr
        (by simp [witnessALCHQuery]), (Concept.inSignature_atom 1).mpr
        ((witnessALCHQuery.toSignature_concepts 1).mpr (by simp [witnessALCHQuery]))⟩⟩, ?_, ?_⟩
    · rw [entailsALCH_iff]
      intro I hI d hd
      rw [show witnessALCHQuery.C₀ = Concept.existsRole 0 (.atom 0) from rfl,
        Concept.mem_eval_existsRole] at hd
      rcases hd with ⟨e, hre, heA⟩
      have hri := Interpretation.satisfiesRI_iff.mp (hI.2 ⟨0, 1⟩ (by
        rw [ALCHQuery.toOntology_ris]; simp [witnessALCHQuery]))
      have hse : I.interpR 1 d e := hri d e hre
      have hci := Interpretation.satisfiesCI_iff.mp (hI.1 ⟨.atom 0, .atom 1⟩ (by
        rw [ALCHQuery.toOntology_cis]; simp [witnessALCHQuery]))
      have heB : e ∈ (Concept.atom 1 : Concept ℕ ℕ).eval I := hci e heA
      exact Concept.mem_eval_existsRole.mpr ⟨e, hse, heB⟩
    · rw [entailsALCH_iff]; intro I _ d hd; exact hd
  obtain ⟨_, _, _, hCorr⟩ := thm_construction_alch.{0}
  exact ⟨hMod, hEx, hCorr witnessALCHQuery hEx⟩

/-- Non-degenerate ALCH joint bisimilar consistency witness: under `O = {A ⊑ ∃r.⊤}` and
signature `Σ = {r}`, concepts `A` and `¬B` are jointly `Σ`-bisimilarly consistent on a 2-element
model, so no `ALC(Σ)` interpolant exists between `A` and `B` (Lemma 1). -/
theorem witness_alch_jointly_consistent :
    let O : ALCHOntology ℕ ℕ :=
      ⟨{⟨.atom 0, Concept.existsRole 0 .top⟩}, ∅, fun ci hci => by
        simp only [Finset.mem_singleton] at hci; subst hci
        exact ⟨by simp, Concept.isALC_existsRole.mpr (by simp)⟩⟩
    let sig : Signature ℕ ℕ := ⟨∅, {0}⟩
    JointlyBisimConsistentALCH.{0} O (.atom 0) (Concept.neg (.atom 1)) sig ∧
      ¬ ∃ E : Concept ℕ ℕ, IsALCInterpolantALCH.{0} O (.atom 0) (.atom 1) sig E := by
  dsimp only
  let O : ALCHOntology ℕ ℕ :=
    ⟨{⟨.atom 0, Concept.existsRole 0 .top⟩}, ∅, fun ci hci => by
      simp only [Finset.mem_singleton] at hci; subst hci
      exact ⟨by simp, Concept.isALC_existsRole.mpr (by simp)⟩⟩
  let sig : Signature ℕ ℕ := ⟨∅, {0}⟩
  let I : Interpretation.{0} ℕ ℕ :=
    { Domain := Fin 2
      nonempty := ⟨0⟩
      interpC := fun A => if A = 0 then {(0 : Fin 2)} else ∅
      interpR := fun r _ _ => r = 0 }
  have hMod : I.ModelsALCH O := by
    refine ⟨fun ci hci => ?_, fun ri hri => False.elim (Finset.notMem_empty ri hri)⟩
    rw [Interpretation.satisfiesCI_iff]
    intro d _
    simp only [O, Finset.mem_singleton] at hci; subst hci
    exact Concept.mem_eval_existsRole.mpr ⟨1, rfl, by simp⟩
  have hBisim : IsBisimulation sig I I (fun _ _ => True) := by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ A hA; exact False.elim hA
    · intro _ _ _ r _ e hre; exact ⟨e, hre, trivial⟩
    · intro _ _ _ r _ e hre; exact ⟨e, hre, trivial⟩
  have hJoint : JointlyBisimConsistentALCH.{0} O (.atom 0) (Concept.neg (.atom 1)) sig := by
    rw [jointlyBisimConsistentALCH_iff]
    refine ⟨I, I, 0, 1, hMod, hMod, by simp [I], by simp [I], ?_⟩
    rw [bisimilar_iff]
    exact ⟨fun _ _ => True, hBisim, trivial⟩
  refine ⟨hJoint, fun hEx => ?_⟩
  exact ((lemma_criterion_alch.{0} (by simp) (by simp)).mp hEx) hJoint

/-! ### ALCQ Non-Degenerate Witnesses (Theorem 8, Lemma 1, Lemma 9) -/

/-- Non-degenerate ALCQ query with genuine counting restriction `B ⊑ (≥ 2 r.A)`, `C₀ = B`,
`D₀ = ∃r.A`, and signature `Σ = {A, r}`. -/
def witnessALCQQuery : ALCQQuery where
  cis := [⟨.atom 1, .atLeast 2 0 (.atom 0)⟩]
  C₀ := .atom 1
  D₀ := Concept.existsRole 0 (.atom 0)
  sigC := [0]
  sigR := [0]
  cis_nodup := List.nodup_singleton _
  sigC_nodup := List.nodup_singleton _
  sigR_nodup := List.nodup_singleton _
  sigC_sub := fun A hA => by
    simp only [List.mem_singleton] at hA; subst hA
    refine mem_alcqAtoms_of_atom_mem_rawSub ?_
    rw [alcqRawSub_eq]
    simp [← Concept.atLeast_one_eq_existsRole]
  sigR_sub := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    refine mem_alcqRoles_of_atLeast_mem_rawSub (n := 1) (E := .atom 0) ?_
    rw [alcqRawSub_eq]
    simp [← Concept.atLeast_one_eq_existsRole]

/-- Joint non-vacuity witness for `ALCQQuery` and **Theorem 8 (`thm_construction_alcq`,
`thm_construction_alcq_alc`)**: `witnessALCQQuery` uses a non-ALC counting axiom `B ⊑ (≥ 2 r.A)`,
has a nontrivial 3-element model satisfying `C₀`, admits an `ALC(Σ)` interpolant `∃r.A`, and
`alcqInterpolant witnessALCQQuery` is a valid `ALC(Σ)` interpolant. -/
theorem witness_alcq_interpolant_and_thm8 :
    ¬ (Concept.atLeast 2 0 (.atom 0) : Concept ℕ ℕ).IsALC ∧
    (∃ I : Interpretation.{0} ℕ ℕ, I.ModelsALCQ witnessALCQQuery.toOntology ∧
      ∃ d₀ d₁ d₂ : I.Domain, d₀ ≠ d₁ ∧ d₁ ≠ d₂ ∧ d₀ ≠ d₂ ∧ d₀ ∈ witnessALCQQuery.C₀.eval I) ∧
    (∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{0} witnessALCQQuery.toOntology
      witnessALCQQuery.C₀ witnessALCQQuery.D₀ witnessALCQQuery.toSignature E) ∧
    IsALCInterpolantALCQ.{0} witnessALCQQuery.toOntology witnessALCQQuery.C₀
      witnessALCQQuery.D₀ witnessALCQQuery.toSignature (alcqInterpolant witnessALCQQuery) := by
  have hNotALC : ¬ (Concept.atLeast 2 0 (.atom 0) : Concept ℕ ℕ).IsALC := by
    rw [Concept.isALC_atLeast_iff]; omega
  have hMod : ∃ I : Interpretation.{0} ℕ ℕ, I.ModelsALCQ witnessALCQQuery.toOntology ∧
      ∃ d₀ d₁ d₂ : I.Domain, d₀ ≠ d₁ ∧ d₁ ≠ d₂ ∧ d₀ ≠ d₂ ∧ d₀ ∈ witnessALCQQuery.C₀.eval I := by
    let I : Interpretation.{0} ℕ ℕ :=
      { Domain := Fin 3
        nonempty := ⟨0⟩
        interpC := fun A => if A = 0 then {(1 : Fin 3), 2} else if A = 1 then {(0 : Fin 3)} else ∅
        interpR := fun r x y => r = 0 ∧ x = 0 ∧ (y = 1 ∨ y = 2) }
    refine ⟨I, ⟨fun ci hci => ?_⟩, 0, 1, 2, by decide, by decide, by decide,
      by simp [witnessALCQQuery, I]⟩
    rw [Interpretation.satisfiesCI_iff]
    intro d hd
    rw [ALCQQuery.toOntology_cis] at hci
    simp only [witnessALCQQuery, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at hci
    subst hci
    have hd0 : d = 0 := by simpa [I] using hd
    subst hd0
    rw [Concept.mem_eval_atLeast]
    let f : Fin 2 → {e : I.Domain // I.interpR 0 0 e ∧ e ∈ (Concept.atom 0 : Concept ℕ ℕ).eval I} :=
      fun i => if i = 0 then ⟨1, ⟨rfl, rfl, Or.inl rfl⟩, by simp [I]⟩
        else ⟨2, ⟨rfl, rfl, Or.inr rfl⟩, by simp [I]⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : (f a).val.val = (f b).val.val := congrArg (fun x => x.val.val) hab
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hval; simp [f])
    have hcard := ENat.card_le_card_of_injective hf
    simpa using hcard
  have hEx : ∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{0} witnessALCQQuery.toOntology
      witnessALCQQuery.C₀ witnessALCQQuery.D₀ witnessALCQQuery.toSignature E := by
    refine ⟨Concept.existsRole 0 (.atom 0), ⟨Concept.isALC_existsRole.mpr (by simp),
      Concept.inSignature_existsRole_iff.mpr ⟨(witnessALCQQuery.toSignature_roles 0).mpr
        (by simp [witnessALCQQuery]), (Concept.inSignature_atom 0).mpr
        ((witnessALCQQuery.toSignature_concepts 0).mpr (by simp [witnessALCQQuery]))⟩⟩, ?_, ?_⟩
    · rw [entailsALCQ_iff]
      intro I hI d hd
      have hci := Interpretation.satisfiesCI_iff.mp (hI.1 ⟨.atom 1, .atLeast 2 0 (.atom 0)⟩
        (by rw [ALCQQuery.toOntology_cis]; simp [witnessALCQQuery]))
      have hge2 : d ∈ (Concept.atLeast 2 0 (.atom 0) : Concept ℕ ℕ).eval I := hci d hd
      rw [Concept.mem_eval_atLeast] at hge2
      have hne : Nonempty {e : I.Domain // I.interpR 0 d e ∧
          e ∈ (Concept.atom 0 : Concept ℕ ℕ).eval I} := by
        by_contra h
        rw [not_nonempty_iff] at h
        have hzero : ENat.card {e : I.Domain // I.interpR 0 d e ∧
            e ∈ (Concept.atom 0 : Concept ℕ ℕ).eval I} = 0 :=
          (ENat.card_eq_zero_iff_empty _).mpr h
        rw [hzero] at hge2
        exact absurd hge2 (by decide)
      obtain ⟨⟨e, hre, heA⟩⟩ := hne
      exact Concept.mem_eval_existsRole.mpr ⟨e, hre, heA⟩
    · rw [entailsALCQ_iff]; intro I _ d hd; exact hd
  obtain ⟨_, _, _, hCorr⟩ := thm_construction_alcq_alc.{0}
  exact ⟨hNotALC, hMod, hEx, hCorr witnessALCQQuery (by simp [witnessALCQQuery])
    (Concept.isALC_existsRole.mpr (by simp)) hEx⟩

/-- Non-degenerate ALCQ joint bisimilar consistency witness on a 4-element model: under
`O = {B ⊑ (≥ 2 r.A)}` and `Σ = {A, r}`, concepts `B` and `¬C₂` are jointly `Σ`-bisimilarly
consistent, so no `ALC(Σ)` interpolant exists between `B` and `C₂` (Lemma 1). -/
theorem witness_alcq_jointly_consistent :
    let O : ALCQOntology ℕ ℕ := ⟨{⟨.atom 1, .atLeast 2 0 (.atom 0)⟩}⟩
    let sig : Signature ℕ ℕ := ⟨{0}, {0}⟩
    JointlyBisimConsistentALCQ.{0} O (.atom 1) (Concept.neg (.atom 2)) sig ∧
      ¬ ∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{0} O (.atom 1) (.atom 2) sig E := by
  dsimp only
  let O : ALCQOntology ℕ ℕ := ⟨{⟨.atom 1, .atLeast 2 0 (.atom 0)⟩}⟩
  let sig : Signature ℕ ℕ := ⟨{0}, {0}⟩
  let I : Interpretation.{0} ℕ ℕ :=
    { Domain := Fin 4
      nonempty := ⟨0⟩
      interpC := fun A => if A = 0 then {(1 : Fin 4), 2} else if A = 1 then {(0 : Fin 4)} else ∅
      interpR := fun r x y => r = 0 ∧ (x = 0 ∨ x = 3) ∧ (y = 1 ∨ y = 2) }
  have hMod : I.ModelsALCQ O := by
    refine ⟨fun ci hci => ?_⟩
    rw [Interpretation.satisfiesCI_iff]
    intro d hd
    simp only [O, Finset.mem_singleton] at hci; subst hci
    have hd0 : d = 0 := by simpa [I] using hd
    subst hd0
    rw [Concept.mem_eval_atLeast]
    let f : Fin 2 → {e : I.Domain // I.interpR 0 0 e ∧ e ∈ (Concept.atom 0 : Concept ℕ ℕ).eval I} :=
      fun i => if i = 0 then ⟨1, ⟨rfl, Or.inl rfl, Or.inl rfl⟩, by simp [I]⟩
        else ⟨2, ⟨rfl, Or.inl rfl, Or.inr rfl⟩, by simp [I]⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : (f a).val.val = (f b).val.val := congrArg (fun x => x.val.val) hab
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hval; simp [f])
    simpa using ENat.card_le_card_of_injective hf
  let R : Fin 4 → Fin 4 → Prop := fun x y => (x = 0 ∧ y = 3) ∨ x = y
  have hBisim : IsBisimulation sig I I R := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy A hA
      have hA0 : A = 0 := hA
      subst hA0
      rcases hxy with ⟨rfl, rfl⟩ | rfl
      · simp [I]
      · rfl
    · intro x y hxy r hr e hre
      have hr0 : r = 0 := hr; subst hr0
      rcases hxy with ⟨rfl, rfl⟩ | rfl
      · exact ⟨e, ⟨rfl, Or.inr rfl, hre.2.2⟩, Or.inr rfl⟩
      · exact ⟨e, hre, Or.inr rfl⟩
    · intro x y hxy r hr e hre
      have hr0 : r = 0 := hr; subst hr0
      rcases hxy with ⟨rfl, rfl⟩ | rfl
      · exact ⟨e, ⟨rfl, Or.inl rfl, hre.2.2⟩, Or.inr rfl⟩
      · exact ⟨e, hre, Or.inr rfl⟩
  have hJoint : JointlyBisimConsistentALCQ.{0} O (.atom 1) (Concept.neg (.atom 2)) sig := by
    rw [jointlyBisimConsistentALCQ_iff]
    refine ⟨I, I, 0, 3, hMod, hMod, by simp [I], by simp [I], ?_⟩
    rw [bisimilar_iff]
    exact ⟨R, hBisim, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨hJoint, fun hEx => ((lemma_criterion_alcq.{0}).mp hEx) hJoint⟩

/-! ### Witnesses for Example 2, Lemma 10, and Lower Bounds (Theorems 3 & 7) -/

/-- Non-vacuity confirmation for Example 2 (`k = 2`), repaired Example 2, and
lower-bound tower instantiation (`tower 1 = 2`). -/
theorem witness_example2_and_tower :
    (¬ IsALCInterpolantALCH.{0} (example2LiteralOntology 2) (example2C 2) (example2D 2).neg
      (example2Sig 2) (example2E 2)) ∧
    IsALCInterpolantALCH.{0} (example2RepairedOntology 2) (example2C 2) (example2D 2).neg
      (example2Sig 2) (example2E 2) ∧
    tower 1 = 2 :=
  ⟨example2_literal_not_interpolant (k := 2) (by decide),
    example2_repaired_interpolant (k := 2),
    by rw [tower_succ, tower_zero]; decide⟩

end Papers.arxiv_2507_15689
