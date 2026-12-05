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

public import Papers.arxiv_2507_11655.CopyCharacterization
import Mathlib.Data.Finset.Card

/-!
# Subtractive Answer Set Counting (Section 4)

This module proves the exact counting theorems of Section 4 of Kabir, Chakraborty, and Meel,
*Counting Answer Sets of Disjunctive Answer Set Programs* (`arXiv:2507.11655`):

* `propVarsFinset_phi2_sdiff_projectionSet`: removing `X = CV' ∪ CV⋆` from `Var(φ₂)` leaves
  `at(P)` under `SurplusVar.orig`.
* `mem_projectedModelSet_phi2_iff`: projected models of `φ₂` modulo `X = CV' ∪ CV⋆` correspond
  bijectively to models of `Comp(P)` that are not answer sets of `P`.
* `lemma_surplus_counting` (**Lemma 4**, `lemma:counting`, `main.tex` L662–666):
  the number of models of `Comp(P)` that are not answer sets of `P` equals `#∃ X φ₂`.
* `theorem_answer_set_counting_add`, `projectedModelCount_phi2_le_propModelCount_phi1`,
  `theorem_answer_set_counting` (**Theorem 1**, counting part, `theorem:counting`,
  `main.tex` L676–679): `|AS(P)| = #φ₁ - #∃ X φ₂`.
* `projectedModelSet_phi2_subset_phi1Lifted`: the subset inclusion required by the subtractive
  reduction definition (Section 2, Section 4).
-/

public section

namespace Papers.arxiv_2507_11655

open Cslib.Logic.PL

namespace Program

variable {V : Type*}

/-- Injectivity of `SurplusVar.orig`. -/
theorem SurplusVar.orig_injective : Function.Injective (SurplusVar.orig (V := V)) := by
  intro a b h
  cases h
  rfl

/-- Removing the projection variables `X = CV' ∪ CV⋆` from `Var(φ₂)` leaves exactly the original
atoms `at(P)` under `SurplusVar.orig`. -/
theorem propVarsFinset_phi2_sdiff_projectionSet [DecidableEq V] (P : Program V) :
    propVarsFinset P.phi2 \ P.projectionSet = P.atoms.image SurplusVar.orig := by
  rw [propVarsFinset_phi2]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, mem_projectionSet_iff]
  constructor
  · rintro ⟨(h | h), hnot⟩
    · exact h
    · exact absurd h hnot
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Or.inl ⟨x, hx, rfl⟩, ?_⟩
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

/-- A projected assignment `N` lies in `projectedModelSet P.phi2 P.projectionSet` iff `N` is the
`.orig`-image of an interpretation `M ⊆ at(P)` satisfying `Comp(P)` that is not an answer set
of `P`. -/
theorem mem_projectedModelSet_phi2_iff [DecidableEq V] (P : Program V) (N : Finset (SurplusVar V)) :
    N ∈ projectedModelSet P.phi2 P.projectionSet ↔
      ∃ M : Finset V, M ⊆ P.atoms ∧ P.clarkCompletion.eval (tauOf M) = true ∧
        ¬ P.IsAnswerSet M ∧ N = M.image SurplusVar.orig := by
  rw [mem_projectedModelSet_iff, propVarsFinset_phi2_sdiff_projectionSet]
  constructor
  · rintro ⟨hNsub, σ, hσN, hσeval⟩
    let M : Finset V := P.atoms.filter fun x => SurplusVar.orig x ∈ N
    have hMsub : M ⊆ P.atoms := Finset.filter_subset _ _
    have hNimg : N = M.image SurplusVar.orig := by
      ext v
      simp only [Finset.mem_image, M, Finset.mem_filter]
      constructor
      · intro hvN
        obtain ⟨x, hxAt, rfl⟩ := Finset.mem_image.mp (hNsub hvN)
        exact ⟨x, ⟨hxAt, hvN⟩, rfl⟩
      · rintro ⟨x, ⟨_, hxN⟩, rfl⟩
        exact hxN
    have hσorig : ∀ x ∈ P.atoms, σ (.orig x) = tauOf M x := by
      intro x hxAt
      have hEq := hσN (.orig x) (Finset.mem_image.mpr ⟨x, hxAt, rfl⟩)
      rw [hEq, Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff]
      simp [M, hxAt]
    obtain ⟨hcompσ, hcopyP, hcopyS, _, x₀, hx₀LA, hx₀Pf, hx₀St⟩ :=
      (eval_phi2_eq_true_iff P σ).mp hσeval
    have hcompM : P.clarkCompletion.eval (tauOf M) = true := by
      have hcongr : P.clarkCompletion.eval (tauOf M) =
          P.clarkCompletion.eval (σ ∘ SurplusVar.orig) := by
        apply eval_prop_congr
        intro x hx
        have hxAt : x ∈ P.atoms := propVarsFinset_clarkCompletion P ▸ mem_propVarsFinset.mpr hx
        exact (hσorig x hxAt).symm
      exact hcongr.trans hcompσ
    have hx₀M : x₀ ∈ M := by
      have ht1 := ((eval_copyCNF_eq_true_iff P (σ ∘ CopyVar.toStar)).mp hcopyS).1 x₀ hx₀LA hx₀St
      have hx₀At : x₀ ∈ P.atoms :=
        P.loopAtoms_subset_atoms (mem_loopAtoms_iff_mem_loopAtomList.mpr hx₀LA)
      simpa only [Function.comp_apply, CopyVar.toStar_orig, hσorig x₀ hx₀At,
        tauOf_eq_true_iff] using ht1
    have hsatCopy : (P.copyCheckCNF M).Satisfiable := by
      rw [satisfiable_copyCheckCNF_iff]
      exact ⟨σ ∘ CopyVar.toPrime, fun x hx => hσorig x hx, hcopyP, x₀, hx₀LA, hx₀M, hx₀Pf⟩
    have hnotAS : ¬ P.IsAnswerSet M := by
      rw [lemma_alternative_answer_set_def P hMsub hcompM]
      exact not_not.mpr hsatCopy
    exact ⟨M, hMsub, hcompM, hnotAS, hNimg⟩
  · rintro ⟨M, hMsub, hcompM, hnotAS, rfl⟩
    have hsatCopy : (P.copyCheckCNF M).Satisfiable := by
      by_contra hunsat
      exact hnotAS ((lemma_alternative_answer_set_def P hMsub hcompM).mpr hunsat)
    obtain ⟨σ', hσ'orig, hσ'copy, x₀, hx₀LA, hx₀M, hx₀f⟩ :=
      (satisfiable_copyCheckCNF_iff P M).mp hsatCopy
    let σ : SurplusVar V → Bool := fun v =>
      match v with
      | .orig x => tauOf M x
      | .copyPrime x => σ' (.copy x)
      | .copyStar x => tauOf M x
    refine ⟨Finset.image_subset_image hMsub, σ, ?_, (eval_phi2_eq_true_iff P σ).mpr ?_⟩
    · intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      dsimp only [σ]
      rw [Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff, Finset.mem_image]
      exact ⟨fun hxM => ⟨x, hxM, rfl⟩, by rintro ⟨y, hyM, h⟩; cases h; exact hyM⟩
    · refine ⟨hcompM, ?_, ?_, ?_, x₀, hx₀LA, hx₀f, (tauOf_eq_true_iff M x₀).mpr hx₀M⟩
      · have hcongr : P.copyCNF.eval (σ ∘ CopyVar.toPrime) = P.copyCNF.eval σ' := by
          apply CNF.eval_congr
          intro v hv
          rcases mem_vars_copyCNF hv with ⟨x, hxAt, rfl⟩ | ⟨x, _, rfl⟩
          · exact (hσ'orig x hxAt).symm
          · rfl
        exact hcongr.trans hσ'copy
      · have hmod : P.IsModel M := isModel_of_eval_clarkCompletion hcompM
        have hpsiStar : ∀ x, (σ ∘ CopyVar.toStar) (P.psiVar x) = tauOf M x := by
          intro x
          by_cases hx : x ∈ P.loopAtomList
          · simp [hx, σ]
          · simp [hx, σ]
        refine (eval_copyCNF_eq_true_iff P (σ ∘ CopyVar.toStar)).mpr ⟨fun _ _ h => h, ?_⟩
        intro r hr _ hposσ hnegσ
        have hpos : ∀ b ∈ r.posBody, b ∈ M := fun b hb =>
          (tauOf_eq_true_iff M b).mp (hpsiStar b ▸ hposσ b hb)
        have hneg : ∀ c ∈ r.negBody, c ∉ M := fun c hc =>
          (tauOf_eq_false_iff M c).mp (hnegσ c hc)
        obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_imp M r).mp (hmod r hr) hpos hneg
        exact ⟨a, ha, by rw [hpsiStar a]; exact (tauOf_eq_true_iff M a).mpr haM⟩
      · intro x hxLA hxpt
        have ht1 := ((eval_copyCNF_eq_true_iff P σ').mp hσ'copy).1 x hxLA hxpt
        have hxAt : x ∈ P.atoms :=
          P.loopAtoms_subset_atoms (mem_loopAtoms_iff_mem_loopAtomList.mpr hxLA)
        change tauOf M x = true
        exact hσ'orig x hxAt ▸ ht1

/-- **Lemma 4** (`lemma:counting`, `main.tex` L662–666):
the number of models of `Comp(P)` that are not answer sets of `P` equals the projected model count
`#∃ (CV' ∪ CV⋆) φ₂(at(P), CV', CV⋆)`. -/
theorem lemma_surplus_counting [DecidableEq V] (P : Program V) :
    (by classical exact (P.atoms.powerset.filter fun M =>
      P.clarkCompletion.eval (tauOf M) = true ∧ ¬ P.IsAnswerSet M).card) =
      projectedModelCount P.phi2 P.projectionSet := by
  classical
  rw [projectedModelCount_eq_card]
  refine Finset.card_bij (fun M _ => M.image SurplusVar.orig) (fun M hM => ?_)
    (fun M₁ _ M₂ _ h => ?_) (fun N hN => ?_)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hM
    exact (mem_projectedModelSet_phi2_iff P _).mpr ⟨M, hM.1, hM.2.1, hM.2.2, rfl⟩
  · exact Finset.image_injective SurplusVar.orig_injective h
  · obtain ⟨M, hMsub, hcomp, hnotAS, rfl⟩ := (mem_projectedModelSet_phi2_iff P N).mp hN
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMsub, hcomp, hnotAS⟩, rfl⟩

/-- Every projected model of `φ₂` modulo `X` is a model of the lifted overcount formula `φ₁`
(subset inclusion (a) of the subtractive reduction in Section 2 and Section 4). -/
theorem projectedModelSet_phi2_subset_phi1Lifted [DecidableEq V] (P : Program V) :
    projectedModelSet P.phi2 P.projectionSet ⊆ projectedModelSet P.phi1Lifted ∅ := by
  intro N hN
  obtain ⟨M, hMsub, hcomp, _, rfl⟩ := (mem_projectedModelSet_phi2_iff P N).mp hN
  rw [mem_projectedModelSet_iff, propVarsFinset_phi1Lifted, Finset.sdiff_empty]
  refine ⟨Finset.image_subset_image hMsub, fun v =>
    match v with
    | .orig x => tauOf M x
    | .copyPrime _ => false
    | .copyStar _ => false, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    rw [Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff, Finset.mem_image]
    exact ⟨fun hxM => ⟨x, hxM, rfl⟩, by rintro ⟨y, hyM, h⟩; cases h; exact hyM⟩
  · rw [eval_phi1Lifted]
    exact hcomp

/-- Exact model count of the lifted overcount formula `φ₁` equals `#φ₁`. -/
theorem projectedModelCount_phi1Lifted_empty [DecidableEq V] (P : Program V) :
    projectedModelCount P.phi1Lifted ∅ = propModelCount P.phi1 := by
  rw [projectedModelCount_eq_card, projectedModelSet_empty, propModelCount_eq_card,
    propVarsFinset_phi1, propVarsFinset_phi1Lifted]
  refine Finset.card_bij (fun N _ => P.atoms.filter fun x => SurplusVar.orig x ∈ N)
    (fun N hN => ?_) (fun N₁ h₁ N₂ h₂ h => ?_) (fun M hM => ?_)
  · rw [mem_propModelsOn] at hN ⊢
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hcongr : P.phi1.eval (tauOf (P.atoms.filter fun x => SurplusVar.orig x ∈ N)) =
        P.phi1Lifted.eval (tauOf N) := by
      rw [eval_phi1, eval_phi1Lifted]
      apply eval_prop_congr
      intro x hx
      have hxAt : x ∈ P.atoms := propVarsFinset_clarkCompletion P ▸ mem_propVarsFinset.mpr hx
      rw [Function.comp_apply, Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff]
      simp [hxAt]
    exact hcongr.trans hN.2
  · rw [mem_propModelsOn] at h₁ h₂
    ext v
    constructor
    · intro hv
      obtain ⟨x, hxAt, rfl⟩ := Finset.mem_image.mp (h₁.1 hv)
      have hx1 : x ∈ P.atoms.filter fun x => SurplusVar.orig x ∈ N₁ :=
        Finset.mem_filter.mpr ⟨hxAt, hv⟩
      rw [h] at hx1
      exact (Finset.mem_filter.mp hx1).2
    · intro hv
      obtain ⟨x, hxAt, rfl⟩ := Finset.mem_image.mp (h₂.1 hv)
      have hx2 : x ∈ P.atoms.filter fun x => SurplusVar.orig x ∈ N₂ :=
        Finset.mem_filter.mpr ⟨hxAt, hv⟩
      rw [← h] at hx2
      exact (Finset.mem_filter.mp hx2).2
  · rw [mem_propModelsOn] at hM
    refine ⟨M.image SurplusVar.orig, mem_propModelsOn.mpr ⟨Finset.image_subset_image hM.1, ?_⟩, ?_⟩
    · rw [eval_phi1Lifted]
      have hcongr : P.clarkCompletion.eval (tauOf (M.image SurplusVar.orig) ∘ SurplusVar.orig) =
          P.clarkCompletion.eval (tauOf M) := by
        apply eval_prop_congr
        intro x _
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, tauOf_eq_true_iff, tauOf_eq_true_iff, Finset.mem_image]
        exact ⟨by rintro ⟨y, hyM, h⟩; cases h; exact hyM, fun hxM => ⟨x, hxM, rfl⟩⟩
      exact hcongr.trans hM.2
    · ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨by rintro ⟨_, y, hyM, h⟩; cases h; exact hyM, fun hxM => ⟨hM.1 hxM, x, hxM, rfl⟩⟩

/-- Additive partition identity underlying Theorem 1:
`|AS(P)| + #∃ X φ₂ = #φ₁`. -/
theorem theorem_answer_set_counting_add [DecidableEq V] (P : Program V) :
    P.answerSets.card + projectedModelCount P.phi2 P.projectionSet = propModelCount P.phi1 := by
  classical
  rw [← lemma_surplus_counting P, propModelCount_eq_card, propVarsFinset_phi1]
  have hpart := Finset.card_filter_add_card_filter_not (s := propModelsOn P.phi1 P.atoms)
    (p := P.IsAnswerSet)
  have hAS : (propModelsOn P.phi1 P.atoms).filter P.IsAnswerSet = P.answerSets := by
    ext M
    simp only [Finset.mem_filter, mem_propModelsOn, eval_phi1, mem_answerSets]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, eval_clarkCompletion_of_isAnswerSet h⟩, h⟩⟩
  have hSur : (propModelsOn P.phi1 P.atoms).filter (fun M => ¬ P.IsAnswerSet M) =
      P.atoms.powerset.filter fun M =>
        P.clarkCompletion.eval (tauOf M) = true ∧ ¬ P.IsAnswerSet M := by
    ext M
    simp only [Finset.mem_filter, mem_propModelsOn, eval_phi1, Finset.mem_powerset, and_assoc]
  rw [hAS, hSur] at hpart
  exact hpart

/-- The surplus count never exceeds the overcount: `#∃ X φ₂ ≤ #φ₁`. -/
theorem projectedModelCount_phi2_le_propModelCount_phi1 [DecidableEq V] (P : Program V) :
    projectedModelCount P.phi2 P.projectionSet ≤ propModelCount P.phi1 := by
  have h := theorem_answer_set_counting_add P
  omega

/-- **Theorem 1 (Counting Formula)** (`theorem:counting`, `main.tex` L676–679):
for any disjunctive answer set program `P`,
`|AS(P)| = #φ₁ - #∃ X φ₂`, where `X = CV' ∪ CV⋆`. -/
theorem theorem_answer_set_counting [DecidableEq V] (P : Program V) :
    P.answerSets.card = propModelCount P.phi1 - projectedModelCount P.phi2 P.projectionSet := by
  have h := theorem_answer_set_counting_add P
  omega

end Program

end Papers.arxiv_2507_11655
