module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.TransE
public import CslibFrontier.Computability.Complexity.Classes.P

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Polynomial-Time Model Checking for Quantifier-Free Logics (Section 3.1)

Completes Section 3.1 of Liang and Wáng (`arXiv:2504.01733`):
* Lemma `lem:mc-el` (`ModelChecking LangMask.L ∈ P encMCInstance`),
* Lemma `thm:complexity` (`ModelChecking m ∈ P encMCInstance` for all `m ⊆ L_{CDEF}`),
* Theorem (`main.tex:996`: `ModelChecking m ∈ P encMCInstance` for all `m ⊆ L_{CDEF+-=≡}`).
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section PolyTimeEval

theorem evalStep_iterate_formula {M : FinModel} {allAgents allSkills : List ℕ}
    {φ : Formula} (hlang : φ.inLang LangMask.LCDEFUpdates = true)
    (hag : ∀ t ∈ φ.tokens, ∀ a ∈ tokenAgents t, a ∈ allAgents)
    (hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills)
    {C : ℕ → Set ℕ} {cap : CapTable} (hcap : CapMatches allAgents allSkills C cap)
    (rest : List FormulaToken) (frames : List EvalFrame) (vals : List (List Bool)) :
    ∃ v : List Bool, VecMatches (M := M) C φ v ∧
      (evalStep (M, allAgents, allSkills))^[evalSteps φ]
        (φ.tokens ++ rest, cap, frames, vals, true) =
        (rest, cap, frames, v :: vals, false) := by
  induction φ generalizing C cap rest frames vals with
  | atom p =>
    refine ⟨(List.range (M.numWorlds + 1)).map fun w => (M.valAtoms w).elem p, ?_, ?_⟩
    · refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
        Option.map_some, Option.getD_some, List.elem_eq_mem, decide_eq_true_eq]
      rfl
    · simp [evalStep_desc_atom]
  | neg ψ ih =>
    simp only [Formula.inLang_neg] at hlang
    have hag' : ∀ t ∈ ψ.tokens, _ := fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, _ := fun t ht => hsk t (by simp [ht])
    obtain ⟨v, hv, hstep⟩ := ih hlang hag' hsk' hcap rest ((0, (.neg, 0, []), cap) :: frames) vals
    refine ⟨(List.range (M.numWorlds + 1)).map fun w => !(v.getD w false), ?_, ?_⟩
    · refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
        Option.map_some, Option.getD_some, Bool.not_eq_true', Models_neg]
      rw [← List.getD_eq_getElem?_getD, ← hv.2 w hw]
      cases v.getD w false <;> simp
    · simp only [evalSteps_neg, Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.neg ψ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ rest, cap, (0, (.neg, 0, []), cap) :: frames, vals, true) := by
        simp [evalStep_desc_unary, applyCapToken_nonupd]
      rw [h1, hstep]
      simp [evalStep_asc_tag0, evalUnaryToken_neg]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hlang
    have hag₁ : ∀ t ∈ ψ.tokens, _ := fun t ht => hag t (by simp [ht])
    have hsk₁ : ∀ t ∈ ψ.tokens, _ := fun t ht => hsk t (by simp [ht])
    have hag₂ : ∀ t ∈ χ.tokens, _ := fun t ht => hag t (by simp [ht])
    have hsk₂ : ∀ t ∈ χ.tokens, _ := fun t ht => hsk t (by simp [ht])
    obtain ⟨vL, hvL, hstep₁⟩ :=
      ih₁ hlang.1 hag₁ hsk₁ hcap (χ.tokens ++ rest) ((1, (.imp, 0, []), cap) :: frames) vals
    obtain ⟨vR, hvR, hstep₂⟩ :=
      ih₂ hlang.2 hag₂ hsk₂ hcap rest ((2, (.imp, 0, []), cap) :: frames) (vL :: vals)
    refine ⟨(List.range (M.numWorlds + 1)).map fun w => !(vL.getD w false) || vR.getD w false,
      ?_, ?_⟩
    · refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
        Option.map_some, Option.getD_some, Bool.or_eq_true, Bool.not_eq_true', Models_imp]
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, ← hvL.2 w hw, ← hvR.2 w hw]
      cases vL.getD w false <;> cases vR.getD w false <;> simp
    · rw [show evalSteps (.imp ψ χ) = 1 + (evalSteps χ + (1 + (evalSteps ψ + 1))) by
          simp; omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.imp ψ χ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ (χ.tokens ++ rest), cap, (1, (.imp, 0, []), cap) :: frames, vals, true) := by
        simp [evalStep_desc_imp, List.append_assoc]
      rw [h1, hstep₁]
      have h2 : evalStep (M, allAgents, allSkills)
          (χ.tokens ++ rest, cap, (1, (.imp, 0, []), cap) :: frames, vL :: vals, false) =
          (χ.tokens ++ rest, cap, (2, (.imp, 0, []), cap) :: frames, vL :: vals, true) := by
        simp [evalStep_asc_tag1]
      rw [h2, hstep₂]
      simp [evalStep_asc_tag2]
  | know a ψ ih =>
    simp only [Formula.inLang_know] at hlang
    have hag' : ∀ t ∈ ψ.tokens, _ := fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, _ := fun t ht => hsk t (by simp [ht])
    obtain ⟨v, hv, hstep⟩ := ih hlang hag' hsk' hcap rest ((0, (.know, a, []), cap) :: frames) vals
    refine ⟨evalUnaryToken M allAgents allSkills cap (.know, a, []) v, ?_, ?_⟩
    · refine ⟨by simp [evalUnaryToken_know], fun w hw => ?_⟩
      simp only [evalUnaryToken_know, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hw, Option.map_some, Option.getD_some, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Models_know, WeightedModel.withCap_E,
        WeightedModel.withCap_C]
      constructor
      · intro h u hu
        rcases h u.1 u.2 with hfalse | htrue
        · have hsub :=
            (rowSubsetEdge_iff (hcap.2.2.2.2 a) (lookupCapRow_spec hcap a).2 hw u.2).mpr hu
          exact absurd hsub (by simp [hfalse])
        · exact (hv.2 u.1 u.2).mp (by simpa [List.getD_eq_getElem?_getD] using htrue)
      · intro h u hu
        by_cases hsub :
            rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u = true
        · right
          rw [← List.getD_eq_getElem?_getD, hv.2 u hu]
          exact h ⟨u, hu⟩
            ((rowSubsetEdge_iff (hcap.2.2.2.2 a) (lookupCapRow_spec hcap a).2 hw hu).mp hsub)
        · left
          cases hr : rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u
          · rfl
          · exact absurd hr hsub
    · simp only [evalSteps_know, Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.know a ψ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ rest, cap, (0, (.know, a, []), cap) :: frames, vals, true) := by
        simp [evalStep_desc_unary, applyCapToken_nonupd]
      rw [h1, hstep]
      simp [evalStep_asc_tag0]
  | common G ψ ih =>
    simp only [Formula.inLang_common, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have hag' : ∀ t ∈ ψ.tokens, _ := fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, _ := fun t ht => hsk t (by simp [ht])
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap rest ((0, (.common, G.1, G.2), cap) :: frames) vals
    refine ⟨evalUnaryToken M allAgents allSkills cap (.common, G.1, G.2) v, ?_, ?_⟩
    · have hcs := commonStep_iterate_spec hcap G hv (M.numWorlds + 1)
      refine ⟨hcs.1, fun w hw => ?_⟩
      simp only [evalUnaryToken_common, AgentGroup.toList_def] at hcs ⊢
      rw [hcs.2 w hw]
      simp only [Models_common, gPath_fin_iff_exists_le]
      constructor
      · intro h u ⟨m, hm1, hmN, hp⟩
        exact h m hm1 hmN u hp
      · intro h m hm1 hmN u hp
        exact h u ⟨m, hm1, hmN, hp⟩
    · simp only [evalSteps_common, Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.common G ψ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ rest, cap, (0, (.common, G.1, G.2), cap) :: frames, vals, true) := by
        simp [evalStep_desc_unary, applyCapToken_nonupd]
      rw [h1, hstep]
      simp [evalStep_asc_tag0]
  | distrib G ψ ih =>
    simp only [Formula.inLang_distrib, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have hag' : ∀ t ∈ ψ.tokens, _ := fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, _ := fun t ht => hsk t (by simp [ht])
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap rest ((0, (.distrib, G.1, G.2), cap) :: frames) vals
    refine ⟨evalUnaryToken M allAgents allSkills cap (.distrib, G.1, G.2) v, ?_, ?_⟩
    · let unionRow := (List.range allSkills.length).map fun j =>
        G.toList.any fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
      have hunion_in : ∀ s ∈ (M.toWeightedModel.withCap C).groupUnionCap G, s ∈ allSkills := by
        rintro s ⟨a, _, hs⟩
        exact hcap.2.2.2.2 a s hs
      have hunion_row : ∀ (j : ℕ) (hj : j < allSkills.length),
          unionRow.getD j false = true ↔
            allSkills[j] ∈ (M.toWeightedModel.withCap C).groupUnionCap G := by
        intro j hj
        simp only [unionRow, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hj, Option.map_some, Option.getD_some, List.any_eq_true,
          WeightedModel.groupUnionCap_def, WeightedModel.withCap_C, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨a, ha, h⟩
        · exact ⟨a, ha, (lookupCapRow_spec hcap a).2 j hj |>.mp
            (by simpa [List.getD_eq_getElem?_getD] using h)⟩
        · exact ⟨a, ha, by
            simpa [List.getD_eq_getElem?_getD] using (lookupCapRow_spec hcap a).2 j hj |>.mpr h⟩
      refine ⟨by simp only [evalUnaryToken_distrib, List.length_map, List.length_range],
        fun w hw => ?_⟩
      simp only [evalUnaryToken_distrib, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hw, Option.map_some, Option.getD_some, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Models_distrib]
      change (∀ x < M.numWorlds + 1, rowSubsetEdge M allSkills unionRow w x = false ∨
          (v[x]?.getD false) = true) ↔ _
      constructor
      · intro h u hu
        rcases h u.1 u.2 with hfalse | htrue
        · have hsub := (rowSubsetEdge_iff hunion_in hunion_row hw u.2).mpr hu
          exact absurd hsub (by simp [hfalse])
        · exact (hv.2 u.1 u.2).mp (by simpa [List.getD_eq_getElem?_getD] using htrue)
      · intro h u hu
        by_cases hsub : rowSubsetEdge M allSkills unionRow w u = true
        · right
          rw [← List.getD_eq_getElem?_getD, hv.2 u hu]
          exact h ⟨u, hu⟩ ((rowSubsetEdge_iff hunion_in hunion_row hw hu).mp hsub)
        · left
          cases hr : rowSubsetEdge M allSkills unionRow w u
          · rfl
          · exact absurd hr hsub
    · simp only [evalSteps_distrib, Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.distrib G ψ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ rest, cap, (0, (.distrib, G.1, G.2), cap) :: frames, vals, true) := by
        simp [evalStep_desc_unary, applyCapToken_nonupd]
      rw [h1, hstep]
      simp [evalStep_asc_tag0]
  | every G ψ ih =>
    simp only [Formula.inLang_every, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have hag' : ∀ t ∈ ψ.tokens, ∀ x ∈ tokenAgents t, x ∈ allAgents :=
      fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills :=
      fun t ht => hsk t (by simp [ht])
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap rest ((0, (.every, G.1, G.2), cap) :: frames) vals
    refine ⟨evalUnaryToken M allAgents allSkills cap (.every, G.1, G.2) v, ?_, ?_⟩
    · refine ⟨by simp only [evalUnaryToken_every, List.length_map, List.length_range],
        fun w hw => ?_⟩
      simp only [evalUnaryToken_every, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hw, Option.map_some, Option.getD_some, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Models_every]
      constructor
      · intro h a ha u hu
        have hgs : gStepBool M allAgents allSkills cap G.toList w u.1 = true :=
          (gStepBool_iff hcap G hw u.2).mpr ⟨a, ha, hu⟩
        rcases h u.1 u.2 with hfalse | htrue
        · exact absurd hgs (by simpa [AgentGroup.toList_def] using hfalse)
        · exact (hv.2 u.1 u.2).mp (by simpa [List.getD_eq_getElem?_getD] using htrue)
      · intro h u hu
        by_cases hgs : gStepBool M allAgents allSkills cap G.toList w u = true
        · right
          rcases (gStepBool_iff hcap G hw hu).mp hgs with ⟨a, ha, hsub⟩
          rw [← List.getD_eq_getElem?_getD, hv.2 u hu]
          exact h a ha ⟨u, hu⟩ hsub
        · left
          cases hg : gStepBool M allAgents allSkills cap (G.1 :: G.2) w u
          · rfl
          · exact absurd hg hgs
    · simp only [evalSteps_every, Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.every G ψ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ rest, cap, (0, (.every, G.1, G.2), cap) :: frames, vals, true) := by
        simp [evalStep_desc_unary, applyCapToken_nonupd]
      rw [h1, hstep]
      simp [evalStep_asc_tag0]
  | field G ψ ih =>
    simp only [Formula.inLang_field, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have hag' : ∀ t ∈ ψ.tokens, ∀ x ∈ tokenAgents t, x ∈ allAgents :=
      fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills :=
      fun t ht => hsk t (by simp [ht])
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap rest ((0, (.field, G.1, G.2), cap) :: frames) vals
    refine ⟨evalUnaryToken M allAgents allSkills cap (.field, G.1, G.2) v, ?_, ?_⟩
    · let interRow := (List.range allSkills.length).map fun j =>
        G.toList.all fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
      have hinter_in : ∀ s ∈ (M.toWeightedModel.withCap C).groupInterCap G, s ∈ allSkills := by
        intro s hs
        exact hcap.2.2.2.2 G.1 s (hs G.1 (by simp [AgentGroup.toList_def]))
      have hinter_row : ∀ (j : ℕ) (hj : j < allSkills.length),
          interRow.getD j false = true ↔
            allSkills[j] ∈ (M.toWeightedModel.withCap C).groupInterCap G := by
        intro j hj
        simp only [interRow, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hj, Option.map_some, Option.getD_some, List.all_eq_true,
          WeightedModel.groupInterCap_def, WeightedModel.withCap_C, Set.mem_ofPred_eq]
        constructor <;> intro h a ha
        · exact (lookupCapRow_spec hcap a).2 j hj |>.mp
            (by simpa [List.getD_eq_getElem?_getD] using h a ha)
        · simpa [List.getD_eq_getElem?_getD] using (lookupCapRow_spec hcap a).2 j hj |>.mpr (h a ha)
      refine ⟨by simp only [evalUnaryToken_field, List.length_map, List.length_range],
        fun w hw => ?_⟩
      simp only [evalUnaryToken_field, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hw, Option.map_some, Option.getD_some, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Models_field]
      change (∀ x < M.numWorlds + 1, rowSubsetEdge M allSkills interRow w x = false ∨
          (v[x]?.getD false) = true) ↔ _
      constructor
      · intro h u hu
        rcases h u.1 u.2 with hfalse | htrue
        · have hsub := (rowSubsetEdge_iff hinter_in hinter_row hw u.2).mpr hu
          exact absurd hsub (by simp [hfalse])
        · exact (hv.2 u.1 u.2).mp (by simpa [List.getD_eq_getElem?_getD] using htrue)
      · intro h u hu
        by_cases hsub : rowSubsetEdge M allSkills interRow w u = true
        · right
          rw [← List.getD_eq_getElem?_getD, hv.2 u hu]
          exact h ⟨u, hu⟩ ((rowSubsetEdge_iff hinter_in hinter_row hw hu).mp hsub)
        · left
          cases hr : rowSubsetEdge M allSkills interRow w u
          · rfl
          · exact absurd hr hsub
    · simp only [evalSteps_field, Function.iterate_add_apply, Function.iterate_one]
      have h1 : evalStep (M, allAgents, allSkills)
          ((Formula.field G ψ).tokens ++ rest, cap, frames, vals, true) =
          (ψ.tokens ++ rest, cap, (0, (.field, G.1, G.2), cap) :: frames, vals, true) := by
        simp [evalStep_desc_unary, applyCapToken_nonupd]
      rw [h1, hstep]
      simp [evalStep_asc_tag0]
  | upskill S a ψ ih =>
    simp only [Formula.inLang_upskill, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have ha : a ∈ allAgents := hag (.upskill, a, S) (by simp) a (by simp)
    have hS : ∀ s ∈ S, s ∈ allSkills := fun s hs =>
      hsk (.upskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hs)
    have hag' : ∀ t ∈ ψ.tokens, ∀ x ∈ tokenAgents t, x ∈ allAgents :=
      fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills :=
      fun t ht => hsk t (by simp [ht])
    have hcap' := applyCapToken_upskill hcap ha hS
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap' rest ((0, (.upskill, a, S), cap) :: frames) vals
    refine ⟨v, ⟨hv.1, fun w hw => by
      simpa [Models_upskill, WeightedModel.withUpdUnion_def] using hv.2 w hw⟩, ?_⟩
    simp only [evalSteps_upskill, Function.iterate_add_apply, Function.iterate_one]
    have h1 : evalStep (M, allAgents, allSkills)
        ((Formula.upskill S a ψ).tokens ++ rest, cap, frames, vals, true) =
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.upskill, a, S),
          (0, (.upskill, a, S), cap) :: frames, vals, true) := by
      simp [evalStep_desc_unary]
    rw [h1, hstep]
    simp [evalStep_asc_tag0, evalUnaryToken_id]
  | downskill S a ψ ih =>
    simp only [Formula.inLang_downskill, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have ha : a ∈ allAgents := hag (.downskill, a, S) (by simp) a (by simp)
    have hag' : ∀ t ∈ ψ.tokens, ∀ x ∈ tokenAgents t, x ∈ allAgents :=
      fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills :=
      fun t ht => hsk t (by simp [ht])
    have hcap' := applyCapToken_downskill (S := S) hcap ha
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap' rest ((0, (.downskill, a, S), cap) :: frames) vals
    refine ⟨v, ⟨hv.1, fun w hw => by
      simpa [Models_downskill, WeightedModel.withUpdDiff_def] using hv.2 w hw⟩, ?_⟩
    simp only [evalSteps_downskill, Function.iterate_add_apply, Function.iterate_one]
    have h1 : evalStep (M, allAgents, allSkills)
        ((Formula.downskill S a ψ).tokens ++ rest, cap, frames, vals, true) =
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.downskill, a, S),
          (0, (.downskill, a, S), cap) :: frames, vals, true) := by
      simp [evalStep_desc_unary]
    rw [h1, hstep]
    simp [evalStep_asc_tag0, evalUnaryToken_id]
  | reskill S a ψ ih =>
    simp only [Formula.inLang_reskill, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have ha : a ∈ allAgents := hag (.reskill, a, S) (by simp) a (by simp)
    have hS : ∀ s ∈ S, s ∈ allSkills := fun s hs =>
      hsk (.reskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hs)
    have hag' : ∀ t ∈ ψ.tokens, ∀ x ∈ tokenAgents t, x ∈ allAgents :=
      fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills :=
      fun t ht => hsk t (by simp [ht])
    have hcap' := applyCapToken_reskill hcap ha hS
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap' rest ((0, (.reskill, a, S), cap) :: frames) vals
    refine ⟨v, ⟨hv.1, fun w hw => by
      simpa [Models_reskill, WeightedModel.withUpdAssign_def] using hv.2 w hw⟩, ?_⟩
    simp only [evalSteps_reskill, Function.iterate_add_apply, Function.iterate_one]
    have h1 : evalStep (M, allAgents, allSkills)
        ((Formula.reskill S a ψ).tokens ++ rest, cap, frames, vals, true) =
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.reskill, a, S),
          (0, (.reskill, a, S), cap) :: frames, vals, true) := by
      simp [evalStep_desc_unary]
    rw [h1, hstep]
    simp [evalStep_asc_tag0, evalUnaryToken_id]
  | learn b a ψ ih =>
    simp only [Formula.inLang_learn, LangMask.LCDEFUpdates_def, Bool.true_and] at hlang
    have ha : a ∈ allAgents := hag (.learn, a, [b]) (by simp) a (by simp)
    have hag' : ∀ t ∈ ψ.tokens, ∀ x ∈ tokenAgents t, x ∈ allAgents :=
      fun t ht => hag t (by simp [ht])
    have hsk' : ∀ t ∈ ψ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills :=
      fun t ht => hsk t (by simp [ht])
    have hcap' := applyCapToken_learn (b := b) hcap ha
    obtain ⟨v, hv, hstep⟩ :=
      ih hlang hag' hsk' hcap' rest ((0, (.learn, a, [b]), cap) :: frames) vals
    refine ⟨v, ⟨hv.1, fun w hw => by
      simpa [Models_learn, WeightedModel.withUpdLearn_def] using hv.2 w hw⟩, ?_⟩
    simp only [evalSteps_learn, Function.iterate_add_apply, Function.iterate_one]
    have h1 : evalStep (M, allAgents, allSkills)
        ((Formula.learn b a ψ).tokens ++ rest, cap, frames, vals, true) =
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.learn, a, [b]),
          (0, (.learn, a, [b]), cap) :: frames, vals, true) := by
      simp [evalStep_desc_unary]
    rw [h1, hstep]
    simp [evalStep_asc_tag0, evalUnaryToken_id]
  | boxPlus _ _ _ | boxMinus _ _ _ | boxReskill _ _ _ | univ _ _ =>
    simp [LangMask.LCDEFUpdates_def] at hlang

theorem evalStep_done_fixed (par : EvalParams) (rem : List FormulaToken) (cap : CapTable)
    (vals : List (List Bool)) (k : ℕ) :
    (evalStep par)^[k] (rem, cap, [], vals, false) = (rem, cap, [], vals, false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [evalStep_asc_nil]

theorem evalTruthVec_spec {M : FinModel} {φ : Formula}
    (hlang : φ.inLang LangMask.LCDEFUpdates = true) {w : ℕ} (hw : w < M.numWorlds + 1) :
    (evalTruthVec M φ).getD w false = true ↔ Models M.toWeightedModel ⟨w, hw⟩ φ := by
  simp only [evalTruthVec_def]
  have hag : ∀ t ∈ φ.tokens, ∀ a ∈ tokenAgents t, a ∈ mcAgents M φ := by
    intro t ht a ha
    simp only [mcAgents_def, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨t, ht, ha⟩
  have hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ mcSkills M φ := by
    intro t ht s hs
    simp only [mcSkills_def, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨t, ht, hs⟩
  obtain ⟨v, hv, hstep⟩ :=
    evalStep_iterate_formula hlang hag hsk (initCapTable_matches M φ) [] [] []
  have hle : evalSteps φ ≤ 3 * φ.tokens.length := evalSteps_le φ
  have hsplit : 3 * φ.tokens.length = (3 * φ.tokens.length - evalSteps φ) + evalSteps φ := by omega
  rw [hsplit, Function.iterate_add_apply]
  simp only [List.append_nil] at hstep
  rw [hstep, evalStep_done_fixed]
  simpa [models_withCap_self] using hv.2 w hw

theorem mem_ModelChecking_iff_mcDeciderP {m : LangMask} (hm : m.subset LangMask.LCDEFUpdates)
    (x : MCInstance) :
    x ∈ ModelChecking m ↔ mcDeciderP m x = true := by
  rcases x with ⟨M, w, φ⟩
  simp only [mem_ModelChecking, mcDeciderP_def, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hlang, hmod⟩
    exact ⟨⟨hw, hlang⟩, (evalTruthVec_spec (Formula.inLang_mono hm hlang) hw).mpr hmod⟩
  · rintro ⟨⟨hw, hlang⟩, hev⟩
    exact ⟨hw, hlang, (evalTruthVec_spec (Formula.inLang_mono hm hlang) hw).mp hev⟩

/-! ### Polynomial-time computability of `mcDeciderP` -/

/-- Binary encoding of a capability table. -/
abbrev encCapTable : CapTable ↪ List Bool := encList (encList encBool)
/-- Binary encoding of an evaluation stack frame. -/
abbrev encEvalFrame : EvalFrame ↪ List Bool :=
  encPair encUnary (encPair encFormulaToken encCapTable)
/-- Binary encoding of the stack-machine evaluation state. -/
abbrev encEvalState : EvalState ↪ List Bool :=
  encPair (encList encFormulaToken)
    (encPair encCapTable
      (encPair (encList encEvalFrame)
        (encPair (encList (encList encBool)) encBool)))
/-- Binary encoding of the static evaluation parameters. -/
abbrev encEvalParams : EvalParams ↪ List Bool :=
  encPair encFinModel (encPair (encList encNat) (encList encNat))

theorem length_encList_bool_le (l : List Bool) :
    (encList encBool l).length ≤ 3 * l.length := by
  have h := length_encList_le encBool l (b := 1) (fun x _ => by cases x <;> simp)
  omega

theorem length_encCapTable_le (cap : CapTable) (A S : ℕ)
    (hlen : cap.length ≤ A) (hrows : ∀ r ∈ cap, r.length ≤ S) :
    (encCapTable cap).length ≤ A * (6 * S + 1) := by
  have h := length_encList_le (encList encBool) cap (b := 3 * S) (fun r hr =>
    (length_encList_bool_le r).trans (Nat.mul_le_mul_left 3 (hrows r hr)))
  have h2 := h.trans (Nat.mul_le_mul_right _ hlen)
  simpa only [show 2 * (3 * S) + 1 = 6 * S + 1 by omega] using h2

@[fun_prop]
theorem computableInPolyTime_tokenAgents :
    ComputableInPolyTime tokenAgents encFormulaToken (encList encNat) := by
  have h : ∀ t : FormulaToken, tokenAgents t =
      if t.1 == .know then [t.2.1]
      else if t.1 == .common || t.1 == .distrib || t.1 == .every || t.1 == .field then
        t.2.1 :: t.2.2
      else if t.1 == .upskill || t.1 == .downskill || t.1 == .reskill then [t.2.1]
      else if t.1 == .learn then t.2.1 :: t.2.2
      else if t.1 == .boxPlus || t.1 == .boxMinus || t.1 == .boxReskill then [t.2.1]
      else [] := by
    rintro ⟨k, a, rest⟩; cases k <;> rfl
  refine ComputableInPolyTime.of_enc_eq ?_ (fun t => congrArg _ (h t))
  polytime

@[fun_prop]
theorem computableInPolyTime_tokenSkills :
    ComputableInPolyTime tokenSkills encFormulaToken (encList encNat) := by
  have h : ∀ t : FormulaToken, tokenSkills t =
      if t.1 == .upskill || t.1 == .downskill || t.1 == .reskill then t.2.2 else [] := by
    rintro ⟨k, a, rest⟩; cases k <;> rfl
  refine ComputableInPolyTime.of_enc_eq ?_ (fun t => congrArg _ (h t))
  polytime

@[fun_prop]
theorem computableInPolyTime_mcAgents :
    ComputableInPolyTime (fun p : FinModel × Formula => mcAgents p.1 p.2)
      (encPair encFinModel encFormula) (encList encNat) := by
  simp only [mcAgents_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_mcSkills :
    ComputableInPolyTime (fun p : FinModel × Formula => mcSkills p.1 p.2)
      (encPair encFinModel encFormula) (encList encNat) := by
  simp only [mcSkills_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_edgeSkills :
    ComputableInPolyTime (fun p : FinModel × ℕ × ℕ => p.1.edgeSkills p.2.1 p.2.2)
      (encPair encFinModel (encPair encUnary encUnary)) (encList encNat) := by
  simp only [FinModel.edgeSkills_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_capSkills :
    ComputableInPolyTime (fun p : FinModel × ℕ => p.1.capSkills p.2)
      (encPair encFinModel encNat) (encList encNat) := by
  simp only [FinModel.capSkills_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_valAtoms :
    ComputableInPolyTime (fun p : FinModel × ℕ => p.1.valAtoms p.2)
      (encPair encFinModel encUnary) (encList encNat) := by
  simp only [FinModel.valAtoms_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_initCapTable :
    ComputableInPolyTime (fun p : FinModel × List ℕ × List ℕ => initCapTable p.1 p.2.1 p.2.2)
      encEvalParams encCapTable := by
  simp only [initCapTable_def]
  polytime

theorem computableInPolyTime_lookupCapRow_pair :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ × CapTable) × ℕ => lookupCapRow p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList encNat) (encPair encUnary encCapTable)) encNat)
      (encList encBool) := by
  simp only [lookupCapRow_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_lookupCapRow {γ : Type} {encIn : γ ↪ List Bool}
    {fAg : γ → List ℕ} {fN : γ → ℕ} {fCap : γ → CapTable} {fA : γ → ℕ}
    (hAg : ComputableInPolyTime fAg encIn (encList encNat))
    (hN : ComputableInPolyTime fN encIn encUnary)
    (hCap : ComputableInPolyTime fCap encIn encCapTable)
    (hA : ComputableInPolyTime fA encIn encNat) :
    ComputableInPolyTime (fun x => lookupCapRow (fAg x) (fN x) (fCap x) (fA x))
      encIn (encList encBool) :=
  computableInPolyTime_lookupCapRow_pair.comp ((hAg.prod (hN.prod hCap)).prod hA)

theorem computableInPolyTime_rowSubsetEdge_pair :
    ComputableInPolyTime
      (fun p : (FinModel × List ℕ × List Bool) × ℕ × ℕ =>
        rowSubsetEdge p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encFinModel (encPair (encList encNat) (encList encBool)))
        (encPair encUnary encUnary)) encBool := by
  simp only [rowSubsetEdge_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_rowSubsetEdge {γ : Type} {encIn : γ ↪ List Bool}
    {fM : γ → FinModel} {fSk : γ → List ℕ} {fRow : γ → List Bool} {fW fU : γ → ℕ}
    (hM : ComputableInPolyTime fM encIn encFinModel)
    (hSk : ComputableInPolyTime fSk encIn (encList encNat))
    (hRow : ComputableInPolyTime fRow encIn (encList encBool))
    (hW : ComputableInPolyTime fW encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime (fun x => rowSubsetEdge (fM x) (fSk x) (fRow x) (fW x) (fU x))
      encIn encBool :=
  computableInPolyTime_rowSubsetEdge_pair.comp ((hM.prod (hSk.prod hRow)).prod (hW.prod hU))

theorem computableInPolyTime_applyCapToken_pair :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × CapTable × FormulaToken =>
        applyCapToken p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair encCapTable encFormulaToken)) encCapTable := by
  let A := (List ℕ × List ℕ) × CapTable × FormulaToken
  let encA : A ↪ List Bool :=
    encPair (encPair (encList encNat) (encList encNat)) (encPair encCapTable encFormulaToken)
  have hgetD : ∀ (cap : CapTable) (i n : ℕ),
      cap.getD i (List.replicate n false) =
        if i < cap.length then cap.getD i [] else List.replicate n false := by
    intro cap i n
    split_ifs with hi
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  let bUp : A → CapTable := fun p =>
    (List.range p.1.1.length).map fun i =>
      if p.1.1.getD i 0 == p.2.2.2.1 then
        (List.range p.1.2.length).map fun j =>
          (p.2.1.getD i []).getD j false || p.2.2.2.2.elem (p.1.2.getD j 0)
      else if i < p.2.1.length then p.2.1.getD i [] else List.replicate p.1.2.length false
  let bDn : A → CapTable := fun p =>
    (List.range p.1.1.length).map fun i =>
      if p.1.1.getD i 0 == p.2.2.2.1 then
        (List.range p.1.2.length).map fun j =>
          (p.2.1.getD i []).getD j false && !(p.2.2.2.2.elem (p.1.2.getD j 0))
      else if i < p.2.1.length then p.2.1.getD i [] else List.replicate p.1.2.length false
  let bRe : A → CapTable := fun p =>
    (List.range p.1.1.length).map fun i =>
      if p.1.1.getD i 0 == p.2.2.2.1 then
        (List.range p.1.2.length).map fun j => p.2.2.2.2.elem (p.1.2.getD j 0)
      else if i < p.2.1.length then p.2.1.getD i [] else List.replicate p.1.2.length false
  let bLn : A → CapTable := fun p =>
    (List.range p.1.1.length).map fun i =>
      if p.1.1.getD i 0 == p.2.2.2.1 then
        lookupCapRow p.1.1 p.1.2.length p.2.1 (p.2.2.2.2.headD 0)
      else if i < p.2.1.length then p.2.1.getD i [] else List.replicate p.1.2.length false
  have hElseRow : ComputableInPolyTime
      (fun q : A × ℕ =>
        if q.2 < q.1.2.1.length then q.1.2.1.getD q.2 [] else List.replicate q.1.1.2.length false)
      (encPair encA encUnary) (encList encBool) := by
    have hc : ComputableInPolyTime (fun q : A × ℕ => decide (q.2 < q.1.2.1.length))
        (encPair encA encUnary) encBool := by polytime
    have ht : ComputableInPolyTime (fun q : A × ℕ => q.1.2.1.getD q.2 [])
        (encPair encA encUnary) (encList encBool) := by polytime
    have hf : ComputableInPolyTime (fun q : A × ℕ => List.replicate q.1.1.2.length false)
        (encPair encA encUnary) (encList encBool) := by polytime
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hc ht hf
  have hCondRow : ComputableInPolyTime (fun q : A × ℕ => q.1.1.1.getD q.2 0 == q.1.2.2.2.1)
      (encPair encA encUnary) encBool := by
    have hget : ComputableInPolyTime (fun q : A × ℕ => q.1.1.1.getD q.2 0)
        (encPair encA encUnary) encNat := by
      dsimp only [A, encA]; polytime
    have ha : ComputableInPolyTime (fun q : A × ℕ => q.1.2.2.2.1)
        (encPair encA encUnary) encNat := by
      dsimp only [A, encA]; polytime
    have heq : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
        (encPair encNat encNat) encBool := by
      have h : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
          (encPair encNat encNat) encBool := by polytime
      exact ComputableInPolyTime.of_enc_eq h (fun p => congrArg encBool (by
        by_cases h1 : p.1 = p.2 <;> simp [h1]))
    exact heq.comp (hget.prod ha)
  have hrow : ComputableInPolyTime (fun r : (A × ℕ) × ℕ => (r.1.1.2.1.getD r.1.2 []).getD r.2 false)
      (encPair (encPair encA encUnary) encUnary) encBool := by
    have hr : ComputableInPolyTime (fun r : (A × ℕ) × ℕ => r.1.1.2.1.getD r.1.2 [])
        (encPair (encPair encA encUnary) encUnary) (encList encBool) := by
      dsimp only [A, encA]; polytime
    have hget : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
        (encPair (encList encBool) encUnary) encBool := by polytime
    exact hget.comp (hr.prod (ComputableInPolyTime.snd (encPair encA encUnary) encUnary))
  have hUp : ComputableInPolyTime bUp encA encCapTable := by
    have helem : ComputableInPolyTime
        (fun r : (A × ℕ) × ℕ => r.1.1.2.2.2.2.elem (r.1.1.1.2.getD r.2 0))
        (encPair (encPair encA encUnary) encUnary) encBool := by
      dsimp only [A, encA]; polytime
    have hor2 : ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2)
        (encPair encBool encBool) encBool := by polytime
    have hT : ComputableInPolyTime
        (fun q : A × ℕ => (List.range q.1.1.2.length).map fun j =>
          (q.1.2.1.getD q.2 []).getD j false || q.1.2.2.2.2.elem (q.1.1.2.getD j 0))
        (encPair encA encUnary) (encList encBool) :=
      ComputableInPolyTime.mapWithInput (by dsimp only [A, encA]; polytime)
        (hor2.comp (hrow.prod helem))
    exact ComputableInPolyTime.mapWithInput (by dsimp only [A, encA]; polytime)
      (ComputableInPolyTime.ite hCondRow hT hElseRow)
  have hDn : ComputableInPolyTime bDn encA encCapTable := by
    have helem : ComputableInPolyTime
        (fun r : (A × ℕ) × ℕ => !(r.1.1.2.2.2.2.elem (r.1.1.1.2.getD r.2 0)))
        (encPair (encPair encA encUnary) encUnary) encBool := by
      dsimp only [A, encA]; polytime
    have hand2 : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encPair encBool encBool) encBool := by polytime
    have hT : ComputableInPolyTime
        (fun q : A × ℕ => (List.range q.1.1.2.length).map fun j =>
          (q.1.2.1.getD q.2 []).getD j false && !(q.1.2.2.2.2.elem (q.1.1.2.getD j 0)))
        (encPair encA encUnary) (encList encBool) :=
      ComputableInPolyTime.mapWithInput (by dsimp only [A, encA]; polytime)
        (hand2.comp (hrow.prod helem))
    exact ComputableInPolyTime.mapWithInput (by dsimp only [A, encA]; polytime)
      (ComputableInPolyTime.ite hCondRow hT hElseRow)
  have hRe : ComputableInPolyTime bRe encA encCapTable := by
    have hT : ComputableInPolyTime
        (fun q : A × ℕ => (List.range q.1.1.2.length).map fun j =>
          q.1.2.2.2.2.elem (q.1.1.2.getD j 0))
        (encPair encA encUnary) (encList encBool) := by dsimp only [A, encA]; polytime
    exact ComputableInPolyTime.mapWithInput (by dsimp only [A, encA]; polytime)
      (ComputableInPolyTime.ite hCondRow hT hElseRow)
  have hLn : ComputableInPolyTime bLn encA encCapTable := by
    have hT : ComputableInPolyTime
        (fun q : A × ℕ => lookupCapRow q.1.1.1 q.1.1.2.length q.1.2.1 (q.1.2.2.2.2.headD 0))
        (encPair encA encUnary) (encList encBool) := by dsimp only [A, encA]; polytime
    exact ComputableInPolyTime.mapWithInput (by dsimp only [A, encA]; polytime)
      (ComputableInPolyTime.ite hCondRow hT hElseRow)
  have hAll : ComputableInPolyTime (fun p : A =>
      if p.2.2.1 == .upskill then bUp p
      else if p.2.2.1 == .downskill then bDn p
      else if p.2.2.1 == .reskill then bRe p
      else if p.2.2.1 == .learn then bLn p
      else p.2.1) encA encCapTable :=
    ComputableInPolyTime.ite
      (by dsimp only [A, encA]; polytime : ComputableInPolyTime _ encA encBool) hUp
      (ComputableInPolyTime.ite
        (by dsimp only [A, encA]; polytime : ComputableInPolyTime _ encA encBool) hDn
        (ComputableInPolyTime.ite
          (by dsimp only [A, encA]; polytime : ComputableInPolyTime _ encA encBool) hRe
          (ComputableInPolyTime.ite
            (by dsimp only [A, encA]; polytime : ComputableInPolyTime _ encA encBool) hLn
            (by dsimp only [A, encA]; polytime))))
  refine ComputableInPolyTime.of_enc_eq hAll (fun p => congrArg _ ?_)
  rcases p with ⟨⟨ag, sk⟩, cap, ⟨k, a, S⟩⟩
  cases k <;> simp only [applyCapToken_def, bUp, bDn, bRe, bLn, beq_self_eq_true, reduceIte]
  all_goals try rfl
  all_goals refine List.map_congr_left fun i _ => ?_
  all_goals by_cases h1 : (ag.getD i 0 == a) = true <;> simp only [h1, ↓reduceIte]
  all_goals try exact hgetD cap i sk.length
  exact List.ext_getElem (by simp) fun j hj1 _ => by
    simp only [List.length_map] at hj1; simp [List.getD_eq_getElem?_getD, hj1]

@[fun_prop]
theorem computableInPolyTime_applyCapToken {γ : Type} {encIn : γ ↪ List Bool}
    {fAg fSk : γ → List ℕ} {fCap : γ → CapTable} {fTok : γ → FormulaToken}
    (hAg : ComputableInPolyTime fAg encIn (encList encNat))
    (hSk : ComputableInPolyTime fSk encIn (encList encNat))
    (hCap : ComputableInPolyTime fCap encIn encCapTable)
    (hTok : ComputableInPolyTime fTok encIn encFormulaToken) :
    ComputableInPolyTime (fun x => applyCapToken (fAg x) (fSk x) (fCap x) (fTok x))
      encIn encCapTable :=
  computableInPolyTime_applyCapToken_pair.comp ((hAg.prod hSk).prod (hCap.prod hTok))

theorem computableInPolyTime_gStepBool_pair :
    ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ) × ℕ × ℕ =>
        gStepBool p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encEvalParams (encPair encCapTable (encList encNat)))
        (encPair encUnary encUnary)) encBool := by
  simp only [gStepBool_def]
  polytime

@[fun_prop]
theorem computableInPolyTime_gStepBool {γ : Type} {encIn : γ ↪ List Bool}
    {fM : γ → FinModel} {fAg fSk : γ → List ℕ} {fCap : γ → CapTable} {fG : γ → List ℕ}
    {fW fU : γ → ℕ}
    (hM : ComputableInPolyTime fM encIn encFinModel)
    (hAg : ComputableInPolyTime fAg encIn (encList encNat))
    (hSk : ComputableInPolyTime fSk encIn (encList encNat))
    (hCap : ComputableInPolyTime fCap encIn encCapTable)
    (hG : ComputableInPolyTime fG encIn (encList encNat))
    (hW : ComputableInPolyTime fW encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime (fun x => gStepBool (fM x) (fAg x) (fSk x) (fCap x) (fG x) (fW x) (fU x))
      encIn encBool :=
  computableInPolyTime_gStepBool_pair.comp
    (((hM.prod (hAg.prod hSk)).prod (hCap.prod hG)).prod (hW.prod hU))

private theorem computableInPolyTime_commonStep :
    ComputableInPolyTime
      (fun p : (EvalParams × CapTable × List ℕ × List Bool) × List Bool =>
        commonStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encEvalParams
        (encPair encCapTable (encPair (encList encNat) (encList encBool))))
        (encList encBool)) (encList encBool) := by
  simp only [commonStep_def]
  polytime

private theorem computableInPolyTime_commonIter :
    ComputableInPolyTime
      (fun p : EvalParams × CapTable × List ℕ × List Bool =>
        (commonStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)^[p.1.1.numWorlds + 1]
          (List.replicate (p.1.1.numWorlds + 1) true))
      (encPair encEvalParams (encPair encCapTable (encPair (encList encNat) (encList encBool))))
      (encList encBool) := by
  let P := EvalParams × CapTable × List ℕ × List Bool
  let encP : P ↪ List Bool :=
    encPair encEvalParams (encPair encCapTable (encPair (encList encNat) (encList encBool)))
  refine ComputableInPolyTime.iterateWith (encIn := encP) (encPar := encP)
    (encState := encList encBool)
    (par := fun p : P => p) (count := fun p : P => p.1.1.numWorlds + 1)
    (init := fun p : P => List.replicate (p.1.1.numWorlds + 1) true)
    (step := fun (p : P) (ok : List Bool) =>
      commonStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 ok)
    (ComputableInPolyTime.id') (by polytime) (by polytime) computableInPolyTime_commonStep
    (bound := fun p : P => 3 * (p.1.1.numWorlds + 1)) ?_ ?_
  · have h1 : PolyBounded (fun p : P => (encP p).length) (fun p => p.1.1.numWorlds + 1) :=
      ComputableInPolyTime.polyBounded (by polytime)
    exact (PolyBounded.const 3).mul h1
  · intro p i _
    have hlen : ((commonStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)^[i]
        (List.replicate (p.1.1.numWorlds + 1) true)).length = p.1.1.numWorlds + 1 := by
      cases i with
      | zero => simp
      | succ i =>
        rw [Function.iterate_succ_apply']
        simp [commonStep_def]
    exact (length_encList_bool_le _).trans (by rw [hlen])

private theorem computableInPolyTime_evalUnaryToken_pair :
    ComputableInPolyTime
      (fun p : EvalParams × CapTable × FormulaToken × List Bool =>
        evalUnaryToken p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encEvalParams (encPair encCapTable (encPair encFormulaToken (encList encBool))))
      (encList encBool) := by
  let Q := EvalParams × CapTable × FormulaToken × List Bool
  let encQ : Q ↪ List Bool :=
    encPair encEvalParams (encPair encCapTable (encPair encFormulaToken (encList encBool)))
  have hneg : ComputableInPolyTime
      (fun p : Q => (List.range (p.1.1.numWorlds + 1)).map fun w => !(p.2.2.2.getD w false))
      encQ (encList encBool) := by polytime
  have hknow : ComputableInPolyTime
      (fun p : Q => (List.range (p.1.1.numWorlds + 1)).map fun w =>
        (List.range (p.1.1.numWorlds + 1)).all fun u =>
          !rowSubsetEdge p.1.1 p.1.2.2
            (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 p.2.2.1.2.1) w u ||
          p.2.2.2.getD u false) encQ (encList encBool) := by polytime
  have hcommon : ComputableInPolyTime
      (fun p : Q =>
        (commonStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 (p.2.2.1.2.1 :: p.2.2.1.2.2) p.2.2.2)^[
          p.1.1.numWorlds + 1] (List.replicate (p.1.1.numWorlds + 1) true))
      encQ (encList encBool) :=
    computableInPolyTime_commonIter.comp
      (by polytime : ComputableInPolyTime
        (fun p : Q => (p.1, p.2.1, p.2.2.1.2.1 :: p.2.2.1.2.2, p.2.2.2))
        encQ (encPair encEvalParams (encPair encCapTable (encPair (encList encNat)
          (encList encBool)))))
  have hGlist : ComputableInPolyTime (fun q : Q × ℕ => q.1.2.2.1.2.1 :: q.1.2.2.1.2.2)
      (encPair encQ encUnary) (encList encNat) := by
    have htok : ComputableInPolyTime (fun q : Q × ℕ => q.1.2.2.1)
        (encPair encQ encUnary) encFormulaToken :=
      (ComputableInPolyTime.fst encFormulaToken (encList encBool)).comp
        ((ComputableInPolyTime.snd encCapTable (encPair encFormulaToken (encList encBool))).comp
          ((ComputableInPolyTime.snd encEvalParams _).comp
            (ComputableInPolyTime.fst encQ encUnary)))
    have hcons : ComputableInPolyTime (fun t : FormulaToken => t.2.1 :: t.2.2)
        encFormulaToken (encList encNat) := by
      simp only [encFormulaToken_def]; polytime
    exact hcons.comp htok
  have hunionRow : ComputableInPolyTime
      (fun p : Q => (List.range p.1.2.2.length).map fun j =>
        (p.2.2.1.2.1 :: p.2.2.1.2.2).any fun a =>
          (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 a).getD j false)
      encQ (encList encBool) := by
    have hbit : ComputableInPolyTime
        (fun r : (Q × ℕ) × ℕ =>
          (lookupCapRow r.1.1.1.2.1 r.1.1.1.2.2.length r.1.1.2.1 r.2).getD r.1.2 false)
        (encPair (encPair encQ encUnary) encNat) encBool := by dsimp only [Q, encQ]; polytime
    have hany : ComputableInPolyTime
        (fun q : Q × ℕ => (q.1.2.2.1.2.1 :: q.1.2.2.1.2.2).any fun a =>
          (lookupCapRow q.1.1.2.1 q.1.1.2.2.length q.1.2.1 a).getD q.2 false)
        (encPair encQ encUnary) encBool :=
      ComputableInPolyTime.anyWithInput hGlist hbit
    exact ComputableInPolyTime.mapWithInput (by dsimp only [Q, encQ]; polytime) hany
  have hdist : ComputableInPolyTime
      (fun p : Q => (List.range (p.1.1.numWorlds + 1)).map fun w =>
        (List.range (p.1.1.numWorlds + 1)).all fun u =>
          !rowSubsetEdge p.1.1 p.1.2.2
            ((List.range p.1.2.2.length).map fun j =>
              (p.2.2.1.2.1 :: p.2.2.1.2.2).any fun a =>
                (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 a).getD j false) w u ||
          p.2.2.2.getD u false) encQ (encList encBool) := by
    have hrow : ComputableInPolyTime
        (fun p : Q × List Bool => (List.range (p.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.1.numWorlds + 1)).all fun u =>
            !rowSubsetEdge p.1.1.1 p.1.1.2.2 p.2 w u || p.1.2.2.2.getD u false)
        (encPair encQ (encList encBool)) (encList encBool) := by dsimp only [Q, encQ]; polytime
    exact hrow.comp (ComputableInPolyTime.id'.prod hunionRow)
  have hevery : ComputableInPolyTime
      (fun p : Q => (List.range (p.1.1.numWorlds + 1)).map fun w =>
        (List.range (p.1.1.numWorlds + 1)).all fun u =>
          !gStepBool p.1.1 p.1.2.1 p.1.2.2 p.2.1 (p.2.2.1.2.1 :: p.2.2.1.2.2) w u ||
          p.2.2.2.getD u false) encQ (encList encBool) := by
    have hG : ComputableInPolyTime (fun p : Q => p.2.2.1.2.1 :: p.2.2.1.2.2)
        encQ (encList encNat) := by
      dsimp only [Q, encQ]
      have htok : ComputableInPolyTime
          (fun p : EvalParams × CapTable × FormulaToken × List Bool => p.2.2.1)
          (encPair encEvalParams (encPair encCapTable (encPair encFormulaToken (encList encBool))))
          encFormulaToken := by polytime
      have hcons : ComputableInPolyTime (fun t : FormulaToken => t.2.1 :: t.2.2)
          encFormulaToken (encList encNat) := by
        simp only [encFormulaToken_def]; polytime
      exact hcons.comp htok
    have hbody : ComputableInPolyTime
        (fun p : Q × List ℕ => (List.range (p.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.1.numWorlds + 1)).all fun u =>
            !gStepBool p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.2 w u || p.1.2.2.2.getD u false)
        (encPair encQ (encList encNat)) (encList encBool) := by dsimp only [Q, encQ]; polytime
    exact hbody.comp (ComputableInPolyTime.id'.prod hG)
  have hinterRow : ComputableInPolyTime
      (fun p : Q => (List.range p.1.2.2.length).map fun j =>
        (p.2.2.1.2.1 :: p.2.2.1.2.2).all fun a =>
          (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 a).getD j false)
      encQ (encList encBool) := by
    have hbit : ComputableInPolyTime
        (fun r : (Q × ℕ) × ℕ =>
          !((lookupCapRow r.1.1.1.2.1 r.1.1.1.2.2.length r.1.1.2.1 r.2).getD r.1.2 false))
        (encPair (encPair encQ encUnary) encNat) encBool := by dsimp only [Q, encQ]; polytime
    have hanyNot : ComputableInPolyTime
        (fun q : Q × ℕ => !((q.1.2.2.1.2.1 :: q.1.2.2.1.2.2).any fun a =>
          !((lookupCapRow q.1.1.2.1 q.1.1.2.2.length q.1.2.1 a).getD q.2 false)))
        (encPair encQ encUnary) encBool :=
      (by polytime : ComputableInPolyTime Bool.not encBool encBool).comp
        (ComputableInPolyTime.anyWithInput hGlist hbit)
    have hall : ComputableInPolyTime
        (fun q : Q × ℕ => (q.1.2.2.1.2.1 :: q.1.2.2.1.2.2).all fun a =>
          (lookupCapRow q.1.1.2.1 q.1.1.2.2.length q.1.2.1 a).getD q.2 false)
        (encPair encQ encUnary) encBool :=
      ComputableInPolyTime.of_enc_eq hanyNot (fun q => congrArg encBool (by
        simp [List.all_eq_not_any_not]))
    exact ComputableInPolyTime.mapWithInput (by dsimp only [Q, encQ]; polytime) hall
  have hfield : ComputableInPolyTime
      (fun p : Q => (List.range (p.1.1.numWorlds + 1)).map fun w =>
        (List.range (p.1.1.numWorlds + 1)).all fun u =>
          !rowSubsetEdge p.1.1 p.1.2.2
            ((List.range p.1.2.2.length).map fun j =>
              (p.2.2.1.2.1 :: p.2.2.1.2.2).all fun a =>
                (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 a).getD j false) w u ||
          p.2.2.2.getD u false) encQ (encList encBool) := by
    have hrow : ComputableInPolyTime
        (fun p : Q × List Bool => (List.range (p.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.1.numWorlds + 1)).all fun u =>
            !rowSubsetEdge p.1.1.1 p.1.1.2.2 p.2 w u || p.1.2.2.2.getD u false)
        (encPair encQ (encList encBool)) (encList encBool) := by dsimp only [Q, encQ]; polytime
    exact hrow.comp (ComputableInPolyTime.id'.prod hinterRow)
  have hAll : ComputableInPolyTime (fun p : Q =>
      if p.2.2.1.1 == .neg then
        (List.range (p.1.1.numWorlds + 1)).map fun w => !(p.2.2.2.getD w false)
      else if p.2.2.1.1 == .know then
        (List.range (p.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.numWorlds + 1)).all fun u =>
            !rowSubsetEdge p.1.1 p.1.2.2
              (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 p.2.2.1.2.1) w u ||
            p.2.2.2.getD u false
      else if p.2.2.1.1 == .common then
        (commonStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 (p.2.2.1.2.1 :: p.2.2.1.2.2) p.2.2.2)^[
          p.1.1.numWorlds + 1] (List.replicate (p.1.1.numWorlds + 1) true)
      else if p.2.2.1.1 == .distrib then
        (List.range (p.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.numWorlds + 1)).all fun u =>
            !rowSubsetEdge p.1.1 p.1.2.2
              ((List.range p.1.2.2.length).map fun j =>
                (p.2.2.1.2.1 :: p.2.2.1.2.2).any fun a =>
                  (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 a).getD j false) w u ||
            p.2.2.2.getD u false
      else if p.2.2.1.1 == .every then
        (List.range (p.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.numWorlds + 1)).all fun u =>
            !gStepBool p.1.1 p.1.2.1 p.1.2.2 p.2.1 (p.2.2.1.2.1 :: p.2.2.1.2.2) w u ||
            p.2.2.2.getD u false
      else if p.2.2.1.1 == .field then
        (List.range (p.1.1.numWorlds + 1)).map fun w =>
          (List.range (p.1.1.numWorlds + 1)).all fun u =>
            !rowSubsetEdge p.1.1 p.1.2.2
              ((List.range p.1.2.2.length).map fun j =>
                (p.2.2.1.2.1 :: p.2.2.1.2.2).all fun a =>
                  (lookupCapRow p.1.2.1 p.1.2.2.length p.2.1 a).getD j false) w u ||
            p.2.2.2.getD u false
      else p.2.2.2) encQ (encList encBool) :=
    ComputableInPolyTime.ite
      (by dsimp only [Q, encQ]; polytime : ComputableInPolyTime _ encQ encBool) hneg
      (ComputableInPolyTime.ite
        (by dsimp only [Q, encQ]; polytime : ComputableInPolyTime _ encQ encBool) hknow
        (ComputableInPolyTime.ite
          (by dsimp only [Q, encQ]; polytime : ComputableInPolyTime _ encQ encBool) hcommon
          (ComputableInPolyTime.ite
            (by dsimp only [Q, encQ]; polytime : ComputableInPolyTime _ encQ encBool) hdist
            (ComputableInPolyTime.ite
              (by dsimp only [Q, encQ]; polytime : ComputableInPolyTime _ encQ encBool) hevery
              (ComputableInPolyTime.ite
                (by dsimp only [Q, encQ]; polytime : ComputableInPolyTime _ encQ encBool) hfield
                (by dsimp only [Q, encQ]; polytime))))))
  refine ComputableInPolyTime.of_enc_eq hAll (fun p => congrArg _ ?_)
  rcases p with ⟨⟨M, ag, sk⟩, cap, ⟨k, a, rest⟩, v⟩
  cases k <;> rfl

@[fun_prop]
private theorem computableInPolyTime_evalUnaryToken {γ : Type} {encIn : γ ↪ List Bool}
    {fM : γ → FinModel} {fAg fSk : γ → List ℕ} {fCap : γ → CapTable}
    {fTok : γ → FormulaToken} {fV : γ → List Bool}
    (hM : ComputableInPolyTime fM encIn encFinModel)
    (hAg : ComputableInPolyTime fAg encIn (encList encNat))
    (hSk : ComputableInPolyTime fSk encIn (encList encNat))
    (hCap : ComputableInPolyTime fCap encIn encCapTable)
    (hTok : ComputableInPolyTime fTok encIn encFormulaToken)
    (hV : ComputableInPolyTime fV encIn (encList encBool)) :
    ComputableInPolyTime (fun x => evalUnaryToken (fM x) (fAg x) (fSk x) (fCap x) (fTok x) (fV x))
      encIn (encList encBool) :=
  computableInPolyTime_evalUnaryToken_pair.comp
    ((hM.prod (hAg.prod hSk)).prod (hCap.prod (hTok.prod hV)))

private theorem computableInPolyTime_valAtoms_pair :
    ComputableInPolyTime (fun p : FinModel × ℕ => p.1.valAtoms p.2)
      (encPair encFinModel encUnary) (encList encNat) := by
  simp only [FinModel.valAtoms_def]
  have hw : ComputableInPolyTime (fun p : FinModel × ℕ => p.2)
      (encPair encFinModel encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encFinModel encUnary)
  have hpred : ComputableInPolyTime
      (fun q : (FinModel × ℕ) × (ℕ × List ℕ) => q.2.1 == q.1.2)
      (encPair (encPair encFinModel encUnary) (encPair encNat (encList encNat))) encBool := by
    have heq : ComputableInPolyTime (fun r : ℕ × ℕ => r.1 == r.2)
        (encPair encNat encNat) encBool := by
      have h : ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = r.2))
          (encPair encNat encNat) encBool := by polytime
      exact ComputableInPolyTime.of_enc_eq h (fun r => congrArg encBool (by
        by_cases h1 : r.1 = r.2 <;> simp [h1]))
    have hl : ComputableInPolyTime (fun q : (FinModel × ℕ) × (ℕ × List ℕ) => q.2.1)
        (encPair (encPair encFinModel encUnary) (encPair encNat (encList encNat))) encNat := by
      polytime
    have hr : ComputableInPolyTime (fun q : (FinModel × ℕ) × (ℕ × List ℕ) => q.1.2)
        (encPair (encPair encFinModel encUnary) (encPair encNat (encList encNat))) encNat :=
      hw.comp (ComputableInPolyTime.fst (encPair encFinModel encUnary) _)
    exact heq.comp (hl.prod hr)
  have hfilt : ComputableInPolyTime
      (fun p : FinModel × ℕ => p.1.vals.filter fun v => v.1 == p.2)
      (encPair encFinModel encUnary) (encList (encPair encNat (encList encNat))) :=
    ComputableInPolyTime.filterWithInput (by polytime) hpred
  have hmap : ComputableInPolyTime
      (fun p : FinModel × ℕ => (p.1.vals.filter fun v => v.1 == p.2).map fun v => v.2)
      (encPair encFinModel encUnary) (encList (encList encNat)) :=
    (ComputableInPolyTime.map (by polytime : ComputableInPolyTime
      (fun v : ℕ × List ℕ => v.2) (encPair encNat (encList encNat)) (encList encNat))).comp hfilt
  simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    (ComputableInPolyTime.flatten encNat).comp hmap

private theorem computableInPolyTime_evalStep :
    ComputableInPolyTime (fun p : EvalParams × EvalState => evalStep p.1 p.2)
      (encPair encEvalParams encEvalState) encEvalState := by
  let S := EvalParams × EvalState
  let encS : S ↪ List Bool := encPair encEvalParams encEvalState
  let bAtom : S → EvalState := fun p =>
    let t := p.2.1.headD (.atom, 0, [])
    let v := (List.range (p.1.1.numWorlds + 1)).map fun w => (p.1.1.valAtoms w).elem t.2.1
    (p.2.1.tail, p.2.2.1, p.2.2.2.1, v :: p.2.2.2.2.1, false)
  let bImp : S → EvalState := fun p =>
    let t := p.2.1.headD (.atom, 0, [])
    (p.2.1.tail, p.2.2.1, (1, t, p.2.2.1) :: p.2.2.2.1, p.2.2.2.2.1, true)
  let bOther : S → EvalState := fun p =>
    let t := p.2.1.headD (.atom, 0, [])
    let cap' := applyCapToken p.1.2.1 p.1.2.2 p.2.2.1 t
    (p.2.1.tail, cap', (0, t, p.2.2.1) :: p.2.2.2.1, p.2.2.2.2.1, true)
  let bFr1 : S → EvalState := fun p =>
    let fr := p.2.2.2.1.headD (0, (.atom, 0, []), [])
    (p.2.1, fr.2.2, (2, fr.2.1, fr.2.2) :: p.2.2.2.1.tail, p.2.2.2.2.1, true)
  let bFr2 : S → EvalState := fun p =>
    let fr := p.2.2.2.1.headD (0, (.atom, 0, []), [])
    let vR := p.2.2.2.2.1.headD []
    let vL := p.2.2.2.2.1.tail.headD []
    let v := (List.range (p.1.1.numWorlds + 1)).map fun w =>
      !(vL.getD w false) || vR.getD w false
    (p.2.1, fr.2.2, p.2.2.2.1.tail, v :: p.2.2.2.2.1.tail.tail, false)
  let bFr0 : S → EvalState := fun p =>
    let fr := p.2.2.2.1.headD (0, (.atom, 0, []), [])
    let v := p.2.2.2.2.1.headD []
    let v' := evalUnaryToken p.1.1 p.1.2.1 p.1.2.2 fr.2.2 fr.2.1 v
    (p.2.1, fr.2.2, p.2.2.2.1.tail, v' :: p.2.2.2.2.1.tail, false)
  have htok : ComputableInPolyTime (fun p : S => p.2.1.headD (.atom, 0, []))
      encS encFormulaToken :=
    (ComputableInPolyTime.headD (encL := encList encFormulaToken) (.atom, 0, [])).comp
      (by dsimp only [S, encS]; polytime)
  have hfr : ComputableInPolyTime (fun p : S => p.2.2.2.1.headD (0, (.atom, 0, []), []))
      encS encEvalFrame :=
    (ComputableInPolyTime.headD (encL := encList encEvalFrame) (0, (.atom, 0, []), [])).comp
      (by dsimp only [S, encS]; polytime)
  have hvR : ComputableInPolyTime (fun p : S => p.2.2.2.2.1.headD []) encS (encList encBool) :=
    (ComputableInPolyTime.headD (encL := encList (encList encBool)) []).comp
      (by dsimp only [S, encS]; polytime)
  have hvL : ComputableInPolyTime (fun p : S => p.2.2.2.2.1.tail.headD []) encS (encList encBool) :=
    (ComputableInPolyTime.headD (encL := encList (encList encBool)) []).comp
      (by dsimp only [S, encS]; polytime)
  have hAtom : ComputableInPolyTime bAtom encS encEvalState := by
    dsimp only [bAtom, S, encS]
    have hval : ComputableInPolyTime (fun q : S × ℕ => q.1.1.1.valAtoms q.2)
        (encPair (encPair encEvalParams encEvalState) encUnary) (encList encNat) :=
      computableInPolyTime_valAtoms_pair.comp
        ((by dsimp only [S]; polytime : ComputableInPolyTime (fun q : S × ℕ => q.1.1.1)
          (encPair (encPair encEvalParams encEvalState) encUnary) encFinModel).prod
          (ComputableInPolyTime.snd _ encUnary))
    have hatom : ComputableInPolyTime (fun q : S × ℕ => (q.1.2.1.headD (.atom, 0, [])).2.1)
        (encPair (encPair encEvalParams encEvalState) encUnary) encNat :=
      (by simp only [encFormulaToken_def]; polytime :
        ComputableInPolyTime (fun t : FormulaToken => t.2.1) encFormulaToken encNat).comp
        (htok.comp (ComputableInPolyTime.fst encS encUnary))
    have helem : ComputableInPolyTime (fun r : List ℕ × ℕ => r.1.elem r.2)
        (encPair (encList encNat) encNat) encBool := by polytime
    have hcell : ComputableInPolyTime
        (fun q : S × ℕ => (q.1.1.1.valAtoms q.2).elem (q.1.2.1.headD (.atom, 0, [])).2.1)
        (encPair (encPair encEvalParams encEvalState) encUnary) encBool :=
      helem.comp (hval.prod hatom)
    have hv : ComputableInPolyTime
        (fun p : S => (List.range (p.1.1.numWorlds + 1)).map fun w =>
          (p.1.1.valAtoms w).elem (p.2.1.headD (.atom, 0, [])).2.1)
        (encPair encEvalParams encEvalState) (encList encBool) :=
      ComputableInPolyTime.mapWithInput (by dsimp only [S]; polytime) hcell
    polytime
  have hImp : ComputableInPolyTime bImp encS encEvalState := by
    dsimp only [bImp, S, encS] at htok ⊢; polytime
  have hOther : ComputableInPolyTime bOther encS encEvalState := by
    dsimp only [bOther, S, encS] at htok ⊢; polytime
  have hFr1 : ComputableInPolyTime bFr1 encS encEvalState := by
    dsimp only [bFr1, S, encS] at hfr ⊢; polytime
  have hFr2 : ComputableInPolyTime bFr2 encS encEvalState := by
    dsimp only [bFr2, S, encS] at hfr hvR hvL ⊢
    have hv : ComputableInPolyTime
        (fun p : EvalParams × EvalState => (List.range (p.1.1.numWorlds + 1)).map fun w =>
          !(p.2.2.2.2.1.tail.headD []).getD w false || (p.2.2.2.2.1.headD []).getD w false)
        (encPair encEvalParams encEvalState) (encList encBool) := by
      have hpair : ComputableInPolyTime
          (fun p : EvalParams × EvalState =>
            (p.1.1.numWorlds + 1, p.2.2.2.2.1.tail.headD [], p.2.2.2.2.1.headD []))
          (encPair encEvalParams encEvalState)
          (encPair encUnary (encPair (encList encBool) (encList encBool))) :=
        (by polytime : ComputableInPolyTime (fun p : EvalParams × EvalState => p.1.1.numWorlds + 1)
          (encPair encEvalParams encEvalState) encUnary).prod (hvL.prod hvR)
      exact (by polytime : ComputableInPolyTime
        (fun q : ℕ × List Bool × List Bool => (List.range q.1).map fun w =>
          !(q.2.1.getD w false) || q.2.2.getD w false)
        (encPair encUnary (encPair (encList encBool) (encList encBool))) (encList encBool)).comp
        hpair
    polytime
  have hFr0 : ComputableInPolyTime bFr0 encS encEvalState := by
    dsimp only [bFr0, S, encS] at hfr hvR ⊢
    have hv' : ComputableInPolyTime
        (fun p : EvalParams × EvalState =>
          evalUnaryToken p.1.1 p.1.2.1 p.1.2.2
            (p.2.2.2.1.headD (0, (.atom, 0, []), [])).2.2
            (p.2.2.2.1.headD (0, (.atom, 0, []), [])).2.1 (p.2.2.2.2.1.headD []))
        (encPair encEvalParams encEvalState) (encList encBool) :=
      computableInPolyTime_evalUnaryToken_pair.comp
        ((by polytime : ComputableInPolyTime (fun p : EvalParams × EvalState => p.1)
          (encPair encEvalParams encEvalState) encEvalParams).prod
          (((by unfold encEvalFrame; polytime :
              ComputableInPolyTime (fun fr : EvalFrame => fr.2.2) encEvalFrame encCapTable).comp
            hfr).prod
            (((by unfold encEvalFrame; polytime :
                ComputableInPolyTime (fun fr : EvalFrame => fr.2.1) encEvalFrame
                  encFormulaToken).comp hfr).prod hvR)))
    polytime
  have hTokAtom : ComputableInPolyTime
      (fun p : S => (p.2.1.headD (.atom, 0, [])).1 == .atom) encS encBool :=
    (by simp only [encFormulaToken_def]; polytime :
      ComputableInPolyTime (fun t : FormulaToken => t.1 == .atom) encFormulaToken encBool).comp htok
  have hTokImp : ComputableInPolyTime
      (fun p : S => (p.2.1.headD (.atom, 0, [])).1 == .imp) encS encBool :=
    (by simp only [encFormulaToken_def]; polytime :
      ComputableInPolyTime (fun t : FormulaToken => t.1 == .imp) encFormulaToken encBool).comp htok
  have hTrue : ComputableInPolyTime (fun p : S =>
      if p.2.1.isEmpty then p.2
      else if (p.2.1.headD (.atom, 0, [])).1 == .atom then bAtom p
      else if (p.2.1.headD (.atom, 0, [])).1 == .imp then bImp p
      else bOther p) encS encEvalState :=
    ComputableInPolyTime.ite
      (by dsimp only [S, encS]; polytime : ComputableInPolyTime _ encS encBool)
      (by dsimp only [S, encS]; polytime)
      (ComputableInPolyTime.ite hTokAtom hAtom (ComputableInPolyTime.ite hTokImp hImp hOther))
  have hfr1eq : ComputableInPolyTime
      (fun p : S => (p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 == 1) encS encBool := by
    have h : ComputableInPolyTime
        (fun p : S => decide ((p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 = 1)) encS encBool := by
      dsimp only [S, encS] at hfr ⊢; polytime
    exact ComputableInPolyTime.of_enc_eq h (fun p => congrArg encBool (by
      generalize (p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 = n
      cases hn : (n == 1) <;> simp_all [beq_iff_eq]))
  have hfr2eq : ComputableInPolyTime
      (fun p : S => (p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 == 2) encS encBool := by
    have h : ComputableInPolyTime
        (fun p : S => decide ((p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 = 2)) encS encBool := by
      dsimp only [S, encS] at hfr ⊢; polytime
    exact ComputableInPolyTime.of_enc_eq h (fun p => congrArg encBool (by
      generalize (p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 = n
      cases hn : (n == 2) <;> simp_all [beq_iff_eq]))
  have hFalse : ComputableInPolyTime (fun p : S =>
      if p.2.2.2.1.isEmpty then p.2
      else if (p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 == 1 then bFr1 p
      else if (p.2.2.2.1.headD (0, (.atom, 0, []), [])).1 == 2 then bFr2 p
      else bFr0 p) encS encEvalState :=
    ComputableInPolyTime.ite
      (by dsimp only [S, encS]; polytime : ComputableInPolyTime _ encS encBool)
      (by dsimp only [S, encS]; polytime)
      (ComputableInPolyTime.ite hfr1eq hFr1 (ComputableInPolyTime.ite hfr2eq hFr2 hFr0))
  have hAll := ComputableInPolyTime.ite (by dsimp only [S, encS]; polytime :
    ComputableInPolyTime (fun p : S => p.2.2.2.2.2) encS encBool) hTrue hFalse
  refine ComputableInPolyTime.of_enc_eq hAll (fun p => congrArg _ ?_)
  rcases p with ⟨⟨M, ag, sk⟩, ⟨rem, cap, frames, vals, mode⟩⟩
  rw [evalStep_def]
  cases frames <;> rfl

/-- Reachable-state structural invariant for bounding the encoded size of `evalStep^[i]`. -/
private def EvalStateInv (M : FinModel) (φ : Formula) (allAgents allSkills : List ℕ)
    (i : ℕ) (st : EvalState) : Prop :=
  (∃ pre, pre ++ st.1 = φ.tokens) ∧
  st.2.1.length = allAgents.length ∧
  (∀ r ∈ st.2.1, r.length = allSkills.length) ∧
  st.2.2.1.length ≤ i ∧
  (∀ fr ∈ st.2.2.1, fr.1 ≤ 2 ∧ fr.2.1 ∈ φ.tokens ∧
    fr.2.2.length = allAgents.length ∧ ∀ r ∈ fr.2.2, r.length = allSkills.length) ∧
  st.2.2.2.1.length ≤ i ∧
  (∀ v ∈ st.2.2.2.1, v.length ≤ M.numWorlds + 1)

private theorem applyCapToken_shape (allAgents allSkills : List ℕ) (cap : CapTable)
    (hcap_len : cap.length = allAgents.length)
    (hcap_rows : ∀ r ∈ cap, r.length = allSkills.length) (t : FormulaToken) :
    (applyCapToken allAgents allSkills cap t).length = allAgents.length ∧
    ∀ r ∈ applyCapToken allAgents allSkills cap t, r.length = allSkills.length := by
  have hget : ∀ i < allAgents.length,
      (cap.getD i (List.replicate allSkills.length false)).length = allSkills.length := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length),
      Option.getD_some]
    exact hcap_rows _ (List.getElem_mem _)
  have hlookup : ∀ b,
      (lookupCapRow allAgents allSkills.length cap b).length = allSkills.length := by
    intro b
    simp only [lookupCapRow_def]
    by_cases h : allAgents.idxOf b < cap.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hcap_rows _ (List.getElem_mem _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact List.length_replicate
  rcases t with ⟨k, a, S⟩
  cases k <;> simp only [applyCapToken_def, List.length_map, List.length_range, List.mem_map,
    List.mem_range, forall_exists_index, and_imp]
  all_goals first
    | exact ⟨hcap_len, hcap_rows⟩
    | refine ⟨trivial, ?_⟩
      intro r i hi hr
      subst hr
      split_ifs
      · first | exact hlookup _ | simp
      · exact hget i hi

private theorem evalUnaryToken_len (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (t : FormulaToken) (v : List Bool) (hv : v.length ≤ M.numWorlds + 1) :
    (evalUnaryToken M allAgents allSkills cap t v).length ≤ M.numWorlds + 1 := by
  rcases t with ⟨k, a, rest⟩
  cases k with
  | neg => simp [evalUnaryToken_neg]
  | know => simp [evalUnaryToken_know]
  | common => rw [evalUnaryToken_common, Function.iterate_succ_apply']; simp [commonStep_def]
  | distrib => simp [evalUnaryToken_distrib]
  | every => simp [evalUnaryToken_every]
  | field => simp [evalUnaryToken_field]
  | _ => rw [evalUnaryToken_id] <;> simp [hv]

private theorem evalStep_preserves_inv (M : FinModel) (φ : Formula) (allAgents allSkills : List ℕ)
    (i : ℕ) (st : EvalState) (h : EvalStateInv M φ allAgents allSkills i st) :
    EvalStateInv M φ allAgents allSkills (i + 1) (evalStep (M, allAgents, allSkills) st) := by
  rcases st with ⟨rem, cap, frames, vals, mode⟩
  rcases h with ⟨⟨pre, hpre⟩, hcap_len, hcap_rows, hfr_len, hfr_mem, hv_len, hv_mem⟩
  dsimp only at hfr_len hv_len
  rw [evalStep_def]; unfold EvalStateInv
  dsimp only
  split_ifs with hmode hrem_empty hatom himp hfr_empty htag1 htag2 <;> dsimp only
  · exact ⟨⟨pre, hpre⟩, hcap_len, hcap_rows, by omega, hfr_mem, by omega, hv_mem⟩
  · cases rem with
    | nil => simp at hrem_empty
    | cons t ts =>
      refine ⟨⟨pre ++ [t], by simpa [List.append_assoc] using hpre⟩, hcap_len, hcap_rows,
        by omega, hfr_mem, by simp; omega, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp
      · exact hv_mem v hv'
  · cases rem with
    | nil => simp at hrem_empty
    | cons t ts =>
      have ht_mem : t ∈ φ.tokens := by rw [← hpre]; simp
      refine ⟨⟨pre ++ [t], by simpa [List.append_assoc] using hpre⟩, hcap_len, hcap_rows,
        by simp; omega, ?_, by omega, hv_mem⟩
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr'
      · exact ⟨by omega, ht_mem, hcap_len, hcap_rows⟩
      · exact hfr_mem fr hfr'
  · cases rem with
    | nil => simp at hrem_empty
    | cons t ts =>
      have ht_mem : t ∈ φ.tokens := by rw [← hpre]; simp
      have hsh := applyCapToken_shape allAgents allSkills cap hcap_len hcap_rows t
      refine ⟨⟨pre ++ [t], by simpa [List.append_assoc] using hpre⟩, hsh.1, hsh.2,
        by simp; omega, ?_, by omega, hv_mem⟩
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr'
      · exact ⟨by omega, ht_mem, hcap_len, hcap_rows⟩
      · exact hfr_mem fr hfr'
  · exact ⟨⟨pre, hpre⟩, hcap_len, hcap_rows, by omega, hfr_mem, by omega, hv_mem⟩
  · cases frames with
    | nil => simp at hfr_empty
    | cons fr frs =>
      have hfr0 := hfr_mem fr (List.mem_cons_self ..)
      refine ⟨⟨pre, hpre⟩, hfr0.2.2.1, hfr0.2.2.2,
        by simp at hfr_len ⊢; omega, ?_, by omega, hv_mem⟩
      intro fr' hfr'
      rcases List.mem_cons.mp hfr' with rfl | hfr''
      · exact ⟨by omega, hfr0.2.1, hfr0.2.2.1, hfr0.2.2.2⟩
      · exact hfr_mem fr' (List.mem_cons_of_mem _ hfr'')
  · cases frames with
    | nil => simp at hfr_empty
    | cons fr frs =>
      have hfr0 := hfr_mem fr (List.mem_cons_self ..)
      refine ⟨⟨pre, hpre⟩, hfr0.2.2.1, hfr0.2.2.2, by simp at hfr_len ⊢; omega,
        fun fr' hfr' => hfr_mem fr' (List.mem_cons_of_mem _ hfr'), ?_, ?_⟩
      · cases vals with
        | nil => simp
        | cons v1 vs1 =>
          cases vs1 with
          | nil => simp
          | cons v2 vs2 => simp at hv_len ⊢; omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp
        · exact hv_mem v (List.mem_of_mem_tail (List.mem_of_mem_tail hv'))
  · cases frames with
    | nil => simp at hfr_empty
    | cons fr frs =>
      have hfr0 := hfr_mem fr (List.mem_cons_self ..)
      have hv0 : (vals.headD []).length ≤ M.numWorlds + 1 := by
        cases vals with
        | nil => simp
        | cons v vs => exact hv_mem v (List.mem_cons_self ..)
      refine ⟨⟨pre, hpre⟩, hfr0.2.2.1, hfr0.2.2.2, by simp at hfr_len ⊢; omega,
        fun fr' hfr' => hfr_mem fr' (List.mem_cons_of_mem _ hfr'), ?_, ?_⟩
      · cases vals with
        | nil => simp
        | cons v vs => simp at hv_len ⊢; omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact evalUnaryToken_len M allAgents allSkills fr.2.2 fr.2.1 (vals.headD []) hv0
        · exact hv_mem v (List.mem_of_mem_tail hv')

private theorem length_encList_suffix_le {α : Type} (enc : α ↪ List Bool) (pre suf : List α) :
    (encList enc suf).length ≤ (encList enc (pre ++ suf)).length := by
  simp only [encList_append, List.length_append]
  omega

private theorem length_encList_mem_le {α : Type} (enc : α ↪ List Bool) {a : α} {l : List α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

private theorem computableInPolyTime_evalTruthVec :
    ComputableInPolyTime (fun p : FinModel × Formula => evalTruthVec p.1 p.2)
      (encPair encFinModel encFormula) (encList encBool) := by
  let parFn : FinModel × Formula → EvalParams := fun p => (p.1, mcAgents p.1 p.2, mcSkills p.1 p.2)
  let initFn : FinModel × Formula → EvalState := fun p =>
    (p.2.tokens, initCapTable p.1 (mcAgents p.1 p.2) (mcSkills p.1 p.2), [], [], true)
  let capBound : FinModel × Formula → ℕ := fun p =>
    (mcAgents p.1 p.2).length * (6 * (mcSkills p.1 p.2).length + 1)
  let sizeFn : FinModel × Formula → ℕ := fun p =>
    let L := p.2.tokens.length
    let F := (encFormula p.2).length
    let C := capBound p
    let N := p.1.numWorlds + 1
    2 * F + 1 + (2 * C + 1 +
      (2 * (3 * L * (2 * (8 + 2 * F + C) + 1)) + 1 +
        (2 * (3 * L * (6 * N + 1)) + 1 + 1)))
  let sz := fun p : FinModel × Formula => (encPair encFinModel encFormula p).length
  have hpoly_L : PolyBounded sz (fun p => p.2.tokens.length) :=
    ComputableInPolyTime.polyBounded (by polytime)
  have hpoly_F : PolyBounded sz (fun p => (encFormula p.2).length) :=
    ComputableInPolyTime.polyBounded (by polytime)
  have hpoly_A : PolyBounded sz (fun p => (mcAgents p.1 p.2).length) :=
    ComputableInPolyTime.polyBounded (by polytime)
  have hpoly_S : PolyBounded sz (fun p => (mcSkills p.1 p.2).length) :=
    ComputableInPolyTime.polyBounded (by polytime)
  have hpoly_N : PolyBounded sz (fun p => p.1.numWorlds + 1) :=
    ComputableInPolyTime.polyBounded (by polytime)
  have hpoly_C : PolyBounded sz capBound :=
    hpoly_A.mul (((PolyBounded.const 6).mul hpoly_S).add (.const 1))
  have hpoly_size : PolyBounded sz sizeFn := by
    dsimp only [sizeFn]
    have hfr : PolyBounded sz (fun p =>
        3 * p.2.tokens.length * (2 * (8 + 2 * (encFormula p.2).length + capBound p) + 1)) :=
      ((PolyBounded.const 3).mul hpoly_L).mul
        (((PolyBounded.const 2).mul (((PolyBounded.const 8).add
          ((PolyBounded.const 2).mul hpoly_F)).add hpoly_C)).add (.const 1))
    have hvl : PolyBounded sz (fun p => 3 * p.2.tokens.length * (6 * (p.1.numWorlds + 1) + 1)) :=
      ((PolyBounded.const 3).mul hpoly_L).mul (((PolyBounded.const 6).mul hpoly_N).add (.const 1))
    exact (((PolyBounded.const 2).mul hpoly_F).add (.const 1)).add
      ((((PolyBounded.const 2).mul hpoly_C).add (.const 1)).add
        ((((PolyBounded.const 2).mul hfr).add (.const 1)).add
          ((((PolyBounded.const 2).mul hvl).add (.const 1)).add (.const 1))))
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (par := parFn) (count := fun p => 3 * p.2.tokens.length)
    (init := initFn) (step := evalStep)
    (by dsimp only [parFn]; polytime)
    (by polytime)
    (by dsimp only [initFn]; polytime)
    computableInPolyTime_evalStep
    (fun p i st => EvalStateInv p.1 p.2 (mcAgents p.1 p.2) (mcSkills p.1 p.2) i st)
    (fun p => by
      refine ⟨⟨[], rfl⟩, by simp [initFn, initCapTable_def], ?_, by simp [initFn], by simp [initFn],
        by simp [initFn], by simp [initFn]⟩
      intro r hr
      simp only [initFn, initCapTable_def, List.mem_map] at hr
      rcases hr with ⟨a, _, rfl⟩
      simp)
    (fun p i st _ hinv =>
      evalStep_preserves_inv p.1 p.2 (mcAgents p.1 p.2) (mcSkills p.1 p.2) i st hinv)
    hpoly_size
    (fun p i st hi hinv => by
      rcases st with ⟨rem, cap, frames, vals, mode⟩
      rcases hinv with ⟨⟨pre, hpre⟩, hcap_len, hcap_rows, hfr_len, hfr_mem, hv_len, hv_mem⟩
      dsimp only at hfr_len hv_len
      have hrem_le : (encList encFormulaToken rem).length ≤ (encFormula p.2).length := by
        rw [encFormula_apply, ← hpre]
        exact length_encList_suffix_le encFormulaToken pre rem
      have hcap_le : (encCapTable cap).length ≤ capBound p :=
        length_encCapTable_le cap _ _ (le_of_eq hcap_len) (fun r hr => le_of_eq (hcap_rows r hr))
      have hfr_le : (encList encEvalFrame frames).length ≤
          3 * p.2.tokens.length * (2 * (8 + 2 * (encFormula p.2).length + capBound p) + 1) := by
        have h1 := length_encList_le encEvalFrame frames
          (b := 8 + 2 * (encFormula p.2).length + capBound p) (fun fr hfr => by
            rcases hfr_mem fr hfr with ⟨htag, htok, hcl, hcr⟩
            have htok_le : (encFormulaToken fr.2.1).length ≤ (encFormula p.2).length :=
              length_encList_mem_le encFormulaToken htok
            have hfc_le : (encCapTable fr.2.2).length ≤ capBound p :=
              length_encCapTable_le fr.2.2 _ _ (le_of_eq hcl) (fun r hr => le_of_eq (hcr r hr))
            rw [encEvalFrame, length_encPair, length_encPair, encUnary_apply, List.length_replicate]
            omega)
        exact h1.trans (Nat.mul_le_mul_right _ (hfr_len.trans hi))
      have hvals_le : (encList (encList encBool) vals).length ≤
          3 * p.2.tokens.length * (6 * (p.1.numWorlds + 1) + 1) := by
        have h1 := length_encList_le (encList encBool) vals (b := 3 * (p.1.numWorlds + 1))
          (fun v hv => (length_encList_bool_le v).trans (Nat.mul_le_mul_left 3 (hv_mem v hv)))
        have h2 := h1.trans (Nat.mul_le_mul_right _ (hv_len.trans hi))
        simpa only [show 2 * (3 * (p.1.numWorlds + 1)) + 1 = 6 * (p.1.numWorlds + 1) + 1 by omega]
          using h2
      have hbm : (encBool mode).length ≤ 1 := by cases mode <;> simp
      rw [encEvalState, length_encPair, length_encPair, length_encPair, length_encPair]
      dsimp only [sizeFn]; omega)).1
  have hvals : ComputableInPolyTime (fun st : EvalState => st.2.2.2.1)
      encEvalState (encList (encList encBool)) := by unfold encEvalState; polytime
  exact ((ComputableInPolyTime.headD (encL := encList (encList encBool)) []).comp hvals).comp hiter

theorem computableInPolyTime_mcDeciderP (m : LangMask) :
    ComputableInPolyTime (mcDeciderP m) encMCInstance encBool := by
  have hM : ComputableInPolyTime (fun x : MCInstance => x.1) encMCInstance encFinModel :=
    ComputableInPolyTime.fst encFinModel (encPair encNat encFormula)
  have hw : ComputableInPolyTime (fun x : MCInstance => x.2.1) encMCInstance encNat :=
    (ComputableInPolyTime.fst encNat encFormula).comp (ComputableInPolyTime.snd encFinModel _)
  have hφ : ComputableInPolyTime (fun x : MCInstance => x.2.2) encMCInstance encFormula :=
    (ComputableInPolyTime.snd encNat encFormula).comp (ComputableInPolyTime.snd encFinModel _)
  have hnum : ComputableInPolyTime (fun x : MCInstance => x.1.numWorlds + 1) encMCInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary).comp
        (computableInPolyTime_finModel_numWorlds.comp hM))
  have hlt : ComputableInPolyTime (fun x : MCInstance => decide (x.2.1 < x.1.numWorlds + 1))
      encMCInstance encBool :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool).comp (hw.prod hnum)
  have hlang : ComputableInPolyTime (fun x : MCInstance => x.2.2.inLang m) encMCInstance encBool :=
    (computableInPolyTime_inLang m).comp hφ
  have hev0 := ComputableInPolyTime.listGetD_binary (encA := encBool) false
    (computableInPolyTime_evalTruthVec.comp (hM.prod hφ)) hw
  have hev : ComputableInPolyTime (fun x : MCInstance => (evalTruthVec x.1 x.2.2).getD x.2.1 false)
      encMCInstance encBool :=
    ComputableInPolyTime.of_enc_eq hev0 (fun x => by simp [List.getD_eq_getElem?_getD])
  have hand2 : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := by polytime
  exact ComputableInPolyTime.of_enc_eq (hand2.comp ((hand2.comp (hlt.prod hlang)).prod hev))
    (fun x => by simp [mcDeciderP_def])

end PolyTimeEval

/-- **Theorem (`main.tex:996`)**: Model checking for `m ⊆ L_{CDEF+-=≡}` is in `P`. -/
theorem modelChecking_mem_P {m : LangMask} (hm : m.subset LangMask.LCDEFUpdates) :
    ModelChecking m ∈ P encMCInstance :=
  ⟨mcDeciderP m, computableInPolyTime_mcDeciderP m, mem_ModelChecking_iff_mcDeciderP hm⟩

/-- **Lemma `lem:mc-el` (`main.tex:853`)**: Model checking for `L` is in `P`. -/
theorem lem_mc_el : ModelChecking LangMask.L ∈ P encMCInstance :=
  modelChecking_mem_P (by simp [LangMask.subset_def, LangMask.L_def, LangMask.LCDEFUpdates_def])

/-- **Lemma `thm:complexity` (`main.tex:903`)**: Model checking for `m ⊆ L_{CDEF}` is in `P`. -/
theorem lem_mc_LCDEF {m : LangMask} (hm : m.subset LangMask.LCDEF) :
    ModelChecking m ∈ P encMCInstance :=
  modelChecking_mem_P (by
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [LangMask.LCDEF_def, LangMask.LCDEFUpdates_def] at * <;> tauto)

theorem encCapTable_def : encCapTable = encList (encList encBool) := rfl

end Papers.arxiv_2504_01733
