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

public import Papers.arxiv_2504_01733.ModelCheckingPSPACEGame

import Papers.arxiv_2504_01733.ModelCheckingP
import Papers.arxiv_2504_01733.ModelCheckingPSPACEPoly
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.2: PSPACE Membership and Completeness of Model Checking with Quantifiers

This module establishes the `PSPACE` upper bound via the alternating polynomial-time Hintikka game
verifier from `ModelCheckingPSPACEGame.lean` (`IsGameVerifier.mem_PSPACE`, `AP = PSPACE`) for:
* All `F`-free Section-2 logics (`m.subset LangMask.LCDEFull`, i.e.,
  `L_{CDE+-=≡\boxplus\boxminus\Box}` and every sublogic), using the exact 1-fresh-skill collapse
  bisimulation `models_iff_finSkillModels_noF`.
* All `⊞`/`□`-free Section-2 logics (`m.subset LangMask.LCDEFBoxMinus`, i.e.,
  `L_{CDEF+-=≡\boxminus}` including field knowledge `F_G`), using the exact 0-fresh-skill
  equivalence `models_iff_finSkillModels_boxMinus`.

Combined with `modelChecking_pspaceHard` (from `ModelCheckingPSPACEHard.lean`), this proves
unconditional `PSPACEComplete` for all quantified logics in both families.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section GameVerifierPSPACE

/-- **Core game correctness theorem**: the alternating Hintikka game on `φ.tokens ++ rest` is won
by the existential player iff `FinSkillModels allSkills M C w φ` holds (when `pol = true`) or fails
(when `pol = false`). -/
private theorem mcGameStep_alternation_iff {M : FinModel} {allAgents allSkills : List ℕ}
    (hnd : allSkills.Nodup) {R : ℕ} (hR : M.numWorlds + allSkills.length + 1 ≤ R)
    (φ : Formula) (hnoU : ∀ t ∈ φ.tokens, t.1 ≠ .univ)
    (hag : ∀ t ∈ φ.tokens, ∀ a ∈ tokenAgents t, a ∈ allAgents)
    (hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ allSkills) :
    ∀ (C : ℕ → Set ℕ) (cap : CapTable) (_hcap : CapMatches allAgents allSkills C cap)
      (rest : List FormulaToken) (w : ℕ) (hw : w < M.numWorlds + 1) (pol : Bool)
      (k : ℕ) (_hk : φ.tokens.length ≤ k),
      Alternation true (List.replicate (2 * (k * R)) 1)
        (fun z =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k]
            (φ.tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 = 1) ↔
        (if pol then FinSkillModels allSkills M C ⟨w, hw⟩ φ
         else ¬ FinSkillModels allSkills M C ⟨w, hw⟩ φ) := by
  induction φ with
  | atom p =>
    intro C cap _ rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    rw [hk1]
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.atom p).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        (if ((M.valAtoms w).elem p == pol) then 1 else 2) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.atom p).tokens ++ rest, cap, w, pol, 0, z) =
          (rest, cap, w, pol, if ((M.valAtoms w).elem p == pol) then 1 else 2, z.drop (2 * R)) := by
        simp [mcGameStep_def]
      rw [h1, mcGameStep_status_ne_zero]
      split_ifs <;> omega
    simp_rw [hstep]
    rw [alternation_const]
    cases pol <;> simp [FinSkillModels_atom]
  | neg ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hsub : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.neg ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest, cap, w, !pol, 0, z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun _ z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, cap, w, !pol, 0, z')).2.2.2.2.1 = 1),
      alternation_const,
      ih (fun t ht => hnoU t (by simp [ht]))
        (fun t ht => hag t (by simp [ht]))
        (fun t ht => hsk t (by simp [ht]))
        C cap hcap rest w hw (!pol) (k - 1) hsub]
    cases pol <;> simp [FinSkillModels_neg]
  | imp ψ χ ih₁ ih₂ =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have hχ : χ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.imp ψ χ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        (if (playerBits pol 1 (z.take (2 * R))).headD false then
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (χ.tokens ++ rest, cap, w, pol, 0, z.drop (2 * R))).2.2.2.2.1
         else
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ (χ.tokens ++ rest), cap, w, !pol, 0, z.drop (2 * R))).2.2.2.2.1) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.imp ψ χ).tokens ++ rest, cap, w, pol, 0, z) =
          if (playerBits pol 1 (z.take (2 * R))).headD false then
            (skipFormula (ψ.tokens ++ (χ.tokens ++ rest)), cap, w, pol, 0, z.drop (2 * R))
          else
            (ψ.tokens ++ (χ.tokens ++ rest), cap, w, !pol, 0, z.drop (2 * R)) := by
        simp [mcGameStep_def, List.append_assoc]
      rw [h1, skipFormula_tokens]
      split_ifs <;> rfl
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun chunk z' =>
        (if (playerBits pol 1 chunk).headD false then
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (χ.tokens ++ rest, cap, w, pol, 0, z')).2.2.2.2.1
         else
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ (χ.tokens ++ rest), cap, w, !pol, 0, z')).2.2.2.2.1) = 1)]
    have h1 := ih₁ (fun t ht => hnoU t (by simp [ht]))
      (fun t ht => hag t (by simp [ht]))
      (fun t ht => hsk t (by simp [ht]))
      C cap hcap (χ.tokens ++ rest) w hw (!pol) (k - 1) hψ
    have h2 := ih₂ (fun t ht => hnoU t (by simp [ht]))
      (fun t ht => hag t (by simp [ht]))
      (fun t ht => hsk t (by simp [ht]))
      C cap hcap rest w hw pol (k - 1) hχ
    cases pol
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, FinSkillModels_imp]
      rw [alternation_playerBits_false (by omega : 1 ≤ R) (P := fun bs =>
        Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          (if bs.headD false then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (χ.tokens ++ rest, cap, w, false, 0, z')).2.2.2.2.1
           else
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ (χ.tokens ++ rest), cap, w, true, 0, z')).2.2.2.2.1) = 1)]
      constructor
      · intro hall himp
        have hfalse := hall [false] rfl
        have htrue := hall [true] rfl
        simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte] at hfalse htrue
        exact (h2.mp htrue) (himp (h1.mp hfalse))
      · intro hnot bs hbs
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs
        cases b
        · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
          exact h1.mpr (by by_contra h; exact hnot (fun hp => absurd hp h))
        · simp only [List.headD_cons, ↓reduceIte]
          exact h2.mpr (by
            simp only [Bool.false_eq_true, ↓reduceIte]; intro hq; exact hnot fun _ => hq)
    · simp only [Bool.not_true, ↓reduceIte, FinSkillModels_imp]
      rw [alternation_playerBits_true (by omega : 1 ≤ R) (P := fun bs =>
        Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          (if bs.headD false then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (χ.tokens ++ rest, cap, w, true, 0, z')).2.2.2.2.1
           else
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ (χ.tokens ++ rest), cap, w, false, 0, z')).2.2.2.2.1) = 1)]
      constructor
      · rintro ⟨bs, hbs, hwin⟩ hψm
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs
        cases b
        · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte] at hwin
          exact absurd hψm (h1.mp hwin)
        · simp only [List.headD_cons, ↓reduceIte] at hwin
          exact h2.mp hwin
      · intro himp
        by_cases hψm : FinSkillModels allSkills M C ⟨w, hw⟩ ψ
        · refine ⟨[true], rfl, ?_⟩
          simp only [List.headD_cons, ↓reduceIte]
          exact h2.mpr (by simpa using himp hψm)
        · refine ⟨[false], rfl, ?_⟩
          simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
          exact h1.mpr (by simpa using hψm)
  | know a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    have hstep : ∀ z,
        (((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.know a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 = 1) ↔
        (let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
         (if rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))).2.2.2.2.1 == 1
          else pol) = true) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.know a ψ).tokens ++ rest, cap, w, pol, 0, z) =
          let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
          if rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u then
            (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))
          else
            (ψ.tokens ++ rest, cap, w, pol, if pol then 1 else 2, z.drop (2 * R)) := by
        simp [mcGameStep_def]
      rw [h1]; dsimp only
      by_cases hacc : rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w
          ((playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id) = true
      · simp [hacc]
      · simp only [hacc]
        rw [mcGameStep_status_ne_zero _ _ _ _ _ (by cases pol <;> simp)]
        cases pol <;> simp
    rw [alternation_congr hstep]
    refine (modal_game_step_iff (by omega : M.numWorlds ≤ R) pol
      (fun u => rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u)
      (fun u => C a ⊆ M.toWeightedModel.E ⟨w, hw⟩ u)
      (fun u hu => rowSubsetEdge_iff (hcap.2.2.2.2 a) (lookupCapRow_spec hcap a).2 hw hu)
      (fun u z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, cap, u, pol, 0, z')).2.2.2.2.1 == 1)
      (fun u => FinSkillModels allSkills M C u ψ)
      (fun u hu => by
        simpa using ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          C cap hcap rest u hu pol (k - 1) hψ))
  | common G ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    have hstep : ∀ z,
        (((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.common G ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 = 1) ↔
        (let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
         (if gPathBool M allAgents allSkills cap G.toList w u then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))).2.2.2.2.1 == 1
          else pol) = true) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.common G ψ).tokens ++ rest, cap, w, pol, 0, z) =
          let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
          if gPathBool M allAgents allSkills cap G.toList w u then
            (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))
          else
            (ψ.tokens ++ rest, cap, w, pol, if pol then 1 else 2, z.drop (2 * R)) := by
        simp [mcGameStep_def, AgentGroup.toList_def]; rfl
      rw [h1]; dsimp only
      by_cases hacc : gPathBool M allAgents allSkills cap G.toList w
          ((playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id) = true
      · simp [hacc]
      · simp only [hacc]
        rw [mcGameStep_status_ne_zero _ _ _ _ _ (by cases pol <;> simp)]
        cases pol <;> simp
    rw [alternation_congr hstep]
    exact modal_game_step_iff (by omega : M.numWorlds ≤ R) pol
      (fun u => gPathBool M allAgents allSkills cap G.toList w u)
      (fun u => (M.toWeightedModel.withCap C).GPath G ⟨w, hw⟩ u)
      (fun u hu => gPathBool_iff hcap G hw hu)
      (fun u z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, cap, u, pol, 0, z')).2.2.2.2.1 == 1)
      (fun u => FinSkillModels allSkills M C u ψ)
      (fun u hu => by
        simpa using ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          C cap hcap rest u hu pol (k - 1) hψ)
  | distrib G ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    let unionRow := (List.range allSkills.length).map fun j =>
      G.toList.any fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
    have hstep : ∀ z,
        (((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.distrib G ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 = 1) ↔
        (let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
         (if rowSubsetEdge M allSkills unionRow w u then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))).2.2.2.2.1 == 1
          else pol) = true) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.distrib G ψ).tokens ++ rest, cap, w, pol, 0, z) =
          let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
          if rowSubsetEdge M allSkills unionRow w u then
            (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))
          else
            (ψ.tokens ++ rest, cap, w, pol, if pol then 1 else 2, z.drop (2 * R)) := by
        simp [mcGameStep_def, AgentGroup.toList_def, unionRow]
      rw [h1]; dsimp only
      by_cases hacc : rowSubsetEdge M allSkills unionRow w
          ((playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id) = true
      · simp [hacc]
      · simp only [hacc]
        rw [mcGameStep_status_ne_zero _ _ _ _ _ (by cases pol <;> simp)]
        cases pol <;> simp
    rw [alternation_congr hstep]
    refine modal_game_step_iff (by omega : M.numWorlds ≤ R) pol
      (fun u => rowSubsetEdge M allSkills unionRow w u)
      (fun u => (M.toWeightedModel.withCap C).groupUnionCap G ⊆ M.toWeightedModel.E ⟨w, hw⟩ u)
      (fun u hu => ?_)
      (fun u z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, cap, u, pol, 0, z')).2.2.2.2.1 == 1)
      (fun u => FinSkillModels allSkills M C u ψ)
      (fun u hu => by
        simpa using ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          C cap hcap rest u hu pol (k - 1) hψ)
    refine rowSubsetEdge_iff (S := (M.toWeightedModel.withCap C).groupUnionCap G) ?_ ?_ hw hu
    · rintro s ⟨a, _, hs⟩; exact hcap.2.2.2.2 a s hs
    · intro j hj
      simp only [unionRow, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, List.any_eq_true,
        WeightedModel.groupUnionCap_def, WeightedModel.withCap_C, Set.mem_ofPred_eq]
      refine exists_congr fun a => and_congr_right fun _ => ?_
      rw [← List.getD_eq_getElem?_getD]
      exact (lookupCapRow_spec hcap a).2 j hj
  | every G ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    have hstep : ∀ z,
        (((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.every G ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 = 1) ↔
        (let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
         (if gStepBool M allAgents allSkills cap G.toList w u then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))).2.2.2.2.1 == 1
          else pol) = true) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.every G ψ).tokens ++ rest, cap, w, pol, 0, z) =
          let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
          if gStepBool M allAgents allSkills cap G.toList w u then
            (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))
          else
            (ψ.tokens ++ rest, cap, w, pol, if pol then 1 else 2, z.drop (2 * R)) := by
        simp [mcGameStep_def, AgentGroup.toList_def]; rfl
      rw [h1]; dsimp only
      by_cases hacc : gStepBool M allAgents allSkills cap G.toList w
          ((playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id) = true
      · simp [hacc]
      · simp only [hacc]
        rw [mcGameStep_status_ne_zero _ _ _ _ _ (by cases pol <;> simp)]
        cases pol <;> simp
    rw [alternation_congr hstep]
    have hev : (∀ u : Fin (M.numWorlds + 1), (M.toWeightedModel.withCap C).gStep G ⟨w, hw⟩ u →
        FinSkillModels allSkills M C u ψ) ↔
        FinSkillModels allSkills M C ⟨w, hw⟩ (.every G ψ) := by
      simp only [FinSkillModels_every, WeightedModel.gStep_def, WeightedModel.withCap_E,
        WeightedModel.withCap_C]
      constructor
      · intro h a ha u hsub; exact h u ⟨a, ha, hsub⟩
      · intro h u ⟨a, ha, hsub⟩; exact h a ha u hsub
    rw [modal_game_step_iff (by omega : M.numWorlds ≤ R) pol
      (fun u => gStepBool M allAgents allSkills cap G.toList w u)
      (fun u => (M.toWeightedModel.withCap C).gStep G ⟨w, hw⟩ u)
      (fun u hu => gStepBool_iff hcap G hw hu)
      (fun u z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, cap, u, pol, 0, z')).2.2.2.2.1 == 1)
      (fun u => FinSkillModels allSkills M C u ψ)
      (fun u hu => by
        simpa using ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          C cap hcap rest u hu pol (k - 1) hψ)]
    cases pol <;> simp [hev]
  | field G ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    rw [hk1]
    let interRow := (List.range allSkills.length).map fun j =>
      G.toList.all fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
    have hstep : ∀ z,
        (((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.field G ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 = 1) ↔
        (let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
         (if rowSubsetEdge M allSkills interRow w u then
            ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
              (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))).2.2.2.2.1 == 1
          else pol) = true) := by
      intro z
      rw [Function.iterate_succ_apply]
      have h1 : mcGameStep (M, allAgents, allSkills, R)
          ((Formula.field G ψ).tokens ++ rest, cap, w, pol, 0, z) =
          let u := (playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id
          if rowSubsetEdge M allSkills interRow w u then
            (ψ.tokens ++ rest, cap, u, pol, 0, z.drop (2 * R))
          else
            (ψ.tokens ++ rest, cap, w, pol, if pol then 1 else 2, z.drop (2 * R)) := by
        simp [mcGameStep_def, AgentGroup.toList_def, interRow]
      rw [h1]; dsimp only
      by_cases hacc : rowSubsetEdge M allSkills interRow w
          ((playerBits (!pol) M.numWorlds (z.take (2 * R))).countP id) = true
      · simp [hacc]
      · simp only [hacc]
        rw [mcGameStep_status_ne_zero _ _ _ _ _ (by cases pol <;> simp)]
        cases pol <;> simp
    rw [alternation_congr hstep]
    refine modal_game_step_iff (by omega : M.numWorlds ≤ R) pol
      (fun u => rowSubsetEdge M allSkills interRow w u)
      (fun u => (M.toWeightedModel.withCap C).groupInterCap G ⊆ M.toWeightedModel.E ⟨w, hw⟩ u)
      (fun u hu => ?_)
      (fun u z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, cap, u, pol, 0, z')).2.2.2.2.1 == 1)
      (fun u => FinSkillModels allSkills M C u ψ)
      (fun u hu => by
        simpa using ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          C cap hcap rest u hu pol (k - 1) hψ)
    refine rowSubsetEdge_iff (S := (M.toWeightedModel.withCap C).groupInterCap G) ?_ ?_ hw hu
    · intro s hs; exact hcap.2.2.2.2 G.1 s (hs G.1 (by simp [AgentGroup.toList_def]))
    · intro j hj
      simp only [interRow, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, List.all_eq_true,
        WeightedModel.groupInterCap_def, WeightedModel.withCap_C, Set.mem_ofPred_eq]
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      rw [← List.getD_eq_getElem?_getD]
      exact (lookupCapRow_spec hcap a).2 j hj
  | upskill S a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.upskill, a, S) (by simp) a (by simp)
    have hS : ∀ s ∈ S, s ∈ allSkills := fun s hs =>
      hsk (.upskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hs)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.upskill S a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.upskill, a, S), w, pol, 0,
            z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun _ z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.upskill, a, S),
          w, pol, 0, z')).2.2.2.2.1 = 1),
      alternation_const]
    exact ih (fun t ht => hnoU t (by simp [ht]))
      (fun t ht => hag t (by simp [ht]))
      (fun t ht => hsk t (by simp [ht]))
      (updUnion C a {s | s ∈ S}) _ (applyCapToken_upskill hcap ha hS) rest w hw pol (k - 1) hψ
  | downskill S a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.downskill, a, S) (by simp) a (by simp)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.downskill S a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.downskill, a, S), w, pol, 0,
            z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun _ z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.downskill, a, S),
          w, pol, 0, z')).2.2.2.2.1 = 1),
      alternation_const]
    exact ih (fun t ht => hnoU t (by simp [ht]))
      (fun t ht => hag t (by simp [ht]))
      (fun t ht => hsk t (by simp [ht]))
      (updDiff C a {s | s ∈ S}) _ (applyCapToken_downskill hcap ha) rest w hw pol (k - 1) hψ
  | reskill S a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.reskill, a, S) (by simp) a (by simp)
    have hS : ∀ s ∈ S, s ∈ allSkills := fun s hs =>
      hsk (.reskill, a, S) (by simp) s (by simpa [tokenSkills_def] using hs)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.reskill S a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.reskill, a, S), w, pol, 0,
            z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun _ z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.reskill, a, S),
          w, pol, 0, z')).2.2.2.2.1 = 1),
      alternation_const]
    exact ih (fun t ht => hnoU t (by simp [ht]))
      (fun t ht => hag t (by simp [ht]))
      (fun t ht => hsk t (by simp [ht]))
      (updAssign C a {s | s ∈ S}) _ (applyCapToken_reskill hcap ha hS) rest w hw pol (k - 1) hψ
  | learn b a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.learn, a, [b]) (by simp) a (by simp)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.learn b a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.learn, a, [b]), w, pol, 0,
            z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun _ z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest, applyCapToken allAgents allSkills cap (.learn, a, [b]),
          w, pol, 0, z')).2.2.2.2.1 = 1),
      alternation_const]
    exact ih (fun t ht => hnoU t (by simp [ht]))
      (fun t ht => hag t (by simp [ht]))
      (fun t ht => hsk t (by simp [ht]))
      (updLearn C a b) _ (applyCapToken_learn hcap ha) rest w hw pol (k - 1) hψ
  | boxPlus a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.boxPlus, a, []) (by simp) a (by simp)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.boxPlus a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest,
            applyQuantMask allAgents allSkills cap .boxPlus a
              (playerBits (!pol) allSkills.length (z.take (2 * R))),
            w, pol, 0, z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun chunk z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest,
          applyQuantMask allAgents allSkills cap .boxPlus a
            (playerBits (!pol) allSkills.length chunk),
          w, pol, 0, z')).2.2.2.2.1 = 1)]
    cases pol
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, FinSkillModels_boxPlus]
      rw [alternation_playerBits_true (by omega : allSkills.length ≤ R)
        (P := fun mask => Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ rest, applyQuantMask allAgents allSkills cap .boxPlus a mask,
              w, false, 0, z')).2.2.2.2.1 = 1)]
      constructor
      · rintro ⟨mask, _, hwin⟩ hall
        have hih := (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updUnion C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).1 rest w hw false (k - 1) hψ).mp hwin
        simp only [Bool.false_eq_true, ↓reduceIte] at hih
        exact hih (hall (maskToSet allSkills mask) (maskToSet_subset allSkills mask))
      · intro hnot
        rw [not_forall] at hnot
        rcases hnot with ⟨S, hS⟩
        rw [not_imp] at hS
        rcases exists_mask_of_subset hnd hS.1 with ⟨mask, hlen, rfl⟩
        refine ⟨mask, hlen, ?_⟩
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updUnion C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).1 rest w hw false (k - 1) hψ).mpr
            (by simpa using hS.2)
    · simp only [Bool.not_true, ↓reduceIte, FinSkillModels_boxPlus]
      rw [alternation_playerBits_false (by omega : allSkills.length ≤ R)
        (P := fun mask => Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ rest, applyQuantMask allAgents allSkills cap .boxPlus a mask,
              w, true, 0, z')).2.2.2.2.1 = 1)]
      constructor
      · intro hall S hS
        rcases exists_mask_of_subset hnd hS with ⟨mask, hlen, rfl⟩
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updUnion C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).1 rest w hw true (k - 1) hψ).mp (hall mask hlen)
      · intro hall mask _
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updUnion C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).1 rest w hw true (k - 1) hψ).mpr
            (by simpa using hall (maskToSet allSkills mask) (maskToSet_subset allSkills mask))
  | boxMinus a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.boxMinus, a, []) (by simp) a (by simp)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.boxMinus a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest,
            applyQuantMask allAgents allSkills cap .boxMinus a
              (playerBits (!pol) allSkills.length (z.take (2 * R))),
            w, pol, 0, z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun chunk z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest,
          applyQuantMask allAgents allSkills cap .boxMinus a
            (playerBits (!pol) allSkills.length chunk),
          w, pol, 0, z')).2.2.2.2.1 = 1)]
    cases pol
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, FinSkillModels_boxMinus]
      rw [alternation_playerBits_true (by omega : allSkills.length ≤ R)
        (P := fun mask => Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ rest, applyQuantMask allAgents allSkills cap .boxMinus a mask,
              w, false, 0, z')).2.2.2.2.1 = 1)]
      constructor
      · rintro ⟨mask, _, hwin⟩ hall
        have hih := (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updDiff C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.1 rest w hw false (k - 1) hψ).mp hwin
        simp only [Bool.false_eq_true, ↓reduceIte] at hih
        exact hih (hall (maskToSet allSkills mask) (maskToSet_subset allSkills mask))
      · intro hnot
        rw [not_forall] at hnot
        rcases hnot with ⟨S, hS⟩
        rw [not_imp] at hS
        rcases exists_mask_of_subset hnd hS.1 with ⟨mask, hlen, rfl⟩
        refine ⟨mask, hlen, ?_⟩
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updDiff C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.1 rest w hw false (k - 1) hψ).mpr
            (by simpa using hS.2)
    · simp only [Bool.not_true, ↓reduceIte, FinSkillModels_boxMinus]
      rw [alternation_playerBits_false (by omega : allSkills.length ≤ R)
        (P := fun mask => Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ rest, applyQuantMask allAgents allSkills cap .boxMinus a mask,
              w, true, 0, z')).2.2.2.2.1 = 1)]
      constructor
      · intro hall S hS
        rcases exists_mask_of_subset hnd hS with ⟨mask, hlen, rfl⟩
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updDiff C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.1 rest w hw true (k - 1) hψ).mp
            (hall mask hlen)
      · intro hall mask _
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updDiff C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.1 rest w hw true (k - 1) hψ).mpr
            (by simpa using hall (maskToSet allSkills mask) (maskToSet_subset allSkills mask))
  | boxReskill a ψ ih =>
    intro C cap hcap rest w hw pol k hk
    have hk1 : k = (k - 1) + 1 := by simp at hk; omega
    have hψ : ψ.tokens.length ≤ k - 1 := by simp at hk; omega
    have ha : a ∈ allAgents :=
      hag (.boxReskill, a, []) (by simp) a (by simp)
    rw [hk1]
    have heq : (k - 1 + 1) * R = R + (k - 1) * R := by ring
    have hstep : ∀ z,
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1 + 1]
          ((Formula.boxReskill a ψ).tokens ++ rest, cap, w, pol, 0, z)).2.2.2.2.1 =
        ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
          (ψ.tokens ++ rest,
            applyQuantMask allAgents allSkills cap .boxReskill a
              (playerBits (!pol) allSkills.length (z.take (2 * R))),
            w, pol, 0, z.drop (2 * R))).2.2.2.2.1 := by
      intro z; rw [Function.iterate_succ_apply]; simp [mcGameStep_def]
    simp_rw [hstep]
    rw [heq, alternation_take_split (k := R) (m := (k - 1) * R)
      (P := fun chunk z' => ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
        (ψ.tokens ++ rest,
          applyQuantMask allAgents allSkills cap .boxReskill a
            (playerBits (!pol) allSkills.length chunk),
          w, pol, 0, z')).2.2.2.2.1 = 1)]
    cases pol
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, FinSkillModels_boxReskill]
      rw [alternation_playerBits_true (by omega : allSkills.length ≤ R)
        (P := fun mask => Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ rest, applyQuantMask allAgents allSkills cap .boxReskill a mask,
              w, false, 0, z')).2.2.2.2.1 = 1)]
      constructor
      · rintro ⟨mask, _, hwin⟩ hall
        have hih := (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updAssign C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.2 rest w hw false (k - 1) hψ).mp hwin
        simp only [Bool.false_eq_true, ↓reduceIte] at hih
        exact hih (hall (maskToSet allSkills mask) (maskToSet_subset allSkills mask))
      · intro hnot
        rw [not_forall] at hnot
        rcases hnot with ⟨S, hS⟩
        rw [not_imp] at hS
        rcases exists_mask_of_subset hnd hS.1 with ⟨mask, hlen, rfl⟩
        refine ⟨mask, hlen, ?_⟩
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updAssign C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.2 rest w hw false (k - 1) hψ).mpr
            (by simpa using hS.2)
    · simp only [Bool.not_true, ↓reduceIte, FinSkillModels_boxReskill]
      rw [alternation_playerBits_false (by omega : allSkills.length ≤ R)
        (P := fun mask => Alternation true (List.replicate (2 * ((k - 1) * R)) 1) fun z' =>
          ((mcGameStep (M, allAgents, allSkills, R))^[k - 1]
            (ψ.tokens ++ rest, applyQuantMask allAgents allSkills cap .boxReskill a mask,
              w, true, 0, z')).2.2.2.2.1 = 1)]
      constructor
      · intro hall S hS
        rcases exists_mask_of_subset hnd hS with ⟨mask, hlen, rfl⟩
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updAssign C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.2 rest w hw true (k - 1) hψ).mp
            (hall mask hlen)
      · intro hall mask _
        exact (ih (fun t ht => hnoU t (by simp [ht]))
          (fun t ht => hag t (by simp [ht]))
          (fun t ht => hsk t (by simp [ht]))
          (updAssign C a (maskToSet allSkills mask)) _
          (applyQuantMask_matches hnd hcap ha mask).2.2 rest w hw true (k - 1) hψ).mpr
            (by simpa using hall (maskToSet allSkills mask) (maskToSet_subset allSkills mask))
  | univ ψ _ =>
    exfalso; exact hnoU (.univ, 0, []) (by simp) rfl

/-- `k` iterations of `mcGameStep` depend only on the first `2 * (k * R)` move bits. -/
private theorem mcGameStep_take (par : GameParams) (k : ℕ) (rem : List FormulaToken)
    (cap : CapTable) (w : ℕ) (pol : Bool) (status : ℕ) (z : List Bool) :
    ((mcGameStep par)^[k] (rem, cap, w, pol, status, z.take (2 * (k * par.2.2.2)))).2.2.2.2.1 =
      ((mcGameStep par)^[k] (rem, cap, w, pol, status, z)).2.2.2.2.1 := by
  induction k generalizing rem cap w pol status z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have htake : (z.take (2 * ((k + 1) * par.2.2.2))).take (2 * par.2.2.2) =
        z.take (2 * par.2.2.2) := by
      rw [List.take_take, Nat.min_eq_left]
      nlinarith
    have hdrop : (z.take (2 * ((k + 1) * par.2.2.2))).drop (2 * par.2.2.2) =
        (z.drop (2 * par.2.2.2)).take (2 * (k * par.2.2.2)) := by
      rw [List.drop_take]
      congr 1
      have : 2 * ((k + 1) * par.2.2.2) = 2 * par.2.2.2 + 2 * (k * par.2.2.2) := by ring
      omega
    cases hstop : (status != 0 || rem.isEmpty) with
    | true =>
      have hs1 : mcGameStep par (rem, cap, w, pol, status, z.take (2 * ((k + 1) * par.2.2.2))) =
          (rem, cap, w, pol, status, z.take (2 * ((k + 1) * par.2.2.2))) := by
        simp [mcGameStep_def, hstop]
      have hs2 : mcGameStep par (rem, cap, w, pol, status, z) = (rem, cap, w, pol, status, z) := by
        simp [mcGameStep_def, hstop]
      rw [hs1, hs2]
      rcases Bool.or_eq_true_iff.mp hstop with hst | hemp
      · have hne : status ≠ 0 := by simpa using hst
        rw [mcGameStep_status_ne_zero par rem cap w pol hne,
          mcGameStep_status_ne_zero par rem cap w pol hne]
      · have hnil : rem = [] := List.isEmpty_iff.mp hemp
        subst hnil
        have hnoop : ∀ (n : ℕ) (bs : List Bool),
            (mcGameStep par)^[n] ([], cap, w, pol, status, bs) = ([], cap, w, pol, status, bs) := by
          intro n bs
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn]; simp [mcGameStep_def]
        rw [hnoop, hnoop]
    | false =>
      have hstep : mcGameStep par (rem, cap, w, pol, status, z.take (2 * ((k + 1) * par.2.2.2))) =
          let nxt := mcGameStep par (rem, cap, w, pol, status, z)
          (nxt.1, nxt.2.1, nxt.2.2.1, nxt.2.2.2.1, nxt.2.2.2.2.1,
            (z.drop (2 * par.2.2.2)).take (2 * (k * par.2.2.2))) := by
        rw [mcGameStep_def, mcGameStep_def]
        simp only [hstop, Bool.false_eq_true, ↓reduceIte, htake, hdrop]
        cases (rem.headD (.atom, 0, [])).1 <;>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] <;>
          split_ifs <;> rfl
      have hnxt_bits : (mcGameStep par (rem, cap, w, pol, status, z)).2.2.2.2.2 =
          z.drop (2 * par.2.2.2) := by
        rw [mcGameStep_def]
        simp only [hstop, Bool.false_eq_true, ↓reduceIte]
        cases (rem.headD (.atom, 0, [])).1 <;>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] <;>
          split_ifs <;> rfl
      rw [hstep]
      set nxt := mcGameStep par (rem, cap, w, pol, status, z)
      have h1 := ih nxt.1 nxt.2.1 nxt.2.2.1 nxt.2.2.2.1 nxt.2.2.2.2.1 (z.drop (2 * par.2.2.2))
      simpa only [← hnxt_bits] using h1

/-! ### `PSPACE` membership and completeness theorems -/

private theorem mcGameVerifier_mem_PSPACE (addFresh : Bool) (m : LangMask)
    (hnoU : m.hasU = false)
    (hfin : ∀ (M : FinModel) (w : Fin (M.numWorlds + 1)) (φ : Formula),
      φ.inLang m = true →
      (Models M.toWeightedModel w φ ↔
        FinSkillModels (gameSkills addFresh M φ) M M.toWeightedModel.C w φ)) :
    ModelChecking m ∈ PSPACE encMCInstance := by
  have hM : ComputableInPolyTime (fun x : MCInstance => x.1) encMCInstance encFinModel :=
    ComputableInPolyTime.fst encFinModel (encPair encNat encFormula)
  have hφ : ComputableInPolyTime (fun x : MCInstance => x.2.2) encMCInstance encFormula :=
    (ComputableInPolyTime.snd encNat encFormula).comp
      (ComputableInPolyTime.snd encFinModel (encPair encNat encFormula))
  have hrounds : ComputableInPolyTime
      (fun x : MCInstance => x.2.2.tokens.length * gameRoundsPerStep addFresh x.1 x.2.2)
      encMCInstance encUnary := by
    have h1 : ComputableInPolyTime (fun x : MCInstance => x.2.2.tokens.length)
        encMCInstance encUnary :=
      ((ComputableInPolyTime.length_list encFormulaToken).comp
        (by polytime : ComputableInPolyTime Formula.tokens encFormula
          (encList encFormulaToken))).comp hφ
    have h2 : ComputableInPolyTime (fun x : MCInstance => gameRoundsPerStep addFresh x.1 x.2.2)
        encMCInstance encUnary :=
      (computableInPolyTime_gameRoundsPerStep addFresh).comp (hM.prod hφ)
    have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
        (encPair encUnary encUnary) encUnary := by polytime
    exact hmul.comp (h1.prod h2)
  obtain ⟨p, hp⟩ := hrounds.polyBounded_length.exists_polynomial
  have hp' : ∀ x : MCInstance,
      x.2.2.tokens.length * gameRoundsPerStep addFresh x.1 x.2.2 ≤
        p.eval (encMCInstance x).length := by
    intro x
    simpa [encUnary_apply, List.length_replicate] using hp x
  refine IsGameVerifier.mem_PSPACE (computableInPolyTime_mcGameVerifier addFresh m) (p := p) ?_
  intro ⟨M, w, φ⟩
  rw [mem_ModelChecking]
  by_cases hvalid : w < M.numWorlds + 1 ∧ φ.inLang m = true
  · rcases hvalid with ⟨hw, hlang⟩
    let total := φ.tokens.length * gameRoundsPerStep addFresh M φ
    have hle : total ≤ p.eval (encMCInstance (M, w, φ)).length := hp' (M, w, φ)
    have hpad : List.replicate (2 * p.eval (encMCInstance (M, w, φ)).length) 1 =
        List.replicate (2 * total) 1 ++
          List.replicate (2 * p.eval (encMCInstance (M, w, φ)).length - 2 * total) 1 := by
      rw [← List.replicate_add]
      congr 1; omega
    rw [hpad, alternation_append_iff (h := fun z => by
      simp only [List.sum_replicate, smul_eq_mul, mul_one, mcGameVerifier_def, hw, decide_true,
        hlang, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      exact Iff.of_eq (congrArg (· = 1)
        (mcGameStep_take _ φ.tokens.length φ.tokens _ _ true 0 z).symm))]
    have hnoU' : ∀ t ∈ φ.tokens, t.1 ≠ .univ := by
      intro t ht htu
      have hall : (φ.tokens.all fun t => FormulaKind.allowed m t.1) = true :=
        (Formula.inLang_eq_all_tokens m φ).symm.trans hlang
      rw [List.all_eq_true] at hall
      have := hall t ht
      rw [htu, FormulaKind.allowed_def, hnoU] at this
      exact Bool.false_ne_true this
    have hag : ∀ t ∈ φ.tokens, ∀ a ∈ tokenAgents t, a ∈ mcAgents M φ := fun t ht a ha => by
      simp only [mcAgents_def, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨t, ht, ha⟩
    have hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ gameSkills addFresh M φ :=
        fun t ht s hs => by
      have hbase : s ∈ baseSkills M φ := by
        simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨t, ht, hs⟩
      have hdedup : s ∈ dedupNat (baseSkills M φ) := (mem_dedupNat _ _).mpr hbase
      simp only [gameSkills_def]
      cases addFresh
      · exact hdedup
      · exact List.mem_cons_of_mem _ hdedup
    have hCout : ∀ a, a ∉ mcAgents M φ → M.toWeightedModel.C a = ∅ := by
      intro a ha
      ext s
      simp only [FinModel.toWeightedModel_C, FinModel.capSkills_def, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, List.mem_flatMap, List.mem_filter, beq_iff_eq,
        not_exists, not_and]
      rintro e ⟨he, hEq⟩ _
      apply ha
      simp only [mcAgents_def, List.mem_append, List.mem_map]
      exact Or.inl ⟨e, he, hEq⟩
    have hCsub : ∀ a s, s ∈ M.toWeightedModel.C a → s ∈ gameSkills addFresh M φ := by
      intro a s hs
      have hbase : s ∈ baseSkills M φ := by
        simp only [FinModel.toWeightedModel_C, FinModel.capSkills_def, List.mem_flatMap,
          List.mem_filter, Set.mem_ofPred_eq] at hs
        rcases hs with ⟨c, ⟨hc, _⟩, hsc⟩
        simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inr ⟨c, hc, hsc⟩)
      have hdedup : s ∈ dedupNat (baseSkills M φ) := (mem_dedupNat _ _).mpr hbase
      simp only [gameSkills_def]
      cases addFresh
      · exact hdedup
      · exact List.mem_cons_of_mem _ hdedup
    have hcap := initCapTable_matches_of_sub M (mcAgents M φ) (gameSkills addFresh M φ) hCout hCsub
    have hgame := mcGameStep_alternation_iff (nodup_gameSkills addFresh M φ) (le_rfl) φ
      hnoU' hag hsk M.toWeightedModel.C _ hcap [] w hw true φ.tokens.length le_rfl
    simp only [List.append_nil, ↓reduceIte] at hgame
    have hver : ∀ z, (mcGameVerifier addFresh m ((M, w, φ), z) = true) ↔
        ((mcGameStep (M, mcAgents M φ, gameSkills addFresh M φ, gameRoundsPerStep addFresh M φ))^[
          φ.tokens.length]
          (φ.tokens, initCapTable M (mcAgents M φ) (gameSkills addFresh M φ), w, true, 0,
            z)).2.2.2.2.1 = 1 := by
      intro z
      simp [mcGameVerifier_def, hw, hlang, clampWorldUnary_eq hw]
    dsimp only [total]
    rw [alternation_congr hver]
    simp only [gameRoundsPerStep_def]
    rw [hgame, ← hfin M ⟨w, hw⟩ φ hlang]
    exact ⟨fun ⟨_, _, hm⟩ => hm, fun hm => ⟨hw, hlang, hm⟩⟩
  · have hfalse : ∀ z, mcGameVerifier addFresh m ((M, w, φ), z) = false := by
      intro z
      rw [mcGameVerifier_def]
      simp only [Bool.not_and, Bool.not_eq_true', Bool.or_eq_true,
        Bool.eq_false_iff, ite_eq_left_iff, not_or, not_not]
      intro ⟨h1, h2⟩
      exact absurd ⟨of_decide_eq_true h1, h2⟩ hvalid
    simp_rw [hfalse]
    simp only [Bool.false_eq_true, alternation_const, iff_false]
    rintro ⟨hw, hlang, _⟩
    exact hvalid ⟨hw, hlang⟩

/-- **PSPACE membership for all `F`-free quantified logics** (`L_{CDE+-=≡\boxplus\boxminus\Box}` and
all its sublogics): `ModelChecking m ∈ PSPACE encMCInstance`. -/
theorem modelChecking_mem_PSPACE_noF (m : LangMask) (hm : m.subset LangMask.LCDEFull) :
    ModelChecking m ∈ PSPACE encMCInstance := by
  have hnoU : m.hasU = false := by
    have := hm.2.2.2.2.2.2.2.2.2.2.2
    cases h : m.hasU <;> simp [LangMask.LCDEFull_def, h] at this ⊢
  refine mcGameVerifier_mem_PSPACE true m hnoU ?_
  intro M w φ hlang
  have hlang' : φ.inLang LangMask.LCDEFull = true := Formula.inLang_mono hm hlang
  let U₀ := dedupNat (baseSkills M φ)
  have hE : ∀ u v : Fin (M.numWorlds + 1), M.toWeightedModel.E u v ⊆ {s | s ∈ U₀} := by
    intro u v s hs
    simp only [FinModel.toWeightedModel_E, FinModel.edgeSkills_def, List.mem_flatMap,
      List.mem_filter, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨e, ⟨he, _⟩, hse⟩
    exact (mem_dedupNat _ _).mpr (by
      simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨e, he, hse⟩))
  have hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ U₀ := by
    intro t ht s hs
    exact (mem_dedupNat _ _).mpr (by
      simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨t, ht, hs⟩)
  have hCsub : ∀ a, M.toWeightedModel.C a ⊆ {s | s ∈ U₀} := by
    intro a s hs
    simp only [FinModel.toWeightedModel_C, FinModel.capSkills_def, List.mem_flatMap,
      List.mem_filter, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨c, ⟨hc, _⟩, hsc⟩
    exact (mem_dedupNat _ _).mpr (by
      simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨c, hc, hsc⟩))
  have hcol : collapseCap U₀ (freshSkill U₀) M.toWeightedModel.C = M.toWeightedModel.C :=
    funext fun a => collapseSet_of_subset (hCsub a)
  have hmain := models_iff_finSkillModels_noF (M := M) (U₀ := U₀) (sStar := freshSkill U₀)
    (freshSkill_not_mem U₀) hE hlang' hsk M.toWeightedModel.C w
  rw [hcol] at hmain
  simpa [gameSkills_def, U₀, models_withCap_self] using hmain

/-- **PSPACE membership for all `⊞`/`□`-free quantified logics** (`L_{CDEF+-=≡\boxminus}`,
including field knowledge `F_G`, and all its sublogics):
`ModelChecking m ∈ PSPACE encMCInstance`. -/
theorem modelChecking_mem_PSPACE_boxMinus (m : LangMask) (hm : m.subset LangMask.LCDEFBoxMinus) :
    ModelChecking m ∈ PSPACE encMCInstance := by
  have hnoU : m.hasU = false := by
    have := hm.2.2.2.2.2.2.2.2.2.2.2
    cases h : m.hasU <;> simp [LangMask.LCDEFBoxMinus_def, h] at this ⊢
  refine mcGameVerifier_mem_PSPACE false m hnoU ?_
  intro M w φ hlang
  have hlang' : φ.inLang LangMask.LCDEFBoxMinus = true := Formula.inLang_mono hm hlang
  let U₀ := dedupNat (baseSkills M φ)
  have hsk : ∀ t ∈ φ.tokens, ∀ s ∈ tokenSkills t, s ∈ U₀ := by
    intro t ht s hs
    exact (mem_dedupNat _ _).mpr (by
      simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨t, ht, hs⟩)
  have hCsub : ∀ a, M.toWeightedModel.C a ⊆ {s | s ∈ U₀} := by
    intro a s hs
    simp only [FinModel.toWeightedModel_C, FinModel.capSkills_def, List.mem_flatMap,
      List.mem_filter, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨c, ⟨hc, _⟩, hsc⟩
    exact (mem_dedupNat _ _).mpr (by
      simp only [baseSkills_def, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨c, hc, hsc⟩))
  simpa [gameSkills_def, U₀, models_withCap_self] using
    models_iff_finSkillModels_boxMinus (M := M) (U₀ := U₀) hlang' hsk M.toWeightedModel.C hCsub w

/-- **PSPACE completeness for all `F`-free quantified Section-2 logics**
(`L_{CDE+-=≡\boxplus\boxminus\Box}` and every sublogic with at least one quantifier `⊞`, `⊟`, or
`□`). -/
theorem modelChecking_pspaceComplete_noF (m : LangMask)
    (hm : m.subset LangMask.LCDEFull) (hq : m.hasQuantifier) :
    PSPACEComplete encMCInstance (ModelChecking m) :=
  ⟨modelChecking_mem_PSPACE_noF m hm, modelChecking_pspaceHard hq⟩

/-- **PSPACE completeness for all `⊞`/`□`-free quantified Section-2 logics**
(`L_{CDEF+-=≡\boxminus}` and every sublogic containing `⊟`, including field knowledge `F_G`). -/
theorem modelChecking_pspaceComplete_boxMinus (m : LangMask)
    (hm : m.subset LangMask.LCDEFBoxMinus) (hq : m.hasBoxMinus = true) :
    PSPACEComplete encMCInstance (ModelChecking m) :=
  ⟨modelChecking_mem_PSPACE_boxMinus m hm, modelChecking_pspaceHard (Or.inr (Or.inl hq))⟩

end GameVerifierPSPACE

end Papers.arxiv_2504_01733
