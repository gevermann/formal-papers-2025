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

public import Papers.arxiv_2504_01733.SatEXPTIMECu
public import Papers.arxiv_2504_01733.SatCPDL
public import Papers.arxiv_2504_01733.SatKU1Hard

import Mathlib.Logic.Relation
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4.2 Semantics (Part 2): EXPTIME Reductions (`S5^C_2 → L_C`, `L_CU → CPDL`, `K^U_2 → L_U`)

This module publicly re-exports `SatEXPTIMECu` (`rwToCU`, `lem_sat_toCU`) and formalizes the
remaining three semantic-invariance reductions of Section 4.2 of Liang and Wáng
(`arXiv:2504.01733`, `main.tex:1820-2080`):
1. `rwS5toC` and `lem_sat_S5toC` (Definition `def:rewrite-S5toC`, Lemma `lem:sat-S5toC` (1)):
   satisfiability-preserving rewriting from two-agent `S5^C_2` to `L_C`;
2. `rwToCPDL` and `lem_sat_toCPDL` (Definition `def:rewrite-toCPDL`, Lemma `lem:sat-toCPDL` (1)):
   satisfiability-preserving rewriting from `L_CU` to `CPDL`;
3. `rwToEq` and `lem_sat_toEq` (Definition `def:rewrite-to=`, Lemma `lem:sat-to=` (1)):
   satisfiability-preserving rewriting from two-agent `K^U_2` to `L_U`.

Polynomial-time computability of all four reductions and the headline EXPTIME-completeness
theorem `thm_sat_CtoCDEF` (Theorem `thm:sat-CtoCDEF`) are established in `SatEXPTIMEPoly.lean`.
-/

public section

namespace Papers.arxiv_2504_01733

/-! ### 1. Definition `def:rewrite-S5toC` and Lemma `lem:sat-S5toC` (`S5^C_2 → L_C`) -/

/-- Schema list `μ(φ)` of Definition `def:rewrite-S5toC` (`main.tex:1834-1835`). -/
@[expose] def muS5toC (φ : Formula) : List Formula :=
  φ.closure.flatMap fun ψ =>
    ([0, 1] : List ℕ).flatMap fun i =>
      [(Formula.know i ψ).imp (.know i (.know i ψ)), (Formula.know i ψ).imp ψ]

/-- Rewriting `ρ(φ)` of Definition `def:rewrite-S5toC` (`main.tex:1833-1835`). -/
@[expose] def rwS5toC (φ : Formula) : Formula :=
  let conj := Formula.bigAnd (muS5toC φ)
  φ.and (conj.and (.common (0, [1]) conj))

theorem rwS5toC_inLang {φ : Formula} (h : φ.inLang LangMask.LC = true) :
    (rwS5toC φ).inLang LangMask.LC = true := by
  have hmu : ∀ χ ∈ muS5toC φ, χ.inLang LangMask.LC = true := by
    intro χ hχ
    unfold muS5toC at hχ
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with ⟨ψ, hψ, _, _, rfl | rfl⟩
    · simp [Formula.inLang_of_mem_closure h hψ]
    · simp [Formula.inLang_of_mem_closure h hψ]
  have hba : (Formula.bigAnd (muS5toC φ)).inLang LangMask.LC = true := Formula.inLang_bigAnd hmu
  refine Formula.inLang_and h (Formula.inLang_and hba ?_)
  simp only [Formula.inLang_common, hba]; simp [LangMask.LC_def]

private theorem kripke_models_iff_weighted_LC {W : Type} (N : KripkeModel W) (M : WeightedModel W)
    (hV : ∀ u p, N.V u p ↔ p ∈ M.val u)
    (hR : ∀ a ∈ ([0, 1] : List ℕ), ∀ u v, N.R a u v ↔ M.C a ⊆ M.E u v)
    {ψ : Formula} (hl : ψ.inLang LangMask.LC = true) (hu : ψ.usesOnlyAgents [0, 1] = true) :
    ∀ u : W, KripkeModels N u ψ ↔ Models M u ψ := by
  induction ψ with
  | atom p => intro u; exact hV u p
  | neg χ ih =>
    intro u
    exact not_congr (ih (by simpa using hl)
      (by simpa using hu) u)
  | imp χ₁ χ₂ ih₁ ih₂ =>
    intro u
    simp only [Formula.inLang_imp, Formula.usesOnlyAgents_imp, Bool.and_eq_true] at hl hu
    exact imp_congr (ih₁ hl.1 hu.1 u) (ih₂ hl.2 hu.2 u)
  | know a χ ih =>
    intro u
    simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true, List.elem_eq_mem,
      decide_eq_true_eq] at hu
    have hl' : χ.inLang LangMask.LC = true := by simpa using hl
    exact forall_congr' fun v => imp_congr (hR a hu.1 u v) (ih hl' hu.2 v)
  | common G χ ih =>
    intro u
    simp only [Formula.inLang_common, LangMask.LC_def, Bool.true_and, Formula.usesOnlyAgents_common,
      Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hl hu
    have hpath : ∀ x y, KripkeReach N G x y ↔ M.GPath G x y := by
      have hst : ∀ x y, (∃ a, a ∈ G.toList ∧ N.R a x y) ↔ M.gStep G x y := fun x y =>
        exists_congr fun a => and_congr_right fun haG => hR a (hu.1 a haG) x y
      intro x y
      exact ⟨fun h => h.lift id fun _ _ h' => (hst _ _).mp h',
        fun h => h.lift id fun _ _ h' => (hst _ _).mpr h'⟩
    exact forall_congr' fun v => imp_congr (hpath u v) (ih hl hu.2 v)
  | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
  | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LC_def] at hl

private theorem usesOnlyAgents_subformula {S : List ℕ} {φ ψ : Formula}
    (h : φ.usesOnlyAgents S = true) (hsub : ψ ∈ φ.subformulas) :
    ψ.usesOnlyAgents S = true := by
  induction φ with
  | atom _ =>
    simp only [Formula.subformulas_atom, List.mem_singleton] at hsub; subst hsub; exact h
  | neg χ ih =>
    simp only [Formula.subformulas_neg, List.mem_cons] at hsub
    exact hsub.elim (fun heq => heq ▸ h) (ih h)
  | imp χ₁ χ₂ ih₁ ih₂ =>
    simp only [Formula.subformulas_imp, List.mem_cons, List.mem_append] at hsub
    simp only [Formula.usesOnlyAgents_imp, Bool.and_eq_true] at h
    rcases hsub with rfl | h1 | h2
    · simp [h.1, h.2]
    · exact ih₁ h.1 h1
    · exact ih₂ h.2 h2
  | know _ χ ih =>
    simp only [Formula.subformulas_know, List.mem_cons] at hsub
    rcases hsub with rfl | hsub
    · exact h
    · simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true] at h; exact ih h.2 hsub
  | common _ χ ih | distrib _ χ ih | every _ χ ih | field _ χ ih =>
    simp only [Formula.subformulas_common, Formula.subformulas_distrib,
      Formula.subformulas_every, Formula.subformulas_field, List.mem_cons] at hsub
    rcases hsub with rfl | hsub
    · exact h
    · simp only [Formula.usesOnlyAgents_common, Formula.usesOnlyAgents_distrib,
        Formula.usesOnlyAgents_every, Formula.usesOnlyAgents_field, Bool.and_eq_true] at h
      exact ih h.2 hsub
  | univ χ ih =>
    simp only [Formula.subformulas_univ, List.mem_cons] at hsub
    exact hsub.elim (fun heq => heq ▸ h) (ih h)
  | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
  | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp at h

/-- Lemma `lem:sat-S5toC` / `lem:S5C-C` (1) (`main.tex:1840-1896`):
for every two-agent `L_C`-formula `φ`, `φ ∈ S5C2Sat` iff `rwS5toC φ` is satisfiable in `L_C`. -/
theorem lem_sat_S5toC {φ : Formula} (hl : φ.inLang LangMask.LC = true)
    (hu : φ.usesOnlyAgents [0, 1] = true) :
    (∃ (W : Type) (N : KripkeModel W) (w : W), N.isS5 ∧ KripkeModels N w φ) ↔
    Satisfiable (rwS5toC φ) := by
  have hmu_use : ∀ χ ∈ muS5toC φ, χ.usesOnlyAgents [0, 1] = true := by
    have hcl_use : ∀ ψ ∈ φ.closure, ψ.usesOnlyAgents [0, 1] = true := by
      intro ψ hψ
      simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap,
        List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | ⟨θ, hθ, rfl | rfl⟩
      · rfl
      · rfl
      · exact usesOnlyAgents_subformula hu hθ
      · simpa using usesOnlyAgents_subformula hu hθ
    intro χ hχ
    unfold muS5toC at hχ
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with ⟨ψ, hψ, i, hi, rfl | rfl⟩ <;>
      rcases hi with rfl | rfl <;>
      simp [hcl_use ψ hψ]
  have hrw_use : (rwS5toC φ).usesOnlyAgents [0, 1] = true := by
    have hba : (Formula.bigAnd (muS5toC φ)).usesOnlyAgents [0, 1] = true := by
      rw [usesOnlyAgents_bigAnd, List.all_eq_true]; exact hmu_use
    rw [rwS5toC, usesOnlyAgents_and, usesOnlyAgents_and]
    simp only [hu, hba, Formula.usesOnlyAgents_common, AgentGroup.toList_def]; decide
  constructor
  · -- Left to right
    rintro ⟨W, N, w, hS5, hφ⟩
    have hNmu : ∀ u : W, KripkeModels N u (Formula.bigAnd (muS5toC φ)) := by
      intro u
      rw [kripkeModels_bigAnd]
      intro χ hχ
      unfold muS5toC at hχ
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with ⟨ψ, _, i, _, rfl | rfl⟩
      · intro hK v hR1 v' hR2; exact hK v' ((hS5 i).2.2 u v v' hR1 hR2)
      · intro hK; exact hK u ((hS5 i).1 u)
    have hNrw : KripkeModels N w (rwS5toC φ) := by
      rw [rwS5toC, kripkeModels_and, kripkeModels_and]
      exact ⟨hφ, hNmu w, fun u _ => hNmu u⟩
    let M : WeightedModel W :=
      { nonempty := ⟨w⟩
        E := fun u v => {x | (x = 0 ∨ x = 1) ∧ N.R x u v}
        C := fun x => {x}
        val := fun u => {p | N.V u p}
        positivity := fun u v hEq => by
          exfalso
          have h2 : (2 : ℕ) ∈ _ := hEq.symm ▸ Set.mem_univ 2
          simp only [Set.mem_ofPred_eq] at h2
          rcases h2.1 with h | h <;> omega
        symmetry := fun u v => by
          ext x; simp only [Set.mem_ofPred_eq]
          exact and_congr_right fun _ => ⟨(hS5 x).2.1 u v, (hS5 x).2.1 v u⟩ }
    have hR : ∀ a ∈ ([0, 1] : List ℕ), ∀ u v, N.R a u v ↔ M.C a ⊆ M.E u v := by
      intro a ha u v
      simp only [M, Set.singleton_subset_iff, Set.mem_ofPred_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
    exact ⟨W, M, w, (kripke_models_iff_weighted_LC N M (fun _ _ => Iff.rfl) hR
      (rwS5toC_inLang hl) hrw_use w).mp hNrw⟩
  · -- Right to left
    rintro ⟨W, M, w, hsat⟩
    let N : KripkeModel W :=
      { R := fun a u v => M.C a ⊆ M.E u v
        V := fun u p => p ∈ M.val u }
    have hNrw : KripkeModels N w (rwS5toC φ) :=
      (kripke_models_iff_weighted_LC N M (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
        (rwS5toC_inLang hl) hrw_use w).mpr hsat
    rw [rwS5toC, kripkeModels_and, kripkeModels_and] at hNrw
    obtain ⟨hNφ, hmu0, hmuC⟩ := hNrw
    let Nstar : KripkeModel W :=
      { R := fun a => Relation.ReflTransGen (N.R a)
        V := N.V }
    have hS5 : Nstar.isS5 := fun a => by
      refine ⟨fun u => Relation.ReflTransGen.refl, ?_, fun u v z h1 h2 => h1.trans h2⟩
      intro u v h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x' y' hstep _ ih =>
        have hsym : N.R a y' x' := by simpa [N, M.symmetry] using hstep
        exact ih.tail hsym
    have hmuAt : ∀ u : W, (u = w ∨ KripkeReach N (0, [1]) w u) →
        ∀ χ ∈ muS5toC φ, KripkeModels N u χ := by
      intro u hreach
      rw [← kripkeModels_bigAnd]
      rcases hreach with rfl | hp
      · exact hmu0
      · exact hmuC u hp
    have hreach_step : ∀ {a : ℕ} {u v : W}, a ∈ ([0, 1] : List ℕ) →
        (u = w ∨ KripkeReach N (0, [1]) w u) → N.R a u v →
        (v = w ∨ KripkeReach N (0, [1]) w v) := by
      intro a u v ha hru hR
      right
      have h1 : KripkeReach N (0, [1]) u v := Relation.TransGen.single ⟨a, ha, hR⟩
      rcases hru with rfl | hp
      · exact h1
      · exact hp.trans h1
    have hreach_star : ∀ {a : ℕ} {u v : W}, a ∈ ([0, 1] : List ℕ) →
        (u = w ∨ KripkeReach N (0, [1]) w u) → Nstar.R a u v →
        (v = w ∨ KripkeReach N (0, [1]) w v) := by
      intro a u v ha hru hst
      induction hst using Relation.ReflTransGen.head_induction_on with
      | refl => exact hru
      | head hstep _ ih => exact ih (hreach_step ha hru hstep)
    have hstar_reach_iff : ∀ (G : AgentGroup), (∀ a ∈ G.toList, a ∈ ([0, 1] : List ℕ)) →
        ∀ u v, KripkeReach Nstar G u v ↔ u = v ∨ KripkeReach N G u v := by
      intro G _ u v
      constructor
      · intro hp
        induction hp using Relation.TransGen.head_induction_on with
        | single hst =>
          rcases hst with ⟨a, haG, hstar⟩
          induction hstar using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inl rfl
          | head hstep _ ih =>
            rcases ih with rfl | hp'
            · exact Or.inr (Relation.TransGen.single ⟨a, haG, hstep⟩)
            · exact Or.inr (Relation.TransGen.head ⟨a, haG, hstep⟩ hp')
        | @head x' y' hst _ ih =>
          rcases hst with ⟨a, haG, hstar⟩
          have h1 : x' = y' ∨ KripkeReach N G x' y' := by
            induction hstar using Relation.ReflTransGen.head_induction_on with
            | refl => exact Or.inl rfl
            | head hstep _ ih2 =>
              rcases ih2 with rfl | hp'
              · exact Or.inr (Relation.TransGen.single ⟨a, haG, hstep⟩)
              · exact Or.inr (Relation.TransGen.head ⟨a, haG, hstep⟩ hp')
          rcases h1 with rfl | hp1 <;> rcases ih with rfl | hp2
          · exact Or.inl rfl
          · exact Or.inr hp2
          · exact Or.inr hp1
          · exact Or.inr (hp1.trans hp2)
      · rintro (rfl | hp)
        · exact Relation.TransGen.single
            ⟨G.1, by simp [AgentGroup.toList_def], Relation.ReflTransGen.refl⟩
        · exact hp.lift id fun _ _ ⟨a, haG, hR⟩ =>
            ⟨a, haG, Relation.ReflTransGen.single hR⟩
    have htruth : ∀ ψ : Formula, ψ ∈ φ.subformulas →
        ∀ u : W, (u = w ∨ KripkeReach N (0, [1]) w u) →
        (KripkeModels N u ψ ↔ KripkeModels Nstar u ψ) := by
      intro ψ
      induction ψ with
      | atom _ => intro _ _ _; rfl
      | neg χ ih =>
        intro hsub u hru
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        exact not_congr (ih hχ u hru)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hsub u hru
        have h1 := Formula.subformulas_subset_of_mem hsub χ₁
          (by simp [χ₁.mem_subformulas_self])
        have h2 := Formula.subformulas_subset_of_mem hsub χ₂
          (by simp [χ₂.mem_subformulas_self])
        exact imp_congr (ih₁ h1 u hru) (ih₂ h2 u hru)
      | know a χ ih =>
        intro hsub u hru
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        have huSub := usesOnlyAgents_subformula hu hsub
        simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true, List.elem_eq_mem,
          decide_eq_true_eq] at huSub
        have ha : a ∈ ([0, 1] : List ℕ) := huSub.1
        have ha01 : a = 0 ∨ a = 1 := by simpa using ha
        have hχcl : χ ∈ φ.closure := Formula.mem_closure_of_subformula hχ
        constructor
        · intro hK v hstar
          have hrv := hreach_star ha hru hstar
          rw [← ih hχ v hrv]
          have hlift : ∀ {x y : W}, Nstar.R a x y →
              (x = w ∨ KripkeReach N (0, [1]) w x) →
              KripkeModels N x (.know a χ) → KripkeModels N y χ := by
            intro x y hs
            induction hs using Relation.ReflTransGen.head_induction_on with
            | refl =>
              intro hrx hKx
              have hT : (Formula.know a χ).imp χ ∈ muS5toC φ := by
                unfold muS5toC; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                  or_false]; exact ⟨χ, hχcl, a, ha01, Or.inr rfl⟩
              exact hmuAt _ hrx _ hT hKx
            | @head x' z' hstep _ ihs =>
              intro hrx hKx
              have h4 : (Formula.know a χ).imp (.know a (.know a χ)) ∈ muS5toC φ := by
                unfold muS5toC; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                  or_false]; exact ⟨χ, hχcl, a, ha01, Or.inl rfl⟩
              exact ihs (hreach_step ha hrx hstep) (hmuAt x' hrx _ h4 hKx z' hstep)
          exact hlift hstar hru hK
        · intro hK v hR
          have hrv := hreach_step ha hru hR
          exact (ih hχ v hrv).mpr (hK v (Relation.ReflTransGen.single hR))
      | common G χ ih =>
        intro hsub u hru
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        have huSub := usesOnlyAgents_subformula hu hsub
        simp only [Formula.usesOnlyAgents_common, Bool.and_eq_true, List.all_eq_true,
          List.elem_eq_mem, decide_eq_true_eq] at huSub
        have hG01 : ∀ a ∈ G.toList, a ∈ ([0, 1] : List ℕ) := huSub.1
        have hχcl : χ ∈ φ.closure := Formula.mem_closure_of_subformula hχ
        have hGreach : ∀ {x y : W}, KripkeReach N G x y →
            (x = w ∨ KripkeReach N (0, [1]) w x) → (y = w ∨ KripkeReach N (0, [1]) w y) := by
          intro x y hp hrx
          have hp01 : KripkeReach N (0, [1]) x y :=
            hp.lift id fun _ _ ⟨a, haG, hR⟩ => ⟨a, hG01 a haG, hR⟩
          right
          rcases hrx with rfl | hwx
          · exact hp01
          · exact hwx.trans hp01
        constructor
        · intro hC v hstar
          rcases (hstar_reach_iff G hG01 u v).mp hstar with rfl | hp
          · rw [← ih hχ u hru]
            have hK1 : KripkeModels N u (.know G.1 χ) := fun z hRz =>
              hC z (Relation.TransGen.single ⟨G.1, by simp [AgentGroup.toList_def], hRz⟩)
            have hG1_01 : G.1 = 0 ∨ G.1 = 1 := by
              simpa using hG01 G.1 (by simp [AgentGroup.toList_def])
            have hT : (Formula.know G.1 χ).imp χ ∈ muS5toC φ := by
              unfold muS5toC; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                or_false]
              exact ⟨χ, hχcl, G.1, hG1_01, Or.inr rfl⟩
            exact hmuAt u hru _ hT hK1
          · exact (ih hχ v (hGreach hp hru)).mp (hC v hp)
        · intro hC v hp
          exact (ih hχ v (hGreach hp hru)).mpr
            (hC v ((hstar_reach_iff G hG01 u v).mpr (Or.inr hp)))
      | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
      | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
        intro hsub
        have hbad := Formula.inLang_of_mem_subformulas hl hsub
        simp [LangMask.LC_def] at hbad
    exact ⟨W, Nstar, w, hS5, (htruth φ φ.mem_subformulas_self w (Or.inl rfl)).mp hNφ⟩

/-! ### 2. Definition `def:rewrite-toCPDL` and Lemma `lem:sat-toCPDL` (`L_CU → CPDL`) -/

/-- Disjunction program `⋃_{a ∈ G} a` for Step (3) of Definition `def:rewrite-toCPDL`. -/
@[expose] def cpdlGroupCup : AgentGroup → CPDLProgram
  | (a, []) => .act a
  | (a, b :: bs) => .cup (.act a) (cpdlGroupCup (b, bs))

theorem cpdlRel_groupCup {W : Type} (N : CPDLModel W) (G : AgentGroup) (u v : W) :
    CPDLRel N (cpdlGroupCup G) u v ↔ ∃ a ∈ G.toList, (u, v) ∈ N.R a := by
  rcases G with ⟨a, bs⟩
  induction bs generalizing a with
  | nil => simp [cpdlGroupCup, CPDLRel, AgentGroup.toList_def]
  | cons b bs ih =>
    simp only [cpdlGroupCup, CPDLRel, AgentGroup.toList_def, List.mem_cons, ih b]
    constructor
    · rintro (h | ⟨c, hc, hR⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨c, Or.inr hc, hR⟩
    · rintro ⟨c, rfl | hc, hR⟩
      · exact Or.inl hR
      · exact Or.inr ⟨c, hc, hR⟩

/-- Steps (2)–(4) `ρ_{234}` of Definition `def:rewrite-toCPDL` (`main.tex:1929-1933`). -/
@[expose] def rwToCPDL234 : Formula → CPDLFormula
  | .atom p => .atom p
  | .neg ψ => .neg (rwToCPDL234 ψ)
  | .imp ψ χ => .imp (rwToCPDL234 ψ) (rwToCPDL234 χ)
  | .know a ψ => .box (.act a) (rwToCPDL234 ψ)
  | .common G ψ =>
    let π := cpdlGroupCup G
    .box (.seq π (.star π)) (rwToCPDL234 ψ)
  | .univ ψ => .box .univ (rwToCPDL234 ψ)
  | _ => .atom 0

/-- Extended closure `cl(φ) ∪ { C_G θ | G ∈ explicitGroups φ, θ ∈ cl(φ) }` (`main.tex:1928`). -/
@[expose] def clExtCPDL (φ : Formula) : List Formula :=
  φ.closure ++ (φ.closure.flatMap fun θ => φ.explicitGroups.map fun G => Formula.common G θ)

/-- Symmetry schema list `μ(φ)` of Definition `def:rewrite-toCPDL` (`main.tex:1928`). -/
@[expose] def muToCPDL (φ : Formula) : List Formula :=
  (clExtCPDL φ).flatMap fun ψ =>
    φ.agentsList.flatMap fun a =>
      [ψ.imp (.know a (.neg (.know a (.neg ψ)))),
       (Formula.neg (.know a (.neg (.know a ψ)))).imp ψ]

/-- Step (1) `ρ₁(φ)` of Definition `def:rewrite-toCPDL`. -/
@[expose] def rwToCPDL1 (φ : Formula) : Formula :=
  φ.and (.univ (Formula.bigAnd (muToCPDL φ)))

/-- Full rewriting `ρ(φ) = ρ_{234}(ρ₁(φ))` of Definition `def:rewrite-toCPDL`. -/
@[expose] def rwToCPDL (φ : Formula) : CPDLFormula :=
  rwToCPDL234 (rwToCPDL1 φ)

private theorem cpdlModels_rwToCPDL234_and {W : Type} (N : CPDLModel W) (w : W) (φ ψ : Formula) :
    CPDLModels N w (rwToCPDL234 (φ.and ψ)) ↔
    CPDLModels N w (rwToCPDL234 φ) ∧ CPDLModels N w (rwToCPDL234 ψ) := by
  simp only [Formula.and_def, rwToCPDL234, CPDLModels]; tauto

private theorem cpdlModels_rwToCPDL234_bigAnd {W : Type} (N : CPDLModel W) (w : W)
    (fs : List Formula) :
    CPDLModels N w (rwToCPDL234 (Formula.bigAnd fs)) ↔
    ∀ f ∈ fs, CPDLModels N w (rwToCPDL234 f) := by
  induction fs with
  | nil => simp [Formula.top_def, Formula.bot_def, rwToCPDL234, CPDLModels]
  | cons f fs ih =>
    cases fs with
    | nil => simp
    | cons g rest =>
      simp only [Formula.bigAnd_cons_cons, cpdlModels_rwToCPDL234_and, ih, List.mem_cons,
        forall_eq_or_imp]

private theorem cpdlRel_seq_star_iff_transGen {W : Type} (N : CPDLModel W) (π : CPDLProgram)
    (u v : W) :
    CPDLRel N (.seq π (.star π)) u v ↔ Relation.TransGen (CPDLRel N π) u v := by
  simp only [CPDLRel]
  constructor
  · rintro ⟨x, h1, h2⟩
    exact Relation.TransGen.head' h1 h2
  · intro hp
    cases hp using Relation.TransGen.head_induction_on with
    | single h1 => exact ⟨v, h1, Relation.ReflTransGen.refl⟩
    | head h1 hrest _ => exact ⟨_, h1, hrest.to_reflTransGen⟩

/-- Lemma `lem:sat-toCPDL` / `lem:CU-CPDL` (1) (`main.tex:1937-1980`):
for every `L_CU`-formula `φ`, `φ` is satisfiable iff `rwToCPDL φ ∈ CPDLSat`. -/
theorem lem_sat_toCPDL {φ : Formula} (hlang : φ.inLang LangMask.LCU = true) :
    Satisfiable φ ↔ rwToCPDL φ ∈ CPDLSat := by
  constructor
  · -- Left to right
    rintro ⟨W, M, w, hφ⟩
    let N : CPDLModel W :=
      { R := fun a => {p | M.C a ⊆ M.E p.1 p.2}
        V := fun p => {u | p ∈ M.val u} }
    have htrans : ∀ ψ : Formula, ψ.inLang LangMask.LCU = true →
        ∀ u : W, Models M u ψ ↔ CPDLModels N u (rwToCPDL234 ψ) := by
      intro ψ
      induction ψ with
      | atom _ => intro _ _; rfl
      | neg χ ih =>
        intro hl u; exact not_congr (ih (by simpa using hl) u)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hl u
        simp only [Formula.inLang_imp, Bool.and_eq_true] at hl
        exact imp_congr (ih₁ hl.1 u) (ih₂ hl.2 u)
      | know a χ ih =>
        intro hl u
        have hl' : χ.inLang LangMask.LCU = true := by simpa using hl
        exact forall_congr' fun v => imp_congr Iff.rfl (ih hl' v)
      | common G χ ih =>
        intro hl u
        have hl' : χ.inLang LangMask.LCU = true := by
          simpa [LangMask.LCU_def] using hl
        have hrel : ∀ x y, M.GPath G x y ↔
            CPDLRel N (.seq (cpdlGroupCup G) (.star (cpdlGroupCup G))) x y := fun x y => by
          rw [cpdlRel_seq_star_iff_transGen]
          have hst : ∀ a b, M.gStep G a b ↔ CPDLRel N (cpdlGroupCup G) a b := fun a b => by
            rw [cpdlRel_groupCup]; rfl
          exact ⟨fun h => h.lift id fun _ _ h' => (hst _ _).mp h',
            fun h => h.lift id fun _ _ h' => (hst _ _).mpr h'⟩
        simp only [rwToCPDL234, Models_common, CPDLModels]
        exact forall_congr' fun v => imp_congr (hrel u v) (ih hl' v)
      | univ χ ih =>
        intro hl u
        have hl' : χ.inLang LangMask.LCU = true := by
          simpa [LangMask.LCU_def] using hl
        simp only [rwToCPDL234, Models_univ, CPDLModels, CPDLRel, true_imp_iff]
        exact forall_congr' fun v => ih hl' v
      | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
      | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
        intro hl; simp [LangMask.LCU_def] at hl
    have hmu_lang : ∀ χ ∈ muToCPDL φ, χ.inLang LangMask.LCU = true := by
      have hcl : ∀ ψ ∈ clExtCPDL φ, ψ.inLang LangMask.LCU = true := by
        intro ψ hψ
        simp only [clExtCPDL, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
        rcases hψ with h1 | ⟨θ, hθ, _, _, rfl⟩
        · exact Formula.inLang_of_mem_closure hlang h1
        · simp only [Formula.inLang_common, Formula.inLang_of_mem_closure hlang hθ]
          simp [LangMask.LCU_def]
      intro χ hχ
      unfold muToCPDL at hχ
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with ⟨ψ, hψ, _, _, rfl | rfl⟩ <;> simp [hcl ψ hψ]
    have hMmu : ∀ u : W, ∀ χ ∈ muToCPDL φ, Models M u χ := by
      intro u χ hχ
      unfold muToCPDL at hχ
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with ⟨ψ, _, a, _, rfl | rfl⟩
      · intro hψ v hCv hKv; exact hKv u (by rwa [M.symmetry]) hψ
      · intro hnn; by_contra hn
        exact hnn fun v hCv hKv => hn (hKv u (by rwa [M.symmetry]))
    refine ⟨W, N, w, ?_⟩
    rw [rwToCPDL, rwToCPDL1, cpdlModels_rwToCPDL234_and]
    refine ⟨(htrans φ hlang w).mp hφ, ?_⟩
    simp only [rwToCPDL234, CPDLModels, CPDLRel, true_imp_iff, cpdlModels_rwToCPDL234_bigAnd]
    intro u χ hχ
    exact (htrans χ (hmu_lang χ hχ) u).mp (hMmu u χ hχ)
  · -- Right to left
    rintro ⟨W, N, w, hsat⟩
    rw [rwToCPDL, rwToCPDL1, cpdlModels_rwToCPDL234_and] at hsat
    obtain ⟨hφw, hmuUniv⟩ := hsat
    have hmuAt : ∀ u : W, ∀ χ ∈ muToCPDL φ, CPDLModels N u (rwToCPDL234 χ) := by
      intro u
      have hu := hmuUniv u trivial
      rwa [cpdlModels_rwToCPDL234_bigAnd] at hu
    let M : WeightedModel W :=
      { nonempty := ⟨w⟩
        E := fun u v => {a | a ∈ φ.agentsList ∧ ((u, v) ∈ N.R a ∨ (v, u) ∈ N.R a)}
        C := fun a => {a}
        val := fun u => {p | u ∈ N.V p}
        positivity := fun u v hEq => by
          exfalso
          have hf : φ.freshAgent ∈ _ := hEq.symm ▸ Set.mem_univ φ.freshAgent
          exact Nat.lt_irrefl _ (φ.lt_freshAgent hf.1)
        symmetry := fun u v => by ext a; simp [or_comm] }
    have hsym_step : ∀ (a : ℕ), a ∈ φ.agentsList → ∀ (θ : Formula), θ ∈ clExtCPDL φ →
        ∀ (u v : W), M.C a ⊆ M.E u v →
        CPDLModels N u (.box (.act a) (rwToCPDL234 θ)) →
        CPDLModels N v (rwToCPDL234 θ) := by
      intro a ha θ hθ u v hsub hbox
      have hmem : a ∈ M.E u v := hsub rfl
      rcases hmem.2 with huv | hvu
      · exact hbox v huv
      · by_contra hn
        have hax : (Formula.neg (.know a (.neg (.know a θ)))).imp θ ∈ muToCPDL φ := by
          unfold muToCPDL; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨θ, hθ, a, ha, Or.inr rfl⟩
        have hv := hmuAt v _ hax
        simp only [rwToCPDL234, CPDLModels, CPDLRel] at hv
        have hnn : ¬ ¬ (∀ x, (v, x) ∈ N.R a → ¬ ∀ y, (x, y) ∈ N.R a →
            CPDLModels N y (rwToCPDL234 θ)) := fun h => hn (hv h)
        exact hnn fun h => h u hvu hbox
    have htruth : ∀ ψ : Formula, ψ ∈ φ.subformulas →
        ∀ u : W, Models M u ψ ↔ CPDLModels N u (rwToCPDL234 ψ) := by
      intro ψ
      induction ψ with
      | atom _ => intro _ _; rfl
      | neg χ ih =>
        intro hsub u
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        exact not_congr (ih hχ u)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hsub u
        have h1 := Formula.subformulas_subset_of_mem hsub χ₁
          (by simp [χ₁.mem_subformulas_self])
        have h2 := Formula.subformulas_subset_of_mem hsub χ₂
          (by simp [χ₂.mem_subformulas_self])
        exact imp_congr (ih₁ h1 u) (ih₂ h2 u)
      | know a χ ih =>
        intro hsub u
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        have ha : a ∈ φ.agentsList := Formula.agentsList_subformula_subset hsub a
          (by simp [Formula.agentsList_def])
        have hχcl : χ ∈ clExtCPDL φ := List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        simp only [rwToCPDL234, Models_know, CPDLModels, CPDLRel]
        constructor
        · intro hK v huv
          have hsubE : M.C a ⊆ M.E u v := by
            simp only [M, Set.singleton_subset_iff, Set.mem_ofPred_eq]; exact ⟨ha, Or.inl huv⟩
          exact (ih hχ v).mp (hK v hsubE)
        · intro hbox v hsubE
          exact (ih hχ v).mpr (hsym_step a ha χ hχcl u v hsubE hbox)
      | common G χ ih =>
        intro hsub u
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        have hG : G ∈ φ.explicitGroups :=
          Formula.explicitGroups_subformula_subset hsub G (by simp)
        have hGags : ∀ a ∈ G.toList, a ∈ φ.agentsList := fun a haG =>
          Formula.group_agents_subset_agentsList (List.mem_append_left _ hG) a haG
        have hχcl : χ ∈ clExtCPDL φ := List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        have hCcl : Formula.common G χ ∈ clExtCPDL φ :=
          List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨χ, Formula.mem_closure_of_subformula hχ, List.mem_map.mpr ⟨G, hG, rfl⟩⟩)
        simp only [rwToCPDL234, Models_common, CPDLModels]
        constructor
        · intro hC v hrel
          rw [cpdlRel_seq_star_iff_transGen] at hrel
          have hpath : M.GPath G u v := hrel.lift id fun x y hxy => by
            rcases (cpdlRel_groupCup N G x y).mp hxy with ⟨a, haG, hR⟩
            exact ⟨a, haG, fun s hs => by
              subst hs; exact ⟨hGags _ haG, Or.inl hR⟩⟩
          exact (ih hχ v).mp (hC v hpath)
        · intro hbox v hpath
          rw [ih hχ v]
          have hlift : ∀ {x y : W}, M.GPath G x y →
              CPDLModels N x (rwToCPDL234 (.common G χ)) → CPDLModels N y (rwToCPDL234 χ) := by
            intro x y hp
            induction hp using Relation.TransGen.head_induction_on with
            | @single x' hst =>
              intro hbx
              rcases hst with ⟨a, haG, hsubE⟩
              have hKa : CPDLModels N x' (.box (.act a) (rwToCPDL234 χ)) := fun z hxz =>
                hbx z ((cpdlRel_seq_star_iff_transGen N _ x' z).mpr
                  (Relation.TransGen.single ((cpdlRel_groupCup N G x' z).mpr ⟨a, haG, hxz⟩)))
              exact hsym_step a (hGags a haG) χ hχcl x' _ hsubE hKa
            | @head x' z' hst _ ihp =>
              intro hbx
              rcases hst with ⟨a, haG, hsubE⟩
              have hKC : CPDLModels N x' (.box (.act a) (rwToCPDL234 (.common G χ))) := by
                intro z hxz w' hzw'
                rw [cpdlRel_seq_star_iff_transGen] at hzw'
                exact hbx w' ((cpdlRel_seq_star_iff_transGen N _ x' w').mpr
                  (Relation.TransGen.head ((cpdlRel_groupCup N G x' z).mpr ⟨a, haG, hxz⟩) hzw'))
              exact ihp (hsym_step a (hGags a haG) (.common G χ) hCcl x' z' hsubE hKC)
          exact hlift hpath hbox
      | univ χ ih =>
        intro hsub u
        have hχ := Formula.subformulas_subset_of_mem hsub χ
          (by simp [χ.mem_subformulas_self])
        simp only [rwToCPDL234, Models_univ, CPDLModels, CPDLRel, true_imp_iff]
        exact forall_congr' fun v => ih hχ v
      | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
      | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
        intro hsub
        have hbad := Formula.inLang_of_mem_subformulas hlang hsub
        simp [LangMask.LCU_def] at hbad
    exact ⟨W, M, w, (htruth φ φ.mem_subformulas_self w).mpr hφw⟩

/-! ### 3. Definition `def:rewrite-to=` and Lemma `lem:sat-to=` (`K^U_2 → L_U`) -/

/-- Step (1) `ρ₁` of Definition `def:rewrite-to=` (`main.tex:2002`): replaces `K_0` by
`K_2 K_3 (p → ·)`, `K_1` by `K_4 K_5 (p → ·)`, and `U` by `U (p → ·)`. -/
@[expose] def rwToEq1 (p : ℕ) : Formula → Formula
  | .atom q => .atom q
  | .neg ψ => .neg (rwToEq1 p ψ)
  | .imp ψ χ => .imp (rwToEq1 p ψ) (rwToEq1 p χ)
  | .know a ψ =>
    if a == 0 then .know 2 (.know 3 ((Formula.atom p).imp (rwToEq1 p ψ)))
    else .know 4 (.know 5 ((Formula.atom p).imp (rwToEq1 p ψ)))
  | .univ ψ => .univ ((Formula.atom p).imp (rwToEq1 p ψ))
  | ψ => ψ

/-- Bipartiteness guard of Step (2) of Definition `def:rewrite-to=` (`main.tex:2004`). -/
@[expose] def rwToEqGuard (p : ℕ) : Formula :=
  .univ
    (((Formula.atom p).imp
        (Formula.bigAnd ([2, 3, 4, 5].map fun x => .know x (.neg (.atom p))))).and
     ((Formula.neg (.atom p)).imp
        (Formula.bigAnd ([2, 3, 4, 5].map fun x => .know x (.atom p)))))

/-- Full rewriting `ρ(φ)` of Definition `def:rewrite-to=` (`main.tex:1999-2006`). -/
@[expose] def rwToEq (φ : Formula) : Formula :=
  let p := φ.freshAtom
  (rwToEq1 p φ).and ((Formula.atom p).and (rwToEqGuard p))

theorem rwToEq1_inLang {p : ℕ} {φ : Formula} (h : φ.inLang LangMask.LU = true) :
    (rwToEq1 p φ).inLang LangMask.LU = true := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih => simpa [rwToEq1] using ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [rwToEq1, ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LU = true := by simpa using h
    unfold rwToEq1; split_ifs <;> simp [ih hψ]
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LU = true := by simpa [LangMask.LU_def] using h
    simp only [rwToEq1, Formula.inLang_univ, Formula.inLang_imp, Formula.inLang_atom, ih hψ]
    simp [LangMask.LU_def]
  | common _ _ | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
  | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LU_def] at h

theorem rwToEq_inLang {φ : Formula} (h : φ.inLang LangMask.LU = true) :
    (rwToEq φ).inLang LangMask.LU = true := by
  refine Formula.inLang_and (rwToEq1_inLang h) (Formula.inLang_and rfl ?_)
  rfl

/-- Lemma `lem:sat-to=` / `lem:red-to=` (1) (`main.tex:2009-2080`):
for every two-agent `L_U`-formula `φ`, `φ ∈ KU2Sat` iff `rwToEq φ` is satisfiable in `L_U`. -/
theorem lem_sat_toEq {φ : Formula} (hl : φ.inLang LangMask.LU = true)
    (hu : φ.usesOnlyAgents [0, 1] = true) :
    (∃ (W : Type) (N : KripkeModel W) (w : W), KripkeModels N w φ) ↔
    Satisfiable (rwToEq φ) := by
  set p := φ.freshAtom
  constructor
  · -- Left to right: bipartite weighted model on `W ⊕ (W × W)`
    rintro ⟨W, N, w, hφ⟩
    let edgeAux (u : W) (yz : W × W) : Set ℕ :=
      {s | (s = 2 ∧ u = yz.1 ∧ N.R 0 yz.1 yz.2) ∨
           (s = 3 ∧ u = yz.2 ∧ N.R 0 yz.1 yz.2) ∨
           (s = 4 ∧ u = yz.1 ∧ N.R 1 yz.1 yz.2) ∨
           (s = 5 ∧ u = yz.2 ∧ N.R 1 yz.1 yz.2)}
    let M : WeightedModel (W ⊕ (W × W)) :=
      { nonempty := ⟨Sum.inl w⟩
        E := fun x y =>
          match x, y with
          | .inl u, .inr yz => edgeAux u yz
          | .inr yz, .inl u => edgeAux u yz
          | _, _ => ∅
        C := fun a => {a}
        val := fun x =>
          match x with
          | .inl u => {q | q = p ∨ N.V u q}
          | .inr _ => ∅
        positivity := fun x y hEq => by
          exfalso
          have h0 : (0 : ℕ) ∈ _ := hEq.symm ▸ Set.mem_univ 0
          cases x <;> cases y <;> simp only [Set.mem_empty_iff_false, edgeAux,
            Set.mem_ofPred_eq] at h0
          all_goals rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        symmetry := fun x y => by cases x <;> cases y <;> rfl }
    have htrans : ∀ ψ : Formula, ψ.inLang LangMask.LU = true →
        ψ.usesOnlyAgents [0, 1] = true →
        (∀ q, (FormulaKind.atom, q, []) ∈ ψ.tokens → q < p) →
        ∀ u : W, KripkeModels N u ψ ↔ Models M (.inl u) (rwToEq1 p ψ) := by
      intro ψ
      induction ψ with
      | atom q =>
        intro _ _ hlt u
        have hqp : q < p := hlt q (by simp)
        simp only [rwToEq1, KripkeModels_atom, Models_atom, M, Set.mem_ofPred_eq]
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left (Nat.ne_of_lt hqp)⟩
      | neg χ ih =>
        intro hl' hu' hlt u
        exact not_congr (ih (by simpa using hl')
          (by simpa using hu')
          (fun q hq => hlt q (by simp [hq])) u)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hl' hu' hlt u
        simp only [Formula.inLang_imp, Formula.usesOnlyAgents_imp, Bool.and_eq_true] at hl' hu'
        exact imp_congr
          (ih₁ hl'.1 hu'.1 (fun q hq => hlt q (by simp [hq])) u)
          (ih₂ hl'.2 hu'.2 (fun q hq => hlt q (by simp [hq])) u)
      | know a χ ih =>
        intro hl' hu' hlt u
        simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true, List.elem_eq_mem,
          decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hu'
        have hlχ : χ.inLang LangMask.LU = true := by simpa using hl'
        have hltχ : ∀ q, (FormulaKind.atom, q, []) ∈ χ.tokens → q < p :=
          fun q hq => hlt q (by simp [hq])
        rcases hu'.1 with rfl | rfl
        · simp only [rwToEq1, beq_self_eq_true, ↓reduceIte, KripkeModels_know, Models_know]
          constructor
          · intro hK z h2 y h3 hp_y
            cases z with
            | inl _ => exfalso; exact h2 rfl
            | inr yz =>
              cases y with
              | inr _ => exact False.elim hp_y
              | inl v =>
                have h2' : 2 ∈ edgeAux u yz := h2 rfl
                have h3' : 3 ∈ edgeAux v yz := h3 rfl
                simp only [edgeAux, Set.mem_ofPred_eq] at h2' h3'
                have hu1 : u = yz.1 ∧ N.R 0 yz.1 yz.2 := by
                  rcases h2' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                  · exact h
                  all_goals omega
                have hv2 : v = yz.2 := by
                  rcases h3' with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                  · omega
                  · exact h
                  all_goals omega
                have hR : N.R 0 u v := by rw [hu1.1, hv2]; exact hu1.2
                exact (ih hlχ hu'.2 hltχ v).mp (hK v hR)
          · intro hM v hR
            refine (ih hlχ hu'.2 hltχ v).mpr (hM (.inr (u, v)) ?_ (.inl v) ?_ (Or.inl rfl))
            · exact fun s hs => by subst hs; exact Or.inl ⟨rfl, rfl, hR⟩
            · exact fun s hs => by subst hs; exact Or.inr (Or.inl ⟨rfl, rfl, hR⟩)
        · simp only [rwToEq1, beq_iff_eq, one_ne_zero, ↓reduceIte, KripkeModels_know, Models_know]
          constructor
          · intro hK z h4 y h5 hp_y
            cases z with
            | inl _ => exfalso; exact h4 rfl
            | inr yz =>
              cases y with
              | inr _ => exact False.elim hp_y
              | inl v =>
                have h4' : 4 ∈ edgeAux u yz := h4 rfl
                have h5' : 5 ∈ edgeAux v yz := h5 rfl
                simp only [edgeAux, Set.mem_ofPred_eq] at h4' h5'
                have hu1 : u = yz.1 ∧ N.R 1 yz.1 yz.2 := by
                  rcases h4' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
                  · omega
                  · omega
                  · exact h
                  · omega
                have hv2 : v = yz.2 := by
                  rcases h5' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
                  · omega
                  · omega
                  · omega
                  · exact h
                have hR : N.R 1 u v := by rw [hu1.1, hv2]; exact hu1.2
                exact (ih hlχ hu'.2 hltχ v).mp (hK v hR)
          · intro hM v hR
            refine (ih hlχ hu'.2 hltχ v).mpr (hM (.inr (u, v)) ?_ (.inl v) ?_ (Or.inl rfl))
            · exact fun s hs => by subst hs; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hR⟩))
            · exact fun s hs => by subst hs; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hR⟩))
      | univ χ ih =>
        intro hl' hu' hlt u
        have hlχ : χ.inLang LangMask.LU = true := by simpa [LangMask.LU_def] using hl'
        have huχ : χ.usesOnlyAgents [0, 1] = true := by simpa using hu'
        have hltχ : ∀ q, (FormulaKind.atom, q, []) ∈ χ.tokens → q < p :=
          fun q hq => hlt q (by simp [hq])
        simp only [rwToEq1, KripkeModels_univ, Models_univ]
        constructor
        · intro hU x hp_x
          cases x with
          | inl v => exact (ih hlχ huχ hltχ v).mp (hU v)
          | inr _ => exact False.elim hp_x
        · intro hM v
          exact (ih hlχ huχ hltχ v).mpr (hM (.inl v) (Or.inl rfl))
      | common _ _ | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
      | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
        intro hl'; simp [LangMask.LU_def] at hl'
    refine ⟨W ⊕ (W × W), M, .inl w, ?_⟩
    rw [rwToEq, models_and, models_and]
    refine ⟨(htrans φ hl hu (fun q hq => atom_lt_freshAtom_of_mem_tokens hq) w).mp hφ,
      Or.inl rfl, ?_⟩
    intro x
    rw [models_and]
    constructor
    · intro hp_x
      cases x with
      | inr _ => exact False.elim hp_x
      | inl u =>
        rw [models_bigAnd]; intro f hf
        rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
        intro y hsub
        cases y with
        | inl _ => exfalso; exact hsub rfl
        | inr _ => exact id
    · intro hnp_x
      cases x with
      | inl _ => exact absurd (Or.inl rfl) hnp_x
      | inr yz =>
        rw [models_bigAnd]; intro f hf
        rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
        intro y hsub
        cases y with
        | inl _ => exact Or.inl rfl
        | inr _ => exfalso; exact hsub rfl
  · -- Right to left: restrict to worlds satisfying `p`
    rintro ⟨W, M, w, hsat⟩
    rw [rwToEq, models_and, models_and] at hsat
    obtain ⟨hφw, hp_w, _⟩ := hsat
    let W' := {u : W // p ∈ M.val u}
    let N : KripkeModel W' :=
      { R := fun a u v =>
          if a = 0 then ∃ x : W, M.C 2 ⊆ M.E u.1 x ∧ M.C 3 ⊆ M.E x v.1
          else if a = 1 then ∃ x : W, M.C 4 ⊆ M.E u.1 x ∧ M.C 5 ⊆ M.E x v.1
          else False
        V := fun u q => q ∈ M.val u.1 }
    have htrans : ∀ ψ : Formula, ψ.inLang LangMask.LU = true →
        ψ.usesOnlyAgents [0, 1] = true →
        ∀ u : W', KripkeModels N u ψ ↔ Models M u.1 (rwToEq1 p ψ) := by
      intro ψ
      induction ψ with
      | atom _ => intro _ _ _; rfl
      | neg χ ih =>
        intro hl' hu' u
        exact not_congr (ih (by simpa using hl')
          (by simpa using hu') u)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hl' hu' u
        simp only [Formula.inLang_imp, Formula.usesOnlyAgents_imp, Bool.and_eq_true] at hl' hu'
        exact imp_congr (ih₁ hl'.1 hu'.1 u) (ih₂ hl'.2 hu'.2 u)
      | know a χ ih =>
        intro hl' hu' u
        simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true, List.elem_eq_mem,
          decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hu'
        have hlχ : χ.inLang LangMask.LU = true := by simpa using hl'
        rcases hu'.1 with rfl | rfl
        · simp only [rwToEq1, beq_self_eq_true, ↓reduceIte, KripkeModels_know, Models_know, N]
          constructor
          · intro hK x h2 v h3 hpv
            exact (ih hlχ hu'.2 ⟨v, hpv⟩).mp (hK ⟨v, hpv⟩ ⟨x, h2, h3⟩)
          · intro hM v ⟨x, h2, h3⟩
            exact (ih hlχ hu'.2 v).mpr (hM x h2 v.1 h3 v.2)
        · simp only [rwToEq1, beq_iff_eq, one_ne_zero, ↓reduceIte, KripkeModels_know,
            Models_know, N]
          constructor
          · intro hK x h4 v h5 hpv
            exact (ih hlχ hu'.2 ⟨v, hpv⟩).mp (hK ⟨v, hpv⟩ ⟨x, h4, h5⟩)
          · intro hM v ⟨x, h4, h5⟩
            exact (ih hlχ hu'.2 v).mpr (hM x h4 v.1 h5 v.2)
      | univ χ ih =>
        intro hl' hu' u
        have hlχ : χ.inLang LangMask.LU = true := by simpa [LangMask.LU_def] using hl'
        have huχ : χ.usesOnlyAgents [0, 1] = true := by simpa using hu'
        simp only [rwToEq1, KripkeModels_univ, Models_univ]
        constructor
        · intro hU v hpv; exact (ih hlχ huχ ⟨v, hpv⟩).mp (hU ⟨v, hpv⟩)
        · intro hM v; exact (ih hlχ huχ v).mpr (hM v.1 v.2)
      | common _ _ | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
      | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
        intro hl'; simp [LangMask.LU_def] at hl'
    exact ⟨W', N, ⟨w, hp_w⟩, (htrans φ hl hu ⟨w, hp_w⟩).mpr hφw⟩

/-! ### Public equation API -/

section SatEXPTIMEAPI

theorem muS5toC_def (φ : Formula) :
    muS5toC φ = φ.closure.flatMap fun ψ => ([0, 1] : List ℕ).flatMap fun i =>
      [(Formula.know i ψ).imp (.know i (.know i ψ)), (Formula.know i ψ).imp ψ] := rfl
theorem clExtCPDL_def (φ : Formula) :
    clExtCPDL φ =
      φ.closure ++ (φ.closure.flatMap fun θ => φ.explicitGroups.map fun G => Formula.common G θ) :=
  rfl
theorem muToCPDL_def (φ : Formula) :
    muToCPDL φ = (clExtCPDL φ).flatMap fun ψ => φ.agentsList.flatMap fun a =>
      [ψ.imp (.know a (.neg (.know a (.neg ψ)))),
       (Formula.neg (.know a (.neg (.know a ψ)))).imp ψ] := rfl
theorem rwToCPDL_def (φ : Formula) : rwToCPDL φ = rwToCPDL234 (rwToCPDL1 φ) := rfl
theorem rwToEq_def (φ : Formula) :
    rwToEq φ = (rwToEq1 φ.freshAtom φ).and ((Formula.atom φ.freshAtom).and
      (rwToEqGuard φ.freshAtom)) := rfl

@[simp] theorem cpdlGroupCup_nil (a : ℕ) : cpdlGroupCup (a, []) = .act a := by simp [cpdlGroupCup]
@[simp] theorem cpdlGroupCup_cons (a b : ℕ) (bs : List ℕ) :
    cpdlGroupCup (a, b :: bs) = .cup (.act a) (cpdlGroupCup (b, bs)) := by simp [cpdlGroupCup]

@[simp] theorem rwToCPDL234_atom (p : ℕ) : rwToCPDL234 (.atom p) = .atom p := rfl
@[simp] theorem rwToCPDL234_neg (ψ : Formula) : rwToCPDL234 (.neg ψ) = .neg (rwToCPDL234 ψ) := rfl
@[simp] theorem rwToCPDL234_imp (ψ χ : Formula) :
    rwToCPDL234 (.imp ψ χ) = .imp (rwToCPDL234 ψ) (rwToCPDL234 χ) := rfl
@[simp] theorem rwToCPDL234_know (a : ℕ) (ψ : Formula) :
    rwToCPDL234 (.know a ψ) = .box (.act a) (rwToCPDL234 ψ) := rfl
@[simp] theorem rwToCPDL234_common (G : AgentGroup) (ψ : Formula) :
    rwToCPDL234 (.common G ψ) =
      .box (.seq (cpdlGroupCup G) (.star (cpdlGroupCup G))) (rwToCPDL234 ψ) := rfl
@[simp] theorem rwToCPDL234_univ (ψ : Formula) :
    rwToCPDL234 (.univ ψ) = .box .univ (rwToCPDL234 ψ) := rfl

@[simp] theorem rwToEq1_atom (p q : ℕ) : rwToEq1 p (.atom q) = .atom q := rfl
@[simp] theorem rwToEq1_neg (p : ℕ) (ψ : Formula) :
    rwToEq1 p (.neg ψ) = .neg (rwToEq1 p ψ) := rfl
@[simp] theorem rwToEq1_imp (p : ℕ) (ψ χ : Formula) :
    rwToEq1 p (.imp ψ χ) = .imp (rwToEq1 p ψ) (rwToEq1 p χ) := rfl
@[simp] theorem rwToEq1_know (p a : ℕ) (ψ : Formula) :
    rwToEq1 p (.know a ψ) =
      if a == 0 then .know 2 (.know 3 ((Formula.atom p).imp (rwToEq1 p ψ)))
      else .know 4 (.know 5 ((Formula.atom p).imp (rwToEq1 p ψ))) := rfl
@[simp] theorem rwToEq1_univ (p : ℕ) (ψ : Formula) :
    rwToEq1 p (.univ ψ) = .univ ((Formula.atom p).imp (rwToEq1 p ψ)) := rfl

end SatEXPTIMEAPI

end Papers.arxiv_2504_01733
