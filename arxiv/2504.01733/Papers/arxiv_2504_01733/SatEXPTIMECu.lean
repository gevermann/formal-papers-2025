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

public import Papers.arxiv_2504_01733.SatToD

import Mathlib.Logic.Relation
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4.2 Semantics (Part 1): Rewriting `L_CDEFU` to `L_CU`

This module formalizes Definition `def:rw-G-CA` and Lemma `lem:sat-toCA` / `lem:CDEF-CU` (1) of
Liang and Wáng (`arXiv:2504.01733`, `main.tex:1693-1815`): the satisfiability-preserving rewriting
`rwToCU` from `L_CDEFU` into `L_CU`.
-/

public section

namespace Papers.arxiv_2504_01733

/-! ### Definition `def:rw-G-CA` and Lemma `lem:sat-toCA` (`L_CDEFU → L_CU`) -/

/-- Designated agent group `f(C_G) = { f(K_a) | a ∈ G }` for Step (4) of `def:rw-G-CA`. -/
@[expose] def desigGroup (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) : AgentGroup :=
  (desigAgent c grps 0 (G.1, []), G.2.map fun a => desigAgent c grps 0 (a, []))

theorem desigGroup_toList (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) :
    (desigGroup c grps G).toList = G.toList.map fun a => desigAgent c grps 0 (a, []) := rfl

/-- Steps (2)–(4) `ρ_{234}` of Definition `def:rw-G-CA` (`main.tex:1708-1715`). -/
@[expose] def rwToCU234 (c : ℕ) (grps : List AgentGroup) : Formula → Formula
  | .atom p => .atom p
  | .neg ψ => .neg (rwToCU234 c grps ψ)
  | .imp ψ χ => .imp (rwToCU234 c grps ψ) (rwToCU234 c grps χ)
  | .know a ψ => .know (desigAgent c grps 0 (a, [])) (rwToCU234 c grps ψ)
  | .distrib G ψ => .know (desigAgent c grps 1 G) (rwToCU234 c grps ψ)
  | .every G ψ => .know (desigAgent c grps 2 G) (rwToCU234 c grps ψ)
  | .field G ψ => .know (desigAgent c grps 3 G) (rwToCU234 c grps ψ)
  | .common G ψ => .common (desigGroup c grps G) (rwToCU234 c grps ψ)
  | .univ ψ => .univ (rwToCU234 c grps ψ)
  | ψ => ψ

/-- Extended closure `cl(φ) ∪ { C_G χ | χ ∈ cl(φ), G ∈ G_φ }` (`main.tex:1697`). -/
@[expose] def clExtCU (φ : Formula) : List Formula :=
  φ.closure ++ (φ.closure.flatMap fun χ => φ.groupsList.map fun G => Formula.common G χ)

/-- Schema list `μ(φ)` of Definition `def:rw-G-CA` (1a)–(1g) (`main.tex:1697-1706`). -/
@[expose] def muToCU (φ : Formula) : List Formula :=
  let cl := clExtCU φ
  let ags := φ.agentsList
  let grps := φ.groupsList
  let s1a := cl.flatMap fun ψ => grps.flatMap fun G =>
    G.toList.map fun a => (Formula.field G ψ).imp (.know a ψ)
  let s1b := cl.flatMap fun ψ => grps.flatMap fun G =>
    G.toList.map fun a => (Formula.know a ψ).imp (.distrib G ψ)
  let s1c := cl.flatMap fun ψ => grps.flatMap fun G =>
    (grps.filter (fun H => groupSubset G H)).map fun H => (Formula.field H ψ).imp (.field G ψ)
  let s1d := cl.flatMap fun ψ => grps.flatMap fun G =>
    (grps.filter (fun H => groupSubset G H)).map fun H => (Formula.distrib G ψ).imp (.distrib H ψ)
  let s1e := cl.flatMap fun ψ => grps.flatMap fun I =>
    (grps.filter (fun J => groupInter I J)).map fun J => (Formula.field I ψ).imp (.distrib J ψ)
  let s1f := cl.flatMap fun ψ => grps.map fun I =>
    (Formula.every I ψ).iff (Formula.bigAnd (I.toList.map fun b => .know b ψ))
  let s1g := cl.flatMap fun ψ => ags.map fun a =>
    ((Formula.distrib (a, []) ψ).iff (.know a ψ)).and
      (((Formula.every (a, []) ψ).iff (.know a ψ)).and ((Formula.field (a, []) ψ).iff (.know a ψ)))
  s1a ++ s1b ++ s1c ++ s1d ++ s1e ++ s1f ++ s1g

/-- Step (1) `ρ₁(φ)` of Definition `def:rw-G-CA` (`main.tex:1697`). -/
@[expose] def rwToCU1 (φ : Formula) : Formula :=
  φ.and (.univ (Formula.bigAnd (muToCU φ)))

/-- Full rewriting `ρ(φ) = ρ_{234}(ρ₁(φ))` of Definition `def:rw-G-CA`. -/
@[expose] def rwToCU (φ : Formula) : Formula :=
  rwToCU234 φ.freshAgent φ.groupsList (rwToCU1 φ)

theorem rwToCU234_and (c : ℕ) (grps : List AgentGroup) (φ ψ : Formula) :
    rwToCU234 c grps (φ.and ψ) = (rwToCU234 c grps φ).and (rwToCU234 c grps ψ) := rfl

theorem rwToCU234_iff (c : ℕ) (grps : List AgentGroup) (φ ψ : Formula) :
    rwToCU234 c grps (φ.iff ψ) = (rwToCU234 c grps φ).iff (rwToCU234 c grps ψ) := rfl

theorem rwToCU234_bigAnd (c : ℕ) (grps : List AgentGroup) (fs : List Formula) :
    rwToCU234 c grps (Formula.bigAnd fs) = Formula.bigAnd (fs.map (rwToCU234 c grps)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons g rest => simp only [Formula.bigAnd_cons_cons, List.map_cons, rwToCU234_and, ih]

theorem rwToCU234_inLang {c : ℕ} {grps : List AgentGroup} {φ : Formula}
    (h : φ.inLang LangMask.LCDEFU = true) :
    (rwToCU234 c grps φ).inLang LangMask.LCU = true := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih =>
    simpa [rwToCU234] using ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [rwToCU234, ih₁ h.1, ih₂ h.2]
  | know _ ψ ih =>
    simpa [rwToCU234] using ih (by simpa using h)
  | distrib _ ψ ih | every _ ψ ih | field _ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by
      simpa [LangMask.LCDEFU_def] using h
    simpa [rwToCU234] using ih hψ
  | common _ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by
      simpa [LangMask.LCDEFU_def] using h
    simp only [rwToCU234, Formula.inLang_common, ih hψ]; decide
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by
      simpa [LangMask.LCDEFU_def] using h
    simp only [rwToCU234, Formula.inLang_univ, ih hψ]; decide
  | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
  | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LCDEFU_def] at h

theorem rwToCU1_inLang {φ : Formula} (h : φ.inLang LangMask.LCDEFU = true) :
    (rwToCU1 φ).inLang LangMask.LCDEFU = true := by
  have hcl : ∀ ψ ∈ clExtCU φ, ψ.inLang LangMask.LCDEFU = true := by
    intro ψ hψ
    simp only [clExtCU, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
    rcases hψ with h1 | ⟨χ, hχ, G, _, rfl⟩
    · exact Formula.inLang_of_mem_closure h h1
    · simp only [Formula.inLang_common, Formula.inLang_of_mem_closure h hχ]
      simp [LangMask.LCDEFU_def]
  have hmu : ∀ χ ∈ muToCU φ, χ.inLang LangMask.LCDEFU = true := by
    intro χ hχ
    unfold muToCU at hχ
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
    rcases hχ with ((((((⟨ψ, hψ, _, _, _, _, rfl⟩ | ⟨ψ, hψ, _, _, _, _, rfl⟩) |
        ⟨ψ, hψ, _, _, _, _, rfl⟩) | ⟨ψ, hψ, _, _, _, _, rfl⟩) |
        ⟨ψ, hψ, _, _, _, _, rfl⟩) | ⟨ψ, hψ, I, _, rfl⟩) | ⟨ψ, hψ, _, _, rfl⟩)
    · simp only [Formula.inLang_imp, Formula.inLang_field, Formula.inLang_know, hcl ψ hψ]
      simp [LangMask.LCDEFU_def]
    · simp only [Formula.inLang_imp, Formula.inLang_know, Formula.inLang_distrib, hcl ψ hψ]
      simp [LangMask.LCDEFU_def]
    · simp only [Formula.inLang_imp, Formula.inLang_field, hcl ψ hψ]
      simp [LangMask.LCDEFU_def]
    · simp only [Formula.inLang_imp, Formula.inLang_distrib, hcl ψ hψ]
      simp [LangMask.LCDEFU_def]
    · simp only [Formula.inLang_imp, Formula.inLang_field, Formula.inLang_distrib, hcl ψ hψ]
      simp [LangMask.LCDEFU_def]
    · have hba : (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)).inLang
          LangMask.LCDEFU = true := Formula.inLang_bigAnd fun f hf => by
        rcases List.mem_map.mp hf with ⟨b, _, rfl⟩; simp [hcl ψ hψ]
      simp only [Formula.iff_def, Formula.and_def, Formula.inLang_neg, Formula.inLang_imp,
        Formula.inLang_every, hcl ψ hψ, hba]
      simp [LangMask.LCDEFU_def]
    · simp only [Formula.iff_def, Formula.and_def, Formula.inLang_neg, Formula.inLang_imp,
        Formula.inLang_distrib, Formula.inLang_every, Formula.inLang_field, Formula.inLang_know,
        hcl ψ hψ]
      simp [LangMask.LCDEFU_def]
  refine Formula.inLang_and h ?_
  change (LangMask.LCDEFU.hasU && (Formula.bigAnd (muToCU φ)).inLang LangMask.LCDEFU) = true
  rw [show LangMask.LCDEFU.hasU = true from rfl, Bool.true_and]
  exact Formula.inLang_bigAnd hmu

theorem rwToCU_inLang {φ : Formula} (h : φ.inLang LangMask.LCDEFU = true) :
    (rwToCU φ).inLang LangMask.LCU = true :=
  rwToCU234_inLang (rwToCU1_inLang h)

private theorem desigAgent_inj_cu {c : ℕ} {grps : List AgentGroup}
    {op₁ op₂ : ℕ} {G₁ G₂ : AgentGroup}
    (hop₁ : op₁ < 4) (hop₂ : op₂ < 4) (hG₁ : G₁ ∈ grps) (hG₂ : G₂ ∈ grps)
    (heq : desigAgent c grps op₁ G₁ = desigAgent c grps op₂ G₂) :
    op₁ = op₂ ∧ G₁ = G₂ := by
  simp only [desigAgent_def] at heq
  have hop : op₁ = op₂ := by omega
  have hidx : grps.idxOf G₁ = grps.idxOf G₂ := by omega
  have h1 : grps[grps.idxOf G₁]'(List.idxOf_lt_length_iff.mpr hG₁) = G₁ :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hG₁)
  have h2 : grps[grps.idxOf G₂]'(List.idxOf_lt_length_iff.mpr hG₂) = G₂ :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hG₂)
  exact ⟨hop, by rw [← h1, ← h2]; congr 1⟩

private theorem models_muToCU {W : Type} (M : WeightedModel W) (u : W) (φ : Formula) :
    ∀ χ ∈ muToCU φ, Models M u χ := by
  intro χ hχ
  unfold muToCU at hχ
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
  rcases hχ with ((((((⟨ψ, _, G, _, a, haG, rfl⟩ | ⟨ψ, _, G, _, a, haG, rfl⟩) |
      ⟨ψ, _, G, _, H, ⟨_, hsub⟩, rfl⟩) | ⟨ψ, _, G, _, H, ⟨_, hsub⟩, rfl⟩) |
      ⟨ψ, _, I, _, J, ⟨_, hinter⟩, rfl⟩) | ⟨ψ, _, I, _, rfl⟩) | ⟨ψ, _, a, _, rfl⟩)
  · intro hF v hCa
    exact hF v fun s hs => hCa (hs a haG)
  · intro hK v hU
    exact hK v fun s hs => hU ⟨a, haG, hs⟩
  · simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hsub
    intro hFH v hIG
    exact hFH v fun s hs => hIG fun a haG => hs a (hsub a haG)
  · simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hsub
    intro hDG v hUH
    exact hDG v fun s ⟨a, haG, hs⟩ => hUH ⟨a, hsub a haG, hs⟩
  · simp only [groupInter_def, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hinter
    rcases hinter with ⟨a, haI, haJ⟩
    intro hFI v hUJ
    exact hFI v fun s hs => hUJ ⟨a, haJ, hs a haI⟩
  · rw [models_iff, models_bigAnd]
    constructor
    · intro hE f hf
      rcases List.mem_map.mp hf with ⟨b, hbI, rfl⟩
      exact hE b hbI
    · intro hB b hbI
      exact hB (.know b ψ) (List.mem_map.mpr ⟨b, hbI, rfl⟩)
  · rw [models_and, models_and, models_iff, models_iff, models_iff]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hD v hCa; exact hD v fun s ⟨b, hb, hs⟩ => by
          simp only [AgentGroup.toList_def, List.mem_singleton] at hb; subst hb; exact hCa hs
      · intro hK v hU; exact hK v fun s hs => hU ⟨a, by simp [AgentGroup.toList_def], hs⟩
    · constructor
      · intro hE; exact hE a (by simp [AgentGroup.toList_def])
      · intro hK b hb
        simp only [AgentGroup.toList_def, List.mem_singleton] at hb; subst hb; exact hK
    · constructor
      · intro hF v hCa; exact hF v fun s hs => hCa (hs a (by simp [AgentGroup.toList_def]))
      · intro hK v hI; exact hK v fun s hs => hI fun b hb => by
          simp only [AgentGroup.toList_def, List.mem_singleton] at hb; subst hb; exact hs

private def cuGroupMask (ags : List ℕ) (G : AgentGroup) : ℕ :=
  G.toList.foldl (fun acc a => acc ||| (1 <<< ags.idxOf a)) 0

private theorem cuGroupMask_lt_and_testBit (ags : List ℕ) (G : AgentGroup)
    (hG : ∀ a ∈ G.toList, a ∈ ags) :
    cuGroupMask ags G < 2 ^ ags.length ∧
    ∀ j : ℕ, (cuGroupMask ags G).testBit j = true ↔ ∃ a ∈ G.toList, ags.idxOf a = j := by
  unfold cuGroupMask
  suffices h : ∀ (l : List ℕ) (init : ℕ),
      (∀ a ∈ l, a ∈ ags) → init < 2 ^ ags.length →
      (l.foldl (fun acc a => acc ||| (1 <<< ags.idxOf a)) init < 2 ^ ags.length ∧
       ∀ j, (l.foldl (fun acc a => acc ||| (1 <<< ags.idxOf a)) init).testBit j = true ↔
         init.testBit j = true ∨ ∃ a ∈ l, ags.idxOf a = j) by
    have h0 := h G.toList 0 hG (Nat.two_pow_pos ags.length)
    exact ⟨h0.1, fun j => by simpa [Nat.zero_testBit] using h0.2 j⟩
  intro l
  induction l with
  | nil => intro init _ hlt; simp [hlt]
  | cons a rest ih =>
    intro init hall hlt
    have ha : a ∈ ags := hall a (List.mem_cons_self ..)
    have hidx : ags.idxOf a < ags.length := List.idxOf_lt_length_iff.mpr ha
    have hpow : (1 <<< ags.idxOf a) < 2 ^ ags.length := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hidx
    have hor : (init ||| (1 <<< ags.idxOf a)) < 2 ^ ags.length := Nat.or_lt_two_pow hlt hpow
    have hrec := ih _ (fun b hb => hall b (List.mem_cons_of_mem _ hb)) hor
    refine ⟨hrec.1, fun j => ?_⟩
    rw [List.foldl_cons, hrec.2 j, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨b, hb, hbj⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, Or.inl rfl, h2⟩
      · exact Or.inr ⟨b, Or.inr hb, hbj⟩
    · rintro (h1 | ⟨b, rfl | hb, hbj⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr hbj)
      · exact Or.inr ⟨b, hb, hbj⟩

private def cuTail {W : Type} (w : W) (σ : List (W × AgentGroup × Bool)) : W :=
  match σ.getLast? with
  | none => w
  | some p => p.1

private theorem cuTail_append_singleton {W : Type} (w : W) (σ : List (W × AgentGroup × Bool))
    (p : W × AgentGroup × Bool) : cuTail w (σ ++ [p]) = p.1 := by
  simp [cuTail]

/-- Lemma `lem:sat-toCA` / `lem:CDEF-CU` (1) (`main.tex:1718-1815`):
for every `L_CDEFU`-formula `φ`, `φ` is satisfiable iff `rwToCU φ` is satisfiable. -/
theorem lem_sat_toCU {φ : Formula} (hlang : φ.inLang LangMask.LCDEFU = true) :
    Satisfiable φ ↔ Satisfiable (rwToCU φ) := by
  set c := φ.freshAgent
  set ags := φ.agentsList
  set grps := φ.groupsList
  have hmem_sing : ∀ a ∈ ags, (a, []) ∈ grps := fun a ha =>
    List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  constructor
  · -- Left to right
    rintro ⟨W, M, w, hφ⟩
    let M' : WeightedModel W :=
      { nonempty := M.nonempty
        E := fun u v =>
          {s | (∃ a ∈ ags, s = desigAgent c grps 0 (a, []) ∧ M.C a ⊆ M.E u v) ∨
               (∃ G ∈ grps, s = desigAgent c grps 1 G ∧ M.groupUnionCap G ⊆ M.E u v) ∨
               (∃ G ∈ grps, s = desigAgent c grps 2 G ∧ ∃ a ∈ G.toList, M.C a ⊆ M.E u v) ∨
               (∃ G ∈ grps, s = desigAgent c grps 3 G ∧ M.groupInterCap G ⊆ M.E u v)}
        C := fun x => {x}
        val := M.val
        positivity := fun u v hEq => by
          exfalso
          have h0 : (0 : ℕ) ∈ _ := hEq.symm ▸ Set.mem_univ 0
          rcases h0 with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;>
            (simp only [desigAgent_def] at h; omega)
        symmetry := fun u v => by
          ext s; simp only [Set.mem_ofPred_eq, M.symmetry u v] }
    have hE0 : ∀ a ∈ ags, ∀ u v,
        M'.C (desigAgent c grps 0 (a, [])) ⊆ M'.E u v ↔ M.C a ⊆ M.E u v := fun a ha u v => by
      simp only [M', Set.singleton_subset_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨a', ha', heq, hsub⟩ | ⟨G, hG, heq, _⟩ | ⟨G, hG, heq, _⟩ | ⟨G, hG, heq, _⟩)
        · have hpair := (desigAgent_inj_cu (by omega) (by omega)
            (hmem_sing a ha) (hmem_sing a' ha') heq).2
          have hae : a = a' := congrArg Prod.fst hpair
          rwa [hae]
        · exact absurd (desigAgent_inj_cu (by omega) (by omega)
            (hmem_sing a ha) hG heq).1 (by omega)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega)
            (hmem_sing a ha) hG heq).1 (by omega)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega)
            (hmem_sing a ha) hG heq).1 (by omega)
      · intro hsub; exact Or.inl ⟨a, ha, rfl, hsub⟩
    have hE1 : ∀ G ∈ grps, ∀ u v,
        M'.C (desigAgent c grps 1 G) ⊆ M'.E u v ↔ M.groupUnionCap G ⊆ M.E u v := fun G hG u v => by
      simp only [M', Set.singleton_subset_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨a', ha', heq, _⟩ | ⟨G', hG', heq, hsub⟩ | ⟨G', hG', heq, _⟩ | ⟨G', hG', heq, _⟩)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega)
            hG (hmem_sing a' ha') heq).1 (by omega)
        · have hEq := (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).2
          rwa [hEq]
        · exact absurd (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).1 (by omega)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).1 (by omega)
      · intro hsub; exact Or.inr (Or.inl ⟨G, hG, rfl, hsub⟩)
    have hE2 : ∀ G ∈ grps, ∀ u v,
        M'.C (desigAgent c grps 2 G) ⊆ M'.E u v ↔ ∃ a ∈ G.toList, M.C a ⊆ M.E u v :=
      fun G hG u v => by
      simp only [M', Set.singleton_subset_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨a', ha', heq, _⟩ | ⟨G', hG', heq, _⟩ | ⟨G', hG', heq, hsub⟩ | ⟨G', hG', heq, _⟩)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega)
            hG (hmem_sing a' ha') heq).1 (by omega)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).1 (by omega)
        · have hEq := (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).2
          rwa [hEq]
        · exact absurd (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).1 (by omega)
      · intro hsub; exact Or.inr (Or.inr (Or.inl ⟨G, hG, rfl, hsub⟩))
    have hE3 : ∀ G ∈ grps, ∀ u v,
        M'.C (desigAgent c grps 3 G) ⊆ M'.E u v ↔ M.groupInterCap G ⊆ M.E u v := fun G hG u v => by
      simp only [M', Set.singleton_subset_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨a', ha', heq, _⟩ | ⟨G', hG', heq, _⟩ | ⟨G', hG', heq, _⟩ | ⟨G', hG', heq, hsub⟩)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega)
            hG (hmem_sing a' ha') heq).1 (by omega)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).1 (by omega)
        · exact absurd (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).1 (by omega)
        · have hEq := (desigAgent_inj_cu (by omega) (by omega) hG hG' heq).2
          rwa [hEq]
      · intro hsub; exact Or.inr (Or.inr (Or.inr ⟨G, hG, rfl, hsub⟩))
    have hGPath : ∀ G ∈ grps, ∀ u v, M'.GPath (desigGroup c grps G) u v ↔ M.GPath G u v := by
      intro G hG u v
      have hstep : ∀ x y, M'.gStep (desigGroup c grps G) x y ↔ M.gStep G x y := fun x y => by
        simp only [WeightedModel.gStep_def, desigGroup_toList, List.mem_map]
        constructor
        · rintro ⟨b, ⟨a, haG, rfl⟩, hsub⟩
          have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
          exact ⟨a, haG, (hE0 a ha x y).mp hsub⟩
        · rintro ⟨a, haG, hsub⟩
          have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
          exact ⟨desigAgent c grps 0 (a, []), ⟨a, haG, rfl⟩, (hE0 a ha x y).mpr hsub⟩
      constructor
      · intro h; exact h.lift id fun x y hxy => (hstep x y).mp hxy
      · intro h; exact h.lift id fun x y hxy => (hstep x y).mpr hxy
    have htrans : ∀ ψ : Formula, ψ.inLang LangMask.LCDEFU = true →
        (∀ a ∈ ψ.agentsList, a ∈ ags) → (∀ G ∈ ψ.explicitGroups, G ∈ grps) →
        ∀ u : W, Models M u ψ ↔ Models M' u (rwToCU234 c grps ψ) := by
      intro ψ
      induction ψ with
      | atom _ => intro _ _ _ _; rfl
      | neg χ ih =>
        intro hl ha hg u
        have hl' : χ.inLang LangMask.LCDEFU = true := by simpa using hl
        exact not_congr (ih hl' (fun a h => ha a (by simpa [Formula.agentsList_def,
          tokenAgents_neg] using h)) (fun G h => hg G (by simpa using h)) u)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hl ha hg u
        simp only [Formula.inLang_imp, Bool.and_eq_true] at hl
        have ha1 : ∀ a ∈ χ₁.agentsList, a ∈ ags := fun a h => ha a (by
          simp only [Formula.agentsList_def, Formula.tokens_imp, List.flatMap_cons,
            List.flatMap_append, tokenAgents_imp, List.nil_append, List.mem_append]
          exact Or.inl h)
        have ha2 : ∀ a ∈ χ₂.agentsList, a ∈ ags := fun a h => ha a (by
          simp only [Formula.agentsList_def, Formula.tokens_imp, List.flatMap_cons,
            List.flatMap_append, tokenAgents_imp, List.nil_append, List.mem_append]
          exact Or.inr h)
        have hg1 : ∀ G ∈ χ₁.explicitGroups, G ∈ grps := fun G h =>
          hg G (by simp [h])
        have hg2 : ∀ G ∈ χ₂.explicitGroups, G ∈ grps := fun G h =>
          hg G (by simp [h])
        exact imp_congr (ih₁ hl.1 ha1 hg1 u) (ih₂ hl.2 ha2 hg2 u)
      | know a χ ih =>
        intro hl ha hg u
        have haMem : a ∈ ags := ha a (by simp [Formula.agentsList_def])
        have hl' : χ.inLang LangMask.LCDEFU = true := by simpa using hl
        have ha' : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb => ha b (by
          simp only [Formula.agentsList_def, Formula.tokens_know, List.flatMap_cons,
            tokenAgents_know, List.mem_append]
          exact Or.inr hb)
        have hg' : ∀ G ∈ χ.explicitGroups, G ∈ grps := fun G hG =>
          hg G (by simpa using hG)
        simp only [rwToCU234, Models_know]
        exact forall_congr' fun v => imp_congr (hE0 a haMem u v).symm (ih hl' ha' hg' v)
      | distrib G χ ih =>
        intro hl ha hg u
        have hG : G ∈ grps := hg G (by simp)
        have hl' : χ.inLang LangMask.LCDEFU = true := by
          simpa [LangMask.LCDEFU_def] using hl
        have ha' : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb => ha b (by
          simp only [Formula.agentsList_def, Formula.tokens_distrib, List.flatMap_cons,
            tokenAgents_distrib, List.mem_append]
          exact Or.inr hb)
        have hg' : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hg H (by simp [hH])
        simp only [rwToCU234, Models_distrib]
        exact forall_congr' fun v => imp_congr (hE1 G hG u v).symm (ih hl' ha' hg' v)
      | every G χ ih =>
        intro hl ha hg u
        have hG : G ∈ grps := hg G (by simp)
        have hl' : χ.inLang LangMask.LCDEFU = true := by
          simpa [LangMask.LCDEFU_def] using hl
        have ha' : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb => ha b (by
          simp only [Formula.agentsList_def, Formula.tokens_every, List.flatMap_cons,
            tokenAgents_every, List.mem_append]
          exact Or.inr hb)
        have hg' : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hg H (by simp [hH])
        simp only [rwToCU234, Models_every]
        constructor
        · intro hE v hsub
          rcases (hE2 G hG u v).mp hsub with ⟨a, haG, hCa⟩
          exact (ih hl' ha' hg' v).mp (hE a haG v hCa)
        · intro hK a haG v hCa
          exact (ih hl' ha' hg' v).mpr (hK v ((hE2 G hG u v).mpr ⟨a, haG, hCa⟩))
      | field G χ ih =>
        intro hl ha hg u
        have hG : G ∈ grps := hg G (by simp)
        have hl' : χ.inLang LangMask.LCDEFU = true := by
          simpa [LangMask.LCDEFU_def] using hl
        have ha' : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb => ha b (by
          simp only [Formula.agentsList_def, Formula.tokens_field, List.flatMap_cons,
            tokenAgents_field, List.mem_append]
          exact Or.inr hb)
        have hg' : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hg H (by simp [hH])
        simp only [rwToCU234, Models_field]
        exact forall_congr' fun v => imp_congr (hE3 G hG u v).symm (ih hl' ha' hg' v)
      | common G χ ih =>
        intro hl ha hg u
        have hG : G ∈ grps := hg G (by simp)
        have hl' : χ.inLang LangMask.LCDEFU = true := by
          simpa [LangMask.LCDEFU_def] using hl
        have ha' : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb => ha b (by
          simp only [Formula.agentsList_def, Formula.tokens_common, List.flatMap_cons,
            tokenAgents_common, List.mem_append]
          exact Or.inr hb)
        have hg' : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hg H (by simp [hH])
        simp only [rwToCU234, Models_common]
        exact forall_congr' fun v => imp_congr (hGPath G hG u v).symm (ih hl' ha' hg' v)
      | univ χ ih =>
        intro hl ha hg u
        have hl' : χ.inLang LangMask.LCDEFU = true := by
          simpa [LangMask.LCDEFU_def] using hl
        have ha' : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb =>
          ha b (by simpa [Formula.agentsList_def] using hb)
        have hg' : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hg H (by simpa using hH)
        simp only [rwToCU234, Models_univ]
        exact forall_congr' fun v => ih hl' ha' hg' v
      | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
      | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
        intro hl; simp [LangMask.LCDEFU_def] at hl
    have hcl0_ag : ∀ ψ ∈ φ.closure, ∀ a ∈ ψ.agentsList, a ∈ ags := by
      intro ψ hψ a ha
      simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap,
        List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | ⟨χ, hχ, rfl | rfl⟩
      · simp [Formula.top_def, Formula.bot_def, Formula.agentsList_def] at ha
      · simp [Formula.bot_def, Formula.agentsList_def] at ha
      · exact Formula.agentsList_subformula_subset hχ a ha
      · exact Formula.agentsList_subformula_subset hχ a
          (by simpa [Formula.agentsList_def] using ha)
    have hcl0_grp : ∀ ψ ∈ φ.closure, ∀ H ∈ ψ.explicitGroups, H ∈ grps := by
      intro ψ hψ H hH
      simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap,
        List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | ⟨χ, hχ, rfl | rfl⟩
      · simp [Formula.top_def, Formula.bot_def] at hH
      · simp [Formula.bot_def] at hH
      · exact List.mem_append_left _ (Formula.explicitGroups_subformula_subset hχ H hH)
      · exact List.mem_append_left _ (Formula.explicitGroups_subformula_subset hχ H
          (by simpa using hH))
    have hcl_ag : ∀ ψ ∈ clExtCU φ, ∀ a ∈ ψ.agentsList, a ∈ ags := by
      intro ψ hψ a ha
      simp only [clExtCU, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
      rcases hψ with h1 | ⟨χ, hχ, G, hG, rfl⟩
      · exact hcl0_ag ψ h1 a ha
      · simp only [Formula.agentsList_def, Formula.tokens_common, List.flatMap_cons,
          tokenAgents_common, List.mem_append] at ha
        rcases ha with haG | haχ
        · exact Formula.group_agents_subset_agentsList hG a haG
        · exact hcl0_ag χ hχ a haχ
    have hcl_grp : ∀ ψ ∈ clExtCU φ, ∀ H ∈ ψ.explicitGroups, H ∈ grps := by
      intro ψ hψ H hH
      simp only [clExtCU, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
      rcases hψ with h1 | ⟨χ, hχ, G, hG, rfl⟩
      · exact hcl0_grp ψ h1 H hH
      · simp only [Formula.explicitGroups_common, List.mem_cons] at hH
        rcases hH with rfl | hHχ
        · exact hG
        · exact hcl0_grp χ hχ H hHχ
    have hcl_lang : ∀ ψ ∈ clExtCU φ, ψ.inLang LangMask.LCDEFU = true := by
      intro ψ hψ
      simp only [clExtCU, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
      rcases hψ with h1 | ⟨χ, hχ, _, _, rfl⟩
      · exact Formula.inLang_of_mem_closure hlang h1
      · simp only [Formula.inLang_common, Formula.inLang_of_mem_closure hlang hχ]
        simp [LangMask.LCDEFU_def]
    have hmu_ag : ∀ χ ∈ muToCU φ, ∀ a ∈ χ.agentsList, a ∈ ags := by
      have hand_ag : ∀ f g : Formula, (∀ a ∈ f.agentsList, a ∈ ags) →
          (∀ a ∈ g.agentsList, a ∈ ags) → ∀ a ∈ (f.and g).agentsList, a ∈ ags := by
        intro f g hf hg a ha
        simp only [Formula.and_def, Formula.agentsList_def, Formula.tokens_neg, Formula.tokens_imp,
          List.flatMap_cons, List.flatMap_append, tokenAgents_neg, tokenAgents_imp,
          List.nil_append, List.mem_append] at ha
        exact ha.elim (hf a) (hg a)
      have hiff_ag : ∀ f g : Formula, (∀ a ∈ f.agentsList, a ∈ ags) →
          (∀ a ∈ g.agentsList, a ∈ ags) → ∀ a ∈ (f.iff g).agentsList, a ∈ ags := by
        intro f g hf hg a ha
        have himp : ∀ x y : Formula, (∀ b ∈ x.agentsList, b ∈ ags) →
            (∀ b ∈ y.agentsList, b ∈ ags) → ∀ b ∈ (Formula.imp x y).agentsList, b ∈ ags := by
          intro x y hx hy b hb
          simp only [Formula.agentsList_def, Formula.tokens_imp, List.flatMap_cons,
            List.flatMap_append, tokenAgents_imp, List.nil_append, List.mem_append] at hb
          exact hb.elim (hx b) (hy b)
        exact hand_ag _ _ (himp f g hf hg) (himp g f hg hf) a ha
      have hbig_ag : ∀ fs : List Formula, (∀ f ∈ fs, ∀ a ∈ f.agentsList, a ∈ ags) →
          ∀ a ∈ (Formula.bigAnd fs).agentsList, a ∈ ags := by
        intro fs
        induction fs with
        | nil => intro _ a ha; simp [Formula.top_def, Formula.bot_def, Formula.agentsList_def] at ha
        | cons f fs ih =>
          intro hall
          cases fs with
          | nil => exact hall f (List.mem_cons_self ..)
          | cons g rest =>
            exact hand_ag f _ (hall f (List.mem_cons_self ..))
              (ih fun x hx => hall x (List.mem_cons_of_mem _ hx))
      intro χ hχ
      unfold muToCU at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
      rcases hχ with ((((((⟨ψ, hψ, G, hG, a, haG, rfl⟩ | ⟨ψ, hψ, G, hG, a, haG, rfl⟩) |
          ⟨ψ, hψ, G, hG, H, ⟨hH, _⟩, rfl⟩) | ⟨ψ, hψ, G, hG, H, ⟨hH, _⟩, rfl⟩) |
          ⟨ψ, hψ, I, hI, J, ⟨hJ, _⟩, rfl⟩) | ⟨ψ, hψ, I, hI, rfl⟩) | ⟨ψ, hψ, a, ha, rfl⟩)
      · intro b hb
        simp only [Formula.agentsList_def, Formula.tokens_imp, Formula.tokens_field,
          Formula.tokens_know, List.flatMap_cons, List.flatMap_append, tokenAgents_imp,
          tokenAgents_field, tokenAgents_know, List.nil_append, List.mem_append,
          List.mem_singleton] at hb
        rcases hb with (hbG | hbψ) | (rfl | hbψ)
        · exact Formula.group_agents_subset_agentsList hG b hbG
        · exact hcl_ag ψ hψ b hbψ
        · exact Formula.group_agents_subset_agentsList hG _ haG
        · exact hcl_ag ψ hψ b hbψ
      · intro b hb
        simp only [Formula.agentsList_def, Formula.tokens_imp, Formula.tokens_know,
          Formula.tokens_distrib, List.flatMap_cons, List.flatMap_append, tokenAgents_imp,
          tokenAgents_know, tokenAgents_distrib, List.nil_append, List.mem_append,
          List.mem_singleton] at hb
        rcases hb with (rfl | hbψ) | (hbG | hbψ)
        · exact Formula.group_agents_subset_agentsList hG _ haG
        · exact hcl_ag ψ hψ b hbψ
        · exact Formula.group_agents_subset_agentsList hG b hbG
        · exact hcl_ag ψ hψ b hbψ
      · intro b hb
        simp only [Formula.agentsList_def, Formula.tokens_imp, Formula.tokens_field,
          List.flatMap_cons, List.flatMap_append, tokenAgents_imp, tokenAgents_field,
          List.nil_append, List.mem_append] at hb
        rcases hb with (hbH | hbψ) | (hbG | hbψ)
        · exact Formula.group_agents_subset_agentsList hH b hbH
        · exact hcl_ag ψ hψ b hbψ
        · exact Formula.group_agents_subset_agentsList hG b hbG
        · exact hcl_ag ψ hψ b hbψ
      · intro b hb
        simp only [Formula.agentsList_def, Formula.tokens_imp, Formula.tokens_distrib,
          List.flatMap_cons, List.flatMap_append, tokenAgents_imp, tokenAgents_distrib,
          List.nil_append, List.mem_append] at hb
        rcases hb with (hbG | hbψ) | (hbH | hbψ)
        · exact Formula.group_agents_subset_agentsList hG b hbG
        · exact hcl_ag ψ hψ b hbψ
        · exact Formula.group_agents_subset_agentsList hH b hbH
        · exact hcl_ag ψ hψ b hbψ
      · intro b hb
        simp only [Formula.agentsList_def, Formula.tokens_imp, Formula.tokens_field,
          Formula.tokens_distrib, List.flatMap_cons, List.flatMap_append, tokenAgents_imp,
          tokenAgents_field, tokenAgents_distrib, List.nil_append, List.mem_append] at hb
        rcases hb with (hbI | hbψ) | (hbJ | hbψ)
        · exact Formula.group_agents_subset_agentsList hI b hbI
        · exact hcl_ag ψ hψ b hbψ
        · exact Formula.group_agents_subset_agentsList hJ b hbJ
        · exact hcl_ag ψ hψ b hbψ
      · refine hiff_ag _ _ (fun b hb => ?_) (hbig_ag _ fun f hf => ?_)
        · simp only [Formula.agentsList_def, Formula.tokens_every, List.flatMap_cons,
            tokenAgents_every, List.mem_append] at hb
          exact hb.elim (Formula.group_agents_subset_agentsList hI b) (hcl_ag ψ hψ b)
        · rcases List.mem_map.mp hf with ⟨c', hc'I, rfl⟩
          intro b hb
          simp only [Formula.agentsList_def, Formula.tokens_know, List.flatMap_cons,
            tokenAgents_know, List.mem_append, List.mem_singleton] at hb
          exact hb.elim (fun heq => heq ▸ Formula.group_agents_subset_agentsList hI c' hc'I)
            (hcl_ag ψ hψ b)
      · have hKa : ∀ b ∈ (Formula.know a ψ).agentsList, b ∈ ags := fun b hb => by
          simp only [Formula.agentsList_def, Formula.tokens_know, List.flatMap_cons,
            tokenAgents_know, List.mem_append, List.mem_singleton] at hb
          exact hb.elim (fun heq => heq ▸ ha) (hcl_ag ψ hψ b)
        have hSing : ∀ b ∈ (Formula.distrib (a, []) ψ).agentsList, b ∈ ags := fun b hb => by
          simp only [Formula.agentsList_def, Formula.tokens_distrib, List.flatMap_cons,
            tokenAgents_distrib, List.mem_append, List.mem_singleton] at hb
          exact hb.elim (fun heq => heq ▸ ha) (hcl_ag ψ hψ b)
        exact hand_ag _ _ (hiff_ag _ _ hSing hKa)
          (hand_ag _ _ (hiff_ag _ _ hSing hKa) (hiff_ag _ _ hSing hKa))
    have hmu_grp : ∀ χ ∈ muToCU φ, ∀ H ∈ χ.explicitGroups, H ∈ grps := by
      have hand_g : ∀ f g : Formula, (∀ H ∈ f.explicitGroups, H ∈ grps) →
          (∀ H ∈ g.explicitGroups, H ∈ grps) → ∀ H ∈ (f.and g).explicitGroups, H ∈ grps := by
        intro f g hf hg H hH
        simp only [Formula.and_def, Formula.explicitGroups_neg, Formula.explicitGroups_imp,
          List.mem_append] at hH
        exact hH.elim (hf H) (hg H)
      have hiff_g : ∀ f g : Formula, (∀ H ∈ f.explicitGroups, H ∈ grps) →
          (∀ H ∈ g.explicitGroups, H ∈ grps) → ∀ H ∈ (f.iff g).explicitGroups, H ∈ grps := by
        intro f g hf hg H hH
        simp only [Formula.iff_def, Formula.and_def, Formula.explicitGroups_neg,
          Formula.explicitGroups_imp, List.mem_append] at hH
        rcases hH with (h1 | h2) | (h1 | h2)
        · exact hf H h1
        · exact hg H h2
        · exact hg H h1
        · exact hf H h2
      have hbig_g : ∀ fs : List Formula, (∀ f ∈ fs, ∀ H ∈ f.explicitGroups, H ∈ grps) →
          ∀ H ∈ (Formula.bigAnd fs).explicitGroups, H ∈ grps := by
        intro fs
        induction fs with
        | nil => intro _ H hH; simp [Formula.top_def, Formula.bot_def] at hH
        | cons f fs ih =>
          intro hall
          cases fs with
          | nil => exact hall f (List.mem_cons_self ..)
          | cons g rest =>
            exact hand_g f _ (hall f (List.mem_cons_self ..))
              (ih fun x hx => hall x (List.mem_cons_of_mem _ hx))
      intro χ hχ
      unfold muToCU at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
      rcases hχ with ((((((⟨ψ, hψ, G, hG, a, _, rfl⟩ | ⟨ψ, hψ, G, hG, a, _, rfl⟩) |
          ⟨ψ, hψ, G, hG, H, ⟨hH, _⟩, rfl⟩) | ⟨ψ, hψ, G, hG, H, ⟨hH, _⟩, rfl⟩) |
          ⟨ψ, hψ, I, hI, J, ⟨hJ, _⟩, rfl⟩) | ⟨ψ, hψ, I, hI, rfl⟩) | ⟨ψ, hψ, a, ha, rfl⟩)
      · intro K hK
        simp only [Formula.explicitGroups_imp, Formula.explicitGroups_field,
          Formula.explicitGroups_know, List.mem_append, List.mem_cons] at hK
        rcases hK with (rfl | h1) | h2
        · exact hG
        · exact hcl_grp ψ hψ K h1
        · exact hcl_grp ψ hψ K h2
      · intro K hK
        simp only [Formula.explicitGroups_imp, Formula.explicitGroups_know,
          Formula.explicitGroups_distrib, List.mem_append, List.mem_cons] at hK
        rcases hK with h1 | (rfl | h2)
        · exact hcl_grp ψ hψ K h1
        · exact hG
        · exact hcl_grp ψ hψ K h2
      · intro K hK
        simp only [Formula.explicitGroups_imp, Formula.explicitGroups_field,
          List.mem_append, List.mem_cons] at hK
        rcases hK with (rfl | h1) | (rfl | h2)
        · exact hH
        · exact hcl_grp ψ hψ K h1
        · exact hG
        · exact hcl_grp ψ hψ K h2
      · intro K hK
        simp only [Formula.explicitGroups_imp, Formula.explicitGroups_distrib,
          List.mem_append, List.mem_cons] at hK
        rcases hK with (rfl | h1) | (rfl | h2)
        · exact hG
        · exact hcl_grp ψ hψ K h1
        · exact hH
        · exact hcl_grp ψ hψ K h2
      · intro K hK
        simp only [Formula.explicitGroups_imp, Formula.explicitGroups_field,
          Formula.explicitGroups_distrib, List.mem_append, List.mem_cons] at hK
        rcases hK with (rfl | h1) | (rfl | h2)
        · exact hI
        · exact hcl_grp ψ hψ K h1
        · exact hJ
        · exact hcl_grp ψ hψ K h2
      · refine hiff_g _ _ (fun K hK => ?_) (hbig_g _ fun f hf => ?_)
        · simp only [Formula.explicitGroups_every, List.mem_cons] at hK
          exact hK.elim (fun heq => heq ▸ hI) (hcl_grp ψ hψ K)
        · rcases List.mem_map.mp hf with ⟨_, _, rfl⟩
          intro K hK; exact hcl_grp ψ hψ K hK
      · have hSing : ∀ K ∈ (Formula.distrib (a, []) ψ).explicitGroups, K ∈ grps := fun K hK => by
          simp only [Formula.explicitGroups_distrib, List.mem_cons] at hK
          exact hK.elim (fun heq => heq ▸ hmem_sing a ha) (hcl_grp ψ hψ K)
        exact hand_g _ _ (hiff_g _ _ hSing (hcl_grp ψ hψ))
          (hand_g _ _ (hiff_g _ _ hSing (hcl_grp ψ hψ)) (hiff_g _ _ hSing (hcl_grp ψ hψ)))
    have hmu_lang : ∀ χ ∈ muToCU φ, χ.inLang LangMask.LCDEFU = true := by
      intro χ hχ
      unfold muToCU at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
      rcases hχ with ((((((⟨ψ, hψ, _, _, _, _, rfl⟩ | ⟨ψ, hψ, _, _, _, _, rfl⟩) |
          ⟨ψ, hψ, _, _, _, _, rfl⟩) | ⟨ψ, hψ, _, _, _, _, rfl⟩) |
          ⟨ψ, hψ, _, _, _, _, rfl⟩) | ⟨ψ, hψ, I, _, rfl⟩) | ⟨ψ, hψ, _, _, rfl⟩)
      · simp only [Formula.inLang_imp, Formula.inLang_field, Formula.inLang_know, hcl_lang ψ hψ]
        simp [LangMask.LCDEFU_def]
      · simp only [Formula.inLang_imp, Formula.inLang_know, Formula.inLang_distrib, hcl_lang ψ hψ]
        simp [LangMask.LCDEFU_def]
      · simp only [Formula.inLang_imp, Formula.inLang_field, hcl_lang ψ hψ]
        simp [LangMask.LCDEFU_def]
      · simp only [Formula.inLang_imp, Formula.inLang_distrib, hcl_lang ψ hψ]
        simp [LangMask.LCDEFU_def]
      · simp only [Formula.inLang_imp, Formula.inLang_field, Formula.inLang_distrib, hcl_lang ψ hψ]
        simp [LangMask.LCDEFU_def]
      · have hba : (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)).inLang
            LangMask.LCDEFU = true := Formula.inLang_bigAnd fun f hf => by
          rcases List.mem_map.mp hf with ⟨_, _, rfl⟩; simp [hcl_lang ψ hψ]
        simp only [Formula.iff_def, Formula.and_def, Formula.inLang_neg, Formula.inLang_imp,
          Formula.inLang_every, hcl_lang ψ hψ, hba]
        simp [LangMask.LCDEFU_def]
      · simp only [Formula.iff_def, Formula.and_def, Formula.inLang_neg, Formula.inLang_imp,
          Formula.inLang_distrib, Formula.inLang_every, Formula.inLang_field, Formula.inLang_know,
          hcl_lang ψ hψ]
        simp [LangMask.LCDEFU_def]
    refine ⟨W, M', w, ?_⟩
    rw [rwToCU, rwToCU1, rwToCU234_and, models_and]
    refine ⟨(htrans φ hlang (fun _ h => h) (fun G hG => List.mem_append_left _ hG) w).mp hφ, ?_⟩
    simp only [rwToCU234, Models_univ, rwToCU234_bigAnd, models_bigAnd]
    intro u f hf
    rcases List.mem_map.mp hf with ⟨χ, hχ, rfl⟩
    exact (htrans χ (hmu_lang χ hχ) (hmu_ag χ hχ) (hmu_grp χ hχ) u).mp (models_muToCU M u φ χ hχ)
  · -- Right to left: tree unravelling on `W₁ = List (W × AgentGroup × Bool)`
    rintro ⟨W, M, w, hsat⟩
    rw [rwToCU, rwToCU1, rwToCU234_and, models_and] at hsat
    obtain ⟨hφw, hmuUniv⟩ := hsat
    have hmuAt : ∀ (u : W) (χ : Formula), χ ∈ muToCU φ → Models M u (rwToCU234 c grps χ) := by
      intro u χ hχ
      have hu := hmuUniv u
      rw [rwToCU234_bigAnd, models_bigAnd] at hu
      exact hu _ (List.mem_map.mpr ⟨χ, hχ, rfl⟩)
    let W₁ := List (W × AgentGroup × Bool)
    let plusRel (G : AgentGroup) (σ σ' : W₁) : Prop :=
      (σ = σ' ++ [(cuTail w σ, G, true)] ∨ σ' = σ ++ [(cuTail w σ', G, true)]) ∧
      ∀ θ ∈ clExtCU φ,
        (Models M (cuTail w σ) (.know (desigAgent c grps 1 G) (rwToCU234 c grps θ)) →
          Models M (cuTail w σ') (rwToCU234 c grps θ)) ∧
        (Models M (cuTail w σ') (.know (desigAgent c grps 1 G) (rwToCU234 c grps θ)) →
          Models M (cuTail w σ) (rwToCU234 c grps θ))
    let minusRel (G : AgentGroup) (σ σ' : W₁) : Prop :=
      (σ = σ' ++ [(cuTail w σ, G, false)] ∨ σ' = σ ++ [(cuTail w σ', G, false)]) ∧
      ∀ θ ∈ clExtCU φ,
        (Models M (cuTail w σ) (.know (desigAgent c grps 3 G) (rwToCU234 c grps θ)) →
          Models M (cuTail w σ') (rwToCU234 c grps θ)) ∧
        (Models M (cuTail w σ') (.know (desigAgent c grps 3 G) (rwToCU234 c grps θ)) →
          Models M (cuTail w σ) (rwToCU234 c grps θ))
    let M' : WeightedModel W₁ :=
      { nonempty := ⟨[]⟩
        E := fun σ σ' =>
          {mask | mask < 2 ^ ags.length ∧
            ((∃ G ∈ grps, plusRel G σ σ' ∧
                ∃ b ∈ G.toList, mask.testBit (ags.idxOf b) = true) ∨
             (∃ G ∈ grps, minusRel G σ σ' ∧
                ∀ b ∈ G.toList, mask.testBit (ags.idxOf b) = true))}
        C := fun a =>
          {mask | mask < 2 ^ ags.length ∧ a ∈ ags ∧ mask.testBit (ags.idxOf a) = true}
        val := fun σ => M.val (cuTail w σ)
        positivity := fun σ σ' hEq => by
          exfalso
          have hbig : 2 ^ ags.length ∈ _ := hEq.symm ▸ Set.mem_univ (2 ^ ags.length)
          exact Nat.lt_irrefl _ hbig.1
        symmetry := fun σ σ' => by
          ext mask
          simp only [Set.mem_ofPred_eq]
          have hps : ∀ G, plusRel G σ σ' ↔ plusRel G σ' σ := fun G => by
            simp only [plusRel]; constructor <;>
              (rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun θ hθ => (h2 θ hθ).symm⟩)
          have hms : ∀ G, minusRel G σ σ' ↔ minusRel G σ' σ := fun G => by
            simp only [minusRel]; constructor <;>
              (rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun θ hθ => (h2 θ hθ).symm⟩)
          simp only [hps, hms] }
    have hstep_uniq : ∀ {σ σ' : W₁} {G₁ G₂ : AgentGroup} {b₁ b₂ : Bool},
        (σ = σ' ++ [(cuTail w σ, G₁, b₁)] ∨ σ' = σ ++ [(cuTail w σ', G₁, b₁)]) →
        (σ = σ' ++ [(cuTail w σ, G₂, b₂)] ∨ σ' = σ ++ [(cuTail w σ', G₂, b₂)]) →
        G₁ = G₂ ∧ b₁ = b₂ := by
      intro σ σ' G₁ G₂ b₁ b₂ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have heq := List.append_inj_right' (h1.symm.trans h2) rfl
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        exact ⟨heq.1.2.1, heq.1.2.2⟩
      · have hlen1 : σ.length = σ'.length + 1 := by
          rw [h1, List.length_append, List.length_singleton]
        have hlen2 : σ'.length = σ.length + 1 := by
          rw [h2, List.length_append, List.length_singleton]
        omega
      · have hlen1 : σ'.length = σ.length + 1 := by
          rw [h1, List.length_append, List.length_singleton]
        have hlen2 : σ.length = σ'.length + 1 := by
          rw [h2, List.length_append, List.length_singleton]
        omega
      · have heq := List.append_inj_right' (h1.symm.trans h2) rfl
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        exact ⟨heq.1.2.1, heq.1.2.2⟩
    have hidx_inj : ∀ {a b : ℕ}, a ∈ ags → b ∈ ags → ags.idxOf a = ags.idxOf b → a = b := by
      intro a b ha hb hEq
      have h1 : ags[ags.idxOf a]'(List.idxOf_lt_length_iff.mpr ha) = a :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have h2 : ags[ags.idxOf b]'(List.idxOf_lt_length_iff.mpr hb) = b :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
      rw [← h1, ← h2]; congr 1
    have hsing_mem : ∀ a ∈ ags, (1 <<< ags.idxOf a) ∈ M'.C a := fun a ha => by
      have hidx : ags.idxOf a < ags.length := List.idxOf_lt_length_iff.mpr ha
      refine ⟨?_, ha, ?_⟩
      · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hidx
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
    have hsing_bit : ∀ {a b : ℕ}, a ∈ ags → b ∈ ags →
        ((1 <<< ags.idxOf a).testBit (ags.idxOf b) = true ↔ a = b) := fun {a b} ha hb => by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff]
      exact ⟨fun h => hidx_inj ha hb h, fun h => by rw [h]⟩
    have hK_step_fwd : ∀ (a : ℕ), a ∈ ags → ∀ (θ : Formula), θ ∈ clExtCU φ →
        ∀ (σ σ' : W₁), M'.C a ⊆ M'.E σ σ' →
        Models M (cuTail w σ) (.know (desigAgent c grps 0 (a, [])) (rwToCU234 c grps θ)) →
        Models M (cuTail w σ') (rwToCU234 c grps θ) := by
      intro a ha θ hθ σ σ' hsubE hK
      have hsm := hsubE (hsing_mem a ha)
      rcases hsm.2 with ⟨G, hG, ⟨_, hcond⟩, b, hbG, hbit⟩ | ⟨G, hG, ⟨_, hcond⟩, hallb⟩
      · have hba : a = b :=
          (hsing_bit ha (Formula.group_agents_subset_agentsList hG b hbG)).mp hbit
        subst hba
        have h1bMem : (Formula.know a θ).imp (.distrib G θ) ∈ muToCU φ := by
          unfold muToCU
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨θ, hθ, G, hG, a, hbG, rfl⟩)))))
        have h1b := hmuAt (cuTail w σ) _ h1bMem
        simp only [rwToCU234, Models_imp] at h1b
        exact (hcond θ hθ).1 (h1b hK)
      · have hGsub : groupSubset G (a, []) = true := by
          simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
            AgentGroup.toList_def, List.mem_singleton]
          intro b hbG
          exact ((hsing_bit ha (Formula.group_agents_subset_agentsList hG b hbG)).mp
            (hallb b hbG)).symm
        have h1gMem : ((Formula.distrib (a, []) θ).iff (.know a θ)).and
            (((Formula.every (a, []) θ).iff (.know a θ)).and
              ((Formula.field (a, []) θ).iff (.know a θ))) ∈ muToCU φ := by
          unfold muToCU
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨θ, hθ, a, ha, rfl⟩
        have h1g := hmuAt (cuTail w σ) _ h1gMem
        rw [rwToCU234_and, rwToCU234_and, rwToCU234_iff, rwToCU234_iff, rwToCU234_iff,
          models_and, models_and, models_iff, models_iff, models_iff] at h1g
        simp only [rwToCU234] at h1g
        have hFa : Models M (cuTail w σ) (.know (desigAgent c grps 3 (a, []))
            (rwToCU234 c grps θ)) := h1g.2.2.2 hK
        have h1cMem : (Formula.field (a, []) θ).imp (.field G θ) ∈ muToCU φ := by
          unfold muToCU
          simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨θ, hθ, G, hG, (a, []), ⟨hmem_sing a ha, hGsub⟩, rfl⟩))))
        have h1c := hmuAt (cuTail w σ) _ h1cMem
        simp only [rwToCU234, Models_imp] at h1c
        exact (hcond θ hθ).1 (h1c hFa)
    have hK_ext : ∀ (a : ℕ), a ∈ ags → ∀ (σ : W₁) (u : W),
        M.C (desigAgent c grps 0 (a, [])) ⊆ M.E (cuTail w σ) u →
        M'.C a ⊆ M'.E σ (σ ++ [(u, (a, []), true)]) := by
      intro a ha σ u hsubU mask hmask
      refine ⟨hmask.1, Or.inl ⟨(a, []), hmem_sing a ha, ⟨Or.inr ?_, ?_⟩,
        a, by simp [AgentGroup.toList_def], hmask.2.2⟩⟩
      · rw [cuTail_append_singleton]
      · intro θ hθ
        have h1gAt : ∀ (v : W),
            Models M v (.know (desigAgent c grps 1 (a, [])) (rwToCU234 c grps θ)) ↔
            Models M v (.know (desigAgent c grps 0 (a, [])) (rwToCU234 c grps θ)) := by
          intro v
          have hmem : ((Formula.distrib (a, []) θ).iff (.know a θ)).and
              (((Formula.every (a, []) θ).iff (.know a θ)).and
                ((Formula.field (a, []) θ).iff (.know a θ))) ∈ muToCU φ := by
            unfold muToCU; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
            exact Or.inr ⟨θ, hθ, a, ha, rfl⟩
          have h1g := hmuAt v _ hmem
          rw [rwToCU234_and, rwToCU234_and, rwToCU234_iff, rwToCU234_iff, rwToCU234_iff,
            models_and, models_and, models_iff, models_iff, models_iff] at h1g
          exact h1g.1
        rw [cuTail_append_singleton]
        exact ⟨fun hD => (h1gAt (cuTail w σ)).mp hD u hsubU,
          fun hD => (h1gAt u).mp hD (cuTail w σ) (by rwa [M.symmetry])⟩
    have htruth : ∀ ψ : Formula, ψ ∈ φ.subformulas →
        ∀ σ : W₁, Models M (cuTail w σ) (rwToCU234 c grps ψ) ↔ Models M' σ ψ := by
      intro ψ
      induction ψ with
      | atom _ => intro _ _; rfl
      | neg χ ih =>
        intro hsub σ
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        exact not_congr (ih hχ σ)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro hsub σ
        have h1 : χ₁ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ₁ (by simp [χ₁.mem_subformulas_self])
        have h2 : χ₂ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ₂ (by simp [χ₂.mem_subformulas_self])
        exact imp_congr (ih₁ h1 σ) (ih₂ h2 σ)
      | know a χ ih =>
        intro hsub σ
        have ha : a ∈ ags :=
          Formula.agentsList_subformula_subset hsub a (by simp [Formula.agentsList_def,
            tokenAgents_know])
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        have hχcl : χ ∈ clExtCU φ :=
          List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        simp only [rwToCU234, Models_know]
        constructor
        · intro hK σ' hsubE
          exact (ih hχ σ').mp (hK_step_fwd a ha χ hχcl σ σ' hsubE hK)
        · intro hM u hsubU
          let σ' := σ ++ [(u, (a, []), true)]
          have htail : cuTail w σ' = u := cuTail_append_singleton w σ _
          rw [← htail, ih hχ σ']
          exact hM σ' (hK_ext a ha σ u hsubU)
      | distrib G χ ih =>
        intro hsub σ
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        have hχcl : χ ∈ clExtCU φ :=
          List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        simp only [rwToCU234, Models_distrib]
        constructor
        · intro hD σ' hsubE
          have hG1a : G.1 ∈ ags :=
            Formula.group_agents_subset_agentsList hG G.1 (by simp [AgentGroup.toList_def])
          have hsm1 := hsubE ⟨G.1, by simp [AgentGroup.toList_def], hsing_mem G.1 hG1a⟩
          rcases hsm1.2 with ⟨G', hG', ⟨hstep, hcond⟩, _, _, _⟩ |
              ⟨G', hG', ⟨hstep, hcond⟩, _⟩
          · have hGsub : groupSubset G G' = true := by
              simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq]
              intro a haG
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              have hsma := hsubE ⟨a, haG, hsing_mem a ha⟩
              rcases hsma.2 with ⟨G'', hG'', ⟨hstep'', _⟩, b, hbG'', hbit⟩ |
                  ⟨_, _, ⟨hstep'', _⟩, _⟩
              · have hEq := (hstep_uniq hstep'' hstep).1; subst hEq
                have hba :=
                  (hsing_bit ha (Formula.group_agents_subset_agentsList hG'' b hbG'')).mp hbit
                rwa [hba]
              · exact absurd (hstep_uniq hstep'' hstep).2 (by decide)
            rw [← ih hχ σ']
            have h1dMem : (Formula.distrib G χ).imp (.distrib G' χ) ∈ muToCU φ := by
              unfold muToCU
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inr ⟨χ, hχcl, G, hG, G', ⟨hG', hGsub⟩, rfl⟩)))
            have h1d := hmuAt (cuTail w σ) _ h1dMem
            simp only [rwToCU234] at h1d
            exact (hcond χ hχcl).1 (h1d hD)
          · have hGa : ∀ a ∈ G.toList, a = G.1 := by
              intro a haG
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              have hsma := hsubE ⟨a, haG, hsing_mem a ha⟩
              rcases hsma.2 with ⟨_, _, ⟨hstep'', _⟩, _, _, _⟩ |
                  ⟨G'', hG'', ⟨hstep'', _⟩, hallb⟩
              · exact absurd (hstep_uniq hstep'' hstep).2 (by decide)
              · have hEq := (hstep_uniq hstep'' hstep).1; subst hEq
                have hG''1 :=
                  Formula.group_agents_subset_agentsList hG'' G''.1
                    (by simp [AgentGroup.toList_def])
                have h1a : a = G''.1 :=
                  (hsing_bit ha hG''1).mp (hallb G''.1 (by simp [AgentGroup.toList_def]))
                rcases hsm1.2 with ⟨_, _, ⟨hstep3, _⟩, _, _, _⟩ |
                    ⟨G3, hG3, ⟨hstep3, _⟩, hallb3⟩
                · exact absurd (hstep_uniq hstep3 hstep).2 (by decide)
                · have hEq3 := (hstep_uniq hstep3 hstep).1; subst hEq3
                  have h1G1 : G.1 = G3.1 :=
                    (hsing_bit hG1a hG''1).mp (hallb3 G3.1 (by simp [AgentGroup.toList_def]))
                  exact h1a.trans h1G1.symm
            have hG'a : ∀ b ∈ G'.toList, b = G.1 := by
              intro b hbG'
              rcases hsm1.2 with ⟨_, _, ⟨hstep3, _⟩, _, _, _⟩ |
                  ⟨G3, hG3, ⟨hstep3, _⟩, hallb3⟩
              · exact absurd (hstep_uniq hstep3 hstep).2 (by decide)
              · have hEq3 := (hstep_uniq hstep3 hstep).1; subst hEq3
                exact ((hsing_bit hG1a (Formula.group_agents_subset_agentsList hG3 b hbG')).mp
                  (hallb3 b hbG')).symm
            have hGsub1 : groupSubset G (G.1, []) = true := by
              simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
                AgentGroup.toList_def, List.mem_singleton]; exact hGa
            have hG'sub1 : groupSubset G' (G.1, []) = true := by
              simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
                AgentGroup.toList_def, List.mem_singleton]; exact hG'a
            rw [← ih hχ σ']
            have h1dMem : (Formula.distrib G χ).imp (.distrib (G.1, []) χ) ∈ muToCU φ := by
              unfold muToCU
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, hχcl, G, hG, (G.1, []), ⟨hmem_sing G.1 hG1a, hGsub1⟩, rfl⟩)))
            have h1d := hmuAt (cuTail w σ) _ h1dMem
            simp only [rwToCU234] at h1d
            have h1gMem : ((Formula.distrib (G.1, []) χ).iff (.know G.1 χ)).and
                (((Formula.every (G.1, []) χ).iff (.know G.1 χ)).and
                  ((Formula.field (G.1, []) χ).iff (.know G.1 χ))) ∈ muToCU φ := by
              unfold muToCU; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              exact Or.inr ⟨χ, hχcl, G.1, hG1a, rfl⟩
            have h1g := hmuAt (cuTail w σ) _ h1gMem
            rw [rwToCU234_and, rwToCU234_and, rwToCU234_iff, rwToCU234_iff, rwToCU234_iff,
              models_and, models_and, models_iff, models_iff, models_iff] at h1g
            have hF1 := h1g.2.2.2 (h1g.1.1 (h1d hD))
            have h1cMem : (Formula.field (G.1, []) χ).imp (.field G' χ) ∈ muToCU φ := by
              unfold muToCU
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, hχcl, G', hG', (G.1, []), ⟨hmem_sing G.1 hG1a, hG'sub1⟩, rfl⟩))))
            have h1c := hmuAt (cuTail w σ) _ h1cMem
            simp only [rwToCU234, Models_imp] at h1c
            exact (hcond χ hχcl).1 (h1c hF1)
        · intro hM u hsubU
          let σ' := σ ++ [(u, G, true)]
          have htail : cuTail w σ' = u := cuTail_append_singleton w σ _
          rw [← htail, ih hχ σ']
          apply hM σ'
          intro mask ⟨b, hbG, hlt, _, hbit⟩
          refine ⟨hlt, Or.inl ⟨G, hG, ⟨Or.inr ?_, ?_⟩, b, hbG, hbit⟩⟩
          · rw [htail]
          · intro θ _
            rw [htail]
            exact ⟨fun hD => hD u hsubU, fun hD => hD (cuTail w σ) (by rwa [M.symmetry])⟩
      | every G χ ih =>
        intro hsub σ
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        have hχcl : χ ∈ clExtCU φ :=
          List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        have h1fMem : (Formula.every G χ).iff (Formula.bigAnd (G.toList.map fun b => .know b χ)) ∈
            muToCU φ := by
          unfold muToCU; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inl (Or.inr ⟨χ, hχcl, G, hG, rfl⟩)
        have h1f := hmuAt (cuTail w σ) _ h1fMem
        rw [rwToCU234_iff, models_iff, rwToCU234_bigAnd, models_bigAnd] at h1f
        have hKeq : ∀ a ∈ G.toList,
            Models M (cuTail w σ) (rwToCU234 c grps (.know a χ)) ↔ Models M' σ (.know a χ) := by
          intro a haG
          have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
          simp only [rwToCU234]
          constructor
          · intro hK σ' hsubE; exact (ih hχ σ').mp (hK_step_fwd a ha χ hχcl σ σ' hsubE hK)
          · intro hM u hsubU
            let σ' := σ ++ [(u, (a, []), true)]
            have htail : cuTail w σ' = u := cuTail_append_singleton w σ _
            rw [← htail, ih hχ σ']
            exact hM σ' (hK_ext a ha σ u hsubU)
        constructor
        · intro hE a haG σ' hsubE
          have hKa :=
            h1f.1 hE _ (List.mem_map.mpr ⟨.know a χ, List.mem_map.mpr ⟨a, haG, rfl⟩, rfl⟩)
          exact (hKeq a haG).mp hKa σ' hsubE
        · intro hM'
          apply h1f.2
          intro f hf
          rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
          rcases List.mem_map.mp hg with ⟨a, haG, rfl⟩
          exact (hKeq a haG).mpr fun σ' hsubE => hM' a haG σ' hsubE
      | field G χ ih =>
        intro hsub σ
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        have hχcl : χ ∈ clExtCU φ :=
          List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        simp only [rwToCU234, Models_field]
        constructor
        · intro hF σ' hsubE
          have hgm := cuGroupMask_lt_and_testBit ags G (Formula.group_agents_subset_agentsList hG)
          have hgm_in : cuGroupMask ags G ∈ M'.groupInterCap G := fun a haG =>
            ⟨hgm.1, Formula.group_agents_subset_agentsList hG a haG,
              (hgm.2 (ags.idxOf a)).mpr ⟨a, haG, rfl⟩⟩
          have hgmE := hsubE hgm_in
          rcases hgmE.2 with ⟨G', hG', ⟨_, hcond⟩, b, hbG', hbit⟩ |
              ⟨G', hG', ⟨_, hcond⟩, hallb⟩
          · rcases (hgm.2 (ags.idxOf b)).mp hbit with ⟨a, haG, hidxEq⟩
            have hab : a = b := hidx_inj (Formula.group_agents_subset_agentsList hG a haG)
              (Formula.group_agents_subset_agentsList hG' b hbG') hidxEq
            subst hab
            have hIJ : groupInter G G' = true := by
              simp only [groupInter_def, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq]
              exact ⟨a, haG, hbG'⟩
            rw [← ih hχ σ']
            have h1eMem : (Formula.field G χ).imp (.distrib G' χ) ∈ muToCU φ := by
              unfold muToCU
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inr ⟨χ, hχcl, G, hG, G', ⟨hG', hIJ⟩, rfl⟩))
            have h1e := hmuAt (cuTail w σ) _ h1eMem
            simp only [rwToCU234] at h1e
            exact (hcond χ hχcl).1 (h1e hF)
          · have hG'sub : groupSubset G' G = true := by
              simp only [groupSubset_def, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq]
              intro b hbG'
              rcases (hgm.2 (ags.idxOf b)).mp (hallb b hbG') with ⟨a, haG, hidxEq⟩
              have hab : a = b := hidx_inj (Formula.group_agents_subset_agentsList hG a haG)
                (Formula.group_agents_subset_agentsList hG' b hbG') hidxEq
              rwa [← hab]
            rw [← ih hχ σ']
            have h1cMem : (Formula.field G χ).imp (.field G' χ) ∈ muToCU φ := by
              unfold muToCU
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, hχcl, G', hG', G, ⟨hG, hG'sub⟩, rfl⟩))))
            have h1c := hmuAt (cuTail w σ) _ h1cMem
            simp only [rwToCU234] at h1c
            exact (hcond χ hχcl).1 (h1c hF)
        · intro hM u hsubU
          let σ' := σ ++ [(u, G, false)]
          have htail : cuTail w σ' = u := cuTail_append_singleton w σ _
          rw [← htail, ih hχ σ']
          apply hM σ'
          intro mask hmask
          have h1 := hmask G.1 (by simp [AgentGroup.toList_def])
          refine ⟨h1.1, Or.inr ⟨G, hG, ⟨Or.inr ?_, ?_⟩, fun b hbG => (hmask b hbG).2.2⟩⟩
          · rw [htail]
          · intro θ _
            rw [htail]
            exact ⟨fun hF => hF u hsubU, fun hF => hF (cuTail w σ) (by rwa [M.symmetry])⟩
      | common G χ ih =>
        intro hsub σ
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        have hχcl : χ ∈ clExtCU φ :=
          List.mem_append_left _ (Formula.mem_closure_of_subformula hχ)
        have hCcl : Formula.common G χ ∈ clExtCU φ :=
          List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨χ, Formula.mem_closure_of_subformula hχ, List.mem_map.mpr ⟨G, hG, rfl⟩⟩)
        simp only [rwToCU234, Models_common]
        constructor
        · intro hC σ' hpath
          rw [← ih hχ σ']
          have hlift : ∀ {σ₁ σ₂ : W₁}, M'.GPath G σ₁ σ₂ →
              Models M (cuTail w σ₁) (.common (desigGroup c grps G) (rwToCU234 c grps χ)) →
              Models M (cuTail w σ₂) (rwToCU234 c grps χ) := by
            intro σ₁ σ₂ hp
            induction hp using Relation.TransGen.head_induction_on with
            | @single τ₁ hst =>
              intro hC1
              rcases hst with ⟨a, haG, hsubE⟩
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              have hK1 : Models M (cuTail w τ₁)
                  (.know (desigAgent c grps 0 (a, [])) (rwToCU234 c grps χ)) := fun v hCv =>
                hC1 v (Relation.TransGen.single ⟨desigAgent c grps 0 (a, []),
                  by rw [desigGroup_toList, List.mem_map]; exact ⟨a, haG, rfl⟩, hCv⟩)
              exact hK_step_fwd a ha χ hχcl τ₁ _ hsubE hK1
            | @head τ₁ τm hst hrest ihp =>
              intro hC1
              rcases hst with ⟨a, haG, hsubE⟩
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              have hKC1 : Models M (cuTail w τ₁)
                  (.know (desigAgent c grps 0 (a, [])) (rwToCU234 c grps (.common G χ))) := by
                intro v hCv v' hpath'
                exact hC1 v' (Relation.TransGen.head ⟨desigAgent c grps 0 (a, []),
                  by rw [desigGroup_toList, List.mem_map]; exact ⟨a, haG, rfl⟩, hCv⟩ hpath')
              exact ihp (hK_step_fwd a ha (.common G χ) hCcl τ₁ τm hsubE hKC1)
          exact hlift hpath hC
        · intro hC v hpath
          have hlift : ∀ {u v : W}, M.GPath (desigGroup c grps G) u v →
              ∀ σ₁ : W₁, cuTail w σ₁ = u →
              ∃ σ₂ : W₁, cuTail w σ₂ = v ∧ M'.GPath G σ₁ σ₂ := by
            intro u v hp
            induction hp using Relation.TransGen.head_induction_on with
            | single hst =>
              intro σ₁ ht1
              rcases hst with ⟨b, hb, hCb⟩
              rw [desigGroup_toList, List.mem_map] at hb
              rcases hb with ⟨a, haG, rfl⟩
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              rw [← ht1] at hCb
              refine ⟨σ₁ ++ [(v, (a, []), true)], cuTail_append_singleton w σ₁ _,
                Relation.TransGen.single ⟨a, haG, hK_ext a ha σ₁ v hCb⟩⟩
            | @head _ vm hst hrest ihp =>
              intro σ₁ ht1
              rcases hst with ⟨b, hb, hCb⟩
              rw [desigGroup_toList, List.mem_map] at hb
              rcases hb with ⟨a, haG, rfl⟩
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              rw [← ht1] at hCb
              let σm := σ₁ ++ [(vm, (a, []), true)]
              have hstep' : M'.gStep G σ₁ σm := ⟨a, haG, hK_ext a ha σ₁ vm hCb⟩
              obtain ⟨σ₂, ht2, hrest'⟩ := ihp σm (cuTail_append_singleton w σ₁ _)
              exact ⟨σ₂, ht2, Relation.TransGen.head hstep' hrest'⟩
          obtain ⟨σ', ht', hpath'⟩ := hlift hpath σ rfl
          rw [← ht', ih hχ σ']
          exact hC σ' hpath'
      | univ χ ih =>
        intro hsub σ
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [rwToCU234, Models_univ]
        constructor
        · intro hU σ'; exact (ih hχ σ').mp (hU (cuTail w σ'))
        · intro hU u
          have ht : cuTail w [(u, (0, []), true)] = u := rfl
          rw [← ht, ih hχ [(u, (0, []), true)]]
          exact hU [(u, (0, []), true)]
      | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
      | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
        intro hsub
        have hbad := Formula.inLang_of_mem_subformulas hlang hsub
        simp [LangMask.LCDEFU_def] at hbad
    exact ⟨W₁, M', [], (htruth φ φ.mem_subformulas_self []).mp hφw⟩

/-! ### Public equation API -/

section SatEXPTIMECuAPI

theorem desigGroup_def (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) :
    desigGroup c grps G =
      (desigAgent c grps 0 (G.1, []), G.2.map fun a => desigAgent c grps 0 (a, [])) := rfl
theorem rwToCU_def (φ : Formula) :
    rwToCU φ = rwToCU234 φ.freshAgent φ.groupsList (rwToCU1 φ) := rfl

@[simp] theorem rwToCU234_atom (c : ℕ) (grps : List AgentGroup) (p : ℕ) :
    rwToCU234 c grps (.atom p) = .atom p := rfl
@[simp] theorem rwToCU234_neg (c : ℕ) (grps : List AgentGroup) (ψ : Formula) :
    rwToCU234 c grps (.neg ψ) = .neg (rwToCU234 c grps ψ) := rfl
@[simp] theorem rwToCU234_imp (c : ℕ) (grps : List AgentGroup) (ψ χ : Formula) :
    rwToCU234 c grps (.imp ψ χ) = .imp (rwToCU234 c grps ψ) (rwToCU234 c grps χ) := rfl
@[simp] theorem rwToCU234_know (c : ℕ) (grps : List AgentGroup) (a : ℕ) (ψ : Formula) :
    rwToCU234 c grps (.know a ψ) =
      .know (desigAgent c grps 0 (a, [])) (rwToCU234 c grps ψ) := rfl
@[simp] theorem rwToCU234_distrib (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) (ψ : Formula) :
    rwToCU234 c grps (.distrib G ψ) = .know (desigAgent c grps 1 G) (rwToCU234 c grps ψ) := rfl
@[simp] theorem rwToCU234_every (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) (ψ : Formula) :
    rwToCU234 c grps (.every G ψ) = .know (desigAgent c grps 2 G) (rwToCU234 c grps ψ) := rfl
@[simp] theorem rwToCU234_field (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) (ψ : Formula) :
    rwToCU234 c grps (.field G ψ) = .know (desigAgent c grps 3 G) (rwToCU234 c grps ψ) := rfl
@[simp] theorem rwToCU234_common (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) (ψ : Formula) :
    rwToCU234 c grps (.common G ψ) = .common (desigGroup c grps G) (rwToCU234 c grps ψ) := rfl
@[simp] theorem rwToCU234_univ (c : ℕ) (grps : List AgentGroup) (ψ : Formula) :
    rwToCU234 c grps (.univ ψ) = .univ (rwToCU234 c grps ψ) := rfl

end SatEXPTIMECuAPI

end Papers.arxiv_2504_01733
