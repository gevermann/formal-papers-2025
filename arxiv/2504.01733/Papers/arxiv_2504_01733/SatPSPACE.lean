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

public import Papers.arxiv_2504_01733.SatKDnPSPACEPoly

import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Semantics: Satisfiability Reductions for `L` through `L_DEF`

This module formalizes the syntax/semantic core of Section 4.1 of Liang and Wáng
(`arXiv:2504.01733`), establishing satisfiability preservation for all three reductions in
Figure `fig:sat-psp`:
* `lem_sat_KBtoL_equiv` (Lemma `lem:sat-KBtoL` (1)): single-agent `L`-satisfiability iff
  `KB₁`-satisfiability.
* `def:closure` (`Formula.subformulas`, `Formula.closure`), `Formula.agentsList`,
  `Formula.freshAgent`, `Formula.groupsList` — shared syntactic infrastructure also reused in
  Section 4.2 (`SatEXPTIME.lean`).
* `def:rewrite-DtoKD` (`rewriteDtoKD'`, `rewriteDtoKD`) and `lem_sat_DtoKD_equiv`
  (Lemma `lem:sat-DtoKD` (1)): `L_D`-satisfiability iff `K^D_n`-satisfiability of `ρ(φ)`.
* `def:re-toD` (`rewriteToD1`, `rewriteToD23`, `rewriteToD`) and `lem_sat_toD`
  (Lemma `lem:sat-toD`): `L_DEF`-satisfiability iff `L_D`-satisfiability of `ρ(φ)`.

Polynomial-time computability of these reductions and the headline PSPACE-completeness theorem
`thm_complexity_satpsp` (`thm:complexity-satpsp`) are proved in `SatPSPACEPoly.lean`.
-/

public section

namespace Papers.arxiv_2504_01733

/-! ### Shared closure, agent, and group extraction (Definitions `def:closure`, `conv:agents`) -/

theorem Formula.mem_subformulas_self (φ : Formula) : φ ∈ φ.subformulas :=
  Formula.self_mem_subformulas φ

theorem Formula.subformulas_length (φ : Formula) : φ.subformulas.length = φ.tokens.length := by
  induction φ <;> simp [*]

theorem Formula.subformulas_subset_of_mem {φ ψ : Formula} (h : ψ ∈ φ.subformulas) :
    ∀ χ ∈ ψ.subformulas, χ ∈ φ.subformulas := by
  induction φ with
  | atom p =>
    simp only [subformulas, List.mem_singleton] at h
    subst h; exact fun _ hc => hc
  | imp a b iha ihb =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ha | hb
    · exact fun _ hc => hc
    · intro χ hχ
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha ha χ hχ))
    · intro χ hχ
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hb χ hχ))
  | neg a ih | know _ a ih | common _ a ih | distrib _ a ih | every _ a ih | field _ a ih
  | upskill _ _ a ih | downskill _ _ a ih | reskill _ _ a ih | learn _ _ a ih
  | boxPlus _ a ih | boxMinus _ a ih | boxReskill _ a ih | univ a ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with rfl | ha
    · exact fun _ hc => hc
    · intro χ hχ; exact List.mem_cons_of_mem _ (ih ha χ hχ)

theorem Formula.inLang_of_mem_subformulas {m : LangMask} {φ ψ : Formula}
    (hφ : φ.inLang m = true) (hmem : ψ ∈ φ.subformulas) : ψ.inLang m = true := by
  induction φ with
  | atom p =>
    simp only [subformulas, List.mem_singleton] at hmem
    subst hmem; exact hφ
  | imp a b iha ihb =>
    simp only [subformulas, List.mem_cons, List.mem_append] at hmem
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hφ
    rcases hmem with rfl | ha | hb
    · simp [hφ.1, hφ.2]
    · exact iha hφ.1 ha
    · exact ihb hφ.2 hb
  | neg a ih | know _ a ih =>
    simp only [subformulas, List.mem_cons] at hmem
    rcases hmem with rfl | ha
    · exact hφ
    · exact ih (by simpa using hφ) ha
  | common _ a ih | distrib _ a ih | every _ a ih | field _ a ih
  | upskill _ _ a ih | downskill _ _ a ih | reskill _ _ a ih | learn _ _ a ih
  | boxPlus _ a ih | boxMinus _ a ih | boxReskill _ a ih | univ a ih =>
    simp only [subformulas, List.mem_cons] at hmem
    rcases hmem with rfl | ha
    · exact hφ
    · exact ih (by have := (Bool.and_eq_true _ _).mp hφ; exact this.2) ha

theorem Formula.mem_closure_of_subformula {φ ψ : Formula} (h : ψ ∈ φ.subformulas) :
    ψ ∈ φ.closure := by
  simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr ⟨ψ, h, by simp⟩)

theorem Formula.neg_mem_closure_of_subformula {φ ψ : Formula} (h : ψ ∈ φ.subformulas) :
    ψ.neg ∈ φ.closure := by
  simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr ⟨ψ, h, by simp⟩)

theorem Formula.inLang_of_mem_closure {m : LangMask} {φ ψ : Formula}
    (hφ : φ.inLang m = true) (hmem : ψ ∈ φ.closure) : ψ.inLang m = true := by
  simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | ⟨χ, hχ, rfl | rfl⟩
  · simp [Formula.top_def, Formula.bot_def]
  · simp [Formula.bot_def]
  · exact Formula.inLang_of_mem_subformulas hφ hχ
  · simp [Formula.inLang_of_mem_subformulas hφ hχ]

/-- List of all agents appearing in `φ` (`A_φ`, Convention `conv:agents`). -/
@[expose] def Formula.agentsList (φ : Formula) : List ℕ :=
  φ.tokens.flatMap tokenAgents

/-- A fresh agent strictly larger than every agent appearing in `φ`. -/
@[expose] def Formula.freshAgent (φ : Formula) : ℕ :=
  φ.agentsList.foldl max 0 + 1

private theorem le_foldl_max (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h := ih (max acc y)
    refine ⟨(Nat.le_max_left acc y).trans h.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (Nat.le_max_right acc x).trans h.1
    · exact h.2 x hys

theorem Formula.lt_freshAgent {φ : Formula} {a : ℕ} (ha : a ∈ φ.agentsList) :
    a < φ.freshAgent := by
  have := (le_foldl_max φ.agentsList 0).2 a ha
  unfold freshAgent; omega

theorem Formula.freshAgent_not_mem (φ : Formula) : φ.freshAgent ∉ φ.agentsList :=
  fun h => Nat.lt_irrefl _ (φ.lt_freshAgent h)

theorem Formula.agentsList_subformula_subset {φ ψ : Formula} (h : ψ ∈ φ.subformulas) :
    ∀ a ∈ ψ.agentsList, a ∈ φ.agentsList := by
  induction φ with
  | atom p =>
    simp only [subformulas, List.mem_singleton] at h; subst h; exact fun _ ha => ha
  | imp a b iha ihb =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ha | hb
    · exact fun _ h' => h'
    · intro x hx
      have := iha ha x hx
      simp only [agentsList, Formula.tokens_imp, List.flatMap_cons, List.flatMap_append,
        List.mem_append] at this ⊢
      exact Or.inr (Or.inl this)
    · intro x hx
      have := ihb hb x hx
      simp only [agentsList, Formula.tokens_imp, List.flatMap_cons, List.flatMap_append,
        List.mem_append] at this ⊢
      exact Or.inr (Or.inr this)
  | neg a ih | know _ a ih | common _ a ih | distrib _ a ih | every _ a ih | field _ a ih
  | upskill _ _ a ih | downskill _ _ a ih | reskill _ _ a ih | learn _ _ a ih
  | boxPlus _ a ih | boxMinus _ a ih | boxReskill _ a ih | univ a ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with rfl | ha
    · exact fun _ h' => h'
    · intro x hx
      have := ih ha x hx
      simp only [agentsList] at this
      simp [agentsList, this]

/-- Groups explicitly appearing in a single serialized `FormulaToken`. -/
@[expose] def tokenGroups (t : FormulaToken) : List AgentGroup :=
  match t.1 with
  | .common | .distrib | .every | .field => [(t.2.1, t.2.2)]
  | _ => []

theorem Formula.explicitGroups_eq_tokens_flatMap (φ : Formula) :
    φ.explicitGroups = φ.tokens.flatMap tokenGroups := by
  induction φ with
  | atom _ => rfl
  | imp ψ χ ih₁ ih₂ => simp [explicitGroups, tokenGroups, ih₁, ih₂]
  | neg _ ih | know _ _ ih | common _ _ ih | distrib _ _ ih | every _ _ ih | field _ _ ih
  | upskill _ _ _ ih | downskill _ _ _ ih | reskill _ _ _ ih | learn _ _ _ ih
  | boxPlus _ _ ih | boxMinus _ _ ih | boxReskill _ _ ih | univ _ ih =>
    simp [explicitGroups, tokenGroups, ih]

/-- List of groups `G_φ = {G | G appears in φ} ∪ {{a} | a ∈ A_φ}` (Convention `conv:agents`). -/
@[expose] def Formula.groupsList (φ : Formula) : List AgentGroup :=
  φ.explicitGroups ++ φ.agentsList.map fun a => (a, [])

theorem Formula.explicitGroups_subformula_subset {φ ψ : Formula} (h : ψ ∈ φ.subformulas) :
    ∀ G ∈ ψ.explicitGroups, G ∈ φ.explicitGroups := by
  induction φ with
  | atom p =>
    simp only [subformulas, List.mem_singleton] at h; subst h; exact fun _ hG => hG
  | imp a b iha ihb =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ha | hb
    · exact fun _ h' => h'
    · intro G hG; exact List.mem_append_left _ (iha ha G hG)
    · intro G hG; exact List.mem_append_right _ (ihb hb G hG)
  | common _ a ih | distrib _ a ih | every _ a ih | field _ a ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with rfl | ha
    · exact fun _ h' => h'
    · intro G hG; exact List.mem_cons_of_mem _ (ih ha G hG)
  | neg a ih | know _ a ih
  | upskill _ _ a ih | downskill _ _ a ih | reskill _ _ a ih | learn _ _ a ih
  | boxPlus _ a ih | boxMinus _ a ih | boxReskill _ a ih | univ a ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with rfl | ha
    · exact fun _ h' => h'
    · intro G hG; exact ih ha G hG

theorem Formula.group_agents_subset_agentsList {φ : Formula} {G : AgentGroup}
    (hG : G ∈ φ.groupsList) : ∀ a ∈ G.toList, a ∈ φ.agentsList := by
  simp only [groupsList, List.mem_append, List.mem_map] at hG
  rcases hG with hexp | ⟨b, hb, rfl⟩
  · rw [Formula.explicitGroups_eq_tokens_flatMap] at hexp
    simp only [List.mem_flatMap] at hexp
    rcases hexp with ⟨⟨k, a', xs⟩, ht, hGt⟩
    intro a ha
    simp only [agentsList, List.mem_flatMap]
    refine ⟨(k, a', xs), ht, ?_⟩
    cases k <;>
      simp only [tokenGroups, List.not_mem_nil, List.mem_singleton] at hGt
    all_goals subst hGt; simpa [AgentGroup.toList_def] using ha
  · intro a ha
    simp only [AgentGroup.toList_def, List.mem_singleton] at ha
    subst ha; exact hb

theorem Formula.modalDepth_le_tokens_length (φ : Formula) :
    φ.modalDepth ≤ φ.tokens.length := by
  induction φ <;> simp <;> omega

/-! ### Lemma `lem:sat-KBtoL` (1): `KB₁` vs single-agent `L` -/

/-- Forward translation from an epistemic skills model `M` to a symmetric Kripke model. -/
@[expose] def WeightedModel.toKripke {W : Type} (M : WeightedModel W) : KripkeModel W where
  R a u v := M.C a ⊆ M.E u v
  V w p := p ∈ M.val w

theorem WeightedModel.toKripke_isSymmetric {W : Type} (M : WeightedModel W) :
    M.toKripke.isSymmetric :=
  fun _ u v h => by simpa [WeightedModel.toKripke, M.symmetry u v] using h

theorem models_iff_toKripke {W : Type} (M : WeightedModel W) :
    ∀ {φ : Formula}, φ.inLang LangMask.LD = true →
      ∀ w : W, Models M w φ ↔ KripkeModels M.toKripke w φ := by
  intro φ hlang
  induction φ with
  | atom p => intro w; rfl
  | neg ψ ih =>
    intro w; simp only [Models_neg, KripkeModels_neg, ih (by simpa using hlang) w]
  | imp ψ χ ih₁ ih₂ =>
    have hboth : ψ.inLang LangMask.LD = true ∧ χ.inLang LangMask.LD = true := by
      simpa using hlang
    intro w; simp only [Models_imp, KripkeModels_imp, ih₁ hboth.1 w, ih₂ hboth.2 w]
  | know a ψ ih =>
    intro w
    simp only [Models_know, KripkeModels_know, WeightedModel.toKripke,
      ih (by simpa using hlang)]
  | distrib G ψ ih =>
    intro w
    have hψ : ψ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hlang
    simp only [Models_distrib, KripkeModels_distrib, WeightedModel.toKripke, ih hψ,
      WeightedModel.groupUnionCap_subset_iff]
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at hlang

/-- Backward translation from a symmetric Kripke model `N` (over a finite agent set or single
agent `0`) to an epistemic skills model (`lem:sat-KBtoL`). Uses `C(a) = {a}` and
`E(u, v) = {a | a = 0 ∧ N.R 0 u v}` so `E(u, v) ≠ Set.univ`. -/
@[expose] def KripkeModel.toWeightedModelAgent0 {W : Type} (N : KripkeModel W)
    (hne : Nonempty W) (hsym : N.isSymmetric) : WeightedModel W where
  nonempty := hne
  E u v := {s | s = 0 ∧ N.R 0 u v}
  C a := {a}
  val w := {p | N.V w p}
  symmetry u v := by
    ext s
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    exact ⟨hsym 0 u v, hsym 0 v u⟩
  positivity u v h := by
    exfalso
    have : (1 : ℕ) ∈ ({s : ℕ | s = 0 ∧ N.R 0 u v} : Set ℕ) := h ▸ Set.mem_univ 1
    simp at this

theorem kripkeModels_iff_toWeightedModelAgent0 {W : Type} (N : KripkeModel W) (hne : Nonempty W)
    (hsym : N.isSymmetric) :
    ∀ {φ : Formula}, φ.inLang LangMask.L = true → φ.usesOnlyAgents [0] = true →
      ∀ w : W, KripkeModels N w φ ↔ Models (N.toWeightedModelAgent0 hne hsym) w φ := by
  intro φ hlang hag
  induction φ with
  | atom p => intro w; rfl
  | neg ψ ih =>
    intro w
    simp only [KripkeModels_neg, Models_neg,
      ih (by simpa using hlang) (by simpa using hag) w]
  | imp ψ χ ih₁ ih₂ =>
    have hl : ψ.inLang LangMask.L = true ∧ χ.inLang LangMask.L = true := by
      simpa using hlang
    have ha : ψ.usesOnlyAgents [0] = true ∧ χ.usesOnlyAgents [0] = true := by
      simpa using hag
    intro w; simp only [KripkeModels_imp, Models_imp, ih₁ hl.1 ha.1 w, ih₂ hl.2 ha.2 w]
  | know a ψ ih =>
    have ha0 : a = 0 := by
      simp only [Formula.usesOnlyAgents_know, Bool.and_eq_true, List.elem_eq_mem,
        decide_eq_true_eq, List.mem_singleton] at hag
      exact hag.1
    subst ha0
    have hψl : ψ.inLang LangMask.L = true := by simpa using hlang
    have hψa : ψ.usesOnlyAgents [0] = true := by simpa using hag
    intro w
    simp only [KripkeModels_know, Models_know, KripkeModel.toWeightedModelAgent0, ih hψl hψa]
    constructor
    · intro h u hsub; exact h u (hsub (Set.mem_singleton 0)).2
    · intro h u hr; exact h u fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact ⟨rfl, hr⟩
  | common _ _ | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
  | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.L_def] at hlang

/-- Lemma `lem:sat-KBtoL` (1) (`main.tex:1380-1398`): a single-agent `L`-formula is
`L`-satisfiable if and only if it is `KB₁`-satisfiable. -/
theorem lem_sat_KBtoL_equiv {φ : Formula} (hlang : φ.inLang LangMask.L = true)
    (hag : φ.usesOnlyAgents [0] = true) :
    Satisfiable φ ↔ φ ∈ KB1Sat := by
  constructor
  · rintro ⟨W, M, w, hmod⟩
    have hld : φ.inLang LangMask.LD = true :=
      Formula.inLang_mono (by simp [LangMask.subset_def, LangMask.L_def, LangMask.LD_def]) hlang
    exact ⟨hlang, hag, W, M.toKripke, w, M.toKripke_isSymmetric,
      (models_iff_toKripke M hld w).mp hmod⟩
  · rintro ⟨_, _, W, N, w, hsym, hmod⟩
    exact ⟨W, N.toWeightedModelAgent0 ⟨w⟩ hsym, w,
      (kripkeModels_iff_toWeightedModelAgent0 N ⟨w⟩ hsym hlang hag w).mp hmod⟩

/-! ### Definition `def:rewrite-DtoKD` and Lemma `lem:sat-DtoKD` (1) (`L_D → K^D_n`) -/

/-- Steps (1)–(2) of Definition `def:rewrite-DtoKD`: replace `K_a` (with `a ≠ c`) by
`D_{a, c}` and `D_G` by `D_{G ∪ {c}}`. -/
@[expose] def rewriteDtoKD' (c : ℕ) : Formula → Formula
  | .atom p => .atom p
  | .neg ψ => .neg (rewriteDtoKD' c ψ)
  | .imp ψ χ => .imp (rewriteDtoKD' c ψ) (rewriteDtoKD' c χ)
  | .know a ψ => if a == c then .know a (rewriteDtoKD' c ψ) else .distrib (a,
    [c]) (rewriteDtoKD' c ψ)
  | .distrib G ψ => .distrib (c, G.1 :: G.2) (rewriteDtoKD' c ψ)
  | ψ => ψ

theorem rewriteDtoKD'_inLang {c : ℕ} {φ : Formula} (h : φ.inLang LangMask.LD = true) :
    (rewriteDtoKD' c φ).inLang LangMask.LD = true := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih => simpa [rewriteDtoKD'] using ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [rewriteDtoKD', ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa using h
    unfold rewriteDtoKD'
    split_ifs
    · simpa using ih hψ
    · simp only [Formula.inLang_distrib, Bool.and_eq_true]
      exact ⟨rfl, ih hψ⟩
  | distrib G ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using h
    simp only [rewriteDtoKD', Formula.inLang_distrib, Bool.and_eq_true]
    exact ⟨rfl, ih hψ⟩
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at h

/-- The symmetry and `c`-equivalence schema list `μ(φ)` of Definition `def:rewrite-DtoKD` (3). -/
@[expose] def muDtoKD (φ : Formula) : List Formula :=
  let c := φ.freshAgent
  let cl' := φ.closure.map (rewriteDtoKD' c)
  let ags := c :: φ.agentsList
  let grps := φ.explicitGroups
  let symA := cl'.flatMap fun ψ => ags.map fun a =>
    (ψ.imp (.know a (.neg (.know a (.neg ψ))))).and
      ((Formula.neg (.know a (.neg (.know a ψ)))).imp ψ)
  let symG := cl'.flatMap fun ψ => grps.map fun G =>
    (ψ.imp (.distrib G (.neg (.distrib G (.neg ψ))))).and
      ((Formula.neg (.distrib G (.neg (.distrib G ψ)))).imp ψ)
  let eqA := cl'.flatMap fun ψ => ags.map fun a =>
    (Formula.distrib (a, [c]) ψ).iff (.know a ψ)
  let eqG := cl'.flatMap fun ψ => grps.map fun G =>
    (Formula.distrib (c, G.1 :: G.2) ψ).iff (.distrib G ψ)
  symA ++ symG ++ eqA ++ eqG

/-- Full rewriting `ρ(φ)` of Definition `def:rewrite-DtoKD` (`main.tex:1417-1433`). -/
@[expose] def rewriteDtoKD (φ : Formula) : Formula :=
  let c := φ.freshAgent
  let conj := Formula.bigAnd (muDtoKD φ)
  (rewriteDtoKD' c φ).and
    (Formula.bigAnd ((List.range (φ.tokens.length + 1)).map fun i => Formula.iterK c i conj))

theorem inLang_bigAnd {m : LangMask} {fs : List Formula}
    (h : ∀ f ∈ fs, f.inLang m = true) : (Formula.bigAnd fs).inLang m = true :=
  Formula.inLang_bigAnd h

theorem inLang_iterK {m : LangMask} {a n : ℕ} {φ : Formula} (h : φ.inLang m = true) :
    (Formula.iterK a n φ).inLang m = true :=
  Formula.inLang_iterK h

theorem rewriteDtoKD_inLang {φ : Formula} (h : φ.inLang LangMask.LD = true) :
    (rewriteDtoKD φ).inLang LangMask.LD = true := by
  unfold rewriteDtoKD
  have hcl : ∀ ψ ∈ φ.closure.map (rewriteDtoKD' φ.freshAgent), ψ.inLang LangMask.LD = true := by
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
    exact rewriteDtoKD'_inLang (Formula.inLang_of_mem_closure h hχ)
  have hmu : ∀ χ ∈ muDtoKD φ, χ.inLang LangMask.LD = true := by
    intro χ hχ
    unfold muDtoKD at hχ
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hχ
    rcases hχ with (((⟨ψ, hψ, _, _, rfl⟩ | ⟨ψ, hψ, _, _, rfl⟩) | ⟨ψ, hψ, _, _, rfl⟩) |
        ⟨ψ, hψ, _, _, rfl⟩)
    all_goals have hψL := hcl ψ (List.mem_map.mpr hψ)
    · simpa [Formula.and_def, LangMask.LD_def] using hψL
    · simpa [Formula.and_def, LangMask.LD_def] using hψL
    · simpa [Formula.iff_def, Formula.and_def, LangMask.LD_def] using hψL
    · simpa [Formula.iff_def, Formula.and_def, LangMask.LD_def] using hψL
  simp only [Formula.and_def, Formula.inLang_neg, Formula.inLang_imp, Bool.and_eq_true]
  refine ⟨rewriteDtoKD'_inLang h, inLang_bigAnd fun f hf => ?_⟩
  rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
  exact inLang_iterK (inLang_bigAnd hmu)

/-- Exact `n`-step reachability along a binary relation `R`. -/
inductive StepReach {W : Type} (R : W → W → Prop) : ℕ → W → W → Prop
  | zero (w : W) : StepReach R 0 w w
  | succ {n : ℕ} {w u v : W} : StepReach R n w u → R u v → StepReach R (n + 1) w v

private theorem StepReach.head {W : Type} {R : W → W → Prop} {n : ℕ} {w a b : W}
    (hwa : R w a) (hab : StepReach R n a b) : StepReach R (n + 1) w b := by
  induction hab with
  | zero => exact .succ (.zero w) hwa
  | succ _ hstep ih => exact .succ (ih hwa) hstep

private theorem StepReach.dest_succ {W : Type} {R : W → W → Prop} {n : ℕ} {w v : W}
    (h : StepReach R (n + 1) w v) : ∃ a, R w a ∧ StepReach R n a v := by
  induction n generalizing v with
  | zero =>
    cases h with
    | succ h0 hstep =>
      cases h0
      exact ⟨v, hstep, .zero v⟩
  | succ n ih =>
    cases h with
    | succ hpre hstep =>
      rcases ih hpre with ⟨a, hwa, hau⟩
      exact ⟨a, hwa, .succ hau hstep⟩

theorem kripkeModels_iterK_iff {W : Type} (N : KripkeModel W) (c : ℕ) (φ : Formula) :
    ∀ n w, KripkeModels N w (Formula.iterK c n φ) ↔
      ∀ u, StepReach (N.R c) n w u → KripkeModels N u φ := by
  intro n
  induction n with
  | zero =>
    intro w; constructor
    · intro h u hst; cases hst; exact h
    · intro h; exact h w (.zero w)
  | succ n ih =>
    intro w; simp only [Formula.iterK_succ, KripkeModels_know, ih]
    constructor
    · intro h u hst
      rcases StepReach.dest_succ hst with ⟨a, hwa, hau⟩
      exact h a hwa u hau
    · intro h a hwa u hau
      exact h u (StepReach.head hwa hau)

theorem models_iterK_stepReach_iff {W : Type} (M : WeightedModel W) (c : ℕ) (φ : Formula) :
    ∀ n w, Models M w (Formula.iterK c n φ) ↔
      ∀ u, StepReach (fun x y => M.C c ⊆ M.E x y) n w u → Models M u φ := by
  intro n
  induction n with
  | zero =>
    intro w; constructor
    · intro h u hst; cases hst; exact h
    · intro h; exact h w (.zero w)
  | succ n ih =>
    intro w; simp only [Formula.iterK_succ, Models_know, ih]
    constructor
    · intro h u hst
      rcases StepReach.dest_succ hst with ⟨a, hwa, hau⟩
      exact h a hwa u hau
    · intro h a hwa u hau
      exact h u (StepReach.head hwa hau)

/-- Forward direction helper: setting a fresh agent `c`'s capability to `∅` preserves `ψ` and
makes `rewriteDtoKD' c ψ` equivalent to `ψ`. -/
private theorem models_rewriteDtoKD'_of_fresh {W : Type} (M : WeightedModel W) {c : ℕ} :
    ∀ {ψ : Formula}, ψ.inLang LangMask.LD = true → c ∉ ψ.agentsList →
      ∀ u : W, Models M u ψ ↔ Models (M.withUpdAssign c ∅) u (rewriteDtoKD' c ψ) := by
  intro ψ hlang hfresh
  induction ψ with
  | atom p => intro u; rfl
  | neg χ ih =>
    intro u
    exact not_congr (ih (by simpa using hlang)
      (by simpa [Formula.agentsList] using hfresh) u)
  | imp χ₁ χ₂ ih₁ ih₂ =>
    have hl : χ₁.inLang LangMask.LD = true ∧ χ₂.inLang LangMask.LD = true := by
      simpa using hlang
    have hf : c ∉ χ₁.agentsList ∧ c ∉ χ₂.agentsList := by
      simpa [Formula.agentsList, not_or] using hfresh
    intro u; exact imp_congr (ih₁ hl.1 hf.1 u) (ih₂ hl.2 hf.2 u)
  | know a χ ih =>
    have hne : a ≠ c := by
      intro h; subst h; apply hfresh
      simp [Formula.agentsList]
    have hχl : χ.inLang LangMask.LD = true := by simpa using hlang
    have hχf : c ∉ χ.agentsList := by
      intro h; apply hfresh
      simp only [Formula.agentsList, Formula.tokens_know, List.flatMap_cons, List.mem_append]
      exact Or.inr h
    intro u
    simp only [rewriteDtoKD', beq_iff_eq, hne, ↓reduceIte, Models_know, Models_distrib,
      WeightedModel.withUpdAssign_def, WeightedModel.withCap_E, WeightedModel.withCap_C,
      WeightedModel.groupUnionCap_def, ih hχl hχf]
    refine forall_congr' fun v => imp_congr_left ?_
    constructor
    · intro hsub s ⟨b, hb, hsb⟩
      simp only [AgentGroup.toList_def, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp only [updAssign_def, hne, ↓reduceIte] at hsb; exact hsub hsb
      · simp [updAssign_def] at hsb
    · intro hsub s hs
      exact hsub ⟨a, by simp [AgentGroup.toList_def], by simpa [updAssign_def, hne] using hs⟩
  | distrib G χ ih =>
    have hχl : χ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hlang
    have hGne : ∀ b ∈ G.toList, b ≠ c := by
      intro b hb hbc; subst hbc; apply hfresh
      simp only [Formula.agentsList, Formula.tokens_distrib, List.flatMap_cons,
        tokenAgents_distrib, List.mem_append]
      exact Or.inl (by simpa [AgentGroup.toList_def] using hb)
    have hχf : c ∉ χ.agentsList := by
      intro h; apply hfresh
      simp only [Formula.agentsList, Formula.tokens_distrib, List.flatMap_cons, List.mem_append]
      exact Or.inr h
    intro u
    simp only [rewriteDtoKD', Models_distrib, WeightedModel.withUpdAssign_def,
      WeightedModel.withCap_E, WeightedModel.withCap_C, WeightedModel.groupUnionCap_def,
      ih hχl hχf]
    refine forall_congr' fun v => imp_congr_left ?_
    constructor
    · intro hsub s ⟨b, hb, hsb⟩
      simp only [AgentGroup.toList_def, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · simp [updAssign_def] at hsb
      · have hbG : b ∈ G.toList := by simpa [AgentGroup.toList_def] using hb'
        have hne : b ≠ c := hGne b hbG
        simp only [updAssign_def, hne, ↓reduceIte] at hsb
        exact hsub ⟨b, hbG, hsb⟩
    · intro hsub s ⟨b, hb, hsb⟩
      have hne : b ≠ c := hGne b hb
      exact hsub ⟨b, List.mem_cons_of_mem c hb, by simpa [updAssign_def, hne] using hsb⟩
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at hlang

/-- Worlds of the unravelling model `W_1` for `lem:sat-DtoKD` right-to-left: root `w` plus a
chain of `(u, G)` extensions connected by consecutive `R c` steps. -/
private structure KDPath {W : Type} (N : KripkeModel W) (c : ℕ) (w : W) where
  steps : List (W × AgentGroup)
  chain : ∀ i (hi : i < steps.length),
    N.R c (if _h : i = 0 then w else (steps[i - 1]'(by omega)).1) (steps[i]'hi).1

private def KDPath.tail {W : Type} {N : KripkeModel W} {c : ℕ} {w : W}
    (σ : KDPath N c w) : W :=
  match σ.steps.getLast? with
  | none => w
  | some p => p.1

private theorem list_getLast?_eq_getElem {α : Type} (xs : List α) (h : xs.length ≠ 0) :
    xs.getLast? = some (xs[xs.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

private theorem KDPath.stepReach_tail {W : Type} {N : KripkeModel W} {c : ℕ} {w : W}
    (σ : KDPath N c w) : StepReach (N.R c) σ.steps.length w σ.tail := by
  rcases σ with ⟨steps, chain⟩
  induction steps using List.reverseRecOn with
  | nil => exact .zero w
  | append_singleton xs p ih =>
    have hxs : ∀ i (hi : i < xs.length),
        N.R c (if _h : i = 0 then w else (xs[i - 1]'(by omega)).1) (xs[i]'hi).1 := by
      intro i hi
      have h := chain i (by simp; omega)
      split_ifs at h ⊢ with h0
      · simpa [List.getElem_append_left hi] using h
      · have h1 : i - 1 < xs.length := by omega
        simpa [List.getElem_append_left hi, List.getElem_append_left h1] using h
    have hlast := chain xs.length (by simp)
    have hpre := ih hxs
    have htail_eq : KDPath.tail ⟨xs ++ [p], chain⟩ = p.1 := by simp [KDPath.tail]
    rw [htail_eq, List.length_append, List.length_singleton]
    refine .succ hpre ?_
    by_cases h0 : xs.length = 0
    · have hnil : xs = [] := List.eq_nil_of_length_eq_zero h0
      simp only [h0, ↓reduceDIte] at hlast
      have htail_nil : KDPath.tail ⟨xs, hxs⟩ = w := by simp [KDPath.tail, hnil]
      rw [htail_nil]
      simpa [hnil] using hlast
    · simp only [h0, ↓reduceDIte] at hlast
      have htail_ne : KDPath.tail ⟨xs, hxs⟩ = (xs[xs.length - 1]'(by omega)).1 := by
        simp [KDPath.tail, list_getLast?_eq_getElem xs h0]
      rw [htail_ne]
      have hget1 : ((xs ++ [p])[xs.length - 1]'(by simp)).1 =
          (xs[xs.length - 1]'(by omega)).1 := by
        rw [List.getElem_append_left (by omega)]
      have hget2 : ((xs ++ [p])[xs.length]'(by simp)).1 = p.1 := by simp
      rwa [hget1, hget2] at hlast

private def KDPath.extend {W : Type} {N : KripkeModel W} {c : ℕ} {w : W}
    (σ : KDPath N c w) (u : W) (G : AgentGroup) (hr : N.R c σ.tail u) : KDPath N c w where
  steps := σ.steps ++ [(u, G)]
  chain := by
    intro i hi
    by_cases hlt : i < σ.steps.length
    · have h := σ.chain i hlt
      split_ifs at h ⊢ with h0
      · simpa [List.getElem_append_left hlt] using h
      · have h1 : i - 1 < σ.steps.length := by omega
        simpa [List.getElem_append_left hlt, List.getElem_append_left h1] using h
    · have heq : i = σ.steps.length := by simp at hi; omega
      subst heq
      by_cases h0 : σ.steps.length = 0
      · have hnil : σ.steps = [] := List.eq_nil_of_length_eq_zero h0
        have htail : σ.tail = w := by simp [KDPath.tail, hnil]
        rw [htail] at hr
        simp only [h0, ↓reduceDIte]
        simpa [hnil] using hr
      · have htail : σ.tail = (σ.steps[σ.steps.length - 1]'(by omega)).1 := by
          simp [KDPath.tail, list_getLast?_eq_getElem σ.steps h0]
        rw [htail] at hr
        simp only [h0, ↓reduceDIte]
        have hget1 : ((σ.steps ++ [(u, G)])[σ.steps.length - 1]'(by simp)).1 =
            (σ.steps[σ.steps.length - 1]'(by omega)).1 := by
          rw [List.getElem_append_left (by omega)]
        have hget2 : ((σ.steps ++ [(u, G)])[σ.steps.length]'(by simp)).1 = u := by simp
        rwa [hget1, hget2]

private theorem KDPath.extend_tail {W : Type} {N : KripkeModel W} {c : ℕ} {w : W}
    (σ : KDPath N c w) (u : W) (G : AgentGroup) (hr : N.R c σ.tail u) :
    (σ.extend u G hr).tail = u := by
  simp [KDPath.extend, KDPath.tail]

/-- Lemma `lem:sat-DtoKD` (1) (`main.tex:1435-1487`): an `L_D`-formula `φ` is `L_D`-satisfiable
if and only if `rewriteDtoKD φ` is `K^D_n`-satisfiable. -/
theorem lem_sat_DtoKD_equiv {φ : Formula} (hlang : φ.inLang LangMask.LD = true) :
    Satisfiable φ ↔ rewriteDtoKD φ ∈ KDnSat := by
  set c := φ.freshAgent
  constructor
  · rintro ⟨W, M, w, hmod⟩
    let M0 := M.withUpdAssign c ∅
    have hρ' : Models M0 w (rewriteDtoKD' c φ) :=
      (models_rewriteDtoKD'_of_fresh M hlang φ.freshAgent_not_mem w).mp hmod
    have hmu_valid : ∀ (u : W) (χ : Formula), χ ∈ muDtoKD φ → Models M0 u χ := by
      intro u χ hχ
      unfold muDtoKD at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hχ
      rcases hχ with (((⟨ψ, _, a, _, rfl⟩ | ⟨ψ, _, G, _, rfl⟩) | ⟨ψ, _, a, _, rfl⟩) |
          ⟨ψ, _, G, _, rfl⟩)
      · -- (3a) symmetry of K_a
        rw [models_and]
        simp only [Models_imp, Models_neg, Models_know]
        refine ⟨?_, ?_⟩
        · intro hψ v hsub hnot; exact hnot u (by rwa [M0.symmetry]) hψ
        · intro hnn
          by_contra hnot
          exact hnn fun v hsub hv => hnot (hv u (by rwa [M0.symmetry]))
      · -- (3b) symmetry of D_G
        rw [models_and]
        simp only [Models_imp, Models_neg, Models_distrib]
        refine ⟨?_, ?_⟩
        · intro hψ v hsub hnot; exact hnot u (by rwa [M0.symmetry]) hψ
        · intro hnn
          by_contra hnot
          exact hnn fun v hsub hv => hnot (hv u (by rwa [M0.symmetry]))
      · -- (3c) D_{a,c} ψ ↔ K_a ψ (since M0.C c = ∅)
        rw [models_iff]
        simp only [Models_distrib, Models_know]
        have hEq : ∀ v : W,
            M0.groupUnionCap (a, [c]) ⊆ M0.E u v ↔ M0.C a ⊆ M0.E u v := by
          intro v; constructor
          · intro hsub s hs
            exact hsub ⟨a, by simp [AgentGroup.toList_def], hs⟩
          · intro hsub s ⟨b, hb, hsb⟩
            simp only [AgentGroup.toList_def, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hsub hsb
            · simp [M0, WeightedModel.withUpdAssign_def, updAssign_def] at hsb
        exact ⟨fun h v hv => h v ((hEq v).mpr hv), fun h v hv => h v ((hEq v).mp hv)⟩
      · -- (3c) D_{G∪{c}} ψ ↔ D_G ψ
        rw [models_iff]
        simp only [Models_distrib]
        have hEq : ∀ v : W,
            M0.groupUnionCap (c, G.1 :: G.2) ⊆ M0.E u v ↔ M0.groupUnionCap G ⊆ M0.E u v := by
          intro v; constructor
          · intro hsub s ⟨b, hb, hsb⟩
            exact hsub ⟨b, List.mem_cons_of_mem c hb, hsb⟩
          · intro hsub s ⟨b, hb, hsb⟩
            simp only [AgentGroup.toList_def, List.mem_cons] at hb
            rcases hb with rfl | hb'
            · simp [M0, WeightedModel.withUpdAssign_def, updAssign_def] at hsb
            · exact hsub ⟨b, by simpa [AgentGroup.toList_def] using hb', hsb⟩
        exact ⟨fun h v hv => h v ((hEq v).mpr hv), fun h v hv => h v ((hEq v).mp hv)⟩
    have hρ : Models M0 w (rewriteDtoKD φ) := by
      unfold rewriteDtoKD
      rw [models_and, models_bigAnd]
      refine ⟨hρ', ?_⟩
      intro f hf
      rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
      exact (models_iterK_stepReach_iff M0 c _ i w).mpr fun u _ =>
        models_bigAnd.mpr fun χ hχ => hmu_valid u χ hχ
    exact ⟨rewriteDtoKD_inLang hlang, W, M0.toKripke, w,
      (models_iff_toKripke M0 (rewriteDtoKD_inLang hlang) w).mp hρ⟩
  · rintro ⟨_, W, N, w, hmod⟩
    unfold rewriteDtoKD at hmod
    rw [kripkeModels_and, kripkeModels_bigAnd] at hmod
    rcases hmod with ⟨hρ'w, hallK⟩
    have hmuAt : ∀ (σ : KDPath N c w), σ.steps.length ≤ φ.tokens.length →
        ∀ χ ∈ muDtoKD φ, KripkeModels N σ.tail χ := by
      intro σ hlen χ hχ
      have hi : Formula.iterK c σ.steps.length (Formula.bigAnd (muDtoKD φ)) ∈
          (List.range (φ.tokens.length + 1)).map
            (fun i => Formula.iterK c i (Formula.bigAnd (muDtoKD φ))) :=
        List.mem_map.mpr ⟨σ.steps.length, List.mem_range.mpr (by omega), rfl⟩
      have hiter := (kripkeModels_iterK_iff N c _ σ.steps.length w).mp (hallK _ hi)
      exact kripkeModels_bigAnd.mp (hiter σ.tail σ.stepReach_tail) χ hχ
    let edgeRel (σ σ' : KDPath N c w) (G : AgentGroup) : Prop :=
      (σ.steps = σ'.steps ++ [(σ.tail, G)] ∨ σ'.steps = σ.steps ++ [(σ'.tail, G)]) ∧
      ((∀ b ∈ G.toList, N.R b σ.tail σ'.tail) ∨ (∀ b ∈ G.toList, N.R b σ'.tail σ.tail))
    let σ₀ : KDPath N c w := ⟨[], fun _ hi => by simp at hi⟩
    let M : WeightedModel (KDPath N c w) :=
      { nonempty := ⟨σ₀⟩
        E := fun σ σ' => {s : ℕ | ∃ G : AgentGroup, edgeRel σ σ' G ∧ s ∈ G.toList}
        C := fun a => {a}
        val := fun σ => {p | N.V σ.tail p}
        symmetry := fun σ σ' => by
          ext s; simp only [Set.mem_ofPred_eq, edgeRel]
          exact exists_congr fun G => and_congr_left fun _ =>
            and_congr or_comm or_comm
        positivity := fun σ σ' h => by
          exfalso
          have hfin : ({s : ℕ | ∃ G : AgentGroup, edgeRel σ σ' G ∧
            s ∈ G.toList} : Set ℕ).Finite := by
            by_cases h1 : ∃ G, σ.steps = σ'.steps ++ [(σ.tail, G)]
            · rcases h1 with ⟨G₀, hG₀⟩
              refine (G₀.toList.finite_toSet).subset fun s hs => ?_
              rcases hs with ⟨G, ⟨hL | hR, _⟩, hsG⟩
              · have hG : G = G₀ := by
                  have := List.append_cancel_left (hL.symm.trans hG₀)
                  simpa using this
                subst hG; exact hsG
              · have : σ.steps.length = σ'.steps.length + 1 := by rw [hG₀]; simp
                have : σ'.steps.length = σ.steps.length + 1 := by rw [hR]; simp
                omega
            · by_cases h2 : ∃ G, σ'.steps = σ.steps ++ [(σ'.tail, G)]
              · rcases h2 with ⟨G₀, hG₀⟩
                refine (G₀.toList.finite_toSet).subset fun s hs => ?_
                rcases hs with ⟨G, ⟨hL | hR, _⟩, hsG⟩
                · exact absurd ⟨G, hL⟩ h1
                · have hG : G = G₀ := by
                    have := List.append_cancel_left (hR.symm.trans hG₀)
                    simpa using this
                  subst hG; exact hsG
              · refine Set.finite_empty.subset fun s hs => ?_
                rcases hs with ⟨G, ⟨hL | hR, _⟩, _⟩
                · exact absurd ⟨G, hL⟩ h1
                · exact absurd ⟨G, hR⟩ h2
          rw [h] at hfin
          exact Set.infinite_univ hfin }
    have htruth : ∀ ψ ∈ φ.subformulas, ∀ (σ : KDPath N c w),
        σ.steps.length + ψ.modalDepth ≤ φ.tokens.length →
        (KripkeModels N σ.tail (rewriteDtoKD' c ψ) ↔ Models M σ ψ) := by
      intro ψ hsub
      induction ψ with
      | atom p => intro σ _; rfl
      | neg χ ih =>
        intro σ hle
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        exact not_congr (ih hχ σ (by simpa using hle))
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro σ hle
        have h1 : χ₁ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ₁ (by simp [χ₁.mem_subformulas_self])
        have h2 : χ₂ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ₂ (by simp [χ₂.mem_subformulas_self])
        simp only [Formula.modalDepth_imp] at hle
        exact imp_congr (ih₁ h1 σ (by omega)) (ih₂ h2 σ (by omega))
      | know a χ ih =>
        intro σ hle
        have ha_mem : a ∈ φ.agentsList :=
          Formula.agentsList_subformula_subset hsub a (by simp [Formula.agentsList,
            tokenAgents_know])
        have hne : a ≠ c := Nat.ne_of_lt (φ.lt_freshAgent ha_mem)
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [Formula.modalDepth_know] at hle
        simp only [rewriteDtoKD', beq_iff_eq, hne, ↓reduceIte]
        constructor
        · intro hK σ' hsubE
          have haE : a ∈ M.E σ σ' := hsubE (Set.mem_singleton a)
          rcases haE with ⟨G, ⟨hstep, hrel⟩, haG⟩
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            rcases hstep with hL | hR
            · have : σ.steps.length = σ'.steps.length + 1 := by rw [hL]; simp
              omega
            · have : σ'.steps.length = σ.steps.length + 1 := by rw [hR]; simp
              omega
          rw [← ih hχ σ' hlen']
          have hKa : KripkeModels N σ.tail (.know a (rewriteDtoKD' c χ)) := by
            have heqMem : (Formula.distrib (a, [c]) (rewriteDtoKD' c χ)).iff
                (.know a (rewriteDtoKD' c χ)) ∈ muDtoKD φ := by
              unfold muDtoKD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              refine Or.inl (Or.inr ⟨rewriteDtoKD' c χ,
                ⟨χ, Formula.mem_closure_of_subformula hχ, rfl⟩,
                a, List.mem_cons_of_mem _ ha_mem, rfl⟩)
            have heq := hmuAt σ (by omega) _ heqMem
            rw [kripkeModels_iff] at heq
            exact heq.mp hK
          rcases hrel with hfwd | hbwd
          · exact hKa σ'.tail (hfwd a haG)
          · by_contra hnot
            set χ' := rewriteDtoKD' c χ
            have hsymMem : (χ'.imp (.know a (.neg (.know a (.neg χ'))))).and
                ((Formula.neg (.know a (.neg (.know a χ')))).imp χ') ∈ muDtoKD φ := by
              unfold muDtoKD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              refine Or.inl (Or.inl (Or.inl ⟨χ',
                ⟨χ, Formula.mem_closure_of_subformula hχ, rfl⟩,
                a, List.mem_cons_of_mem _ ha_mem, rfl⟩))
            have hsym := hmuAt σ' (by omega) _ hsymMem
            rw [kripkeModels_and] at hsym
            have hnn : ¬ KripkeModels N σ'.tail (.neg (.know a (.neg (.know a χ')))) :=
              fun hn => hnot (hsym.2 hn)
            simp only [KripkeModels_neg, KripkeModels_know, not_not] at hnn
            exact hnn σ.tail (hbwd a haG) hKa
        · intro hM u hall
          have hra : N.R a σ.tail u := hall a (by simp [AgentGroup.toList_def])
          have hrc : N.R c σ.tail u := hall c (by simp [AgentGroup.toList_def])
          let σ' := σ.extend u (a, [c]) hrc
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            simp [σ', KDPath.extend]; omega
          rw [← σ.extend_tail u (a, [c]) hrc, ih hχ σ' hlen']
          apply hM σ'
          intro s hs
          rw [Set.mem_singleton_iff.mp hs]
          refine ⟨(a, [c]), ⟨Or.inr ?_, Or.inl ?_⟩, by simp [AgentGroup.toList_def]⟩
          · simp [σ', KDPath.extend, KDPath.tail]
          · intro b hb
            simp only [AgentGroup.toList_def, List.mem_cons, List.not_mem_nil, or_false] at hb
            rw [σ.extend_tail]
            rcases hb with rfl | rfl
            · exact hra
            · exact hrc
      | distrib G χ ih =>
        intro σ hle
        have hG_mem : G ∈ φ.explicitGroups :=
          Formula.explicitGroups_subformula_subset hsub G (by simp)
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [Formula.modalDepth_distrib] at hle
        simp only [rewriteDtoKD']
        constructor
        · intro hD σ' hsubE
          have hG1 : G.1 ∈ M.E σ σ' :=
            hsubE ⟨G.1, by simp [AgentGroup.toList_def], Set.mem_singleton G.1⟩
          rcases hG1 with ⟨G', ⟨hstep, hrel⟩, _⟩
          have hGsub : ∀ b ∈ G.toList, b ∈ G'.toList := by
            intro b hb
            have hbE : b ∈ M.E σ σ' :=
              hsubE ⟨b, hb, Set.mem_singleton b⟩
            rcases hbE with ⟨G'', ⟨hstep'', _⟩, hbG''⟩
            have hEq : G'' = G' := by
              rcases hstep with hL | hR <;> rcases hstep'' with hL'' | hR''
              · have := List.append_cancel_left (hL''.symm.trans hL); simpa using this
              · have : σ.steps.length = σ'.steps.length + 1 := by rw [hL]; simp
                have : σ'.steps.length = σ.steps.length + 1 := by rw [hR'']; simp
                omega
              · have : σ'.steps.length = σ.steps.length + 1 := by rw [hR]; simp
                have : σ.steps.length = σ'.steps.length + 1 := by rw [hL'']; simp
                omega
              · have := List.append_cancel_left (hR''.symm.trans hR); simpa using this
            rwa [← hEq]
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            rcases hstep with hL | hR
            · have : σ.steps.length = σ'.steps.length + 1 := by rw [hL]; simp
              omega
            · have : σ'.steps.length = σ.steps.length + 1 := by rw [hR]; simp
              omega
          rw [← ih hχ σ' hlen']
          have hDG : KripkeModels N σ.tail (.distrib G (rewriteDtoKD' c χ)) := by
            have heqMem : (Formula.distrib (c, G.1 :: G.2) (rewriteDtoKD' c χ)).iff
                (.distrib G (rewriteDtoKD' c χ)) ∈ muDtoKD φ := by
              unfold muDtoKD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              refine Or.inr ⟨rewriteDtoKD' c χ,
                ⟨χ, Formula.mem_closure_of_subformula hχ, rfl⟩,
                G, hG_mem, rfl⟩
            have heq := hmuAt σ (by omega) _ heqMem
            rw [kripkeModels_iff] at heq
            exact heq.mp hD
          rcases hrel with hfwd | hbwd
          · exact hDG σ'.tail fun b hb => hfwd b (hGsub b hb)
          · by_contra hnot
            set χ' := rewriteDtoKD' c χ
            have hsymMem : (χ'.imp (.distrib G (.neg (.distrib G (.neg χ'))))).and
                ((Formula.neg (.distrib G (.neg (.distrib G χ')))).imp χ') ∈ muDtoKD φ := by
              unfold muDtoKD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              refine Or.inl (Or.inl (Or.inr ⟨χ',
                ⟨χ, Formula.mem_closure_of_subformula hχ, rfl⟩,
                G, hG_mem, rfl⟩))
            have hsym := hmuAt σ' (by omega) _ hsymMem
            rw [kripkeModels_and] at hsym
            have hnn : ¬ KripkeModels N σ'.tail (.neg (.distrib G (.neg (.distrib G χ')))) :=
              fun hn => hnot (hsym.2 hn)
            simp only [KripkeModels_neg, KripkeModels_distrib, not_not] at hnn
            exact hnn σ.tail (fun b hb => hbwd b (hGsub b hb)) hDG
        · intro hM u hall
          have hrc : N.R c σ.tail u := hall c (by simp [AgentGroup.toList_def])
          let σ' := σ.extend u (c, G.1 :: G.2) hrc
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            simp [σ', KDPath.extend]; omega
          rw [← σ.extend_tail u (c, G.1 :: G.2) hrc, ih hχ σ' hlen']
          apply hM σ'
          intro s hs
          rcases hs with ⟨b, hb, hsb⟩
          rw [Set.mem_singleton_iff.mp hsb]
          refine ⟨(c, G.1 :: G.2), ⟨Or.inr ?_, Or.inl ?_⟩, ?_⟩
          · simp [σ', KDPath.extend, KDPath.tail]
          · intro a ha; rw [σ.extend_tail]; exact hall a ha
          · exact List.mem_cons_of_mem c hb
      | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
      | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
        have hbad := Formula.inLang_of_mem_subformulas hlang hsub
        simp [LangMask.LD_def] at hbad
    have h0 : σ₀.steps.length + φ.modalDepth ≤ φ.tokens.length := by
      simpa [σ₀] using φ.modalDepth_le_tokens_length
    exact ⟨KDPath N c w, M, σ₀, (htruth φ φ.mem_subformulas_self σ₀ h0).mp hρ'w⟩

/-! ### Public equation API -/

section SatPSPACEAPI

theorem Formula.agentsList_def (φ : Formula) : φ.agentsList = φ.tokens.flatMap tokenAgents := rfl
theorem Formula.freshAgent_def (φ : Formula) : φ.freshAgent = φ.agentsList.foldl max 0 + 1 := rfl
theorem Formula.groupsList_def (φ : Formula) :
    φ.groupsList = φ.explicitGroups ++ φ.agentsList.map fun a => (a, []) := rfl
theorem tokenGroups_def (t : FormulaToken) :
    tokenGroups t = match t.1 with
      | .common | .distrib | .every | .field => [(t.2.1, t.2.2)]
      | _ => [] := rfl

@[simp] theorem rewriteDtoKD'_atom (c p : ℕ) : rewriteDtoKD' c (.atom p) = .atom p := rfl
@[simp] theorem rewriteDtoKD'_neg (c : ℕ) (ψ : Formula) :
    rewriteDtoKD' c (.neg ψ) = .neg (rewriteDtoKD' c ψ) := rfl
@[simp] theorem rewriteDtoKD'_imp (c : ℕ) (ψ χ : Formula) :
    rewriteDtoKD' c (.imp ψ χ) = .imp (rewriteDtoKD' c ψ) (rewriteDtoKD' c χ) := rfl
@[simp] theorem rewriteDtoKD'_know (c a : ℕ) (ψ : Formula) :
    rewriteDtoKD' c (.know a ψ) =
      if a == c then .know a (rewriteDtoKD' c ψ) else .distrib (a, [c]) (rewriteDtoKD' c ψ) := rfl
@[simp] theorem rewriteDtoKD'_distrib (c : ℕ) (G : AgentGroup) (ψ : Formula) :
    rewriteDtoKD' c (.distrib G ψ) = .distrib (c, G.1 :: G.2) (rewriteDtoKD' c ψ) := rfl

theorem rewriteDtoKD_def (φ : Formula) :
    rewriteDtoKD φ =
      let c := φ.freshAgent
      let conj := Formula.bigAnd (muDtoKD φ)
      (rewriteDtoKD' c φ).and
        (Formula.bigAnd ((List.range (φ.tokens.length + 1)).map fun i => Formula.iterK c i conj)) :=
  rfl

theorem muDtoKD_def (φ : Formula) :
    muDtoKD φ =
      let c := φ.freshAgent; let cl' := φ.closure.map (rewriteDtoKD' c)
      let ags := c :: φ.agentsList; let grps := φ.explicitGroups
      let symA := cl'.flatMap fun ψ => ags.map fun a =>
        (ψ.imp (.know a (.neg (.know a (.neg ψ))))).and
          ((Formula.neg (.know a (.neg (.know a ψ)))).imp ψ)
      let symG := cl'.flatMap fun ψ => grps.map fun G =>
        (ψ.imp (.distrib G (.neg (.distrib G (.neg ψ))))).and
          ((Formula.neg (.distrib G (.neg (.distrib G ψ)))).imp ψ)
      let eqA := cl'.flatMap fun ψ => ags.map fun a => (Formula.distrib (a, [c]) ψ).iff (.know a ψ)
      let eqG := cl'.flatMap fun ψ => grps.map fun G =>
        (Formula.distrib (c, G.1 :: G.2) ψ).iff (.distrib G ψ)
      symA ++ symG ++ eqA ++ eqG := rfl

end SatPSPACEAPI

end Papers.arxiv_2504_01733
