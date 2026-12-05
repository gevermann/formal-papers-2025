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

public import Papers.arxiv_2504_01733.SatPSPACE

import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Semantics: Rewriting `L_DEF` to `L_D` (Definition `def:re-toD`, Lemma `lem:sat-toD`)

This module formalizes Definition `def:re-toD` and Lemma `lem:sat-toD` of Liang and Wáng
(`arXiv:2504.01733`), establishing satisfiability preservation for the rewriting from `L_DEF`
to `L_D`.
-/

public section

namespace Papers.arxiv_2504_01733

/-! ### Definition `def:re-toD` and Lemma `lem:sat-toD` (`L_DEF → L_D`) -/

/-- Designated agent map `f(op, G)` for Definition `def:re-toD` (Convention `conv:agents`).
`op = 0` for `K_a`, `1` for `D_G`, `2` for `E_G`, `3` for `F_G`, all strictly greater than `c`. -/
@[expose] def desigAgent (c : ℕ) (grps : List AgentGroup) (op : ℕ) (G : AgentGroup) : ℕ :=
  c + 1 + 4 * grps.idxOf G + op

private theorem desigAgent_gt_c (c : ℕ) (grps : List AgentGroup) (op : ℕ) (G : AgentGroup) :
    c < desigAgent c grps op G := by
  unfold desigAgent; omega

private theorem desigAgent_inj {c : ℕ} {grps : List AgentGroup}
    {op₁ op₂ : ℕ} {G₁ G₂ : AgentGroup}
    (hop₁ : op₁ < 4) (hop₂ : op₂ < 4) (hG₁ : G₁ ∈ grps) (hG₂ : G₂ ∈ grps)
    (heq : desigAgent c grps op₁ G₁ = desigAgent c grps op₂ G₂) :
    op₁ = op₂ ∧ G₁ = G₂ := by
  unfold desigAgent at heq
  have hop : op₁ = op₂ := by omega
  have hidx : grps.idxOf G₁ = grps.idxOf G₂ := by omega
  have h1 : grps[grps.idxOf G₁]'(List.idxOf_lt_length_iff.mpr hG₁) = G₁ :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hG₁)
  have h2 : grps[grps.idxOf G₂]'(List.idxOf_lt_length_iff.mpr hG₂) = G₂ :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hG₂)
  refine ⟨hop, ?_⟩
  rw [← h1, ← h2]
  congr 1

/-- Steps (2)–(3) of Definition `def:re-toD`: rewrite `K_a, D_G, E_G, F_G` to
`D_{c, f(op, G)}` while preserving `K_c`. -/
@[expose] def rewriteToD23 (c : ℕ) (grps : List AgentGroup) : Formula → Formula
  | .atom p => .atom p
  | .neg ψ => .neg (rewriteToD23 c grps ψ)
  | .imp ψ χ => .imp (rewriteToD23 c grps ψ) (rewriteToD23 c grps χ)
  | .know a ψ =>
    if a == c then .know a (rewriteToD23 c grps ψ)
    else .distrib (c, [desigAgent c grps 0 (a, [])]) (rewriteToD23 c grps ψ)
  | .distrib G ψ => .distrib (c, [desigAgent c grps 1 G]) (rewriteToD23 c grps ψ)
  | .every G ψ => .distrib (c, [desigAgent c grps 2 G]) (rewriteToD23 c grps ψ)
  | .field G ψ => .distrib (c, [desigAgent c grps 3 G]) (rewriteToD23 c grps ψ)
  | ψ => ψ

theorem rewriteToD23_inLang {c : ℕ} {grps : List AgentGroup} {φ : Formula}
    (h : φ.inLang LangMask.LDEF = true) :
    (rewriteToD23 c grps φ).inLang LangMask.LD = true := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih =>
    simpa [rewriteToD23] using ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [rewriteToD23, ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LDEF = true := by simpa using h
    unfold rewriteToD23
    split_ifs
    · simp only [Formula.inLang_know, ih hψ]
    · rw [Formula.inLang_distrib, ih hψ]; simp [LangMask.LD_def]
  | distrib _ ψ ih | every _ ψ ih | field _ ψ ih =>
    have hψ : ψ.inLang LangMask.LDEF = true := by
      simpa [LangMask.LDEF_def] using h
    rw [rewriteToD23, Formula.inLang_distrib, ih hψ]
    simp [LangMask.LD_def]
  | common _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LDEF_def] at h

/-- Subset test on `AgentGroup` lists (`G ⊆ H`). -/
@[expose] def groupSubset (G H : AgentGroup) : Bool :=
  G.toList.all fun a => H.toList.elem a

/-- Non-empty intersection test on `AgentGroup` lists (`I ∩ J ≠ ∅`). -/
@[expose] def groupInter (I J : AgentGroup) : Bool :=
  I.toList.any fun a => J.toList.elem a

/-- Schema list `μ(φ)` of Definition `def:re-toD` (1a)–(1g) (`main.tex:1515-1524`). -/
@[expose] def muToD (φ : Formula) : List Formula :=
  let cl := φ.closure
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

/-- Step (1) `ρ₁(φ)` of Definition `def:re-toD`. -/
@[expose] def rewriteToD1 (φ : Formula) : Formula :=
  let c := φ.freshAgent
  let conj := Formula.bigAnd (muToD φ)
  φ.and (Formula.bigAnd ((List.range (φ.tokens.length + 1)).map fun i => Formula.iterK c i conj))

/-- Full rewriting `ρ(φ) = ρ_{23}(ρ₁(φ))` of Definition `def:re-toD` (`main.tex:1511-1532`). -/
@[expose] def rewriteToD (φ : Formula) : Formula :=
  rewriteToD23 φ.freshAgent φ.groupsList (rewriteToD1 φ)

theorem rewriteToD1_inLang {φ : Formula} (h : φ.inLang LangMask.LDEF = true) :
    (rewriteToD1 φ).inLang LangMask.LDEF = true := by
  unfold rewriteToD1
  have hcl : ∀ ψ ∈ φ.closure, ψ.inLang LangMask.LDEF = true :=
    fun ψ hψ => Formula.inLang_of_mem_closure h hψ
  have hmu : ∀ χ ∈ muToD φ, χ.inLang LangMask.LDEF = true := by
    intro χ hχ
    unfold muToD at hχ
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
    rcases hχ with ((((((⟨ψ, hψ, _, _, _, _, rfl⟩ | ⟨ψ, hψ, _, _, _, _, rfl⟩) |
        ⟨ψ, hψ, _, _, _, _, rfl⟩) | ⟨ψ, hψ, _, _, _, _, rfl⟩) |
        ⟨ψ, hψ, _, _, _, _, rfl⟩) | ⟨ψ, hψ, I, _, rfl⟩) | ⟨ψ, hψ, _, _, rfl⟩)
    · simp only [Formula.inLang_imp, Formula.inLang_field, Formula.inLang_know, hcl ψ hψ]
      simp [LangMask.LDEF_def]
    · simp only [Formula.inLang_imp, Formula.inLang_know, Formula.inLang_distrib, hcl ψ hψ]
      simp [LangMask.LDEF_def]
    · simp only [Formula.inLang_imp, Formula.inLang_field, hcl ψ hψ]
      simp [LangMask.LDEF_def]
    · simp only [Formula.inLang_imp, Formula.inLang_distrib, hcl ψ hψ]
      simp [LangMask.LDEF_def]
    · simp only [Formula.inLang_imp, Formula.inLang_field, Formula.inLang_distrib, hcl ψ hψ]
      simp [LangMask.LDEF_def]
    · have hba : (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)).inLang LangMask.LDEF =
          true := inLang_bigAnd fun f hf => by
        rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
        simp [hcl ψ hψ]
      simp only [Formula.iff_def, Formula.and_def, Formula.inLang_neg, Formula.inLang_imp,
        Formula.inLang_every, hcl ψ hψ, hba]
      simp [LangMask.LDEF_def]
    · simp only [Formula.iff_def, Formula.and_def, Formula.inLang_neg, Formula.inLang_imp,
        Formula.inLang_distrib, Formula.inLang_every, Formula.inLang_field, Formula.inLang_know,
        hcl ψ hψ]
      simp [LangMask.LDEF_def]
  simp only [Formula.and_def, Formula.inLang_neg, Formula.inLang_imp, Bool.and_eq_true]
  refine ⟨h, inLang_bigAnd fun f hf => ?_⟩
  rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
  exact inLang_iterK (inLang_bigAnd hmu)

theorem rewriteToD_inLang {φ : Formula} (h : φ.inLang LangMask.LDEF = true) :
    (rewriteToD φ).inLang LangMask.LD = true :=
  rewriteToD23_inLang (rewriteToD1_inLang h)

/-- Helper: bitmask for a group `G` relative to `A_φ`. -/
private def groupMask (ags : List ℕ) (G : AgentGroup) : ℕ :=
  G.toList.foldl (fun acc a => acc ||| (1 <<< ags.idxOf a)) 0

private theorem groupMask_lt_and_testBit (ags : List ℕ) (G : AgentGroup)
    (hG : ∀ a ∈ G.toList, a ∈ ags) :
    groupMask ags G < 2 ^ ags.length ∧
    ∀ j : ℕ, (groupMask ags G).testBit j = true ↔ ∃ a ∈ G.toList, ags.idxOf a = j := by
  unfold groupMask
  suffices h : ∀ (l : List ℕ) (init : ℕ),
      (∀ a ∈ l, a ∈ ags) →
      init < 2 ^ ags.length →
      (l.foldl (fun acc a => acc ||| (1 <<< ags.idxOf a)) init < 2 ^ ags.length ∧
       ∀ j, (l.foldl (fun acc a => acc ||| (1 <<< ags.idxOf a)) init).testBit j = true ↔
         init.testBit j = true ∨ ∃ a ∈ l, ags.idxOf a = j) by
    have h0 := h G.toList 0 hG (Nat.two_pow_pos ags.length)
    refine ⟨h0.1, fun j => ?_⟩
    simpa [Nat.zero_testBit] using h0.2 j
  intro l
  induction l with
  | nil => intro init _ hlt; simp [hlt]
  | cons a rest ih =>
    intro init hall hlt
    have ha : a ∈ ags := hall a (List.mem_cons_self ..)
    have hidx : ags.idxOf a < ags.length := List.idxOf_lt_length_iff.mpr ha
    have hpow : (1 <<< ags.idxOf a) < 2 ^ ags.length := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by omega) hidx
    have hor : (init ||| (1 <<< ags.idxOf a)) < 2 ^ ags.length :=
      Nat.or_lt_two_pow hlt hpow
    have hrec := ih (init ||| (1 <<< ags.idxOf a))
      (fun b hb => hall b (List.mem_cons_of_mem _ hb)) hor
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

/-- Paths for the right-to-left unravelling model of `lem:sat-toD`. -/
private structure DefPath {W : Type} (M : WeightedModel W) (c : ℕ)
    (grps : List AgentGroup) (w : W) where
  steps : List (W × AgentGroup × Bool)
  mem_grps : ∀ p ∈ steps, p.2.1 ∈ grps
  chain : ∀ i (hi : i < steps.length),
    M.C c ⊆ M.E (if _ : i = 0 then w else (steps[i - 1]'(by omega)).1) (steps[i]'hi).1

private def DefPath.tail {W : Type} {M : WeightedModel W} {c : ℕ}
    {grps : List AgentGroup} {w : W} (σ : DefPath M c grps w) : W :=
  match σ.steps.getLast? with
  | none => w
  | some p => p.1

private theorem list_getLast?_eq_getElem_def {α : Type*} (l : List α) (h : 0 < l.length) :
    l.getLast? = some (l[l.length - 1]'(by omega)) := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have ht : 0 < (b :: t').length := by simp
      simpa using ih ht

private theorem DefPath.stepReach_tail {W : Type} {M : WeightedModel W} {c : ℕ}
    {grps : List AgentGroup} {w : W} (σ : DefPath M c grps w) :
    StepReach (fun x y => M.C c ⊆ M.E x y) σ.steps.length w σ.tail := by
  rcases σ with ⟨steps, mem_grps, chain⟩
  induction steps using List.reverseRecOn with
  | nil => exact .zero w
  | append_singleton xs p ih =>
    have hmem : ∀ q ∈ xs, q.2.1 ∈ grps := fun q hq => mem_grps q (by simp [hq])
    have hxs : ∀ i (hi : i < xs.length),
        M.C c ⊆ M.E (if _ : i = 0 then w else (xs[i - 1]'(by omega)).1) (xs[i]'hi).1 := by
      intro i hi
      have h := chain i (by simp; omega)
      split_ifs at h ⊢ with h0
      · simpa [List.getElem_append_left hi] using h
      · have h1 : i - 1 < xs.length := by omega
        simpa [List.getElem_append_left hi, List.getElem_append_left h1] using h
    have hlast := chain xs.length (by simp)
    have hpre := ih hmem hxs
    have htail_eq : DefPath.tail ⟨xs ++ [p], mem_grps, chain⟩ = p.1 := by simp [DefPath.tail]
    rw [htail_eq, List.length_append, List.length_singleton]
    refine .succ hpre ?_
    by_cases h0 : xs.length = 0
    · have hnil : xs = [] := List.eq_nil_of_length_eq_zero h0
      have htail0 : DefPath.tail ⟨xs, hmem, hxs⟩ = w := by simp [DefPath.tail, hnil]
      rw [htail0]
      simp only [h0, ↓reduceDIte] at hlast
      simpa [hnil] using hlast
    · have hpos : 0 < xs.length := Nat.pos_of_ne_zero h0
      have htail1 : DefPath.tail ⟨xs, hmem, hxs⟩ = (xs[xs.length - 1]'(by omega)).1 := by
        simp [DefPath.tail, list_getLast?_eq_getElem_def xs hpos]
      rw [htail1]
      simp only [h0, ↓reduceDIte] at hlast
      have h1 : xs.length - 1 < xs.length := by omega
      have hget1 : ((xs ++ [p])[xs.length - 1]'(by simp)).1 = (xs[xs.length - 1]'h1).1 := by
        rw [List.getElem_append_left h1]
      have hget2 : ((xs ++ [p])[xs.length]'(by simp)).1 = p.1 := by simp
      rwa [hget1, hget2] at hlast

private def DefPath.extend {W : Type} {M : WeightedModel W} {c : ℕ}
    {grps : List AgentGroup} {w : W} (σ : DefPath M c grps w) (u : W) (G : AgentGroup)
    (sign : Bool) (hG : G ∈ grps) (hr : M.C c ⊆ M.E σ.tail u) : DefPath M c grps w where
  steps := σ.steps ++ [(u, G, sign)]
  mem_grps := by
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact σ.mem_grps q hq
    · exact hG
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
        have htail : σ.tail = w := by simp [DefPath.tail, hnil]
        rw [htail] at hr
        simp only [h0, ↓reduceDIte]
        simpa [hnil] using hr
      · have hpos : 0 < σ.steps.length := Nat.pos_of_ne_zero h0
        have htail : σ.tail = (σ.steps[σ.steps.length - 1]'(by omega)).1 := by
          simp [DefPath.tail, list_getLast?_eq_getElem_def σ.steps hpos]
        rw [htail] at hr
        simp only [h0, ↓reduceDIte]
        have h1 : σ.steps.length - 1 < σ.steps.length := by omega
        rw [List.getElem_append_left h1]
        simpa using hr

private theorem DefPath.extend_tail {W : Type} {M : WeightedModel W} {c : ℕ}
    {grps : List AgentGroup} {w : W} (σ : DefPath M c grps w) (u : W)
    (G : AgentGroup) (sign : Bool) (hG : G ∈ grps) (hr : M.C c ⊆ M.E σ.tail u) :
    (σ.extend u G sign hG hr).tail = u := by
  simp [DefPath.extend, DefPath.tail]

/-- Lemma `lem:sat-toD` (`main.tex:1534-1633`): an `L_DEF`-formula `φ` is satisfiable if and only
if `rewriteToD φ` is satisfiable (in `L_D`). -/
theorem lem_sat_toD {φ : Formula} (hlang : φ.inLang LangMask.LDEF = true) :
    Satisfiable φ ↔ Satisfiable (rewriteToD φ) := by
  set c := φ.freshAgent
  set ags := φ.agentsList
  set grps := φ.groupsList
  constructor
  · -- Left to right
    rintro ⟨W, M, w, hmod⟩
    -- All formulas in `muToD φ` are valid in `M`.
    have hmu_valid : ∀ (u : W) (χ : Formula), χ ∈ muToD φ → Models M u χ := by
      intro u χ hχ
      unfold muToD at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
      rcases hχ with ((((((⟨ψ, _, G, _, a, ha, rfl⟩ | ⟨ψ, _, G, _, a, ha, rfl⟩) |
          ⟨ψ, _, G, _, H, ⟨_, hGH⟩, rfl⟩) | ⟨ψ, _, G, _, H, ⟨_, hGH⟩, rfl⟩) |
          ⟨ψ, _, I, _, J, ⟨_, hIJ⟩, rfl⟩) | ⟨ψ, _, I, _, rfl⟩) | ⟨ψ, _, a, _, rfl⟩)
      · -- (1a) F_G ψ → K_a ψ (a ∈ G)
        intro hF v hsub
        exact hF v fun s hs => hsub (hs a ha)
      · -- (1b) K_a ψ → D_G ψ (a ∈ G)
        intro hK v hsub
        exact hK v fun s hs => hsub ⟨a, ha, hs⟩
      · -- (1c) F_H ψ → F_G ψ (G ⊆ H)
        have hsubGH : ∀ b ∈ G.toList, b ∈ H.toList := by
          simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hGH
          exact hGH
        intro hFH v hsub
        exact hFH v fun s hs => hsub fun b hb => hs b (hsubGH b hb)
      · -- (1d) D_G ψ → D_H ψ (G ⊆ H)
        have hsubGH : ∀ b ∈ G.toList, b ∈ H.toList := by
          simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hGH
          exact hGH
        intro hDG v hsub
        exact hDG v fun s ⟨b, hb, hsb⟩ => hsub ⟨b, hsubGH b hb, hsb⟩
      · -- (1e) F_I ψ → D_J ψ (I ∩ J ≠ ∅)
        simp only [groupInter, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hIJ
        rcases hIJ with ⟨b, hbI, hbJ⟩
        intro hFI v hsub
        exact hFI v fun s hs => hsub ⟨b, hbJ, hs b hbI⟩
      · -- (1f) E_I ψ ↔ ⋀_{b ∈ I} K_b ψ
        rw [models_iff, models_bigAnd]
        simp only [Models_every]
        constructor
        · intro hE f hf
          rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
          exact hE b hb
        · intro hall b hb
          exact hall (.know b ψ) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      · -- (1g) D_{a} ↔ K_a, E_{a} ↔ K_a, F_{a} ↔ K_a
        rw [models_and, models_and, models_iff, models_iff, models_iff]
        simp only [Models_distrib, Models_every, Models_field, Models_know,
          WeightedModel.groupUnionCap_def, WeightedModel.groupInterCap_def,
          AgentGroup.toList_def, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨⟨fun h v hv => h v fun s ⟨b, hb, hsb⟩ => by subst hb; exact hv hsb,
          fun h v hv => h v fun s hs => hv ⟨a, rfl, hs⟩⟩,
          ⟨fun h v hv => h a rfl v hv, fun h b hb v hv => by subst hb; exact h v hv⟩,
          ⟨fun h v hv => h v fun s hs => hv (hs a rfl),
          fun h v hv => h v fun s hs => hv fun b hb => by subst hb; exact hs⟩⟩
    -- Build `M'` where skills encode designated agents and `c`.
    let edgeSet (u v : W) : Set ℕ :=
      {s | s = c ∨
        (∃ a ∈ ags, s = desigAgent c grps 0 (a, []) ∧ M.C a ⊆ M.E u v) ∨
        (∃ G ∈ grps, s = desigAgent c grps 1 G ∧ M.groupUnionCap G ⊆ M.E u v) ∨
        (∃ G ∈ grps, s = desigAgent c grps 2 G ∧ ∃ a ∈ G.toList, M.C a ⊆ M.E u v) ∨
        (∃ G ∈ grps, s = desigAgent c grps 3 G ∧ M.groupInterCap G ⊆ M.E u v)}
    let M' : WeightedModel W :=
      { nonempty := M.nonempty
        E := edgeSet
        C := fun a => {a}
        val := M.val
        symmetry := fun u v => by
          ext s; simp only [edgeSet, Set.mem_ofPred_eq, M.symmetry u v]
        positivity := fun u v h => by
          exfalso
          let bound := c + 1 + 4 * grps.length + 4
          have hmem : bound ∈ edgeSet u v := h ▸ Set.mem_univ bound
          simp only [edgeSet, Set.mem_ofPred_eq] at hmem
          rcases hmem with h0 | ⟨a, ha, h0, _⟩ | ⟨G, hG, h0, _⟩ | ⟨G, hG, h0, _⟩ |
              ⟨G, hG, h0, _⟩
          · omega
          · have hlt : grps.idxOf (a, []) < grps.length :=
              List.idxOf_lt_length_iff.mpr (by
                simp only [grps, Formula.groupsList_def, List.mem_append, List.mem_map]
                exact Or.inr ⟨a, ha, rfl⟩)
            unfold desigAgent at h0; omega
          · have hlt : grps.idxOf G < grps.length := List.idxOf_lt_length_iff.mpr hG
            unfold desigAgent at h0; omega
          · have hlt : grps.idxOf G < grps.length := List.idxOf_lt_length_iff.mpr hG
            unfold desigAgent at h0; omega
          · have hlt : grps.idxOf G < grps.length := List.idxOf_lt_length_iff.mpr hG
            unfold desigAgent at h0; omega }
    have hM'_in : ∀ (u v : W) (s : ℕ), s ∈ M'.E u v ↔
        s = c ∨
        (∃ a ∈ ags, s = desigAgent c grps 0 (a, []) ∧ M.C a ⊆ M.E u v) ∨
        (∃ G ∈ grps, s = desigAgent c grps 1 G ∧ M.groupUnionCap G ⊆ M.E u v) ∨
        (∃ G ∈ grps, s = desigAgent c grps 2 G ∧ ∃ a ∈ G.toList, M.C a ⊆ M.E u v) ∨
        (∃ G ∈ grps, s = desigAgent c grps 3 G ∧ M.groupInterCap G ⊆ M.E u v) :=
      fun _ _ _ => Iff.rfl
    have hpairSub : ∀ (u v : W) (d : ℕ),
        M'.groupUnionCap (c, [d]) ⊆ M'.E u v ↔ d ∈ M'.E u v := by
      intro u v d
      constructor
      · intro hsub
        exact hsub ⟨d, by simp [AgentGroup.toList_def], Set.mem_singleton d⟩
      · intro hd s ⟨b, hb, hsb⟩
        simp only [AgentGroup.toList_def, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [Set.mem_singleton_iff.mp hsb]; exact Or.inl rfl
        · rw [Set.mem_singleton_iff.mp hsb]; exact hd
    have hmem_sing : ∀ a ∈ ags, (a, []) ∈ grps := fun a ha => by
      simp only [grps, Formula.groupsList_def, List.mem_append, List.mem_map]
      exact Or.inr ⟨a, ha, rfl⟩
    have h23 : ∀ {ψ : Formula}, ψ.inLang LangMask.LDEF = true →
        (∀ a ∈ ψ.agentsList, a ∈ ags) → (∀ G ∈ ψ.explicitGroups, G ∈ grps) →
        ∀ u : W, Models M u ψ ↔ Models M' u (rewriteToD23 c grps ψ) := by
      intro ψ hψl hψa hψg
      induction ψ with
      | atom _ => intro _; rfl
      | neg χ ih =>
        intro u
        exact not_congr (ih (by simpa using hψl)
          (fun a ha => hψa a (Formula.agentsList_subformula_subset
            (by simp [χ.mem_subformulas_self]) a ha))
          (fun G hG => hψg G (by simpa using hG)) u)
      | imp χ₁ χ₂ ih₁ ih₂ =>
        have hl : χ₁.inLang LangMask.LDEF = true ∧ χ₂.inLang LangMask.LDEF = true := by
          simpa using hψl
        have ha1 : ∀ a ∈ χ₁.agentsList, a ∈ ags := fun a ha =>
          hψa a (Formula.agentsList_subformula_subset
            (by simp [χ₁.mem_subformulas_self]) a ha)
        have ha2 : ∀ a ∈ χ₂.agentsList, a ∈ ags := fun a ha =>
          hψa a (Formula.agentsList_subformula_subset
            (by simp [χ₂.mem_subformulas_self]) a ha)
        have hg1 : ∀ G ∈ χ₁.explicitGroups, G ∈ grps := fun G hG =>
          hψg G (by simp [hG])
        have hg2 : ∀ G ∈ χ₂.explicitGroups, G ∈ grps := fun G hG =>
          hψg G (by simp [hG])
        intro u; exact imp_congr (ih₁ hl.1 ha1 hg1 u) (ih₂ hl.2 ha2 hg2 u)
      | know a χ ih =>
        have ha : a ∈ ags := hψa a (by simp [Formula.agentsList_def])
        have hne : a ≠ c := Nat.ne_of_lt (φ.lt_freshAgent ha)
        have hχl : χ.inLang LangMask.LDEF = true := by simpa using hψl
        have hχa : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb =>
          hψa b (Formula.agentsList_subformula_subset
            (by simp [χ.mem_subformulas_self]) b hb)
        have hχg : ∀ G ∈ χ.explicitGroups, G ∈ grps := fun G hG =>
          hψg G (by simp [hG])
        intro u
        simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte, Models_know, ih hχl hχa hχg]
        refine forall_congr' fun v => imp_congr_left ?_
        rw [hpairSub u v, hM'_in]
        constructor
        · intro hsub; exact Or.inr (Or.inl ⟨a, ha, rfl, hsub⟩)
        · rintro (h0 | ⟨a', ha', h0, hsub⟩ | ⟨G, hG, h0, _⟩ | ⟨G, hG, h0, _⟩ | ⟨G, hG, h0, _⟩)
          · exact absurd h0 (Nat.ne_of_gt (desigAgent_gt_c c grps 0 (a, [])))
          · have hEq := (desigAgent_inj (by omega) (by omega) (hmem_sing a ha)
              (hmem_sing a' ha') h0).2
            have haEq : a = a' := congrArg Prod.fst hEq
            rwa [haEq]
          · exact absurd (desigAgent_inj (by omega) (by omega) (hmem_sing a ha) hG h0).1 (by omega)
          · exact absurd (desigAgent_inj (by omega) (by omega) (hmem_sing a ha) hG h0).1 (by omega)
          · exact absurd (desigAgent_inj (by omega) (by omega) (hmem_sing a ha) hG h0).1 (by omega)
      | distrib G χ ih =>
        have hG : G ∈ grps := hψg G (by simp)
        have hχl : χ.inLang LangMask.LDEF = true := by
          simpa [LangMask.LDEF_def] using hψl
        have hχa : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb =>
          hψa b (Formula.agentsList_subformula_subset
            (by simp [χ.mem_subformulas_self]) b hb)
        have hχg : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hψg H (by simp [hH])
        intro u
        simp only [rewriteToD23, Models_distrib, ih hχl hχa hχg]
        refine forall_congr' fun v => imp_congr_left ?_
        rw [hpairSub u v, hM'_in]
        constructor
        · intro hsub; exact Or.inr (Or.inr (Or.inl ⟨G, hG, rfl, hsub⟩))
        · rintro (h0 | ⟨a', ha', h0, _⟩ | ⟨G', hG', h0, hsub⟩ | ⟨G', hG', h0, _⟩ | ⟨G', hG', h0, _⟩)
          · exact absurd h0 (Nat.ne_of_gt (desigAgent_gt_c c grps 1 G))
          · exact absurd (desigAgent_inj (by omega) (by omega) hG (hmem_sing a' ha') h0).1
              (by omega)
          · have hEq := (desigAgent_inj (by omega) (by omega) hG hG' h0).2
            rwa [hEq]
          · exact absurd (desigAgent_inj (by omega) (by omega) hG hG' h0).1 (by omega)
          · exact absurd (desigAgent_inj (by omega) (by omega) hG hG' h0).1 (by omega)
      | every G χ ih =>
        have hG : G ∈ grps := hψg G (by simp)
        have hχl : χ.inLang LangMask.LDEF = true := by
          simpa [LangMask.LDEF_def] using hψl
        have hχa : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb =>
          hψa b (Formula.agentsList_subformula_subset
            (by simp [χ.mem_subformulas_self]) b hb)
        have hχg : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hψg H (by simp [hH])
        intro u
        simp only [rewriteToD23, Models_every, ih hχl hχa hχg]
        constructor
        · intro hE v hsub
          rw [hpairSub u v, hM'_in] at hsub
          rcases hsub with h0 | ⟨a', ha', h0, _⟩ | ⟨G', hG', h0, _⟩ |
              ⟨G', hG', h0, a, ha, hsub⟩ | ⟨G', hG', h0, _⟩
          · exact absurd h0 (Nat.ne_of_gt (desigAgent_gt_c c grps 2 G))
          · exact absurd (desigAgent_inj (by omega) (by omega) hG (hmem_sing a' ha') h0).1
              (by omega)
          · exact absurd (desigAgent_inj (by omega) (by omega) hG hG' h0).1 (by omega)
          · have hEq := (desigAgent_inj (by omega) (by omega) hG hG' h0).2
            subst hEq
            exact hE a ha v hsub
          · exact absurd (desigAgent_inj (by omega) (by omega) hG hG' h0).1 (by omega)
        · intro hM' a ha v hsub
          exact hM' v ((hpairSub u v _).mpr (by
            rw [hM'_in]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, hG, rfl, a, ha, hsub⟩)))))
      | field G χ ih =>
        have hG : G ∈ grps := hψg G (by simp)
        have hχl : χ.inLang LangMask.LDEF = true := by
          simpa [LangMask.LDEF_def] using hψl
        have hχa : ∀ b ∈ χ.agentsList, b ∈ ags := fun b hb =>
          hψa b (Formula.agentsList_subformula_subset
            (by simp [χ.mem_subformulas_self]) b hb)
        have hχg : ∀ H ∈ χ.explicitGroups, H ∈ grps := fun H hH =>
          hψg H (by simp [hH])
        intro u
        simp only [rewriteToD23, Models_field, ih hχl hχa hχg]
        refine forall_congr' fun v => imp_congr_left ?_
        rw [hpairSub u v, hM'_in]
        constructor
        · intro hsub; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, hG, rfl, hsub⟩)))
        · rintro (h0 | ⟨a', ha', h0, _⟩ | ⟨G', hG', h0, _⟩ | ⟨G', hG', h0, _⟩ | ⟨G', hG', h0, hsub⟩)
          · exact absurd h0 (Nat.ne_of_gt (desigAgent_gt_c c grps 3 G))
          · exact absurd (desigAgent_inj (by omega) (by omega) hG (hmem_sing a' ha') h0).1
              (by omega)
          · exact absurd (desigAgent_inj (by omega) (by omega) hG hG' h0).1 (by omega)
          · exact absurd (desigAgent_inj (by omega) (by omega) hG hG' h0).1 (by omega)
          · have hEq := (desigAgent_inj (by omega) (by omega) hG hG' h0).2
            rwa [hEq]
      | common _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
      | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
        simp [LangMask.LDEF_def] at hψl
    -- Helper: `rewriteToD23` distributes over `bigAnd` and `iterK c`.
    have h23_bigAnd : ∀ (fs : List Formula),
        rewriteToD23 c grps (Formula.bigAnd fs) =
          Formula.bigAnd (fs.map (rewriteToD23 c grps)) := by
      intro fs
      induction fs with
      | nil => rfl
      | cons f rest ih =>
        cases rest with
        | nil => rfl
        | cons g rest' => simp [Formula.and_def, rewriteToD23, ih]
    have h23_iterK : ∀ (n : ℕ) (ψ : Formula),
        rewriteToD23 c grps (Formula.iterK c n ψ) = Formula.iterK c n (rewriteToD23 c grps ψ) := by
      intro n ψ
      induction n with
      | zero => rfl
      | succ n ih => simp [rewriteToD23, ih]
    -- Every formula in `muToD φ` uses only agents in `ags` and groups in `grps`.
    have hcl_ag : ∀ ψ ∈ φ.closure, ∀ a ∈ ψ.agentsList, a ∈ ags := by
      intro ψ hψ a ha
      simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap,
        List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | ⟨χ, hχ, rfl | rfl⟩
      · simp [Formula.top_def, Formula.bot_def, Formula.agentsList_def] at ha
      · simp [Formula.bot_def, Formula.agentsList_def] at ha
      · exact Formula.agentsList_subformula_subset hχ a ha
      · exact Formula.agentsList_subformula_subset hχ a
          (by simpa [Formula.agentsList_def] using ha)
    have hcl_gr : ∀ ψ ∈ φ.closure, ∀ G ∈ ψ.explicitGroups, G ∈ grps := by
      intro ψ hψ G hG
      simp only [Formula.closure_def, List.mem_cons, List.mem_flatMap,
        List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | ⟨χ, hχ, rfl | rfl⟩
      · simp [Formula.top_def, Formula.bot_def] at hG
      · simp [Formula.bot_def] at hG
      · exact List.mem_append_left _ (Formula.explicitGroups_subformula_subset hχ G hG)
      · exact List.mem_append_left _ (Formula.explicitGroups_subformula_subset hχ G
          (by simpa using hG))
    have hmu_ag : ∀ χ ∈ muToD φ, ∀ a ∈ χ.agentsList, a ∈ ags := by
      intro χ hχ a ha
      have h_imp : ∀ f₁ f₂ : Formula,
          (∀ x ∈ f₁.agentsList, x ∈ ags) → (∀ x ∈ f₂.agentsList, x ∈ ags) →
          ∀ x ∈ (f₁.imp f₂).agentsList, x ∈ ags := fun f₁ f₂ h1 h2 x hx => by
        simp only [Formula.agentsList_def, Formula.tokens_imp, tokenAgents_imp, List.flatMap_cons,
          List.flatMap_append, List.nil_append, List.mem_append] at hx
        exact hx.elim (h1 x) (h2 x)
      have h_and : ∀ f₁ f₂ : Formula,
          (∀ x ∈ f₁.agentsList, x ∈ ags) → (∀ x ∈ f₂.agentsList, x ∈ ags) →
          ∀ x ∈ (f₁.and f₂).agentsList, x ∈ ags := fun f₁ f₂ h1 h2 x hx => by
        simp only [Formula.and_def, Formula.agentsList_def, Formula.tokens_neg,
          Formula.tokens_imp, tokenAgents_neg, tokenAgents_imp, List.flatMap_cons,
          List.flatMap_append, List.nil_append, List.mem_append] at hx
        exact hx.elim (h1 x) (h2 x)
      have h_iff : ∀ f₁ f₂ : Formula,
          (∀ x ∈ f₁.agentsList, x ∈ ags) → (∀ x ∈ f₂.agentsList, x ∈ ags) →
          ∀ x ∈ (f₁.iff f₂).agentsList, x ∈ ags :=
        fun f₁ f₂ h1 h2 => h_and _ _ (h_imp _ _ h1 h2) (h_imp _ _ h2 h1)
      have h_know : ∀ b ψ, b ∈ ags → (∀ x ∈ ψ.agentsList, x ∈ ags) →
          ∀ x ∈ (Formula.know b ψ).agentsList, x ∈ ags := fun b ψ hb hψ x hx => by
        simp only [Formula.agentsList_def, Formula.tokens_know, tokenAgents_know, List.flatMap_cons,
          List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact hψ x hx
      have h_grp : ∀ (k : AgentGroup → Formula → Formula),
          (∀ G ψ, (k G ψ).agentsList = G.toList ++ ψ.agentsList) →
          ∀ G ∈ grps, ∀ ψ, (∀ x ∈ ψ.agentsList, x ∈ ags) →
          ∀ x ∈ (k G ψ).agentsList, x ∈ ags := fun k hk G hG ψ hψ x hx => by
        rw [hk, List.mem_append] at hx
        exact hx.elim (Formula.group_agents_subset_agentsList hG x) (hψ x)
      have h_dist : ∀ G ∈ grps, ∀ ψ, (∀ x ∈ ψ.agentsList, x ∈ ags) →
          ∀ x ∈ (Formula.distrib G ψ).agentsList, x ∈ ags :=
        h_grp Formula.distrib fun _ _ => rfl
      have h_every : ∀ G ∈ grps, ∀ ψ, (∀ x ∈ ψ.agentsList, x ∈ ags) →
          ∀ x ∈ (Formula.every G ψ).agentsList, x ∈ ags :=
        h_grp Formula.every fun _ _ => rfl
      have h_field : ∀ G ∈ grps, ∀ ψ, (∀ x ∈ ψ.agentsList, x ∈ ags) →
          ∀ x ∈ (Formula.field G ψ).agentsList, x ∈ ags :=
        h_grp Formula.field fun _ _ => rfl
      unfold muToD at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
      rcases hχ with ((((((⟨ψ, hψ, G, hG, b, hb, rfl⟩ | ⟨ψ, hψ, G, hG, b, hb, rfl⟩) |
          ⟨ψ, hψ, G, hG, H, ⟨hH, _⟩, rfl⟩) | ⟨ψ, hψ, G, hG, H, ⟨hH, _⟩, rfl⟩) |
          ⟨ψ, hψ, I, hI, J, ⟨hJ, _⟩, rfl⟩) | ⟨ψ, hψ, I, hI, rfl⟩) | ⟨ψ, hψ, b, hb, rfl⟩)
      · exact h_imp _ _ (h_field G hG ψ (hcl_ag ψ hψ))
          (h_know b ψ (Formula.group_agents_subset_agentsList hG b hb) (hcl_ag ψ hψ)) a ha
      · exact h_imp _ _ (h_know b ψ (Formula.group_agents_subset_agentsList hG b hb) (hcl_ag ψ hψ))
          (h_dist G hG ψ (hcl_ag ψ hψ)) a ha
      · exact h_imp _ _ (h_field H hH ψ (hcl_ag ψ hψ)) (h_field G hG ψ (hcl_ag ψ hψ)) a ha
      · exact h_imp _ _ (h_dist G hG ψ (hcl_ag ψ hψ)) (h_dist H hH ψ (hcl_ag ψ hψ)) a ha
      · exact h_imp _ _ (h_field I hI ψ (hcl_ag ψ hψ)) (h_dist J hJ ψ (hcl_ag ψ hψ)) a ha
      · have hbig : ∀ fs : List Formula, (∀ f ∈ fs, ∀ x ∈ f.agentsList, x ∈ ags) →
            ∀ x ∈ (Formula.bigAnd fs).agentsList, x ∈ ags := by
          intro fs hfs
          induction fs with
          | nil => intro x hx; simp [Formula.top_def, Formula.bot_def, Formula.agentsList_def] at hx
          | cons f rest ih =>
            cases rest with
            | nil => exact hfs f (List.mem_cons_self ..)
            | cons g rest' =>
              exact h_and f (Formula.bigAnd (g :: rest')) (hfs f (List.mem_cons_self ..))
                (ih fun y hy => hfs y (List.mem_cons_of_mem _ hy))
        have hba : ∀ x ∈ (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)).agentsList,
            x ∈ ags := hbig _ fun f hf => by
          rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
          exact h_know b ψ (Formula.group_agents_subset_agentsList hI b hb) (hcl_ag ψ hψ)
        exact h_iff _ _ (h_every I hI ψ (hcl_ag ψ hψ)) hba a ha
      · exact h_and _ _
          (h_iff _ _ (h_dist (b, []) (hmem_sing b hb) ψ (hcl_ag ψ hψ))
            (h_know b ψ hb (hcl_ag ψ hψ)))
          (h_and _ _
            (h_iff _ _ (h_every (b, []) (hmem_sing b hb) ψ (hcl_ag ψ hψ))
              (h_know b ψ hb (hcl_ag ψ hψ)))
            (h_iff _ _ (h_field (b, []) (hmem_sing b hb) ψ (hcl_ag ψ hψ))
              (h_know b ψ hb (hcl_ag ψ hψ)))) a ha
    have hmu_gr : ∀ χ ∈ muToD φ, ∀ G ∈ χ.explicitGroups, G ∈ grps := by
      intro χ hχ G hG
      have h_imp : ∀ f₁ f₂ : Formula,
          (∀ H ∈ f₁.explicitGroups, H ∈ grps) → (∀ H ∈ f₂.explicitGroups, H ∈ grps) →
          ∀ H ∈ (f₁.imp f₂).explicitGroups, H ∈ grps := fun f₁ f₂ h1 h2 H hH => by
        simp only [Formula.explicitGroups_imp, List.mem_append] at hH
        exact hH.elim (h1 H) (h2 H)
      have h_and : ∀ f₁ f₂ : Formula,
          (∀ H ∈ f₁.explicitGroups, H ∈ grps) → (∀ H ∈ f₂.explicitGroups, H ∈ grps) →
          ∀ H ∈ (f₁.and f₂).explicitGroups, H ∈ grps := fun f₁ f₂ h1 h2 H hH => by
        simp only [Formula.and_def, Formula.explicitGroups_neg, Formula.explicitGroups_imp,
          List.mem_append] at hH
        exact hH.elim (h1 H) (h2 H)
      have h_iff : ∀ f₁ f₂ : Formula,
          (∀ H ∈ f₁.explicitGroups, H ∈ grps) → (∀ H ∈ f₂.explicitGroups, H ∈ grps) →
          ∀ H ∈ (f₁.iff f₂).explicitGroups, H ∈ grps :=
        fun f₁ f₂ h1 h2 => h_and _ _ (h_imp _ _ h1 h2) (h_imp _ _ h2 h1)
      have h_know : ∀ b ψ, (∀ H ∈ ψ.explicitGroups, H ∈ grps) →
          ∀ H ∈ (Formula.know b ψ).explicitGroups, H ∈ grps := fun _ _ hψ => hψ
      have h_dist : ∀ K ∈ grps, ∀ ψ, (∀ H ∈ ψ.explicitGroups, H ∈ grps) →
          ∀ H ∈ (Formula.distrib K ψ).explicitGroups, H ∈ grps := fun K hK ψ hψ H hH => by
        rcases List.mem_cons.mp hH with rfl | hH'; exacts [hK, hψ H hH']
      have h_every : ∀ K ∈ grps, ∀ ψ, (∀ H ∈ ψ.explicitGroups, H ∈ grps) →
          ∀ H ∈ (Formula.every K ψ).explicitGroups, H ∈ grps := fun K hK ψ hψ H hH => by
        rcases List.mem_cons.mp hH with rfl | hH'; exacts [hK, hψ H hH']
      have h_field : ∀ K ∈ grps, ∀ ψ, (∀ H ∈ ψ.explicitGroups, H ∈ grps) →
          ∀ H ∈ (Formula.field K ψ).explicitGroups, H ∈ grps := fun K hK ψ hψ H hH => by
        rcases List.mem_cons.mp hH with rfl | hH'; exacts [hK, hψ H hH']
      unfold muToD at hχ
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hχ
      rcases hχ with ((((((⟨ψ, hψ, K, hK, _, _, rfl⟩ | ⟨ψ, hψ, K, hK, _, _, rfl⟩) |
          ⟨ψ, hψ, K, hK, H, ⟨hH, _⟩, rfl⟩) | ⟨ψ, hψ, K, hK, H, ⟨hH, _⟩, rfl⟩) |
          ⟨ψ, hψ, I, hI, J, ⟨hJ, _⟩, rfl⟩) | ⟨ψ, hψ, I, hI, rfl⟩) | ⟨ψ, hψ, b, hb, rfl⟩)
      · exact h_imp _ _ (h_field K hK ψ (hcl_gr ψ hψ)) (h_know _ ψ (hcl_gr ψ hψ)) G hG
      · exact h_imp _ _ (h_know _ ψ (hcl_gr ψ hψ)) (h_dist K hK ψ (hcl_gr ψ hψ)) G hG
      · exact h_imp _ _ (h_field H hH ψ (hcl_gr ψ hψ)) (h_field K hK ψ (hcl_gr ψ hψ)) G hG
      · exact h_imp _ _ (h_dist K hK ψ (hcl_gr ψ hψ)) (h_dist H hH ψ (hcl_gr ψ hψ)) G hG
      · exact h_imp _ _ (h_field I hI ψ (hcl_gr ψ hψ)) (h_dist J hJ ψ (hcl_gr ψ hψ)) G hG
      · have hbig : ∀ fs : List Formula, (∀ f ∈ fs, ∀ H ∈ f.explicitGroups, H ∈ grps) →
            ∀ H ∈ (Formula.bigAnd fs).explicitGroups, H ∈ grps := by
          intro fs hfs
          induction fs with
          | nil => intro H hH; simp [Formula.top_def, Formula.bot_def] at hH
          | cons f rest ih =>
            cases rest with
            | nil => exact hfs f (List.mem_cons_self ..)
            | cons g rest' =>
              exact h_and f (Formula.bigAnd (g :: rest')) (hfs f (List.mem_cons_self ..))
                (ih fun y hy => hfs y (List.mem_cons_of_mem _ hy))
        have hba : ∀ H ∈ (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)).explicitGroups,
            H ∈ grps := hbig _ fun f hf => by
          rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
          exact h_know b ψ (hcl_gr ψ hψ)
        exact h_iff _ _ (h_every I hI ψ (hcl_gr ψ hψ)) hba G hG
      · exact h_and _ _
          (h_iff _ _ (h_dist (b, []) (hmem_sing b hb) ψ (hcl_gr ψ hψ))
            (h_know b ψ (hcl_gr ψ hψ)))
          (h_and _ _
            (h_iff _ _ (h_every (b, []) (hmem_sing b hb) ψ (hcl_gr ψ hψ))
              (h_know b ψ (hcl_gr ψ hψ)))
            (h_iff _ _ (h_field (b, []) (hmem_sing b hb) ψ (hcl_gr ψ hψ))
              (h_know b ψ (hcl_gr ψ hψ)))) G hG
    have hmu_inL : ∀ χ ∈ muToD φ, χ.inLang LangMask.LDEF = true := by
      have h1 := rewriteToD1_inLang hlang
      unfold rewriteToD1 at h1
      simp only [Formula.and_def, Formula.inLang_neg, Formula.inLang_imp, Bool.and_eq_true] at h1
      have h0 : Formula.iterK c 0 (Formula.bigAnd (muToD φ)) ∈
          (List.range (φ.tokens.length + 1)).map
            (fun i => Formula.iterK c i (Formula.bigAnd (muToD φ))) :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      -- Directly from `rewriteToD1_inLang` or re-proving: simpler to extract from `bigAnd`:
      have hbig_in : ∀ fs : List Formula, (Formula.bigAnd fs).inLang LangMask.LDEF = true →
          ∀ f ∈ fs, f.inLang LangMask.LDEF = true := by
        intro fs hfs
        induction fs with
        | nil => intro _ hf; simp at hf
        | cons f rest ih =>
          cases rest with
          | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hfs
          | cons g rest' =>
            simp only [Formula.bigAnd_cons_cons, Formula.and_def, Formula.inLang_neg,
              Formula.inLang_imp, Bool.and_eq_true] at hfs
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hfs.1
            · exact ih hfs.2 x hx'
      exact hbig_in (muToD φ) (hbig_in _ h1.2 _ h0)
    refine ⟨W, M', w, ?_⟩
    unfold rewriteToD rewriteToD1
    have h23_and : ∀ ψ₁ ψ₂, rewriteToD23 c grps (ψ₁.and ψ₂) =
        (rewriteToD23 c grps ψ₁).and (rewriteToD23 c grps ψ₂) := fun _ _ => rfl
    rw [h23_and, models_and, h23_bigAnd, models_bigAnd]
    refine ⟨(h23 hlang (fun _ ha => ha) (fun _ hG => List.mem_append_left _ hG) w).mp hmod, ?_⟩
    intro f hf
    rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    rw [h23_iterK, h23_bigAnd]
    refine (models_iterK_stepReach_iff M' c _ i w).mpr fun u _ => models_bigAnd.mpr fun χ hχ => ?_
    rcases List.mem_map.mp hχ with ⟨χ₀, hχ₀, rfl⟩
    exact (h23 (hmu_inL χ₀ hχ₀) (hmu_ag χ₀ hχ₀) (hmu_gr χ₀ hχ₀) u).mp (hmu_valid u χ₀ hχ₀)
  · -- Right to left
    rintro ⟨W, M, w, hmod⟩
    have h23_bigAnd : ∀ (fs : List Formula),
        rewriteToD23 c grps (Formula.bigAnd fs) =
          Formula.bigAnd (fs.map (rewriteToD23 c grps)) := by
      intro fs
      induction fs with
      | nil => rfl
      | cons f rest ih =>
        cases rest with
        | nil => rfl
        | cons g rest' => simp [Formula.and_def, rewriteToD23, ih]
    have h23_iterK : ∀ (n : ℕ) (ψ : Formula),
        rewriteToD23 c grps (Formula.iterK c n ψ) = Formula.iterK c n (rewriteToD23 c grps ψ) := by
      intro n ψ
      induction n with
      | zero => rfl
      | succ n ih => simp [rewriteToD23, ih]
    have h23_and : ∀ ψ₁ ψ₂, rewriteToD23 c grps (ψ₁.and ψ₂) =
        (rewriteToD23 c grps ψ₁).and (rewriteToD23 c grps ψ₂) := fun _ _ => rfl
    have h23_iff : ∀ ψ₁ ψ₂, rewriteToD23 c grps (ψ₁.iff ψ₂) =
        (rewriteToD23 c grps ψ₁).iff (rewriteToD23 c grps ψ₂) := fun _ _ => rfl
    unfold rewriteToD rewriteToD1 at hmod
    rw [h23_and, models_and, h23_bigAnd, models_bigAnd] at hmod
    rcases hmod with ⟨hφw, hallK⟩
    have hmuAt : ∀ (σ : DefPath M c grps w), σ.steps.length ≤ φ.tokens.length →
        ∀ χ ∈ muToD φ, Models M σ.tail (rewriteToD23 c grps χ) := by
      intro σ hlen χ hχ
      have hmem : rewriteToD23 c grps (Formula.iterK c σ.steps.length (Formula.bigAnd (muToD φ))) ∈
          ((List.range (φ.tokens.length + 1)).map
            (fun i => Formula.iterK c i (Formula.bigAnd (muToD φ)))).map (rewriteToD23 c grps) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨σ.steps.length, List.mem_range.mpr (by omega), rfl⟩,
          rfl⟩
      have hiter := hallK _ hmem
      rw [h23_iterK, h23_bigAnd] at hiter
      have hat := (models_iterK_stepReach_iff M c _ σ.steps.length w).mp hiter σ.tail
        σ.stepReach_tail
      exact models_bigAnd.mp hat _ (List.mem_map.mpr ⟨χ, hχ, rfl⟩)
    -- Construct the unravelling model `M'` with bitmask skills `mask < 2 ^ ags.length`.
    let condPlus (σ σ' : DefPath M c grps w) (G : AgentGroup) : Prop :=
      (σ.steps = σ'.steps ++ [(σ.tail, G, true)] ∨ σ'.steps = σ.steps ++ [(σ'.tail, G, true)]) ∧
      (∀ θ ∈ φ.closure,
        (Models M σ.tail (.distrib (c, [desigAgent c grps 1 G]) (rewriteToD23 c grps θ)) →
          Models M σ'.tail (rewriteToD23 c grps θ)) ∧
        (Models M σ'.tail (.distrib (c, [desigAgent c grps 1 G]) (rewriteToD23 c grps θ)) →
          Models M σ.tail (rewriteToD23 c grps θ)))
    let condMinus (σ σ' : DefPath M c grps w) (G : AgentGroup) : Prop :=
      (σ.steps = σ'.steps ++ [(σ.tail, G, false)] ∨ σ'.steps = σ.steps ++ [(σ'.tail, G, false)]) ∧
      (∀ θ ∈ φ.closure,
        (Models M σ.tail (.distrib (c, [desigAgent c grps 3 G]) (rewriteToD23 c grps θ)) →
          Models M σ'.tail (rewriteToD23 c grps θ)) ∧
        (Models M σ'.tail (.distrib (c, [desigAgent c grps 3 G]) (rewriteToD23 c grps θ)) →
          Models M σ.tail (rewriteToD23 c grps θ)))
    let E' (σ σ' : DefPath M c grps w) : Set ℕ :=
      {mask | mask < 2 ^ ags.length ∧
        ((∃ G ∈ grps, condPlus σ σ' G ∧ ∃ b ∈ G.toList, mask.testBit (ags.idxOf b) = true) ∨
         (∃ G ∈ grps, condMinus σ σ' G ∧ ∀ b ∈ G.toList, mask.testBit (ags.idxOf b) = true))}
    let σ₀ : DefPath M c grps w := ⟨[], fun _ h => by simp at h, fun _ hi => by simp at hi⟩
    let M' : WeightedModel (DefPath M c grps w) :=
      { nonempty := ⟨σ₀⟩
        E := E'
        C := fun a => {mask | mask < 2 ^ ags.length ∧ mask.testBit (ags.idxOf a) = true}
        val := fun σ => M.val σ.tail
        symmetry := fun σ σ' => by
          ext mask
          simp only [E', Set.mem_ofPred_eq, condPlus, condMinus]
          refine and_congr_right fun _ => or_congr ?_ ?_
          · exact exists_congr fun G => and_congr_right fun _ => and_congr_left fun _ =>
              and_congr or_comm (forall_congr' fun _ => imp_congr_right fun _ => and_comm)
          · exact exists_congr fun G => and_congr_right fun _ => and_congr_left fun _ =>
              and_congr or_comm (forall_congr' fun _ => imp_congr_right fun _ => and_comm)
        positivity := fun σ σ' h => by
          exfalso
          have : (2 ^ ags.length) ∈ E' σ σ' := h ▸ Set.mem_univ _
          exact Nat.lt_irrefl _ this.1 }
    have hidx_inj : ∀ {a b : ℕ}, a ∈ ags → b ∈ ags → ags.idxOf a = ags.idxOf b → a = b := by
      intro a b ha hb heq
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
      rw [← h1, ← h2]; congr 1
    have hmem_sing : ∀ a ∈ ags, (a, []) ∈ grps := fun a ha => by
      simp only [grps, Formula.groupsList_def, List.mem_append, List.mem_map]
      exact Or.inr ⟨a, ha, rfl⟩
    -- Uniqueness of the extending step between `σ` and `σ'`.
    have hstep_uniq : ∀ {σ σ' : DefPath M c grps w} {G₁ G₂ : AgentGroup} {b₁ b₂ : Bool},
        (σ.steps = σ'.steps ++ [(σ.tail, G₁, b₁)] ∨ σ'.steps = σ.steps ++ [(σ'.tail, G₁, b₁)]) →
        (σ.steps = σ'.steps ++ [(σ.tail, G₂, b₂)] ∨ σ'.steps = σ.steps ++ [(σ'.tail, G₂, b₂)]) →
        G₁ = G₂ ∧ b₁ = b₂ := by
      intro σ σ' G₁ G₂ b₁ b₂ h1 h2
      rcases h1 with hL1 | hR1 <;> rcases h2 with hL2 | hR2
      · have := List.append_cancel_left (hL1.symm.trans hL2); simpa using this
      · have : σ.steps.length = σ'.steps.length + 1 := by rw [hL1]; simp
        have : σ'.steps.length = σ.steps.length + 1 := by rw [hR2]; simp
        omega
      · have : σ'.steps.length = σ.steps.length + 1 := by rw [hR1]; simp
        have : σ.steps.length = σ'.steps.length + 1 := by rw [hL2]; simp
        omega
      · have := List.append_cancel_left (hR1.symm.trans hR2); simpa using this
    have hlen_step : ∀ {σ σ' : DefPath M c grps w} {G : AgentGroup} {b : Bool},
        (σ.steps = σ'.steps ++ [(σ.tail, G, b)] ∨ σ'.steps = σ.steps ++ [(σ'.tail, G, b)]) →
        σ'.steps.length ≤ σ.steps.length + 1 := by
      intro σ σ' G b h
      rcases h with hL | hR
      · have : σ.steps.length = σ'.steps.length + 1 := by rw [hL]; simp
        omega
      · have : σ'.steps.length = σ.steps.length + 1 := by rw [hR]; simp
        omega
    -- Key helper: `a ∈ ags` singleton mask `1 <<< ags.idxOf a` belongs to `M'.C a`.
    have hsing_mem : ∀ a ∈ ags, (1 <<< ags.idxOf a) ∈ M'.C a := by
      intro a ha
      have hidx : ags.idxOf a < ags.length := List.idxOf_lt_length_iff.mpr ha
      refine ⟨by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hidx, ?_⟩
      simp [Nat.testBit_shiftLeft]
    have hsing_bit : ∀ {a b : ℕ}, a ∈ ags → b ∈ ags →
        ((1 <<< ags.idxOf a).testBit (ags.idxOf b) = true ↔ a = b) := by
      intro a b ha hb
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff]
      exact ⟨hidx_inj ha hb, fun h => by rw [h]⟩
    -- Main induction on `ψ ∈ φ.subformulas`.
    have htruth : ∀ ψ ∈ φ.subformulas, ∀ (σ : DefPath M c grps w),
        σ.steps.length + ψ.modalDepth ≤ φ.tokens.length →
        (Models M σ.tail (rewriteToD23 c grps ψ) ↔ Models M' σ ψ) := by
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
        have ha : a ∈ ags :=
          Formula.agentsList_subformula_subset hsub a (by simp [Formula.agentsList_def,
            tokenAgents_know])
        have hne : a ≠ c := Nat.ne_of_lt (φ.lt_freshAgent ha)
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [Formula.modalDepth_know] at hle
        simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte]
        constructor
        · intro hK σ' hsubE
          have hsm := hsubE (hsing_mem a ha)
          rcases hsm.2 with ⟨G, hG, ⟨hstep, hcond⟩, b, hbG, hbit⟩ |
              ⟨G, hG, ⟨hstep, hcond⟩, hallb⟩
          · have hba : a = b :=
            (hsing_bit ha (Formula.group_agents_subset_agentsList hG b hbG)).mp hbit
            subst hba
            have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              have := hlen_step hstep; omega
            rw [← ih hχ σ' hlen']
            have h1bMem : (Formula.know a χ).imp (.distrib G χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G, hG, a, hbG, rfl⟩)))))
            have h1b := hmuAt σ (by omega) _ h1bMem
            simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte] at h1b
            exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1b hK)
          · have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              have := hlen_step hstep; omega
            rw [← ih hχ σ' hlen']
            have hGsub : groupSubset G (a, []) = true := by
              simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
                AgentGroup.toList_def, List.mem_singleton]
              intro b hbG
              exact ((hsing_bit ha (Formula.group_agents_subset_agentsList hG b hbG)).mp
                (hallb b hbG)).symm
            have h1gMem : ((Formula.distrib (a, []) χ).iff (.know a χ)).and
                (((Formula.every (a, []) χ).iff (.know a χ)).and
                  ((Formula.field (a, []) χ).iff (.know a χ))) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              exact Or.inr ⟨χ, Formula.mem_closure_of_subformula hχ, a, ha, rfl⟩
            have h1g := hmuAt σ (by omega) _ h1gMem
            rw [h23_and, h23_and, h23_iff, h23_iff, h23_iff,
              models_and, models_and, models_iff, models_iff, models_iff] at h1g
            simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte] at h1g
            have hFa : Models M σ.tail (.distrib (c, [desigAgent c grps 3 (a, [])])
                (rewriteToD23 c grps χ)) := h1g.2.2.2 hK
            have h1cMem : (Formula.field (a, []) χ).imp (.field G χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G, hG, (a, []),
                  ⟨hmem_sing a ha, hGsub⟩, rfl⟩))))
            have h1c := hmuAt σ (by omega) _ h1cMem
            simp only [rewriteToD23] at h1c
            exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1c hFa)
        · intro hM u hsubU
          have hrc : M.C c ⊆ M.E σ.tail u := fun s hs =>
            hsubU ⟨c, by simp [AgentGroup.toList_def], hs⟩
          let σ' := σ.extend u (a, []) true (hmem_sing a ha) hrc
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            simp [σ', DefPath.extend]; omega
          rw [← σ.extend_tail u (a, []) true (hmem_sing a ha) hrc, ih hχ σ' hlen']
          apply hM σ'
          intro mask hmask
          refine ⟨hmask.1, Or.inl ⟨(a, []), hmem_sing a ha, ⟨Or.inr ?_, ?_⟩,
            a, by simp [AgentGroup.toList_def], hmask.2⟩⟩
          · simp [σ', DefPath.extend, DefPath.tail]
          · intro θ hθ
            have h1gAt : ∀ (σx : DefPath M c grps w), σx.steps.length ≤ φ.tokens.length →
                (Models M σx.tail (.distrib (c, [desigAgent c grps 1 (a,
                  [])]) (rewriteToD23 c grps θ)) ↔
                 Models M σx.tail (.distrib (c, [desigAgent c grps 0 (a,
                   [])]) (rewriteToD23 c grps θ))) := by
              intro σx hlenx
              have hmem : ((Formula.distrib (a, []) θ).iff (.know a θ)).and
                  (((Formula.every (a, []) θ).iff (.know a θ)).and
                    ((Formula.field (a, []) θ).iff (.know a θ))) ∈ muToD φ := by
                unfold muToD
                simp only [List.mem_append, List.mem_flatMap, List.mem_map]
                exact Or.inr ⟨θ, hθ, a, ha, rfl⟩
              have h1g := hmuAt σx hlenx _ hmem
              rw [h23_and, h23_and, h23_iff, h23_iff, h23_iff,
                models_and, models_and, models_iff, models_iff, models_iff] at h1g
              simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte] at h1g
              exact h1g.1
            constructor
            · intro hD
              rw [σ.extend_tail]
              exact (h1gAt σ (by omega)).mp hD u hsubU
            · intro hD
              have hK' := (h1gAt σ' (by omega)).mp hD
              rw [σ.extend_tail] at hK'
              exact hK' σ.tail (by rwa [M.symmetry])
      | distrib G χ ih =>
        intro σ hle
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [Formula.modalDepth_distrib] at hle
        simp only [rewriteToD23]
        constructor
        · intro hD σ' hsubE
          have hG1a : G.1 ∈ ags :=
            Formula.group_agents_subset_agentsList hG G.1 (by simp [AgentGroup.toList_def])
          have hsm1 := hsubE ⟨G.1, by simp [AgentGroup.toList_def], hsing_mem G.1 hG1a⟩
          rcases hsm1.2 with ⟨G', hG', ⟨hstep, hcond⟩, _, _, _⟩ |
              ⟨G', hG', ⟨hstep, hcond⟩, _⟩
          · -- Plus case: every `a ∈ G` satisfies `a ∈ G'`, so `G ⊆ G'`.
            have hGsub : groupSubset G G' = true := by
              simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq]
              intro a haG
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              have hsma := hsubE ⟨a, haG, hsing_mem a ha⟩
              rcases hsma.2 with ⟨G'', hG'', ⟨hstep'', _⟩, b, hbG'', hbit⟩ |
                  ⟨G'', _, ⟨hstep'', _⟩, _⟩
              · have hEq := (hstep_uniq hstep'' hstep).1
                subst hEq
                have hba :=
                  (hsing_bit ha (Formula.group_agents_subset_agentsList hG'' b hbG'')).mp hbit
                rwa [hba]
              · exact absurd (hstep_uniq hstep'' hstep).2 (by decide)
            have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              have := hlen_step hstep; omega
            rw [← ih hχ σ' hlen']
            have h1dMem : (Formula.distrib G χ).imp (.distrib G' χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G, hG, G', ⟨hG', hGsub⟩, rfl⟩)))
            have h1d := hmuAt σ (by omega) _ h1dMem
            simp only [rewriteToD23] at h1d
            exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1d hD)
          · -- Minus case: `G` and `G'` are singletons `{G.1}`!
            have hGa : ∀ a ∈ G.toList, a = G.1 := by
              intro a haG
              have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
              have hsma := hsubE ⟨a, haG, hsing_mem a ha⟩
              rcases hsma.2 with ⟨G'', _, ⟨hstep'', _⟩, _, _, _⟩ |
                  ⟨G'', hG'', ⟨hstep'', _⟩, hallb⟩
              · exact absurd (hstep_uniq hstep'' hstep).2 (by decide)
              · have hEq := (hstep_uniq hstep'' hstep).1
                subst hEq
                have hb1 := hallb G''.1 (by simp [AgentGroup.toList_def])
                have hG''1 :=
                  Formula.group_agents_subset_agentsList hG'' G''.1
                    (by simp [AgentGroup.toList_def])
                have h1a : a = G''.1 := (hsing_bit ha hG''1).mp hb1
                have hsm1' := hsubE ⟨G.1, by simp [AgentGroup.toList_def], hsing_mem G.1 hG1a⟩
                rcases hsm1'.2 with ⟨_, _, ⟨hstep3, _⟩, _, _, _⟩ |
                    ⟨G3, hG3, ⟨hstep3, _⟩, hallb3⟩
                · exact absurd (hstep_uniq hstep3 hstep).2 (by decide)
                · have hEq3 := (hstep_uniq hstep3 hstep).1
                  subst hEq3
                  have hb3 := hallb3 G3.1 (by simp [AgentGroup.toList_def])
                  have h1G1 : G.1 = G3.1 := (hsing_bit hG1a hG''1).mp hb3
                  exact h1a.trans h1G1.symm
            have hG'a : ∀ b ∈ G'.toList, b = G.1 := by
              intro b hbG'
              rcases hsm1.2 with ⟨_, _, ⟨hstep3, _⟩, _, _, _⟩ |
                  ⟨G3, hG3, ⟨hstep3, _⟩, hallb3⟩
              · exact absurd (hstep_uniq hstep3 hstep).2 (by decide)
              · have hEq3 := (hstep_uniq hstep3 hstep).1
                subst hEq3
                exact ((hsing_bit hG1a (Formula.group_agents_subset_agentsList hG3 b hbG')).mp
                  (hallb3 b hbG')).symm
            have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              have := hlen_step hstep; omega
            rw [← ih hχ σ' hlen']
            have hGsub1 : groupSubset G (G.1, []) = true := by
              simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
                AgentGroup.toList_def, List.mem_singleton]
              exact hGa
            have hG'sub1 : groupSubset G' (G.1, []) = true := by
              simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
                AgentGroup.toList_def, List.mem_singleton]
              exact hG'a
            have h1dMem : (Formula.distrib G χ).imp (.distrib (G.1, []) χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G, hG, (G.1, []),
                  ⟨hmem_sing G.1 hG1a, hGsub1⟩, rfl⟩)))
            have h1d := hmuAt σ (by omega) _ h1dMem
            simp only [rewriteToD23, Models_imp] at h1d
            have h1gMem : ((Formula.distrib (G.1, []) χ).iff (.know G.1 χ)).and
                (((Formula.every (G.1, []) χ).iff (.know G.1 χ)).and
                  ((Formula.field (G.1, []) χ).iff (.know G.1 χ))) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              exact Or.inr ⟨χ, Formula.mem_closure_of_subformula hχ, G.1, hG1a, rfl⟩
            have h1g := hmuAt σ (by omega) _ h1gMem
            have hne1 : G.1 ≠ c := Nat.ne_of_lt (φ.lt_freshAgent hG1a)
            rw [h23_and, h23_and, h23_iff, h23_iff, h23_iff,
              models_and, models_and, models_iff, models_iff, models_iff] at h1g
            simp only [rewriteToD23, beq_iff_eq, hne1, ↓reduceIte] at h1g
            have hF1 := h1g.2.2.2 (h1g.1.1 (h1d hD))
            have h1cMem : (Formula.field (G.1, []) χ).imp (.field G' χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G', hG', (G.1, []),
                  ⟨hmem_sing G.1 hG1a, hG'sub1⟩, rfl⟩))))
            have h1c := hmuAt σ (by omega) _ h1cMem
            simp only [rewriteToD23, Models_imp] at h1c
            exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1c hF1)
        · intro hM u hsubU
          have hrc : M.C c ⊆ M.E σ.tail u := fun s hs =>
            hsubU ⟨c, by simp [AgentGroup.toList_def], hs⟩
          let σ' := σ.extend u G true hG hrc
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            simp [σ', DefPath.extend]; omega
          rw [← σ.extend_tail u G true hG hrc, ih hχ σ' hlen']
          apply hM σ'
          intro mask ⟨b, hbG, hlt, hbit⟩
          refine ⟨hlt, Or.inl ⟨G, hG, ⟨Or.inr ?_, ?_⟩, b, hbG, hbit⟩⟩
          · simp [σ', DefPath.extend, DefPath.tail]
          · intro θ _
            constructor
            · intro hD; rw [σ.extend_tail]; exact hD u hsubU
            · intro hD; rw [σ.extend_tail] at hD; exact hD σ.tail (by rwa [M.symmetry])
      | every G χ ih =>
        intro σ hle
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [Formula.modalDepth_every] at hle
        have h1fMem : (Formula.every G χ).iff (Formula.bigAnd (G.toList.map fun b => .know b χ)) ∈
            muToD φ := by
          unfold muToD
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inl (Or.inr ⟨χ, Formula.mem_closure_of_subformula hχ, G, hG, rfl⟩)
        have h1f := hmuAt σ (by omega) _ h1fMem
        rw [h23_iff, models_iff, h23_bigAnd, models_bigAnd] at h1f
        have hKeq : ∀ a ∈ G.toList,
            Models M σ.tail (rewriteToD23 c grps (.know a χ)) ↔ Models M' σ (.know a χ) := by
          intro a haG
          have ha : a ∈ ags := Formula.group_agents_subset_agentsList hG a haG
          have hne : a ≠ c := Nat.ne_of_lt (φ.lt_freshAgent ha)
          simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte]
          constructor
          · intro hK σ' hsubE
            have hsm := hsubE (hsing_mem a ha)
            rcases hsm.2 with ⟨G', hG', ⟨hstep, hcond⟩, b, hbG', hbit⟩ |
                ⟨G', hG', ⟨hstep, hcond⟩, hallb⟩
            · have hba : a = b :=
              (hsing_bit ha (Formula.group_agents_subset_agentsList hG' b hbG')).mp hbit
              subst hba
              have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
                have := hlen_step hstep; omega
              rw [← ih hχ σ' hlen']
              have h1bMem : (Formula.know a χ).imp (.distrib G' χ) ∈ muToD φ := by
                unfold muToD
                simp only [List.mem_append, List.mem_flatMap, List.mem_map]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  ⟨χ, Formula.mem_closure_of_subformula hχ, G', hG', a, hbG', rfl⟩)))))
              have h1b := hmuAt σ (by omega) _ h1bMem
              simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte] at h1b
              exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1b hK)
            · have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
                have := hlen_step hstep; omega
              rw [← ih hχ σ' hlen']
              have hG'sub : groupSubset G' (a, []) = true := by
                simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq,
                  AgentGroup.toList_def, List.mem_singleton]
                intro b hbG'
                exact ((hsing_bit ha (Formula.group_agents_subset_agentsList hG' b hbG')).mp
                  (hallb b hbG')).symm
              have h1gMem : ((Formula.distrib (a, []) χ).iff (.know a χ)).and
                  (((Formula.every (a, []) χ).iff (.know a χ)).and
                    ((Formula.field (a, []) χ).iff (.know a χ))) ∈ muToD φ := by
                unfold muToD
                simp only [List.mem_append, List.mem_flatMap, List.mem_map]
                exact Or.inr ⟨χ, Formula.mem_closure_of_subformula hχ, a, ha, rfl⟩
              have h1g := hmuAt σ (by omega) _ h1gMem
              rw [h23_and, h23_and, h23_iff, h23_iff, h23_iff,
                models_and, models_and, models_iff, models_iff, models_iff] at h1g
              simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte] at h1g
              have hFa := h1g.2.2.2 hK
              have h1cMem : (Formula.field (a, []) χ).imp (.field G' χ) ∈ muToD φ := by
                unfold muToD
                simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  ⟨χ, Formula.mem_closure_of_subformula hχ, G', hG', (a, []),
                    ⟨hmem_sing a ha, hG'sub⟩, rfl⟩))))
              have h1c := hmuAt σ (by omega) _ h1cMem
              simp only [rewriteToD23] at h1c
              exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1c hFa)
          · intro hM u hsubU
            have hrc : M.C c ⊆ M.E σ.tail u := fun s hs =>
              hsubU ⟨c, by simp [AgentGroup.toList_def], hs⟩
            let σ' := σ.extend u (a, []) true (hmem_sing a ha) hrc
            have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              simp [σ', DefPath.extend]; omega
            rw [← σ.extend_tail u (a, []) true (hmem_sing a ha) hrc, ih hχ σ' hlen']
            apply hM σ'
            intro mask hmask
            refine ⟨hmask.1, Or.inl ⟨(a, []), hmem_sing a ha, ⟨Or.inr ?_, ?_⟩,
              a, by simp [AgentGroup.toList_def], hmask.2⟩⟩
            · simp [σ', DefPath.extend, DefPath.tail]
            · intro θ hθ
              have h1gAt : ∀ (σx : DefPath M c grps w), σx.steps.length ≤ φ.tokens.length →
                  (Models M σx.tail (.distrib (c, [desigAgent c grps 1 (a,
                    [])]) (rewriteToD23 c grps θ)) ↔
                   Models M σx.tail (.distrib (c, [desigAgent c grps 0 (a,
                     [])]) (rewriteToD23 c grps θ))) := by
                intro σx hlenx
                have hmem : ((Formula.distrib (a, []) θ).iff (.know a θ)).and
                    (((Formula.every (a, []) θ).iff (.know a θ)).and
                      ((Formula.field (a, []) θ).iff (.know a θ))) ∈ muToD φ := by
                  unfold muToD
                  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
                  exact Or.inr ⟨θ, hθ, a, ha, rfl⟩
                have h1g := hmuAt σx hlenx _ hmem
                rw [h23_and, h23_and, h23_iff, h23_iff, h23_iff,
                  models_and, models_and, models_iff, models_iff, models_iff] at h1g
                simp only [rewriteToD23, beq_iff_eq, hne, ↓reduceIte] at h1g
                exact h1g.1
              constructor
              · intro hD; rw [σ.extend_tail]; exact (h1gAt σ (by omega)).mp hD u hsubU
              · intro hD
                have hK' := (h1gAt σ' (by omega)).mp hD
                rw [σ.extend_tail] at hK'; exact hK' σ.tail (by rwa [M.symmetry])
        constructor
        · intro hE a haG σ' hsub
          have hKa :=
            h1f.1 hE _ (List.mem_map.mpr ⟨.know a χ, List.mem_map.mpr ⟨a, haG, rfl⟩, rfl⟩)
          exact (hKeq a haG).mp hKa σ' hsub
        · intro hM'
          apply h1f.2
          intro f hf
          rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
          rcases List.mem_map.mp hg with ⟨a, haG, rfl⟩
          exact (hKeq a haG).mpr fun σ' hsub => hM' a haG σ' hsub
      | field G χ ih =>
        intro σ hle
        have hG : G ∈ grps := List.mem_append_left _
          (Formula.explicitGroups_subformula_subset hsub G (by simp))
        have hχ : χ ∈ φ.subformulas :=
          Formula.subformulas_subset_of_mem hsub χ (by simp [χ.mem_subformulas_self])
        simp only [Formula.modalDepth_field] at hle
        simp only [rewriteToD23]
        constructor
        · intro hF σ' hsubE
          have hgm := groupMask_lt_and_testBit ags G (Formula.group_agents_subset_agentsList hG)
          have hgm_in : groupMask ags G ∈ M'.groupInterCap G := fun a haG =>
            ⟨hgm.1, (hgm.2 (ags.idxOf a)).mpr ⟨a, haG, rfl⟩⟩
          have hgmE := hsubE hgm_in
          rcases hgmE.2 with ⟨G', hG', ⟨hstep, hcond⟩, b, hbG', hbit⟩ |
              ⟨G', hG', ⟨hstep, hcond⟩, hallb⟩
          · -- Plus case: `b ∈ G'` has bit set in `groupMask ags G`, so `b ∈ G`, i.e., `G ∩ G' ≠ ∅`!
            rcases (hgm.2 (ags.idxOf b)).mp hbit with ⟨a, haG, hidxEq⟩
            have hab : a = b := hidx_inj (Formula.group_agents_subset_agentsList hG a haG)
              (Formula.group_agents_subset_agentsList hG' b hbG') hidxEq
            subst hab
            have hIJ : groupInter G G' = true := by
              simp only [groupInter, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq]
              exact ⟨a, haG, hbG'⟩
            have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              have := hlen_step hstep; omega
            rw [← ih hχ σ' hlen']
            have h1eMem : (Formula.field G χ).imp (.distrib G' χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G, hG, G', ⟨hG', hIJ⟩, rfl⟩))
            have h1e := hmuAt σ (by omega) _ h1eMem
            simp only [rewriteToD23] at h1e
            exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1e hF)
          · -- Minus case: every `b ∈ G'` has bit set in `groupMask ags G`, so `G' ⊆ G`!
            have hG'sub : groupSubset G' G = true := by
              simp only [groupSubset, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq]
              intro b hbG'
              rcases (hgm.2 (ags.idxOf b)).mp (hallb b hbG') with ⟨a, haG, hidxEq⟩
              have hab : a = b := hidx_inj (Formula.group_agents_subset_agentsList hG a haG)
                (Formula.group_agents_subset_agentsList hG' b hbG') hidxEq
              rwa [← hab]
            have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
              have := hlen_step hstep; omega
            rw [← ih hχ σ' hlen']
            have h1cMem : (Formula.field G χ).imp (.field G' χ) ∈ muToD φ := by
              unfold muToD
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨χ, Formula.mem_closure_of_subformula hχ, G', hG', G, ⟨hG, hG'sub⟩, rfl⟩))))
            have h1c := hmuAt σ (by omega) _ h1cMem
            simp only [rewriteToD23] at h1c
            exact (hcond χ (Formula.mem_closure_of_subformula hχ)).1 (h1c hF)
        · intro hM u hsubU
          have hrc : M.C c ⊆ M.E σ.tail u := fun s hs =>
            hsubU ⟨c, by simp [AgentGroup.toList_def], hs⟩
          let σ' := σ.extend u G false hG hrc
          have hlen' : σ'.steps.length + χ.modalDepth ≤ φ.tokens.length := by
            simp [σ', DefPath.extend]; omega
          rw [← σ.extend_tail u G false hG hrc, ih hχ σ' hlen']
          apply hM σ'
          intro mask hmask
          have h1 := hmask G.1 (by simp [AgentGroup.toList_def])
          refine ⟨h1.1, Or.inr ⟨G, hG, ⟨Or.inr ?_, ?_⟩, fun b hbG => (hmask b hbG).2⟩⟩
          · simp [σ', DefPath.extend, DefPath.tail]
          · intro θ _
            constructor
            · intro hF; rw [σ.extend_tail]; exact hF u hsubU
            · intro hF; rw [σ.extend_tail] at hF; exact hF σ.tail (by rwa [M.symmetry])
      | common _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
      | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
        have hbad := Formula.inLang_of_mem_subformulas hlang hsub
        simp [LangMask.LDEF_def] at hbad
    have h0 : σ₀.steps.length + φ.modalDepth ≤ φ.tokens.length := by
      simpa [σ₀] using φ.modalDepth_le_tokens_length
    exact ⟨DefPath M c grps w, M', σ₀, (htruth φ φ.mem_subformulas_self σ₀ h0).mp hφw⟩

/-! ### Public equation API -/

section SatToDAPI

theorem desigAgent_def (c : ℕ) (grps : List AgentGroup) (op : ℕ) (G : AgentGroup) :
    desigAgent c grps op G = c + 1 + 4 * grps.idxOf G + op := rfl
theorem groupSubset_def (G H : AgentGroup) :
    groupSubset G H = G.toList.all fun a => H.toList.elem a := rfl
theorem groupInter_def (I J : AgentGroup) :
    groupInter I J = I.toList.any fun a => J.toList.elem a := rfl
theorem rewriteToD1_def (φ : Formula) :
    rewriteToD1 φ =
      let c := φ.freshAgent
      let conj := Formula.bigAnd (muToD φ)
      φ.and (Formula.bigAnd ((List.range (φ.tokens.length + 1)).map fun i =>
        Formula.iterK c i conj)) := rfl
theorem rewriteToD_def (φ : Formula) :
    rewriteToD φ = rewriteToD23 φ.freshAgent φ.groupsList (rewriteToD1 φ) := rfl

@[simp] theorem rewriteToD23_atom (c : ℕ) (grps : List AgentGroup) (p : ℕ) :
    rewriteToD23 c grps (.atom p) = .atom p := rfl
@[simp] theorem rewriteToD23_neg (c : ℕ) (grps : List AgentGroup) (ψ : Formula) :
    rewriteToD23 c grps (.neg ψ) = .neg (rewriteToD23 c grps ψ) := rfl
@[simp] theorem rewriteToD23_imp (c : ℕ) (grps : List AgentGroup) (ψ χ : Formula) :
    rewriteToD23 c grps (.imp ψ χ) = .imp (rewriteToD23 c grps ψ) (rewriteToD23 c grps χ) := rfl
@[simp] theorem rewriteToD23_know (c : ℕ) (grps : List AgentGroup) (a : ℕ) (ψ : Formula) :
    rewriteToD23 c grps (.know a ψ) =
      if a == c then .know a (rewriteToD23 c grps ψ)
      else .distrib (c, [desigAgent c grps 0 (a, [])]) (rewriteToD23 c grps ψ) := rfl
@[simp] theorem rewriteToD23_distrib (c : ℕ) (grps : List AgentGroup) (G : AgentGroup)
    (ψ : Formula) :
    rewriteToD23 c grps (.distrib G ψ) =
      .distrib (c, [desigAgent c grps 1 G]) (rewriteToD23 c grps ψ) := rfl
@[simp] theorem rewriteToD23_every (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) (ψ : Formula) :
    rewriteToD23 c grps (.every G ψ) =
      .distrib (c, [desigAgent c grps 2 G]) (rewriteToD23 c grps ψ) := rfl
@[simp] theorem rewriteToD23_field (c : ℕ) (grps : List AgentGroup) (G : AgentGroup) (ψ : Formula) :
    rewriteToD23 c grps (.field G ψ) =
      .distrib (c, [desigAgent c grps 3 G]) (rewriteToD23 c grps ψ) := rfl

theorem muToD_def (φ : Formula) :
    muToD φ =
      let cl := φ.closure; let ags := φ.agentsList; let grps := φ.groupsList
      let s1a := cl.flatMap fun ψ => grps.flatMap fun G =>
        G.toList.map fun a => (Formula.field G ψ).imp (.know a ψ)
      let s1b := cl.flatMap fun ψ => grps.flatMap fun G =>
        G.toList.map fun a => (Formula.know a ψ).imp (.distrib G ψ)
      let s1c := cl.flatMap fun ψ => grps.flatMap fun G =>
        (grps.filter (fun H => groupSubset G H)).map fun H => (Formula.field H ψ).imp (.field G ψ)
      let s1d := cl.flatMap fun ψ => grps.flatMap fun G =>
        (grps.filter (fun H => groupSubset G H)).map fun H =>
          (Formula.distrib G ψ).imp (.distrib H ψ)
      let s1e := cl.flatMap fun ψ => grps.flatMap fun I =>
        (grps.filter (fun J => groupInter I J)).map fun J => (Formula.field I ψ).imp (.distrib J ψ)
      let s1f := cl.flatMap fun ψ => grps.map fun I =>
        (Formula.every I ψ).iff (Formula.bigAnd (I.toList.map fun b => .know b ψ))
      let s1g := cl.flatMap fun ψ => ags.map fun a =>
        ((Formula.distrib (a, []) ψ).iff (.know a ψ)).and
          (((Formula.every (a, []) ψ).iff (.know a ψ)).and
            ((Formula.field (a, []) ψ).iff (.know a ψ)))
      s1a ++ s1b ++ s1c ++ s1d ++ s1e ++ s1f ++ s1g := rfl

end SatToDAPI

end Papers.arxiv_2504_01733
