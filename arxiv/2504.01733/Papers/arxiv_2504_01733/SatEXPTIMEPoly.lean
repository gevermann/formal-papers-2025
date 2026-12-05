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

public import Papers.arxiv_2504_01733.SatEXPTIME
public import Papers.arxiv_2504_01733.SatEXPTIMEHard
public import Papers.arxiv_2504_01733.SatCPDLPoly
public import Papers.arxiv_2504_01733.SatPSPACEPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Section 4.2 Complexity: EXPTIME-Completeness for `L_C` / `L_U` through `L_CDEFU`

This module establishes polynomial-time computability of the four reductions of Section 4.2 of
Liang and Wáng (`arXiv:2504.01733`, `main.tex:1693-2090`) and combines them with the unconditional
EXPTIME upper bound (`cpdlSat_mem_EXP`) and lower bounds (`s5c2Sat_expHard`, `ku2Sat_expHard`):

* `lem_CDEF_CU` (Lemma `lem:CDEF-CU`): `SatProblem LangMask.LCDEFU ≤p SatProblem LangMask.LCU`;
* `lem_S5C_C` (Lemma `lem:S5C-C`): `S5C2Sat ≤p SatProblem LangMask.LC`;
* `lem_CU_CPDL` (Lemma `lem:CU-CPDL`): `SatProblem LangMask.LCU ≤p CPDLSat`;
* `lem_red_toEq` (Lemma `lem:red-to=`): `KU2Sat ≤p SatProblem LangMask.LU`;
* `thm_sat_CtoCDEF` (Theorem `thm:sat-CtoCDEF`): for every logic mask `m` with `C` or `U` and
  `m ⊆ L_CDEFU`, `SatProblem m` is EXPTIME-complete (`PolyTimeComplete @EXP encFormula`).
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Shared polynomial-time helpers -/

@[fun_prop]
private theorem computableInPolyTime_formula_every_exp {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AgentGroup} {φ : γ → Formula}
    (hG : ComputableInPolyTime G encIn (encPair encNat (encList encNat)))
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.every (G x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.every, (G x).1, (G x).2) :: (φ x).tokens) (by polytime) fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_formula_field_exp {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AgentGroup} {φ : γ → Formula}
    (hG : ComputableInPolyTime G encIn (encPair encNat (encList encNat)))
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.field (G x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.field, (G x).1, (G x).2) :: (φ x).tokens) (by polytime) fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_groupSubset_exp :
    ComputableInPolyTime (fun p : AgentGroup × AgentGroup => groupSubset p.1 p.2)
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat))) encBool := by
  simp only [groupSubset_def, AgentGroup.toList_def]
  have h1 : ComputableInPolyTime (fun p : AgentGroup × AgentGroup => p.1.1 :: p.1.2)
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
      (encList encNat) := by polytime
  have htest : ComputableInPolyTime
      (fun q : (AgentGroup × AgentGroup) × ℕ => (q.1.2.1 :: q.1.2.2).elem q.2)
      (encPair (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat))) encNat)
      encBool := by polytime
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : AgentGroup × AgentGroup) (a : ℕ) => (p.2.1 :: p.2.2).elem a) h1 htest

@[fun_prop]
private theorem computableInPolyTime_groupInter_exp :
    ComputableInPolyTime (fun p : AgentGroup × AgentGroup => groupInter p.1 p.2)
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat))) encBool := by
  simp only [groupInter_def, AgentGroup.toList_def]
  have h1 : ComputableInPolyTime (fun p : AgentGroup × AgentGroup => p.1.1 :: p.1.2)
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
      (encList encNat) := by polytime
  have htest : ComputableInPolyTime
      (fun q : (AgentGroup × AgentGroup) × ℕ => (q.1.2.1 :: q.1.2.2).elem q.2)
      (encPair (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat))) encNat)
      encBool := by polytime
  exact ComputableInPolyTime.anyWithInput
    (test := fun (p : AgentGroup × AgentGroup) (a : ℕ) => (p.2.1 :: p.2.2).elem a) h1 htest

private theorem fkindPred_poly_exp (f : FormulaKind → Bool) :
    ComputableInPolyTime f encFormulaKind encBool :=
  ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool) f

private theorem list_idxOf_eq_of_lawful_exp {α : Type} (b₁ b₂ : BEq α)
    (h₁ : @LawfulBEq α b₁) (h₂ : @LawfulBEq α b₂) (x : α) (l : List α) :
    @List.idxOf α b₁ x l = @List.idxOf α b₂ x l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hbeq : b₁.beq a x = b₂.beq a x := by
      have e1 : b₁.beq a x = true ↔ a = x :=
        ⟨@LawfulBEq.eq_of_beq α b₁ h₁ a x, fun h => h ▸ @ReflBEq.rfl α b₁ h₁.toReflBEq a⟩
      have e2 : b₂.beq a x = true ↔ a = x :=
        ⟨@LawfulBEq.eq_of_beq α b₂ h₂ a x, fun h => h ▸ @ReflBEq.rfl α b₂ h₂.toReflBEq a⟩
      cases h1 : b₁.beq a x <;> cases h2 : b₂.beq a x <;> simp_all
    simp only [List.idxOf_cons]
    change (if b₁.beq a x then 0 else @List.idxOf α b₁ x as + 1) =
      (if b₂.beq a x then 0 else @List.idxOf α b₂ x as + 1)
    rw [hbeq, ih]

private theorem idxOf_poly_exp {α γ : Type} [b : BEq α] [hb : LawfulBEq α]
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool} {list : γ → List α} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).idxOf (val x)) encIn encUnary := by
  let hdec : DecidableEq α := Classical.decEq α
  exact (@ComputableInPolyTime.idxOfWithInput α γ encA encIn hdec list val hlist hval).of_enc_eq
    fun x => congrArg encUnary
      (list_idxOf_eq_of_lawful_exp b (@instBEqOfDecidableEq α hdec) hb inferInstance (val x)
        (list x))

@[fun_prop]
private theorem computableInPolyTime_desigAgent_exp (op : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List AgentGroup) × AgentGroup => desigAgent p.1.1 p.1.2 op p.2)
      (encPair (encPair encNat (encList (encPair encNat (encList encNat))))
        (encPair encNat (encList encNat))) encNat := by
  simp only [desigAgent_def]
  let encG := encPair encNat (encList encNat)
  let P := (ℕ × List AgentGroup) × AgentGroup
  let encP := encPair (encPair encNat (encList encG)) encG
  have hc : ComputableInPolyTime (fun p : P => p.1.1) encP encNat := by
    dsimp only [P, encP]; polytime
  have hidxU : ComputableInPolyTime (fun p : P => p.1.2.idxOf p.2) encP encUnary :=
    idxOf_poly_exp ((ComputableInPolyTime.snd encNat (encList encG)).comp
      (ComputableInPolyTime.fst _ encG)) (ComputableInPolyTime.snd _ encG)
  have hidxB : ComputableInPolyTime (fun p : P => p.1.2.idxOf p.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hidxU
  have h4 : ComputableInPolyTime (fun p : P => 4 * p.1.2.idxOf p.2) encP encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 4).prod hidxB)
  have hc1 : ComputableInPolyTime (fun p : P => p.1.1 + 1) encP encNat :=
    ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 1)
  have hc2 : ComputableInPolyTime (fun p : P => p.1.1 + 1 + 4 * p.1.2.idxOf p.2) encP encNat :=
    ComputableInPolyTime.binary_add' hc1 h4
  exact ComputableInPolyTime.binary_add' hc2 (ComputableInPolyTime.const op)

private theorem usesOnlyAgents_eq_all_tokens_exp (S : List ℕ) {φ : Formula}
    (h : φ.inLang LangMask.LCDEFU = true) :
    φ.usesOnlyAgents S = φ.tokens.all (fun t => (tokenAgents t).all fun a => S.elem a) := by
  induction φ with
  | atom _ => simp
  | neg ψ ih =>
    simp [ih (by simpa using h)]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    simp [ih (by simpa using h)]
  | common G ψ ih | distrib G ψ ih | every G ψ ih | field G ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by simpa [LangMask.LCDEFU_def] using h
    rcases G with ⟨a, bs⟩
    simp [AgentGroup.toList_def, ih hψ]
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by simpa [LangMask.LCDEFU_def] using h
    simp [ih hψ]
  | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
  | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LCDEFU_def] at h

private theorem computableInPolyTime_inLang_and_usesOnlyAgents (m : LangMask)
    (hm : m.subset LangMask.LCDEFU) (S : List ℕ) :
    ComputableInPolyTime (fun φ : Formula => φ.inLang m && φ.usesOnlyAgents S)
      encFormula encBool := by
  have hallTok : ComputableInPolyTime
      (fun ts : List FormulaToken => ts.all fun t => (tokenAgents t).all fun a => S.elem a)
      (encList encFormulaToken) encBool := by
    have hinner : ComputableInPolyTime
        (fun t : FormulaToken => (tokenAgents t).all fun a => S.elem a)
        encFormulaToken encBool :=
      ComputableInPolyTime.allWithInput
        (test := fun (_ : FormulaToken) (a : ℕ) => S.elem a)
        computableInPolyTime_tokenAgents_sat
        ((by polytime : ComputableInPolyTime (fun a : ℕ => S.elem a) encNat encBool).comp
          (ComputableInPolyTime.snd encFormulaToken encNat))
    exact ComputableInPolyTime.allWithInput
      (test := fun (_ : List FormulaToken) (t : FormulaToken) =>
        (tokenAgents t).all fun a => S.elem a)
      ComputableInPolyTime.id'
      (hinner.comp (ComputableInPolyTime.snd (encList encFormulaToken) encFormulaToken))
  have hcomb : ComputableInPolyTime
      (fun φ : Formula => φ.inLang m &&
        φ.tokens.all fun t => (tokenAgents t).all fun a => S.elem a)
      encFormula encBool :=
    (by polytime : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool).comp
      ((computableInPolyTime_inLang m).prod
        (hallTok.comp computableInPolyTime_formulaTokens))
  refine hcomb.of_enc_eq fun φ => congrArg encBool ?_
  cases hL : φ.inLang m with
  | false => simp
  | true =>
    have hU : φ.inLang LangMask.LCDEFU = true := Formula.inLang_mono hm hL
    simp [usesOnlyAgents_eq_all_tokens_exp S hU]

/-! ### 1. Lemma `lem:CDEF-CU`: `SatProblem LangMask.LCDEFU ≤p SatProblem LangMask.LCU` -/

/-- Total polynomial-time reduction `SatProblem LangMask.LCDEFU → SatProblem LangMask.LCU`. -/
@[expose] def redToCU (φ : Formula) : Formula :=
  if φ.inLang LangMask.LCDEFU then rwToCU φ else Formula.bot

@[fun_prop]
private theorem computableInPolyTime_clExtCU :
    ComputableInPolyTime clExtCU encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have hleaf : ComputableInPolyTime (fun p : (Formula × Formula) × AgentGroup =>
      Formula.common p.2 p.1.2)
      (encPair (encPair encFormula encFormula) encG) encFormula := by
    dsimp only [encG]; polytime
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (q : Formula × Formula) (G : AgentGroup) => Formula.common G q.2)
    (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hleaf
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (φ : Formula) (χ : Formula) => φ.groupsList.map fun G => Formula.common G χ)
    computableInPolyTime_closure hmap
  exact (ComputableInPolyTime.listAppend encFormula).comp
    (computableInPolyTime_closure.prod hflat)

private theorem computableInPolyTime_muToCU_1ab :
    ComputableInPolyTime (fun φ : Formula =>
      ((clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        G.toList.map fun a => (Formula.field G ψ).imp (Formula.know a ψ)) ++
      ((clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        G.toList.map fun a => (Formula.know a ψ).imp (Formula.distrib G ψ)))
      encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have h1a : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        G.toList.map fun a => (Formula.field G ψ).imp (Formula.know a ψ))
      encFormula (encList encFormula) := by
    have hleaf : ComputableInPolyTime (fun p : ((Formula × Formula) × AgentGroup) × ℕ =>
        (Formula.field p.1.2 p.1.1.2).imp (Formula.know p.2 p.1.1.2))
        (encPair (encPair (encPair encFormula encFormula) encG) encNat) encFormula := by
      dsimp only [encG]; polytime
    have hmid1 := ComputableInPolyTime.mapWithInput
      (f := fun (q : (Formula × Formula) × AgentGroup) (a : ℕ) =>
        (Formula.field q.2 q.1.2).imp (Formula.know a q.1.2))
      (by dsimp only [encG]; simp only [AgentGroup.toList_def]; polytime : ComputableInPolyTime
        (fun q : (Formula × Formula) × AgentGroup => q.2.toList)
        (encPair (encPair encFormula encFormula) encG) (encList encNat)) hleaf
    have hmid2 := ComputableInPolyTime.flatMapWithInput
      (f := fun (q : Formula × Formula) (G : AgentGroup) =>
        G.toList.map fun a => (Formula.field G q.2).imp (Formula.know a q.2))
      (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hmid1
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.groupsList.flatMap fun G => G.toList.map fun a =>
          (Formula.field G ψ).imp (Formula.know a ψ))
      computableInPolyTime_clExtCU hmid2
  have h1b : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        G.toList.map fun a => (Formula.know a ψ).imp (Formula.distrib G ψ))
      encFormula (encList encFormula) := by
    have hleaf : ComputableInPolyTime (fun p : ((Formula × Formula) × AgentGroup) × ℕ =>
        (Formula.know p.2 p.1.1.2).imp (Formula.distrib p.1.2 p.1.1.2))
        (encPair (encPair (encPair encFormula encFormula) encG) encNat) encFormula := by
      dsimp only [encG]; polytime
    have hmid1 := ComputableInPolyTime.mapWithInput
      (f := fun (q : (Formula × Formula) × AgentGroup) (a : ℕ) =>
        (Formula.know a q.1.2).imp (Formula.distrib q.2 q.1.2))
      (by dsimp only [encG]; simp only [AgentGroup.toList_def]; polytime : ComputableInPolyTime
        (fun q : (Formula × Formula) × AgentGroup => q.2.toList)
        (encPair (encPair encFormula encFormula) encG) (encList encNat)) hleaf
    have hmid2 := ComputableInPolyTime.flatMapWithInput
      (f := fun (q : Formula × Formula) (G : AgentGroup) =>
        G.toList.map fun a => (Formula.know a q.2).imp (Formula.distrib G q.2))
      (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hmid1
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.groupsList.flatMap fun G => G.toList.map fun a =>
          (Formula.know a ψ).imp (Formula.distrib G ψ))
      computableInPolyTime_clExtCU hmid2
  exact (ComputableInPolyTime.listAppend encFormula).comp (h1a.prod h1b)

private theorem computableInPolyTime_muToCU_1cde :
    ComputableInPolyTime (fun φ : Formula =>
      ((clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.field H ψ).imp (Formula.field G ψ)) ++
      ((clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.distrib G ψ).imp (Formula.distrib H ψ)) ++
      ((clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun I =>
        (φ.groupsList.filter fun J => groupInter I J).map fun J =>
          (Formula.field I ψ).imp (Formula.distrib J ψ)))
      encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have hfiltSub : ComputableInPolyTime
      (fun q : (Formula × Formula) × AgentGroup =>
        q.1.1.groupsList.filter fun H => groupSubset q.2 H)
      (encPair (encPair encFormula encFormula) encG) (encList encG) :=
    ComputableInPolyTime.filterWithInput
      (test := fun (q : (Formula × Formula) × AgentGroup) (H : AgentGroup) => groupSubset q.2 H)
      (computableInPolyTime_groupsList.comp
        ((ComputableInPolyTime.fst encFormula encFormula).comp (ComputableInPolyTime.fst _ encG)))
      ((computableInPolyTime_groupSubset_exp.comp
        (((ComputableInPolyTime.snd (encPair encFormula encFormula) encG).comp
          (ComputableInPolyTime.fst _ encG)).prod (ComputableInPolyTime.snd _ encG))).of_enc_eq
        fun _ => rfl)
  have hfiltInt : ComputableInPolyTime
      (fun q : (Formula × Formula) × AgentGroup =>
        q.1.1.groupsList.filter fun J => groupInter q.2 J)
      (encPair (encPair encFormula encFormula) encG) (encList encG) :=
    ComputableInPolyTime.filterWithInput
      (test := fun (q : (Formula × Formula) × AgentGroup) (J : AgentGroup) => groupInter q.2 J)
      (computableInPolyTime_groupsList.comp
        ((ComputableInPolyTime.fst encFormula encFormula).comp (ComputableInPolyTime.fst _ encG)))
      ((computableInPolyTime_groupInter_exp.comp
        (((ComputableInPolyTime.snd (encPair encFormula encFormula) encG).comp
          (ComputableInPolyTime.fst _ encG)).prod (ComputableInPolyTime.snd _ encG))).of_enc_eq
        fun _ => rfl)
  have h1c : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.field H ψ).imp (Formula.field G ψ))
      encFormula (encList encFormula) := by
    have hleaf : ComputableInPolyTime (fun p : ((Formula × Formula) × AgentGroup) × AgentGroup =>
        (Formula.field p.2 p.1.1.2).imp (Formula.field p.1.2 p.1.1.2))
        (encPair (encPair (encPair encFormula encFormula) encG) encG) encFormula := by
      dsimp only [encG]; polytime
    have hmid1 := ComputableInPolyTime.mapWithInput
      (f := fun (q : (Formula × Formula) × AgentGroup) (H : AgentGroup) =>
        (Formula.field H q.1.2).imp (Formula.field q.2 q.1.2)) hfiltSub hleaf
    have hmid2 := ComputableInPolyTime.flatMapWithInput
      (f := fun (q : Formula × Formula) (G : AgentGroup) =>
        (q.1.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.field H q.2).imp (Formula.field G q.2))
      (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hmid1
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.groupsList.flatMap fun G =>
          (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
            (Formula.field H ψ).imp (Formula.field G ψ))
      computableInPolyTime_clExtCU hmid2
  have h1d : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun G =>
        (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.distrib G ψ).imp (Formula.distrib H ψ))
      encFormula (encList encFormula) := by
    have hleaf : ComputableInPolyTime (fun p : ((Formula × Formula) × AgentGroup) × AgentGroup =>
        (Formula.distrib p.1.2 p.1.1.2).imp (Formula.distrib p.2 p.1.1.2))
        (encPair (encPair (encPair encFormula encFormula) encG) encG) encFormula := by
      dsimp only [encG]; polytime
    have hmid1 := ComputableInPolyTime.mapWithInput
      (f := fun (q : (Formula × Formula) × AgentGroup) (H : AgentGroup) =>
        (Formula.distrib q.2 q.1.2).imp (Formula.distrib H q.1.2)) hfiltSub hleaf
    have hmid2 := ComputableInPolyTime.flatMapWithInput
      (f := fun (q : Formula × Formula) (G : AgentGroup) =>
        (q.1.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.distrib G q.2).imp (Formula.distrib H q.2))
      (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hmid1
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.groupsList.flatMap fun G =>
          (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
            (Formula.distrib G ψ).imp (Formula.distrib H ψ))
      computableInPolyTime_clExtCU hmid2
  have h1e : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.groupsList.flatMap fun I =>
        (φ.groupsList.filter fun J => groupInter I J).map fun J =>
          (Formula.field I ψ).imp (Formula.distrib J ψ))
      encFormula (encList encFormula) := by
    have hleaf : ComputableInPolyTime (fun p : ((Formula × Formula) × AgentGroup) × AgentGroup =>
        (Formula.field p.1.2 p.1.1.2).imp (Formula.distrib p.2 p.1.1.2))
        (encPair (encPair (encPair encFormula encFormula) encG) encG) encFormula := by
      dsimp only [encG]; polytime
    have hmid1 := ComputableInPolyTime.mapWithInput
      (f := fun (q : (Formula × Formula) × AgentGroup) (J : AgentGroup) =>
        (Formula.field q.2 q.1.2).imp (Formula.distrib J q.1.2)) hfiltInt hleaf
    have hmid2 := ComputableInPolyTime.flatMapWithInput
      (f := fun (q : Formula × Formula) (I : AgentGroup) =>
        (q.1.groupsList.filter fun J => groupInter I J).map fun J =>
          (Formula.field I q.2).imp (Formula.distrib J q.2))
      (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hmid1
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.groupsList.flatMap fun I =>
          (φ.groupsList.filter fun J => groupInter I J).map fun J =>
            (Formula.field I ψ).imp (Formula.distrib J ψ))
      computableInPolyTime_clExtCU hmid2
  exact (ComputableInPolyTime.listAppend encFormula).comp
    (((ComputableInPolyTime.listAppend encFormula).comp (h1c.prod h1d)).prod h1e)

private theorem computableInPolyTime_muToCU_1fg :
    ComputableInPolyTime (fun φ : Formula =>
      ((clExtCU φ).flatMap fun ψ => φ.groupsList.map fun I =>
        (Formula.every I ψ).iff (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ))) ++
      ((clExtCU φ).flatMap fun ψ => φ.agentsList.map fun a =>
        ((Formula.distrib (a, []) ψ).iff (Formula.know a ψ)).and
          (((Formula.every (a, []) ψ).iff (Formula.know a ψ)).and
            ((Formula.field (a, []) ψ).iff (Formula.know a ψ)))))
      encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have h1f : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.groupsList.map fun I =>
        (Formula.every I ψ).iff (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)))
      encFormula (encList encFormula) := by
    have hmapK := ComputableInPolyTime.mapWithInput
      (f := fun (p : (Formula × Formula) × AgentGroup) (b : ℕ) => Formula.know b p.1.2)
      (by dsimp only [encG]; simp only [AgentGroup.toList_def]; polytime : ComputableInPolyTime
        (fun p : (Formula × Formula) × AgentGroup => p.2.toList)
        (encPair (encPair encFormula encFormula) encG) (encList encNat))
      (by dsimp only [encG]; polytime)
    have hleaf : ComputableInPolyTime (fun p : (Formula × Formula) × AgentGroup =>
        (Formula.every p.2 p.1.2).iff
          (Formula.bigAnd (p.2.toList.map fun b => Formula.know b p.1.2)))
        (encPair (encPair encFormula encFormula) encG) encFormula :=
      computableInPolyTime_formula_iff
        (by dsimp only [encG]; polytime) (computableInPolyTime_formula_bigAnd hmapK)
    have hmid := ComputableInPolyTime.mapWithInput
      (f := fun (q : Formula × Formula) (I : AgentGroup) =>
        (Formula.every I q.2).iff (Formula.bigAnd (I.toList.map fun b => Formula.know b q.2)))
      (computableInPolyTime_groupsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hleaf
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.groupsList.map fun I =>
          (Formula.every I ψ).iff (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ)))
      computableInPolyTime_clExtCU hmid
  have h1g : ComputableInPolyTime (fun φ : Formula =>
      (clExtCU φ).flatMap fun ψ => φ.agentsList.map fun a =>
        ((Formula.distrib (a, []) ψ).iff (Formula.know a ψ)).and
          (((Formula.every (a, []) ψ).iff (Formula.know a ψ)).and
            ((Formula.field (a, []) ψ).iff (Formula.know a ψ))))
      encFormula (encList encFormula) := by
    have hleaf : ComputableInPolyTime (fun p : (Formula × Formula) × ℕ =>
        ((Formula.distrib (p.2, []) p.1.2).iff (Formula.know p.2 p.1.2)).and
          (((Formula.every (p.2, []) p.1.2).iff (Formula.know p.2 p.1.2)).and
            ((Formula.field (p.2, []) p.1.2).iff (Formula.know p.2 p.1.2))))
        (encPair (encPair encFormula encFormula) encNat) encFormula := by polytime
    have hmid := ComputableInPolyTime.mapWithInput
      (f := fun (q : Formula × Formula) (a : ℕ) =>
        ((Formula.distrib (a, []) q.2).iff (Formula.know a q.2)).and
          (((Formula.every (a, []) q.2).iff (Formula.know a q.2)).and
            ((Formula.field (a, []) q.2).iff (Formula.know a q.2))))
      (computableInPolyTime_agentsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hleaf
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (ψ : Formula) =>
        φ.agentsList.map fun a =>
          ((Formula.distrib (a, []) ψ).iff (Formula.know a ψ)).and
            (((Formula.every (a, []) ψ).iff (Formula.know a ψ)).and
              ((Formula.field (a, []) ψ).iff (Formula.know a ψ))))
      computableInPolyTime_clExtCU hmid
  exact (ComputableInPolyTime.listAppend encFormula).comp (h1f.prod h1g)

@[fun_prop]
private theorem computableInPolyTime_muToCU :
    ComputableInPolyTime muToCU encFormula (encList encFormula) := by
  have h := (ComputableInPolyTime.listAppend encFormula).comp
    (((ComputableInPolyTime.listAppend encFormula).comp
      (computableInPolyTime_muToCU_1ab.prod computableInPolyTime_muToCU_1cde)).prod
      computableInPolyTime_muToCU_1fg)
  refine h.of_enc_eq fun φ => congrArg (encList encFormula) ?_
  dsimp only [Function.comp_def]
  symm; simp only [← List.append_assoc]; rfl

@[fun_prop]
private theorem computableInPolyTime_rwToCU1 :
    ComputableInPolyTime rwToCU1 encFormula encFormula :=
  computableInPolyTime_formula_and ComputableInPolyTime.id'
    (computableInPolyTime_formula_univ (computableInPolyTime_formula_bigAnd
      computableInPolyTime_muToCU))

private def rwToCU234Tok (c : ℕ) (grps : List AgentGroup) (t : FormulaToken) : FormulaToken :=
  if t.1 == .know then (.know, desigAgent c grps 0 (t.2.1, []), [])
  else if t.1 == .distrib then (.know, desigAgent c grps 1 (t.2.1, t.2.2), [])
  else if t.1 == .every then (.know, desigAgent c grps 2 (t.2.1, t.2.2), [])
  else if t.1 == .field then (.know, desigAgent c grps 3 (t.2.1, t.2.2), [])
  else if t.1 == .common then
    (.common, desigAgent c grps 0 (t.2.1, []), t.2.2.map fun a => desigAgent c grps 0 (a, []))
  else t

private theorem tokens_rwToCU234 (c : ℕ) (grps : List AgentGroup) {φ : Formula}
    (h : φ.inLang LangMask.LCDEFU = true) :
    (rwToCU234 c grps φ).tokens = φ.tokens.map (rwToCU234Tok c grps) := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih =>
    simp [rwToCU234Tok, ih (by simpa using h)]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [rwToCU234Tok, ih₁ h.1, ih₂ h.2]
  | know _ ψ ih =>
    simp [rwToCU234Tok, ih (by simpa using h)]
  | distrib _ ψ ih | every _ ψ ih | field _ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by simpa [LangMask.LCDEFU_def] using h
    simp [rwToCU234Tok, ih hψ]
  | common _ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by simpa [LangMask.LCDEFU_def] using h
    simp [desigGroup_def, rwToCU234Tok, ih hψ]
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by simpa [LangMask.LCDEFU_def] using h
    simp [rwToCU234Tok, ih hψ]
  | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
  | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LCDEFU_def] at h

private theorem computableInPolyTime_rwToCU234Tok :
    ComputableInPolyTime
      (fun p : (ℕ × List AgentGroup) × FormulaToken => rwToCU234Tok p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList (encPair encNat (encList encNat)))) encFormulaToken)
      encFormulaToken := by
  unfold rwToCU234Tok
  let encG := encPair encNat (encList encNat)
  let P := (ℕ × List AgentGroup) × FormulaToken
  let encP := encPair (encPair encNat (encList encG)) encFormulaToken
  have hcg : ComputableInPolyTime (fun p : P => p.1) encP (encPair encNat (encList encG)) :=
    ComputableInPolyTime.fst _ encFormulaToken
  have ht : ComputableInPolyTime (fun p : P => p.2) encP encFormulaToken :=
    ComputableInPolyTime.snd _ encFormulaToken
  have hk : ComputableInPolyTime (fun p : P => p.2.1) encP encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind _).comp ht
  have ha : ComputableInPolyTime (fun p : P => p.2.2.1) encP encNat :=
    (ComputableInPolyTime.fst encNat _).comp ((ComputableInPolyTime.snd encFormulaKind _).comp ht)
  have hl : ComputableInPolyTime (fun p : P => p.2.2.2) encP (encList encNat) :=
    (ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd encFormulaKind _).comp ht)
  have hG : ComputableInPolyTime (fun p : P => (p.2.2.1, p.2.2.2)) encP encG :=
    (ComputableInPolyTime.snd encFormulaKind _).comp ht
  have hGa : ComputableInPolyTime (fun p : P => (p.2.2.1, ([] : List ℕ))) encP encG :=
    ha.prod (ComputableInPolyTime.const [])
  have hmkK : ∀ (op : ℕ) {g : P → AgentGroup}, ComputableInPolyTime g encP encG →
      ComputableInPolyTime
        (fun p : P => (.know, desigAgent p.1.1 p.1.2 op (g p), ([] : List ℕ)))
        encP encFormulaToken := fun op _ hg =>
    (ComputableInPolyTime.const FormulaKind.know).prod
      (((computableInPolyTime_desigAgent_exp op).comp (hcg.prod hg)).prod
        (ComputableInPolyTime.const []))
  have hmapC : ComputableInPolyTime
      (fun p : P => p.2.2.2.map fun a => desigAgent p.1.1 p.1.2 0 (a, []))
      encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : P) (a : ℕ) => desigAgent p.1.1 p.1.2 0 (a, [])) hl
      ((computableInPolyTime_desigAgent_exp 0).comp
        ((hcg.comp (ComputableInPolyTime.fst encP encNat)).prod
          ((ComputableInPolyTime.snd encP encNat).prod (ComputableInPolyTime.const []))))
  have hmkC : ComputableInPolyTime
      (fun p : P => (.common, desigAgent p.1.1 p.1.2 0 (p.2.2.1, []),
        p.2.2.2.map fun a => desigAgent p.1.1 p.1.2 0 (a, [])))
      encP encFormulaToken :=
    (ComputableInPolyTime.const FormulaKind.common).prod
      (((computableInPolyTime_desigAgent_exp 0).comp (hcg.prod hGa)).prod hmapC)
  exact ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .know)).comp hk) (hmkK 0 hGa)
    (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .distrib)).comp hk) (hmkK 1 hG)
      (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .every)).comp hk) (hmkK 2 hG)
        (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .field)).comp hk) (hmkK 3 hG)
          (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .common)).comp hk) hmkC ht))))

private theorem computableInPolyTime_redToCU :
    ComputableInPolyTime redToCU encFormula encFormula := by
  have hstep : ComputableInPolyTime
      (fun p : Formula × FormulaToken => rwToCU234Tok p.1.freshAgent p.1.groupsList p.2)
      (encPair encFormula encFormulaToken) encFormulaToken :=
    (computableInPolyTime_rwToCU234Tok.comp
      (((computableInPolyTime_freshAgent.comp
          (ComputableInPolyTime.fst encFormula encFormulaToken)).prod
        (computableInPolyTime_groupsList.comp
          (ComputableInPolyTime.fst encFormula encFormulaToken))).prod
        (ComputableInPolyTime.snd encFormula encFormulaToken))).of_enc_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun φ : Formula => (rwToCU1 φ).tokens.map (rwToCU234Tok φ.freshAgent φ.groupsList))
      encFormula (encList encFormulaToken) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (φ : Formula) (t : FormulaToken) => rwToCU234Tok φ.freshAgent φ.groupsList t)
      (computableInPolyTime_formulaTokens.comp computableInPolyTime_rwToCU1) hstep
  refine computableInPolyTime_of_formulaTokens
    (l := fun φ : Formula =>
      if φ.inLang LangMask.LCDEFU then
        (rwToCU1 φ).tokens.map (rwToCU234Tok φ.freshAgent φ.groupsList)
      else Formula.bot.tokens)
    (ComputableInPolyTime.ite (computableInPolyTime_inLang LangMask.LCDEFU) hmap
      (ComputableInPolyTime.const Formula.bot.tokens))
    fun φ => ?_
  unfold redToCU
  cases hL : φ.inLang LangMask.LCDEFU with
  | false => simp
  | true =>
    simp only [↓reduceIte, rwToCU_def]
    exact tokens_rwToCU234 φ.freshAgent φ.groupsList (rwToCU1_inLang hL)

/-- Lemma `lem:CDEF-CU` (`main.tex:1718-1818`): `SatProblem LangMask.LCDEFU` reduces in polynomial
time to `SatProblem LangMask.LCU`. -/
theorem lem_CDEF_CU :
    PolyTimeReducible encFormula encFormula
      (SatProblem LangMask.LCDEFU) (SatProblem LangMask.LCU) := by
  refine ⟨redToCU, computableInPolyTime_redToCU, fun φ => ?_⟩
  unfold redToCU; cases hL : φ.inLang LangMask.LCDEFU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h1, _⟩ => absurd (hL ▸ h1) (by decide),
      fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨rwToCU_inLang hL, (lem_sat_toCU hL).mp hsat⟩,
      fun ⟨_, hsat⟩ => ⟨hL, (lem_sat_toCU hL).mpr hsat⟩⟩

/-! ### 2. Lemma `lem:S5C-C`: `S5C2Sat ≤p SatProblem LangMask.LC` -/

/-- Total polynomial-time reduction `S5C2Sat → SatProblem LangMask.LC`. -/
@[expose] def redS5toC (φ : Formula) : Formula :=
  if φ.inLang LangMask.LC && φ.usesOnlyAgents [0, 1] then rwS5toC φ else Formula.bot

private theorem computableInPolyTime_muS5toC :
    ComputableInPolyTime muS5toC encFormula (encList encFormula) := by
  have hstep : ComputableInPolyTime (fun p : Formula × Formula =>
      [(Formula.know 0 p.2).imp (.know 0 (.know 0 p.2)), (Formula.know 0 p.2).imp p.2,
       (Formula.know 1 p.2).imp (.know 1 (.know 1 p.2)), (Formula.know 1 p.2).imp p.2])
      (encPair encFormula encFormula) (encList encFormula) := by polytime
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : Formula) (ψ : Formula) =>
      [(Formula.know 0 ψ).imp (.know 0 (.know 0 ψ)), (Formula.know 0 ψ).imp ψ,
       (Formula.know 1 ψ).imp (.know 1 (.know 1 ψ)), (Formula.know 1 ψ).imp ψ])
    computableInPolyTime_closure hstep
  refine hflat.of_enc_eq fun φ => congrArg (encList encFormula) ?_
  simp only [muS5toC_def]; rfl

private theorem computableInPolyTime_rwS5toC :
    ComputableInPolyTime rwS5toC encFormula encFormula := by
  have hconj : ComputableInPolyTime (fun φ : Formula => Formula.bigAnd (muS5toC φ))
      encFormula encFormula := computableInPolyTime_formula_bigAnd computableInPolyTime_muS5toC
  exact computableInPolyTime_formula_and ComputableInPolyTime.id'
    (computableInPolyTime_formula_and hconj
      (computableInPolyTime_formula_common (ComputableInPolyTime.const (0, [1])) hconj))

/-- Lemma `lem:S5C-C` (`main.tex:1899-1906`): two-agent `S5^C_2` satisfiability reduces in
polynomial time to `SatProblem LangMask.LC`. -/
theorem lem_S5C_C :
    PolyTimeReducible encFormula encFormula S5C2Sat (SatProblem LangMask.LC) := by
  refine ⟨redS5toC, ?_, fun φ => ?_⟩
  · unfold redS5toC
    exact ComputableInPolyTime.ite
      (computableInPolyTime_inLang_and_usesOnlyAgents LangMask.LC
        (by simp [LangMask.subset_def, LangMask.LC_def, LangMask.LCDEFU_def]) [0, 1])
      computableInPolyTime_rwS5toC (ComputableInPolyTime.const Formula.bot)
  · unfold redS5toC
    cases hL : φ.inLang LangMask.LC <;> cases hU : φ.usesOnlyAgents [0, 1]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
        fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
        fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨_, h, _⟩ => absurd (hU ▸ h) (by decide),
        fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
    · simp only [Bool.and_self, ↓reduceIte]
      exact ⟨fun ⟨_, _, hsat⟩ => ⟨rwS5toC_inLang hL, (lem_sat_S5toC hL hU).mp hsat⟩,
        fun ⟨_, hsat⟩ => ⟨hL, hU, (lem_sat_S5toC hL hU).mpr hsat⟩⟩

/-! ### 3. Lemma `lem:CU-CPDL`: `SatProblem LangMask.LCU ≤p CPDLSat` -/

/-- Canonical unsatisfiable CPDL formula used as fallback in reductions. -/
@[expose] def cpdlBot : CPDLFormula := .neg (.imp (.atom 0) (.atom 0))

/-- Total polynomial-time reduction `SatProblem LangMask.LCU → CPDLSat`. -/
@[expose] def redToCPDL (φ : Formula) : CPDLFormula :=
  if φ.inLang LangMask.LCU then rwToCPDL φ else cpdlBot

private theorem computableInPolyTime_clExtCPDL :
    ComputableInPolyTime clExtCPDL encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have hleaf : ComputableInPolyTime (fun p : (Formula × Formula) × AgentGroup =>
      Formula.common p.2 p.1.2)
      (encPair (encPair encFormula encFormula) encG) encFormula := by
    dsimp only [encG]; polytime
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (q : Formula × Formula) (G : AgentGroup) => Formula.common G q.2)
    (computableInPolyTime_explicitGroups.comp (ComputableInPolyTime.fst encFormula encFormula))
    hleaf
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (φ : Formula) (θ : Formula) => φ.explicitGroups.map fun G => Formula.common G θ)
    computableInPolyTime_closure hmap
  exact (ComputableInPolyTime.listAppend encFormula).comp
    (computableInPolyTime_closure.prod hflat)

private theorem computableInPolyTime_muToCPDL :
    ComputableInPolyTime muToCPDL encFormula (encList encFormula) := by
  have hleaf : ComputableInPolyTime (fun p : (Formula × Formula) × ℕ =>
      [p.1.2.imp (.know p.2 (.neg (.know p.2 (.neg p.1.2)))),
       (Formula.neg (.know p.2 (.neg (.know p.2 p.1.2)))).imp p.1.2])
      (encPair (encPair encFormula encFormula) encNat) (encList encFormula) := by polytime
  have hmid := ComputableInPolyTime.flatMapWithInput
    (f := fun (q : Formula × Formula) (a : ℕ) =>
      [q.2.imp (.know a (.neg (.know a (.neg q.2)))),
       (Formula.neg (.know a (.neg (.know a q.2)))).imp q.2])
    (computableInPolyTime_agentsList.comp (ComputableInPolyTime.fst encFormula encFormula)) hleaf
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (φ : Formula) (ψ : Formula) =>
      φ.agentsList.flatMap fun a =>
        [ψ.imp (.know a (.neg (.know a (.neg ψ)))),
         (Formula.neg (.know a (.neg (.know a ψ)))).imp ψ])
    computableInPolyTime_clExtCPDL hmid

private theorem computableInPolyTime_rwToCPDL1 :
    ComputableInPolyTime rwToCPDL1 encFormula encFormula :=
  computableInPolyTime_formula_and ComputableInPolyTime.id'
    (computableInPolyTime_formula_univ (computableInPolyTime_formula_bigAnd
      computableInPolyTime_muToCPDL))

private theorem rwToCPDL1_inLang {φ : Formula} (h : φ.inLang LangMask.LCU = true) :
    (rwToCPDL1 φ).inLang LangMask.LCU = true := by
  have hcl : ∀ ψ ∈ clExtCPDL φ, ψ.inLang LangMask.LCU = true := by
    intro ψ hψ
    simp only [clExtCPDL_def, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
    rcases hψ with h1 | ⟨θ, hθ, _, _, rfl⟩
    · exact Formula.inLang_of_mem_closure h h1
    · simp only [Formula.inLang_common, Formula.inLang_of_mem_closure h hθ]
      simp [LangMask.LCU_def]
  have hmu : ∀ χ ∈ muToCPDL φ, χ.inLang LangMask.LCU = true := by
    intro χ hχ
    simp only [muToCPDL_def] at hχ
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with ⟨ψ, hψ, _, _, rfl | rfl⟩ <;> simp [hcl ψ hψ]
  refine Formula.inLang_and h ?_
  change (LangMask.LCU.hasU && (Formula.bigAnd (muToCPDL φ)).inLang LangMask.LCU) = true
  rw [show LangMask.LCU.hasU = true from rfl, Bool.true_and]
  exact Formula.inLang_bigAnd hmu

private def cpdlGroupCupToks (G : AgentGroup) : List CPDLToken :=
  ((G.1 :: G.2).take G.2.length).flatMap (fun x => [(.cup, 0), (.act, x)]) ++
    [(.act, G.2.reverse.headD G.1)]

private theorem headD_reverse_cons (a b : ℕ) (bs : List ℕ) :
    (b :: bs).reverse.headD a = bs.reverse.headD b := by
  rw [List.reverse_cons]
  cases h : bs.reverse with
  | nil => rfl
  | cons x xs => rfl

private theorem tokens_cpdlGroupCup (G : AgentGroup) :
    (cpdlGroupCup G).tokens = cpdlGroupCupToks G := by
  rcases G with ⟨a, bs⟩
  induction bs generalizing a with
  | nil => simp [CPDLProgram.tokens, cpdlGroupCupToks]
  | cons b bs ih =>
    simp only [cpdlGroupCup_cons, CPDLProgram.tokens, ih b, cpdlGroupCupToks, List.length_cons,
      List.take_succ_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      headD_reverse_cons]

private def rwToCPDL234Tok (t : FormulaToken) : List CPDLToken :=
  if t.1 == .atom then [(.atom, t.2.1)]
  else if t.1 == .neg then [(.neg, 0)]
  else if t.1 == .imp then [(.imp, 0)]
  else if t.1 == .know then [(.box, 0), (.act, t.2.1)]
  else if t.1 == .common then
    let pt := cpdlGroupCupToks (t.2.1, t.2.2)
    (.box, 0) :: (.seq, 0) :: (pt ++ (.star, 0) :: pt)
  else if t.1 == .univ then [(.box, 0), (.univ, 0)]
  else [(.atom, 0)]

private theorem tokens_rwToCPDL234 {φ : Formula} (h : φ.inLang LangMask.LCU = true) :
    (rwToCPDL234 φ).tokens = φ.tokens.flatMap rwToCPDL234Tok := by
  induction φ with
  | atom p => simp [CPDLFormula.tokens, rwToCPDL234Tok]
  | neg ψ ih =>
    simp [CPDLFormula.tokens, rwToCPDL234Tok,
      ih (by simpa using h)]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [CPDLFormula.tokens, rwToCPDL234Tok, ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    simp [CPDLFormula.tokens, CPDLProgram.tokens, rwToCPDL234Tok,
      ih (by simpa using h)]
  | common G ψ ih =>
    have hψ : ψ.inLang LangMask.LCU = true := by simpa [LangMask.LCU_def] using h
    simp [CPDLFormula.tokens, CPDLProgram.tokens, rwToCPDL234Tok,
      tokens_cpdlGroupCup G, ih hψ, List.append_assoc]
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LCU = true := by simpa [LangMask.LCU_def] using h
    simp [CPDLFormula.tokens, CPDLProgram.tokens, rwToCPDL234Tok,
      ih hψ]
  | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
  | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LCU_def] at h

private theorem computableInPolyTime_cpdlGroupCupToks :
    ComputableInPolyTime cpdlGroupCupToks
      (encPair encNat (encList encNat)) (encList encCPDLToken) := by
  unfold cpdlGroupCupToks
  let encG := encPair encNat (encList encNat)
  have ha : ComputableInPolyTime (fun G : AgentGroup => G.1) encG encNat :=
    ComputableInPolyTime.fst encNat (encList encNat)
  have hbs : ComputableInPolyTime (fun G : AgentGroup => G.2) encG (encList encNat) :=
    ComputableInPolyTime.snd encNat (encList encNat)
  have htake : ComputableInPolyTime (fun G : AgentGroup => (G.1 :: G.2).take G.2.length)
      encG (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      ((ComputableInPolyTime.cons encNat).comp (ha.prod hbs))
      ((ComputableInPolyTime.length_list encNat).comp hbs)
  have hitem : ComputableInPolyTime (fun x : ℕ => [(CPDLKind.cup, 0), (CPDLKind.act, x)])
      encNat (encList encCPDLToken) := by
    simp only [encCPDLToken_def]; polytime
  have hprefix : ComputableInPolyTime
      (fun G : AgentGroup =>
        ((G.1 :: G.2).take G.2.length).flatMap fun x => [(CPDLKind.cup, 0), (CPDLKind.act, x)])
      encG (encList encCPDLToken) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (_ : AgentGroup) (x : ℕ) => [(CPDLKind.cup, 0), (CPDLKind.act, x)]) htake
      (hitem.comp (ComputableInPolyTime.snd encG encNat))
  have hlastNat : ComputableInPolyTime (fun G : AgentGroup => G.2.reverse.headD G.1) encG encNat :=
    ComputableInPolyTime.listHeadDWithInput ((ComputableInPolyTime.listReverse encNat).comp hbs) ha
  have hlastTok : ComputableInPolyTime
      (fun G : AgentGroup => [(CPDLKind.act, G.2.reverse.headD G.1)])
      encG (encList encCPDLToken) :=
    ((by simp only [encCPDLToken_def]; polytime : ComputableInPolyTime
      (fun x : ℕ => [(CPDLKind.act, x)]) encNat (encList encCPDLToken)).comp hlastNat).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.listAppend encCPDLToken).comp (hprefix.prod hlastTok)

private theorem computableInPolyTime_rwToCPDL234Tok :
    ComputableInPolyTime rwToCPDL234Tok encFormulaToken (encList encCPDLToken) := by
  unfold rwToCPDL234Tok
  have hk : ComputableInPolyTime (fun t : FormulaToken => t.1) encFormulaToken encFormulaKind :=
    ComputableInPolyTime.fst encFormulaKind _
  have ha : ComputableInPolyTime (fun t : FormulaToken => t.2.1) encFormulaToken encNat :=
    (ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd encFormulaKind _)
  have hG : ComputableInPolyTime (fun t : FormulaToken => (t.2.1, t.2.2))
      encFormulaToken (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.snd encFormulaKind _
  have hAtom : ComputableInPolyTime (fun t : FormulaToken => [(CPDLKind.atom, t.2.1)])
      encFormulaToken (encList encCPDLToken) :=
    ((by simp only [encCPDLToken_def]; polytime : ComputableInPolyTime
      (fun x : ℕ => [(CPDLKind.atom, x)]) encNat (encList encCPDLToken)).comp ha).of_enc_eq
      fun _ => rfl
  have hKnow : ComputableInPolyTime
      (fun t : FormulaToken => [(CPDLKind.box, 0), (CPDLKind.act, t.2.1)])
      encFormulaToken (encList encCPDLToken) :=
    ((by simp only [encCPDLToken_def]; polytime : ComputableInPolyTime
      (fun x : ℕ => [(CPDLKind.box, 0), (CPDLKind.act, x)])
      encNat (encList encCPDLToken)).comp ha).of_enc_eq fun _ => rfl
  have hCommon : ComputableInPolyTime (fun t : FormulaToken =>
      let pt := cpdlGroupCupToks (t.2.1, t.2.2)
      (CPDLKind.box, 0) :: (CPDLKind.seq, 0) :: (pt ++ (CPDLKind.star, 0) :: pt))
      encFormulaToken (encList encCPDLToken) := by
    have hwrap : ComputableInPolyTime (fun pt : List CPDLToken =>
        (CPDLKind.box, 0) :: (CPDLKind.seq, 0) :: (pt ++ (CPDLKind.star, 0) :: pt))
        (encList encCPDLToken) (encList encCPDLToken) := by
      simp only [encCPDLToken_def]; polytime
    exact (hwrap.comp (computableInPolyTime_cpdlGroupCupToks.comp hG)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .atom)).comp hk) hAtom
    (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .neg)).comp hk)
      (ComputableInPolyTime.const [(CPDLKind.neg, 0)])
      (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .imp)).comp hk)
        (ComputableInPolyTime.const [(CPDLKind.imp, 0)])
        (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .know)).comp hk) hKnow
          (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .common)).comp hk) hCommon
            (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .univ)).comp hk)
              (ComputableInPolyTime.const [(CPDLKind.box, 0), (CPDLKind.univ, 0)])
              (ComputableInPolyTime.const [(CPDLKind.atom, 0)]))))))

private theorem computableInPolyTime_redToCPDL :
    ComputableInPolyTime redToCPDL encFormula encCPDL := by
  have hflat : ComputableInPolyTime
      (fun φ : Formula => (rwToCPDL1 φ).tokens.flatMap rwToCPDL234Tok)
      encFormula (encList encCPDLToken) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (_ : Formula) (t : FormulaToken) => rwToCPDL234Tok t)
      (computableInPolyTime_formulaTokens.comp computableInPolyTime_rwToCPDL1)
      (computableInPolyTime_rwToCPDL234Tok.comp
        (ComputableInPolyTime.snd encFormula encFormulaToken))
  have htoks : ComputableInPolyTime
      (fun φ : Formula =>
        if φ.inLang LangMask.LCU then (rwToCPDL1 φ).tokens.flatMap rwToCPDL234Tok
        else cpdlBot.tokens)
      encFormula (encList encCPDLToken) :=
    ComputableInPolyTime.ite (computableInPolyTime_inLang LangMask.LCU) hflat
      (ComputableInPolyTime.const cpdlBot.tokens)
  refine htoks.of_enc_eq fun φ => ?_
  rw [encCPDL_apply]
  refine congrArg (encList encCPDLToken) ?_
  unfold redToCPDL
  cases hL : φ.inLang LangMask.LCU with
  | false => simp
  | true =>
    simp only [↓reduceIte, rwToCPDL_def]
    exact tokens_rwToCPDL234 (rwToCPDL1_inLang hL)

/-- Lemma `lem:CU-CPDL` (`main.tex:1983-1991`): `SatProblem LangMask.LCU` reduces in polynomial
time to `CPDLSat`. -/
theorem lem_CU_CPDL :
    PolyTimeReducible encFormula encCPDL (SatProblem LangMask.LCU) CPDLSat := by
  refine ⟨redToCPDL, computableInPolyTime_redToCPDL, fun φ => ?_⟩
  unfold redToCPDL; cases hL : φ.inLang LangMask.LCU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
      fun ⟨_, _, _, hbot⟩ => by simp [cpdlBot, CPDLModels] at hbot⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => (lem_sat_toCPDL hL).mp hsat,
      fun hsat => ⟨hL, (lem_sat_toCPDL hL).mpr hsat⟩⟩

/-! ### 4. Lemma `lem:red-to=`: `KU2Sat ≤p SatProblem LangMask.LU` -/

/-- Total polynomial-time reduction `KU2Sat → SatProblem LangMask.LU`. -/
@[expose] def redToEq (φ : Formula) : Formula :=
  if φ.inLang LangMask.LU && φ.usesOnlyAgents [0, 1] then rwToEq φ else Formula.bot

private def rwToEq1Tok (p : ℕ) (t : FormulaToken) : List FormulaToken :=
  if t.1 == .atom then [(.atom, t.2.1, [])]
  else if t.1 == .neg then [(.neg, 0, [])]
  else if t.1 == .imp then [(.imp, 0, [])]
  else if t.1 == .know then
    if t.2.1 == 0 then [(.know, 2, []), (.know, 3, []), (.imp, 0, []), (.atom, p, [])]
    else [(.know, 4, []), (.know, 5, []), (.imp, 0, []), (.atom, p, [])]
  else if t.1 == .univ then [(.univ, 0, []), (.imp, 0, []), (.atom, p, [])]
  else [(.atom, 0, [])]

private theorem tokens_rwToEq1 (p : ℕ) {φ : Formula} (h : φ.inLang LangMask.LU = true) :
    (rwToEq1 p φ).tokens = φ.tokens.flatMap (rwToEq1Tok p) := by
  induction φ with
  | atom _ => simp [rwToEq1Tok]
  | neg ψ ih =>
    simp [rwToEq1Tok, ih (by simpa using h)]
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [rwToEq1Tok, ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LU = true := by simpa using h
    rw [rwToEq1_know]
    split_ifs with ha <;> simp [rwToEq1Tok, ha, ih hψ]
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LU = true := by simpa [LangMask.LU_def] using h
    simp [rwToEq1Tok, ih hψ]
  | common _ _ | distrib _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _
  | reskill _ _ _ | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LU_def] at h

private theorem computableInPolyTime_rwToEq1Tok :
    ComputableInPolyTime (fun p : Formula × FormulaToken => rwToEq1Tok p.1.freshAtom p.2)
      (encPair encFormula encFormulaToken) (encList encFormulaToken) := by
  unfold rwToEq1Tok
  have hp : ComputableInPolyTime (fun p : Formula × FormulaToken => p.1.freshAtom)
      (encPair encFormula encFormulaToken) encNat :=
    computableInPolyTime_freshAtom.comp (ComputableInPolyTime.fst encFormula encFormulaToken)
  have hk : ComputableInPolyTime (fun p : Formula × FormulaToken => p.2.1)
      (encPair encFormula encFormulaToken) encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind _).comp
      (ComputableInPolyTime.snd encFormula encFormulaToken)
  have ha : ComputableInPolyTime (fun p : Formula × FormulaToken => p.2.2.1)
      (encPair encFormula encFormulaToken) encNat :=
    (ComputableInPolyTime.fst encNat _).comp
      ((ComputableInPolyTime.snd encFormulaKind _).comp
        (ComputableInPolyTime.snd encFormula encFormulaToken))
  have hAtom : ComputableInPolyTime
      (fun p : Formula × FormulaToken => [(FormulaKind.atom, p.2.2.1, [])])
      (encPair encFormula encFormulaToken) (encList encFormulaToken) :=
    ((by simp only [encFormulaToken_def]; polytime : ComputableInPolyTime
      (fun q : ℕ => [(FormulaKind.atom, q, [])]) encNat (encList encFormulaToken)).comp
      ha).of_enc_eq fun _ => rfl
  have hK0 : ComputableInPolyTime (fun p : Formula × FormulaToken =>
      [(FormulaKind.know, 2, []), (.know, 3, []), (.imp, 0, []), (.atom, p.1.freshAtom, [])])
      (encPair encFormula encFormulaToken) (encList encFormulaToken) :=
    ((by simp only [encFormulaToken_def]; polytime : ComputableInPolyTime
      (fun q : ℕ => [(FormulaKind.know, 2, []), (.know, 3, []), (.imp, 0, []), (.atom, q, [])])
      encNat (encList encFormulaToken)).comp hp).of_enc_eq fun _ => rfl
  have hK1 : ComputableInPolyTime (fun p : Formula × FormulaToken =>
      [(FormulaKind.know, 4, []), (.know, 5, []), (.imp, 0, []), (.atom, p.1.freshAtom, [])])
      (encPair encFormula encFormulaToken) (encList encFormulaToken) :=
    ((by simp only [encFormulaToken_def]; polytime : ComputableInPolyTime
      (fun q : ℕ => [(FormulaKind.know, 4, []), (.know, 5, []), (.imp, 0, []), (.atom, q, [])])
      encNat (encList encFormulaToken)).comp hp).of_enc_eq fun _ => rfl
  have hU : ComputableInPolyTime (fun p : Formula × FormulaToken =>
      [(FormulaKind.univ, 0, []), (.imp, 0, []), (.atom, p.1.freshAtom, [])])
      (encPair encFormula encFormulaToken) (encList encFormulaToken) :=
    ((by simp only [encFormulaToken_def]; polytime : ComputableInPolyTime
      (fun q : ℕ => [(FormulaKind.univ, 0, []), (.imp, 0, []), (.atom, q, [])])
      encNat (encList encFormulaToken)).comp hp).of_enc_eq fun _ => rfl
  have ha0 : ComputableInPolyTime (fun p : Formula × FormulaToken => p.2.2.1 == 0)
      (encPair encFormula encFormulaToken) encBool :=
    ComputableInPolyTime.beq ha (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .atom)).comp hk) hAtom
    (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .neg)).comp hk)
      (ComputableInPolyTime.const [(FormulaKind.neg, 0, [])])
      (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .imp)).comp hk)
        (ComputableInPolyTime.const [(FormulaKind.imp, 0, [])])
        (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .know)).comp hk)
          (ComputableInPolyTime.ite ha0 hK0 hK1)
          (ComputableInPolyTime.ite ((fkindPred_poly_exp (· == .univ)).comp hk) hU
            (ComputableInPolyTime.const [(FormulaKind.atom, 0, [])])))))

private theorem computableInPolyTime_rwToEqGuard :
    ComputableInPolyTime (fun p : ℕ => rwToEqGuard p) encNat encFormula := by
  have hp : ComputableInPolyTime (fun p : ℕ => Formula.atom p) encNat encFormula :=
    computableInPolyTime_formula_atom ComputableInPolyTime.id'
  have hnp : ComputableInPolyTime (fun p : ℕ => Formula.neg (.atom p)) encNat encFormula :=
    computableInPolyTime_formula_neg hp
  have hb1 : ComputableInPolyTime (fun p : ℕ =>
      Formula.bigAnd ([2, 3, 4, 5].map fun x => Formula.know x (.neg (.atom p))))
      encNat encFormula := by
    have hl : ComputableInPolyTime (fun p : ℕ =>
        [Formula.know 2 (.neg (.atom p)), Formula.know 3 (.neg (.atom p)),
         Formula.know 4 (.neg (.atom p)), Formula.know 5 (.neg (.atom p))])
        encNat (encList encFormula) := by polytime
    exact (computableInPolyTime_formula_bigAnd hl).of_enc_eq fun _ => rfl
  have hb2 : ComputableInPolyTime (fun p : ℕ =>
      Formula.bigAnd ([2, 3, 4, 5].map fun x => Formula.know x (.atom p)))
      encNat encFormula := by
    have hl : ComputableInPolyTime (fun p : ℕ =>
        [Formula.know 2 (.atom p), Formula.know 3 (.atom p),
         Formula.know 4 (.atom p), Formula.know 5 (.atom p)])
        encNat (encList encFormula) := by polytime
    exact (computableInPolyTime_formula_bigAnd hl).of_enc_eq fun _ => rfl
  exact computableInPolyTime_formula_univ
    (computableInPolyTime_formula_and
      (computableInPolyTime_formula_imp hp hb1)
      (computableInPolyTime_formula_imp hnp hb2))

private theorem computableInPolyTime_redToEq :
    ComputableInPolyTime redToEq encFormula encFormula := by
  have hcond := computableInPolyTime_inLang_and_usesOnlyAgents LangMask.LU
    (by simp [LangMask.subset_def, LangMask.LU_def, LangMask.LCDEFU_def]) [0, 1]
  have hflat : ComputableInPolyTime
      (fun φ : Formula => φ.tokens.flatMap (rwToEq1Tok φ.freshAtom))
      encFormula (encList encFormulaToken) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : Formula) (t : FormulaToken) => rwToEq1Tok φ.freshAtom t)
      computableInPolyTime_formulaTokens computableInPolyTime_rwToEq1Tok
  have hrw1 : ComputableInPolyTime
      (fun φ : Formula =>
        if φ.inLang LangMask.LU && φ.usesOnlyAgents [0, 1] then rwToEq1 φ.freshAtom φ
        else Formula.bot) encFormula encFormula := by
    refine computableInPolyTime_of_formulaTokens
      (ComputableInPolyTime.ite hcond hflat (ComputableInPolyTime.const Formula.bot.tokens))
      fun φ => ?_
    cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0, 1]
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte]
      exact tokens_rwToEq1 φ.freshAtom hL
  have hcomb := computableInPolyTime_formula_and hrw1
    (computableInPolyTime_formula_and
      (computableInPolyTime_formula_atom computableInPolyTime_freshAtom)
      (computableInPolyTime_rwToEqGuard.comp computableInPolyTime_freshAtom))
  refine (ComputableInPolyTime.ite hcond hcomb (ComputableInPolyTime.const Formula.bot)).of_enc_eq
    fun φ => congrArg encFormula ?_
  rw [redToEq, rwToEq_def]
  cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0, 1] <;> simp

/-- Lemma `lem:red-to=` (`main.tex:2070-2082`): two-agent `K^U_2` satisfiability reduces in
polynomial time to `SatProblem LangMask.LU`. -/
theorem lem_red_toEq :
    PolyTimeReducible encFormula encFormula KU2Sat (SatProblem LangMask.LU) := by
  refine ⟨redToEq, computableInPolyTime_redToEq, fun φ => ?_⟩
  unfold redToEq
  cases hL : φ.inLang LangMask.LU <;> cases hU : φ.usesOnlyAgents [0, 1]
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
      fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h, _⟩ => absurd (hL ▸ h) (by decide),
      fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨_, h, _⟩ => absurd (hU ▸ h) (by decide),
      fun ⟨_, _, _, _, hbot⟩ => absurd hbot models_bot⟩
  · simp only [Bool.and_self, ↓reduceIte]
    exact ⟨fun ⟨_, _, hsat⟩ => ⟨rwToEq_inLang hL, (lem_sat_toEq hL hU).mp hsat⟩,
      fun ⟨_, hsat⟩ => ⟨hL, hU, (lem_sat_toEq hL hU).mpr hsat⟩⟩

/-! ### 5. Theorem `thm:sat-CtoCDEF`: EXPTIME-completeness for `L_C` / `L_U` through `L_CDEFU` -/

/-- Theorem `thm:sat-CtoCDEF` (`main.tex:2085-2088`): the satisfiability problem for every logic
between `L_C` or `L_U` and `L_CDEFU` (i.e., `(m.hasC = true ∨ m.hasU = true)` and
`m.subset LangMask.LCDEFU`) is EXPTIME-complete. -/
theorem thm_sat_CtoCDEF (m : LangMask)
    (hCU : m.hasC = true ∨ m.hasU = true)
    (hsub : m.subset LangMask.LCDEFU) :
    PolyTimeComplete @EXP encFormula (SatProblem m) := by
  refine ⟨(((satProblem_polyTimeReducible_of_subset hsub).trans lem_CDEF_CU).trans
      lem_CU_CPDL).mem_EXP cpdlSat_mem_EXP, ?_⟩
  rcases hCU with hC | hU
  · have hLCm : LangMask.LC.subset m := by
      simp [LangMask.LC_def, LangMask.subset_def, hC]
    exact fun α enc A hA =>
      ((s5c2Sat_expHard enc A hA).trans lem_S5C_C).trans
        (satProblem_polyTimeReducible_of_subset hLCm)
  · have hLUm : LangMask.LU.subset m := by
      simp [LangMask.LU_def, LangMask.subset_def, hU]
    exact fun α enc A hA =>
      ((ku2Sat_expHard enc A hA).trans lem_red_toEq).trans
        (satProblem_polyTimeReducible_of_subset hLUm)

/-- Witness for Formalization Note 4 (`main.tex:1715`): Step (1) `rwToCU1 φ = φ ∧ U(⋀ μ(φ))`
of Definition `def:rw-G-CA` uses `U`, so it lies in `L_{CDEFU}` rather than `L_{CDEF}` (while the
full rewriting `rwToCU φ` lies in `L_{CU}`). -/
theorem rwToCU1_not_inLang_LCDEF :
    (rwToCU1 (.atom 0)).inLang LangMask.LCDEF = false ∧
    (rwToCU1 (.atom 0)).inLang LangMask.LCDEFU = true ∧
    (rwToCU (.atom 0)).inLang LangMask.LCU = true :=
  ⟨rfl, rwToCU1_inLang rfl, rwToCU_inLang rfl⟩

end Papers.arxiv_2504_01733
