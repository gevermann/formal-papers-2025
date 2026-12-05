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

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Polynomial-Time Reductions and PSPACE-Completeness (`L` through `L_DEF`)

This module proves polynomial-time computability of the shared closure/agent/group extractors
and the three satisfiability reductions of Section 4.1 of Liang and Wáng (`arXiv:2504.01733`):
* `computableInPolyTime_subformulas`, `computableInPolyTime_closure`,
  `computableInPolyTime_agentsList`, `computableInPolyTime_freshAgent`,
  `computableInPolyTime_explicitGroups`, `computableInPolyTime_groupsList` (reused in Section 4.2);
* `lem_sat_KBtoL` (Lemma `lem:sat-KBtoL` (2)): `KB1Sat ≤p SatProblem LangMask.L`;
* `lem_sat_DtoKD` (Lemma `lem:sat-DtoKD` (2)): `SatProblem LangMask.LD ≤p KDnSat`;
* `lem_red_toD` (Lemma `lem:red-toD`): `SatProblem LangMask.LDEF ≤p SatProblem LangMask.LD`;
* `thm_complexity_satpsp` (Theorem `thm:complexity-satpsp`): for every logic `m` with
  `m.subset LangMask.LDEF = true`, `PSPACEComplete encFormula (SatProblem m)`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-time subformula, closure, agent, and group extraction -/

private theorem fkindPred_poly (f : FormulaKind → Bool) :
    ComputableInPolyTime f encFormulaKind encBool :=
  ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool) f

private theorem list_idxOf_eq_of_lawful {α : Type} (b₁ b₂ : BEq α)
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

private theorem idxOf_poly {α γ : Type} [b : BEq α] [hb : LawfulBEq α]
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool} {list : γ → List α} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).idxOf (val x)) encIn encUnary := by
  let hdec : DecidableEq α := Classical.decEq α
  exact (@ComputableInPolyTime.idxOfWithInput α γ encA encIn hdec list val hlist hval).of_enc_eq
    fun x => congrArg encUnary
      (list_idxOf_eq_of_lawful b (@instBEqOfDecidableEq α hdec) hb inferInstance (val x) (list x))

/-- Bottom-up step computing the token-length of the subformula starting at token `t`, capped at
`lim`. Works uniformly across all 16 constructors of `Formula`. -/
@[expose] def tokenLenStep (lim : ℕ) (t : FormulaToken) (acc : List ℕ) : List ℕ :=
  if t.1 == .atom then 1 :: acc
  else if t.1 == .imp then
    let l1 := acc.headD 1
    let l2 := acc.getD l1 1
    min (1 + l1 + l2) lim :: acc
  else
    min (1 + acc.headD 1) lim :: acc

/-- Token-length table for all positions of a serialized formula token list. -/
@[expose] def tokenLensAux (lim : ℕ) (toks : List FormulaToken) : List ℕ :=
  toks.foldr (tokenLenStep lim) []

/-- Exact token-length table of `toks`. -/
@[expose] def tokenLens (toks : List FormulaToken) : List ℕ :=
  tokenLensAux (toks.length + 1) toks

private theorem tokenLensAux_length (lim : ℕ) (toks : List FormulaToken) :
    (tokenLensAux lim toks).length = toks.length := by
  induction toks with
  | nil => rfl
  | cons t ts ih =>
    simp only [tokenLensAux, List.foldr_cons, tokenLenStep] at ih ⊢
    split_ifs <;> simp [ih]

private theorem formula_tokens_pos (φ : Formula) : 0 < φ.tokens.length := by
  cases φ <;> simp

private theorem tokenLensAux_formula (φ : Formula) {lim : ℕ} (hlim : φ.tokens.length ≤ lim)
    (rest : List FormulaToken) :
    ∃ pre : List ℕ,
      tokenLensAux lim (φ.tokens ++ rest) = pre ++ tokenLensAux lim rest ∧
      pre.length = φ.tokens.length ∧
      pre.headD 1 = φ.tokens.length ∧
      (List.range φ.tokens.length).map
        (fun i => ((φ.tokens ++ rest).drop i).take (pre.getD i 1)) =
      φ.subformulas.map Formula.tokens := by
  induction φ generalizing rest with
  | atom p =>
    refine ⟨[1], ?_, rfl, rfl, ?_⟩
    · simp [tokenLensAux, tokenLenStep]
    · simp
  | imp ψ χ ih₁ ih₂ =>
    have hlim₁ : ψ.tokens.length ≤ lim := by simp at hlim; omega
    have hlim₂ : χ.tokens.length ≤ lim := by simp at hlim; omega
    rcases ih₂ hlim₂ rest with ⟨pre₂, heq₂, hlen₂, hhead₂, hmap₂⟩
    rcases ih₁ hlim₁ (χ.tokens ++ rest) with ⟨pre₁, heq₁, hlen₁, hhead₁, hmap₁⟩
    cases pre₁ with
    | nil => exact absurd hlen₁.symm (Nat.ne_of_gt (formula_tokens_pos ψ))
    | cons hd₁ tl₁ =>
      cases pre₂ with
      | nil => exact absurd hlen₂.symm (Nat.ne_of_gt (formula_tokens_pos χ))
      | cons hd₂ tl₂ =>
        simp only [List.headD_cons] at hhead₁ hhead₂
        have hmin : min (1 + hd₁ + hd₂) lim = 1 + hd₁ + hd₂ := by
          simp at hlim; omega
        have hget : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ tokenLensAux lim rest).getD hd₁ 1 = hd₂ := by
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega),
            show hd₁ - (hd₁ :: tl₁).length = 0 by omega]
          simp
        refine ⟨(1 + hd₁ + hd₂) :: ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)), ?_, ?_, ?_, ?_⟩
        · simp only [Formula.tokens_imp, List.cons_append, List.append_assoc, tokenLensAux,
            List.foldr_cons]
          change tokenLenStep lim (.imp, 0, [])
            (tokenLensAux lim (ψ.tokens ++ (χ.tokens ++ rest))) = _
          rw [heq₁, heq₂, ← List.append_assoc]
          have hhd : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ tokenLensAux lim rest).headD 1 = hd₁ := rfl
          simp only [tokenLenStep, reduceCtorEq, beq_iff_eq, ↓reduceIte, beq_self_eq_true]
          rw [hhd, hget, hmin]
          simp only [List.cons_append, List.append_assoc, tokenLensAux]
        · simp only [Formula.tokens_imp, List.length_cons, List.length_append] at hlen₁ hlen₂ ⊢
          omega
        · simp only [List.headD_cons, Formula.tokens_imp, List.length_cons, List.length_append]
          omega
        · simp only [Formula.tokens_imp, Formula.subformulas_imp, List.length_cons,
            List.length_append, List.map_cons, List.map_append]
          rw [List.range_succ_eq_map, List.map_cons, List.drop_zero, List.getD_cons_zero]
          have htake0 : ((FormulaKind.imp, 0, []) :: (ψ.tokens ++ χ.tokens) ++ rest).take
              (1 + hd₁ + hd₂) = (FormulaKind.imp, 0, []) :: (ψ.tokens ++ χ.tokens) := by
            have hL : (1 + hd₁ + hd₂) =
              ((FormulaKind.imp, 0, []) :: (ψ.tokens ++ χ.tokens)).length := by
              simp; omega
            rw [hL, List.take_left]
          rw [htake0]
          congr 1
          rw [List.range_add, List.map_append, List.map_append, List.map_map, List.map_map]
          congr 1
          · rw [← hmap₁]
            refine List.map_congr_left fun i hi => ?_
            rw [List.mem_range] at hi
            simp only [Function.comp_apply, List.cons_append, List.drop_succ_cons,
              List.getD_cons_succ, List.append_assoc]
            have hi' : i < (hd₁ :: tl₁).length := by omega
            rw [← List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hi',
              ← List.getD_eq_getElem?_getD]
          · rw [← hmap₂]
            rw [List.map_map]
            refine List.map_congr_left fun j hj => ?_
            rw [List.mem_range] at hj
            simp only [Function.comp_apply, List.cons_append, List.drop_succ_cons,
              List.getD_cons_succ]
            have hdrop : (ψ.tokens ++ χ.tokens ++ rest).drop (ψ.tokens.length + j) =
                (χ.tokens ++ rest).drop j := by
              rw [List.append_assoc, ← List.drop_drop, List.drop_left]
            have hget' : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)).getD (ψ.tokens.length + j) 1 =
                (hd₂ :: tl₂).getD j 1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                show ψ.tokens.length + j - (hd₁ :: tl₁).length = j by omega,
                ← List.getD_eq_getElem?_getD]
            rw [← List.cons_append, hdrop, hget']
  | neg ψ ih | know _ ψ ih | common _ ψ ih | distrib _ ψ ih | every _ ψ ih | field _ ψ ih
  | upskill _ _ ψ ih | downskill _ _ ψ ih | reskill _ _ ψ ih | learn _ _ ψ ih
  | boxPlus _ ψ ih | boxMinus _ ψ ih | boxReskill _ ψ ih | univ ψ ih =>
    have hlim' : ψ.tokens.length ≤ lim := by simp at hlim; omega
    rcases ih hlim' rest with ⟨pre, heq, hlen, hhead, hmap⟩
    cases pre with
    | nil => exact absurd hlen.symm (Nat.ne_of_gt (formula_tokens_pos ψ))
    | cons hd tl =>
      simp only [List.headD_cons] at hhead
      have hmin : min (1 + hd) lim = 1 + hd := by simp at hlim; omega
      refine ⟨(1 + hd) :: hd :: tl, ?_, ?_, ?_, ?_⟩
      · simp only [Formula.tokens_neg, Formula.tokens_know, Formula.tokens_common,
          Formula.tokens_distrib, Formula.tokens_every, Formula.tokens_field,
          Formula.tokens_upskill, Formula.tokens_downskill, Formula.tokens_reskill,
          Formula.tokens_learn, Formula.tokens_boxPlus, Formula.tokens_boxMinus,
          Formula.tokens_boxReskill, Formula.tokens_univ, List.cons_append, tokenLensAux,
          List.foldr_cons]
        change tokenLenStep lim _ (tokenLensAux lim (ψ.tokens ++ rest)) = _
        rw [heq]
        simp only [tokenLenStep, reduceCtorEq, beq_iff_eq, ↓reduceIte,
          List.headD_cons, hmin, List.cons_append, tokenLensAux]
      · simp at hlen ⊢; omega
      · simp; omega
      · simp only [Formula.tokens_neg, Formula.tokens_know, Formula.tokens_common,
          Formula.tokens_distrib, Formula.tokens_every, Formula.tokens_field,
          Formula.tokens_upskill, Formula.tokens_downskill, Formula.tokens_reskill,
          Formula.tokens_learn, Formula.tokens_boxPlus, Formula.tokens_boxMinus,
          Formula.tokens_boxReskill, Formula.tokens_univ, Formula.subformulas_neg,
          Formula.subformulas_know, Formula.subformulas_common, Formula.subformulas_distrib,
          Formula.subformulas_every, Formula.subformulas_field, Formula.subformulas_upskill,
          Formula.subformulas_downskill, Formula.subformulas_reskill, Formula.subformulas_learn,
          Formula.subformulas_boxPlus, Formula.subformulas_boxMinus, Formula.subformulas_boxReskill,
          Formula.subformulas_univ, List.length_cons, List.map_cons]
        rw [List.range_succ_eq_map, List.map_cons, List.drop_zero, List.getD_cons_zero]
        rw [List.take_left' (by simp; omega)]
        congr 1
        rw [List.map_map, ← hmap]
        refine List.map_congr_left fun i _ => ?_
        simp [Function.comp_apply]

theorem subformulas_tokens_eq (φ : Formula) :
    φ.subformulas.map Formula.tokens =
      (List.range φ.tokens.length).map
        (fun i => (φ.tokens.drop i).take ((tokenLens φ.tokens).getD i 1)) := by
  unfold tokenLens tokenLensAux
  rcases tokenLensAux_formula φ (lim := φ.tokens.length + 1) (by omega) [] with
    ⟨pre, heq, _, _, hmap⟩
  simp only [List.append_nil, tokenLensAux, List.foldr_nil] at heq hmap
  rw [heq]
  exact hmap.symm

private theorem tokenLenStep_bound (lim : ℕ) (t : FormulaToken) (acc : List ℕ)
    (h : ∀ x ∈ acc, x ≤ lim) (hlim : 1 ≤ lim) :
    ∀ x ∈ tokenLenStep lim t acc, x ≤ lim := by
  unfold tokenLenStep
  split_ifs
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hlim
    · exact h x hx'
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.min_le_right _ _
    · exact h x hx'
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.min_le_right _ _
    · exact h x hx'

private theorem length_encList_unary_cons_le (x : ℕ) (acc : List ℕ) :
    (encList encUnary (x :: acc)).length ≤ (encList encUnary acc).length + 2 * x + 6 := by
  simp only [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega

@[fun_prop]
theorem computableInPolyTime_tokenLens :
    ComputableInPolyTime tokenLens (encList encFormulaToken) (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × FormulaToken => tokenLenStep p.1.1 p.2 p.1.2)
      (encPair (encPair encUnary (encList encUnary)) encFormulaToken) (encList encUnary) := by
    let P := (ℕ × List ℕ) × FormulaToken
    let encP := encPair (encPair encUnary (encList encUnary)) encFormulaToken
    have hlim : ComputableInPolyTime (fun p : P => p.1.1) encP encUnary := by
      dsimp only [P, encP]; polytime
    have hacc : ComputableInPolyTime (fun p : P => p.1.2) encP (encList encUnary) := by
      dsimp only [P, encP]; polytime
    have hk : ComputableInPolyTime (fun p : P => p.2.1) encP encFormulaKind := by
      dsimp only [P, encP]; polytime
    have hA : ComputableInPolyTime (fun p : P => p.2.1 == .atom) encP encBool :=
      (fkindPred_poly (· == .atom)).comp hk
    have hI : ComputableInPolyTime (fun p : P => p.2.1 == .imp) encP encBool :=
      (fkindPred_poly (· == .imp)).comp hk
    have hl1 : ComputableInPolyTime (fun p : P => p.1.2.headD 1) encP encUnary :=
      ComputableInPolyTime.listHeadDWithInput hacc (ComputableInPolyTime.const 1)
    have hl2 : ComputableInPolyTime (fun p : P => p.1.2.getD (p.1.2.headD 1) 1) encP encUnary :=
      ComputableInPolyTime.listGetDWithInput hacc hl1 1
    have hbA : ComputableInPolyTime (fun p : P => 1 :: p.1.2) encP (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp ((ComputableInPolyTime.const 1).prod hacc)
    have hbI : ComputableInPolyTime
        (fun p : P => min (1 + p.1.2.headD 1 + p.1.2.getD (p.1.2.headD 1) 1) p.1.1 :: p.1.2)
        encP (encList encUnary) := by
      have hm : ComputableInPolyTime
          (fun p : P => min (1 + p.1.2.headD 1 + p.1.2.getD (p.1.2.headD 1) 1) p.1.1)
          encP encUnary :=
        (by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min (1 + q.1.1 + q.1.2) q.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary).comp ((hl1.prod hl2).prod hlim)
      exact (ComputableInPolyTime.cons encUnary).comp (hm.prod hacc)
    have hbU : ComputableInPolyTime
        (fun p : P => min (1 + p.1.2.headD 1) p.1.1 :: p.1.2) encP (encList encUnary) := by
      have hm : ComputableInPolyTime
          (fun p : P => min (1 + p.1.2.headD 1) p.1.1) encP encUnary :=
        (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => min (1 + q.1) q.2)
          (encPair encUnary encUnary) encUnary).comp (hl1.prod hlim)
      exact (ComputableInPolyTime.cons encUnary).comp (hm.prod hacc)
    exact ComputableInPolyTime.ite hA hbA (ComputableInPolyTime.ite hI hbI hbU)
  have hfold : ComputableInPolyTime
      (fun ts : List FormulaToken =>
        ts.reverse.foldl (fun acc t => tokenLenStep (ts.length + 1) t acc) [])
      (encList encFormulaToken) (encList encUnary) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun ts : List FormulaToken => ts.length + 1)
      (list := List.reverse) (init := fun _ => ([] : List ℕ))
      (step := fun lim acc t => tokenLenStep lim t acc)
      (by polytime) (ComputableInPolyTime.listReverse encFormulaToken)
      (ComputableInPolyTime.const []) hstep
      (growth := fun ts => 2 * (ts.length + 1) + 8)
      (((PolyBounded.const 2).mul
        ((ComputableInPolyTime.length_list encFormulaToken).polyBounded.add (.const 1))).add
        (.const 8)) ?_
    intro ts acc t _
    unfold tokenLenStep
    split_ifs
    · have := length_encList_unary_cons_le 1 acc; omega
    · dsimp only
      have := length_encList_unary_cons_le
        (min (1 + acc.headD 1 + acc.getD (acc.headD 1) 1) (ts.length + 1)) acc
      have hm := Nat.min_le_right (1 + acc.headD 1 + acc.getD (acc.headD 1) 1) (ts.length + 1)
      omega
    · have := length_encList_unary_cons_le (min (1 + acc.headD 1) (ts.length + 1)) acc
      have hm := Nat.min_le_right (1 + acc.headD 1) (ts.length + 1)
      omega
  refine hfold.of_enc_eq fun ts => congrArg (encList encUnary) ?_
  unfold tokenLens tokenLensAux
  rw [← List.foldr_reverse]
  simp

@[fun_prop]
theorem computableInPolyTime_subformulas :
    ComputableInPolyTime Formula.subformulas encFormula (encList encFormula) := by
  have hmap : ComputableInPolyTime
      (fun ts : List FormulaToken =>
        (List.range ts.length).map fun i => (ts.drop i).take ((tokenLens ts).getD i 1))
      (encList encFormulaToken) (encList (encList encFormulaToken)) := by
    have hpair : ComputableInPolyTime
        (fun p : List FormulaToken × ℕ => (p.1.drop p.2).take ((tokenLens p.1).getD p.2 1))
        (encPair (encList encFormulaToken) encUnary) (encList encFormulaToken) := by
      have hdrop : ComputableInPolyTime (fun p : List FormulaToken × ℕ => p.1.drop p.2)
          (encPair (encList encFormulaToken) encUnary) (encList encFormulaToken) := by polytime
      have hlen : ComputableInPolyTime
          (fun p : List FormulaToken × ℕ => (tokenLens p.1).getD p.2 1)
          (encPair (encList encFormulaToken) encUnary) encUnary :=
        ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_tokenLens.comp (ComputableInPolyTime.fst _ encUnary))
          (ComputableInPolyTime.snd _ encUnary) 1
      exact ComputableInPolyTime.listTakeWithInput hdrop hlen
    exact ComputableInPolyTime.mapWithInput
      (f := fun (ts : List FormulaToken) (i : ℕ) => (ts.drop i).take ((tokenLens ts).getD i 1))
      (by polytime : ComputableInPolyTime (fun ts : List FormulaToken => List.range ts.length)
        (encList encFormulaToken) (encList encUnary))
      hpair
  refine (hmap.comp computableInPolyTime_formulaTokens).of_enc_eq fun φ => ?_
  have henc : ∀ fs : List Formula,
      encList (encList encFormulaToken) (fs.map Formula.tokens) = encList encFormula fs := by
    intro fs
    induction fs with
    | nil => simp [encList_nil]
    | cons f rest ih => simp [encList_cons, encFormula_apply, ih]
  dsimp only [Function.comp_def]
  rw [← subformulas_tokens_eq φ, henc]

@[fun_prop]
theorem computableInPolyTime_closure :
    ComputableInPolyTime Formula.closure encFormula (encList encFormula) := by
  have hpair : ComputableInPolyTime (fun p : Formula × Formula => [p.2, .neg p.2])
      (encPair encFormula encFormula) (encList encFormula) :=
    (ComputableInPolyTime.cons encFormula).comp
      ((ComputableInPolyTime.snd encFormula encFormula).prod
        ((ComputableInPolyTime.cons encFormula).comp
          ((computableInPolyTime_formula_neg (ComputableInPolyTime.snd encFormula encFormula)).prod
            (ComputableInPolyTime.const []))))
  have hflat : ComputableInPolyTime
      (fun φ : Formula => φ.subformulas.flatMap fun ψ => [ψ, .neg ψ])
      encFormula (encList encFormula) :=
    ComputableInPolyTime.flatMapWithInput (f := fun (_ : Formula) (ψ : Formula) => [ψ, .neg ψ])
      computableInPolyTime_subformulas hpair
  have hc1 := (ComputableInPolyTime.cons encFormula).comp
    ((ComputableInPolyTime.const Formula.bot).prod hflat)
  exact ((ComputableInPolyTime.cons encFormula).comp
    ((ComputableInPolyTime.const Formula.top).prod hc1)).of_enc_eq fun φ =>
      congrArg (encList encFormula) (Formula.closure_def φ).symm

@[fun_prop]
theorem computableInPolyTime_tokenAgents_sat :
    ComputableInPolyTime tokenAgents encFormulaToken (encList encNat) := by
  have hk : ComputableInPolyTime (fun t : FormulaToken => t.1) encFormulaToken encFormulaKind :=
    ComputableInPolyTime.fst encFormulaKind _
  have ha : ComputableInPolyTime (fun t : FormulaToken => t.2.1) encFormulaToken encNat :=
    (ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd encFormulaKind _)
  have hl : ComputableInPolyTime (fun t : FormulaToken => t.2.2) encFormulaToken (encList encNat) :=
    (ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.snd encFormulaKind _)
  have hsingle : ComputableInPolyTime (fun t : FormulaToken => [t.2.1])
      encFormulaToken (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (ha.prod (ComputableInPolyTime.const []))
  have hcons : ComputableInPolyTime (fun t : FormulaToken => t.2.1 :: t.2.2)
      encFormulaToken (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (ha.prod hl)
  have his1 : ComputableInPolyTime
      (fun t : FormulaToken =>
        t.1 == .know || t.1 == .upskill || t.1 == .downskill || t.1 == .reskill ||
        t.1 == .boxPlus || t.1 == .boxMinus || t.1 == .boxReskill)
      encFormulaToken encBool :=
    (fkindPred_poly fun k =>
      k == .know || k == .upskill || k == .downskill || k == .reskill ||
      k == .boxPlus || k == .boxMinus || k == .boxReskill).comp hk
  have his2 : ComputableInPolyTime
      (fun t : FormulaToken =>
        t.1 == .common || t.1 == .distrib || t.1 == .every || t.1 == .field || t.1 == .learn)
      encFormulaToken encBool :=
    (fkindPred_poly fun k =>
      k == .common || k == .distrib || k == .every || k == .field || k == .learn).comp hk
  refine (ComputableInPolyTime.ite his1 hsingle
    (ComputableInPolyTime.ite his2 hcons (ComputableInPolyTime.const []))).of_enc_eq fun t =>
    congrArg (encList encNat) ?_
  cases t with | mk k rest => cases k <;> rfl

@[fun_prop]
theorem computableInPolyTime_agentsList :
    ComputableInPolyTime Formula.agentsList encFormula (encList encNat) :=
  (ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : Formula) (t : FormulaToken) => tokenAgents t)
    computableInPolyTime_formulaTokens
    (computableInPolyTime_tokenAgents_sat.comp
      (ComputableInPolyTime.snd encFormula encFormulaToken))).of_enc_eq fun φ =>
        congrArg (encList encNat) (Formula.agentsList_def φ).symm

private theorem length_encNat_mem_le {a : ℕ} {l : List ℕ} (ha : a ∈ l) :
    (encNat a).length ≤ (encList encNat l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

@[fun_prop]
theorem computableInPolyTime_freshAgent :
    ComputableInPolyTime Formula.freshAgent encFormula encNat := by
  have hmax : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => max p.1.2 p.2)
      (encPair (encPair encBool encNat) encNat) encNat := by
    have hle : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
        (encPair (encPair encBool encNat) encNat) encBool := by polytime
    refine (ComputableInPolyTime.ite hle (ComputableInPolyTime.snd _ encNat)
      ((ComputableInPolyTime.snd encBool encNat).comp
        (ComputableInPolyTime.fst _ encNat))).of_enc_eq
      fun p => congrArg encNat ?_
    simp only [decide_eq_true_eq]
    by_cases h : p.1.2 ≤ p.2
    · simp [h]
    · simp [h, Nat.le_of_not_le h]
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun _ : List ℕ => false) (list := id) (init := fun _ => (0 : ℕ))
      (step := fun _ acc x => max acc x)
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) hmax
      (growth := fun l => (encList encNat l).length) PolyBounded.self ?_
    intro l acc x hx
    simp only [id] at hx
    by_cases h : acc ≤ x
    · rw [max_eq_right h]; have := length_encNat_mem_le hx; omega
    · rw [max_eq_left (Nat.le_of_not_le h)]; omega
  exact (ComputableInPolyTime.binary_add' (hfold.comp computableInPolyTime_agentsList)
    (ComputableInPolyTime.const 1)).of_enc_eq fun φ =>
      congrArg encNat (Formula.freshAgent_def φ).symm

@[fun_prop]
theorem computableInPolyTime_tokenGroups :
    ComputableInPolyTime tokenGroups encFormulaToken (encList (encPair encNat (encList encNat)))
      := by
  let encG := encPair encNat (encList encNat)
  have hk : ComputableInPolyTime (fun t : FormulaToken => t.1) encFormulaToken encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind encG).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun t : FormulaToken => t.2) encFormulaToken encG :=
    (ComputableInPolyTime.snd encFormulaKind encG).of_enc_eq fun _ => rfl
  have his : ComputableInPolyTime
      (fun t : FormulaToken =>
        t.1 == .common || t.1 == .distrib || t.1 == .every || t.1 == .field)
      encFormulaToken encBool :=
    ((fkindPred_poly fun k => k == .common || k == .distrib || k == .every || k == .field).comp
      hk).of_enc_eq fun _ => rfl
  have hsingle : ComputableInPolyTime (fun t : FormulaToken => [t.2])
      encFormulaToken (encList encG) :=
    ((ComputableInPolyTime.cons encG).comp (h2.prod (ComputableInPolyTime.const []))).of_enc_eq
      fun _ => rfl
  refine (ComputableInPolyTime.ite his hsingle (ComputableInPolyTime.const [])).of_enc_eq fun t =>
    congrArg (encList encG) ?_
  rcases t with ⟨k, a, l⟩
  simp only [tokenGroups_def]
  cases k <;> rfl

@[fun_prop]
theorem computableInPolyTime_explicitGroups :
    ComputableInPolyTime Formula.explicitGroups encFormula
      (encList (encPair encNat (encList encNat))) := by
  have hflat : ComputableInPolyTime (fun φ : Formula => φ.tokens.flatMap tokenGroups) encFormula
      (encList (encPair encNat (encList encNat))) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (_ : Formula) (t : FormulaToken) => tokenGroups t)
      computableInPolyTime_formulaTokens
      (computableInPolyTime_tokenGroups.comp (ComputableInPolyTime.snd encFormula encFormulaToken))
  exact hflat.of_enc_eq fun φ =>
    congrArg (encList (encPair encNat (encList encNat)))
      (Formula.explicitGroups_eq_tokens_flatMap φ)

@[fun_prop]
theorem computableInPolyTime_groupsList :
    ComputableInPolyTime Formula.groupsList encFormula
      (encList (encPair encNat (encList encNat))) := by
  have hsing : ComputableInPolyTime (fun l : List ℕ => l.map fun a => (a, ([] : List ℕ)))
      (encList encNat) (encList (encPair encNat (encList encNat))) :=
    ComputableInPolyTime.map (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  exact ((ComputableInPolyTime.listAppend (encPair encNat (encList encNat))).comp
    (computableInPolyTime_explicitGroups.prod
      (hsing.comp computableInPolyTime_agentsList))).of_enc_eq fun φ =>
        congrArg (encList (encPair encNat (encList encNat))) (Formula.groupsList_def φ).symm

/-! ### Lemma `lem:sat-KBtoL` (2): `KB1Sat ≤p SatProblem LangMask.L` -/

/-- Polynomial-time reduction from `KB1Sat` to `SatProblem LangMask.L` (`lem:sat-KBtoL` (2)). -/
@[expose] def kb1ToL (φ : Formula) : Formula :=
  if φ.inLang LangMask.L && φ.usesOnlyAgents [0] then φ else Formula.bot

private theorem usesOnlyAgents_eq_all_tokens (S : List ℕ) {φ : Formula}
    (h : φ.inLang LangMask.LCDEFU = true) :
    φ.usesOnlyAgents S = φ.tokens.all (fun t => (tokenAgents t).all fun a => S.elem a) := by
  induction φ with
  | atom _ => simp
  | neg ψ ih =>
    simpa using
      ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    simp [ih (by simpa using h)]
  | common G ψ ih | distrib G ψ ih | every G ψ ih | field G ψ ih =>
    rcases G with ⟨a, xs⟩
    have hψ : ψ.inLang LangMask.LCDEFU = true := by
      simpa [LangMask.LCDEFU_def] using h
    simp [AgentGroup.toList_def, ih hψ]
  | univ ψ ih =>
    have hψ : ψ.inLang LangMask.LCDEFU = true := by
      simpa [LangMask.LCDEFU_def] using h
    simp [ih hψ]
  | upskill _ _ _ | downskill _ _ _ | reskill _ _ _ | learn _ _ _
  | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ =>
    simp [LangMask.LCDEFU_def] at h

@[fun_prop]
theorem computableInPolyTime_usesOnlyAgents_L (S : List ℕ) :
    ComputableInPolyTime (fun φ : Formula => φ.inLang LangMask.L && φ.usesOnlyAgents S)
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
      (fun φ : Formula => φ.inLang LangMask.L &&
        φ.tokens.all fun t => (tokenAgents t).all fun a => S.elem a)
      encFormula encBool :=
    (by polytime : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool).comp
      ((computableInPolyTime_inLang LangMask.L).prod
        (hallTok.comp computableInPolyTime_formulaTokens))
  refine hcomb.of_enc_eq fun φ => congrArg encBool ?_
  cases hL : φ.inLang LangMask.L with
  | false => simp
  | true =>
    have hU : φ.inLang LangMask.LCDEFU = true :=
      Formula.inLang_mono (by simp [LangMask.subset_def, LangMask.L_def, LangMask.LCDEFU_def]) hL
    simp [usesOnlyAgents_eq_all_tokens S hU]

/-- Lemma `lem:sat-KBtoL` (2) (`main.tex:1380-1398`): `KB1Sat` reduces in polynomial time to
`SatProblem LangMask.L`. -/
theorem lem_sat_KBtoL : PolyTimeReducible encFormula encFormula KB1Sat (SatProblem LangMask.L) := by
  refine ⟨kb1ToL, ?_, ?_⟩
  · unfold kb1ToL
    exact ComputableInPolyTime.ite (computableInPolyTime_usesOnlyAgents_L [0])
      ComputableInPolyTime.id' (ComputableInPolyTime.const Formula.bot)
  · intro φ
    unfold kb1ToL
    cases hc : φ.inLang LangMask.L && φ.usesOnlyAgents [0] with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨hL, hA, _⟩; rw [hL, hA] at hc; simp at hc
      · rintro ⟨_, W, M, w, hbot⟩
        simp [Formula.bot_def, Models_neg, Models_imp, Models_atom] at hbot
    | true =>
      simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at hc
      constructor
      · intro hkb; exact ⟨hc.1, (lem_sat_KBtoL_equiv hc.1 hc.2).mpr hkb⟩
      · rintro ⟨_, hsat⟩; exact (lem_sat_KBtoL_equiv hc.1 hc.2).mp hsat

/-! ### Lemma `lem:sat-DtoKD` (2): `SatProblem LangMask.LD ≤p KDnSat` -/

private theorem tokens_rewriteDtoKD' (c : ℕ) {φ : Formula} (h : φ.inLang LangMask.LD = true) :
    (rewriteDtoKD' c φ).tokens =
      φ.tokens.map fun t =>
        if t.1 == .know && !(t.2.1 == c) then (.distrib, t.2.1, [c])
        else if t.1 == .distrib then (.distrib, c, t.2.1 :: t.2.2)
        else t := by
  induction φ with
  | atom _ => simp
  | neg ψ ih =>
    simpa using ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa using h
    rw [rewriteDtoKD'_know]
    by_cases heq : a = c
    · simp [heq, ih hψ]
    · simp [heq, ih hψ]
  | distrib G ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using h
    simp [ih hψ]
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at h

/-- Token-level map implementing `rewriteDtoKD' c` on all `LD` formulas. -/
@[expose] def rewriteDtoKDTok (c : ℕ) (t : FormulaToken) : FormulaToken :=
  if t.1 == .know && !(t.2.1 == c) then (.distrib, t.2.1, [c])
  else if t.1 == .distrib then (.distrib, c, t.2.1 :: t.2.2)
  else t

/-- Guarded reduction `SatProblem LangMask.LD → KDnSat`. -/
@[expose] def redDtoKD (φ : Formula) : Formula :=
  if φ.inLang LangMask.LD then rewriteDtoKD φ else Formula.bot

@[fun_prop]
private theorem computableInPolyTime_rewriteDtoKDTok :
    ComputableInPolyTime (fun p : ℕ × FormulaToken => rewriteDtoKDTok p.1 p.2)
      (encPair encNat encFormulaToken) encFormulaToken := by
  unfold rewriteDtoKDTok
  have hc : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.1)
      (encPair encNat encFormulaToken) encNat := ComputableInPolyTime.fst encNat encFormulaToken
  have ht : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.2)
      (encPair encNat encFormulaToken) encFormulaToken :=
    ComputableInPolyTime.snd encNat encFormulaToken
  have hk : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.2.1)
      (encPair encNat encFormulaToken) encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind _).comp ht
  have ha : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.2.2.1)
      (encPair encNat encFormulaToken) encNat :=
    (ComputableInPolyTime.fst encNat _).comp ((ComputableInPolyTime.snd encFormulaKind _).comp ht)
  have hl : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.2.2.2)
      (encPair encNat encFormulaToken) (encList encNat) :=
    (ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd encFormulaKind _).comp ht)
  have hisK : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.2.1 == .know)
      (encPair encNat encFormulaToken) encBool :=
    (fkindPred_poly (· == .know)).comp hk
  have hisD : ComputableInPolyTime (fun p : ℕ × FormulaToken => p.2.1 == .distrib)
      (encPair encNat encFormulaToken) encBool :=
    (fkindPred_poly (· == .distrib)).comp hk
  have hneq : ComputableInPolyTime (fun p : ℕ × FormulaToken => !(p.2.2.1 == p.1))
      (encPair encNat encFormulaToken) encBool :=
    (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
      (ComputableInPolyTime.beq ha hc)
  have hc1 : ComputableInPolyTime
      (fun p : ℕ × FormulaToken => p.2.1 == .know && !(p.2.2.1 == p.1))
      (encPair encNat encFormulaToken) encBool :=
    (by polytime : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encPair encBool encBool) encBool).comp (hisK.prod hneq)
  have hb1 : ComputableInPolyTime (fun p : ℕ × FormulaToken => (.distrib, p.2.2.1, [p.1]))
      (encPair encNat encFormulaToken) encFormulaToken :=
    (ComputableInPolyTime.const FormulaKind.distrib).prod
      (ha.prod ((ComputableInPolyTime.cons encNat).comp (hc.prod (ComputableInPolyTime.const []))))
  have hb2 : ComputableInPolyTime
      (fun p : ℕ × FormulaToken => (.distrib, p.1, p.2.2.1 :: p.2.2.2))
      (encPair encNat encFormulaToken) encFormulaToken :=
    (ComputableInPolyTime.const FormulaKind.distrib).prod
      (hc.prod ((ComputableInPolyTime.cons encNat).comp (ha.prod hl)))
  exact ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hisD hb2 ht)

private def rwLD (c : ℕ) (ψ : Formula) : Formula :=
  if ψ.inLang LangMask.LD then rewriteDtoKD' c ψ else Formula.bot

private theorem computableInPolyTime_rwLD :
    ComputableInPolyTime (fun p : ℕ × Formula => rwLD p.1 p.2)
      (encPair encNat encFormula) encFormula := by
  have hrwStep : ComputableInPolyTime
      (fun q : (ℕ × Formula) × FormulaToken => rewriteDtoKDTok q.1.1 q.2)
      (encPair (encPair encNat encFormula) encFormulaToken) encFormulaToken :=
    (computableInPolyTime_rewriteDtoKDTok.comp
      (((ComputableInPolyTime.fst encNat encFormula).comp
        (ComputableInPolyTime.fst (encPair encNat encFormula) encFormulaToken)).prod
        (ComputableInPolyTime.snd _ encFormulaToken))).of_enc_eq fun _ => rfl
  have hrwTok : ComputableInPolyTime
      (fun p : ℕ × Formula => p.2.tokens.map (rewriteDtoKDTok p.1))
      (encPair encNat encFormula) (encList encFormulaToken) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : ℕ × Formula) (t : FormulaToken) => rewriteDtoKDTok p.1 t)
      (computableInPolyTime_formulaTokens.comp (ComputableInPolyTime.snd encNat encFormula))
      hrwStep
  refine computableInPolyTime_of_formulaTokens
    (l := fun p : ℕ × Formula =>
      if p.2.inLang LangMask.LD then p.2.tokens.map (rewriteDtoKDTok p.1)
      else Formula.bot.tokens)
    (ComputableInPolyTime.ite
      ((computableInPolyTime_inLang LangMask.LD).comp (ComputableInPolyTime.snd encNat encFormula))
      hrwTok (ComputableInPolyTime.const Formula.bot.tokens))
    fun p => ?_
  unfold rwLD
  cases h : p.2.inLang LangMask.LD with
  | false => simp
  | true => simp [tokens_rewriteDtoKD' p.1 h, rewriteDtoKDTok]

private def symAtomA (ψ : Formula) (a : ℕ) : Formula :=
  (ψ.imp (Formula.know a (Formula.neg (Formula.know a (Formula.neg ψ))))).and
    ((Formula.neg (Formula.know a (Formula.neg (Formula.know a ψ)))).imp ψ)

private def symAtomG (ψ : Formula) (G : AgentGroup) : Formula :=
  (ψ.imp (Formula.distrib G (Formula.neg (Formula.distrib G (Formula.neg ψ))))).and
    ((Formula.neg (Formula.distrib G (Formula.neg (Formula.distrib G ψ)))).imp ψ)

private def eqAtomA (c : ℕ) (ψ : Formula) (a : ℕ) : Formula :=
  (Formula.distrib (a, [c]) ψ).iff (Formula.know a ψ)

private def eqAtomG (c : ℕ) (ψ : Formula) (G : AgentGroup) : Formula :=
  (Formula.distrib (c, G.1 :: G.2) ψ).iff (Formula.distrib G ψ)

private theorem computableInPolyTime_symAtomA :
    ComputableInPolyTime (fun p : Formula × ℕ => symAtomA p.1 p.2)
      (encPair encFormula encNat) encFormula := by
  have hψ := ComputableInPolyTime.fst encFormula encNat
  have ha := ComputableInPolyTime.snd encFormula encNat
  have h1 := computableInPolyTime_formula_imp hψ
    (computableInPolyTime_formula_know ha (computableInPolyTime_formula_neg
      (computableInPolyTime_formula_know ha (computableInPolyTime_formula_neg hψ))))
  have h2 := computableInPolyTime_formula_imp (computableInPolyTime_formula_neg
    (computableInPolyTime_formula_know ha (computableInPolyTime_formula_neg
      (computableInPolyTime_formula_know ha hψ)))) hψ
  exact (computableInPolyTime_formula_and h1 h2).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_symAtomG :
    ComputableInPolyTime (fun p : Formula × AgentGroup => symAtomG p.1 p.2)
      (encPair encFormula (encPair encNat (encList encNat))) encFormula := by
  let encG := encPair encNat (encList encNat)
  have hψ := ComputableInPolyTime.fst encFormula encG
  have hG := ComputableInPolyTime.snd encFormula encG
  have h1 := computableInPolyTime_formula_imp hψ
    (computableInPolyTime_formula_distrib hG (computableInPolyTime_formula_neg
      (computableInPolyTime_formula_distrib hG (computableInPolyTime_formula_neg hψ))))
  have h2 := computableInPolyTime_formula_imp (computableInPolyTime_formula_neg
    (computableInPolyTime_formula_distrib hG (computableInPolyTime_formula_neg
      (computableInPolyTime_formula_distrib hG hψ)))) hψ
  exact (computableInPolyTime_formula_and h1 h2).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_eqAtomA :
    ComputableInPolyTime (fun p : (ℕ × Formula) × ℕ => eqAtomA p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encFormula) encNat) encFormula := by
  let encNF := encPair encNat encFormula
  have hc :=
    (ComputableInPolyTime.fst encNat encFormula).comp (ComputableInPolyTime.fst encNF encNat)
  have hψ :=
    (ComputableInPolyTime.snd encNat encFormula).comp (ComputableInPolyTime.fst encNF encNat)
  have ha := ComputableInPolyTime.snd encNF encNat
  have hGa :=
    ha.prod ((ComputableInPolyTime.cons encNat).comp (hc.prod (ComputableInPolyTime.const [])))
  exact (computableInPolyTime_formula_iff (computableInPolyTime_formula_distrib hGa hψ)
    (computableInPolyTime_formula_know ha hψ)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_eqAtomG :
    ComputableInPolyTime (fun p : (ℕ × Formula) × AgentGroup => eqAtomG p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encFormula) (encPair encNat (encList encNat))) encFormula := by
  let encNF := encPair encNat encFormula
  let encG := encPair encNat (encList encNat)
  have hc := (ComputableInPolyTime.fst encNat encFormula).comp (ComputableInPolyTime.fst encNF encG)
  have hψ := (ComputableInPolyTime.snd encNat encFormula).comp (ComputableInPolyTime.fst encNF encG)
  have hG := ComputableInPolyTime.snd encNF encG
  have hcG := hc.prod ((ComputableInPolyTime.cons encNat).comp
    (((ComputableInPolyTime.fst encNat (encList encNat)).comp hG).prod
      ((ComputableInPolyTime.snd encNat (encList encNat)).comp hG)))
  exact (computableInPolyTime_formula_iff (computableInPolyTime_formula_distrib hcG hψ)
    (computableInPolyTime_formula_distrib hG hψ)).of_enc_eq fun _ => rfl

private def muDtoKDAlt (φ : Formula) : List Formula :=
  let c := φ.freshAgent
  let cl' := φ.closure.map (rwLD c)
  let ags := c :: φ.agentsList
  let grps := φ.explicitGroups
  (cl'.flatMap fun ψ => ags.map (symAtomA ψ)) ++
  (cl'.flatMap fun ψ => grps.map (symAtomG ψ)) ++
  (cl'.flatMap fun ψ => ags.map (eqAtomA c ψ)) ++
  (cl'.flatMap fun ψ => grps.map (eqAtomG c ψ))

private theorem computableInPolyTime_muHcl :
    ComputableInPolyTime (fun φ : Formula => φ.closure.map (rwLD φ.freshAgent))
      encFormula (encList encFormula) :=
  ComputableInPolyTime.mapWithInput (f := fun (φ ψ : Formula) => rwLD φ.freshAgent ψ)
    computableInPolyTime_closure
    (computableInPolyTime_rwLD.comp ((computableInPolyTime_freshAgent.comp
      (ComputableInPolyTime.fst encFormula encFormula)).prod
      (ComputableInPolyTime.snd encFormula encFormula)))

private theorem computableInPolyTime_muHags :
    ComputableInPolyTime (fun φ : Formula => φ.freshAgent :: φ.agentsList)
      encFormula (encList encNat) :=
  ((ComputableInPolyTime.cons encNat).comp
    (computableInPolyTime_freshAgent.prod computableInPolyTime_agentsList)).of_enc_eq
    fun _ => congrArg (encList encNat) rfl

private theorem computableInPolyTime_muSymA :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.map (rwLD φ.freshAgent)).flatMap fun ψ =>
        (φ.freshAgent :: φ.agentsList).map (symAtomA ψ)) encFormula (encList encFormula) := by
  let encFF := encPair encFormula encFormula
  have h1 : ComputableInPolyTime (fun q : (Formula × Formula) × ℕ => symAtomA q.1.2 q.2)
      (encPair encFF encNat) encFormula :=
    (computableInPolyTime_symAtomA.comp
      (((ComputableInPolyTime.snd encFormula encFormula).comp
        (ComputableInPolyTime.fst encFF encNat)).prod
        (ComputableInPolyTime.snd encFF encNat))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (φ ψ : Formula) => (φ.freshAgent :: φ.agentsList).map (symAtomA ψ))
    computableInPolyTime_muHcl
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : Formula × Formula) (a : ℕ) => symAtomA q.2 a)
      (computableInPolyTime_muHags.comp (ComputableInPolyTime.fst encFormula encFormula)) h1)

private theorem computableInPolyTime_muSymG :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.map (rwLD φ.freshAgent)).flatMap fun ψ =>
        φ.explicitGroups.map (symAtomG ψ)) encFormula (encList encFormula) := by
  let encFF := encPair encFormula encFormula
  let encG := encPair encNat (encList encNat)
  have h1 : ComputableInPolyTime (fun q : (Formula × Formula) × AgentGroup => symAtomG q.1.2 q.2)
      (encPair encFF encG) encFormula :=
    (computableInPolyTime_symAtomG.comp
      (((ComputableInPolyTime.snd encFormula encFormula).comp
        (ComputableInPolyTime.fst encFF encG)).prod
        (ComputableInPolyTime.snd encFF encG))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (φ ψ : Formula) => φ.explicitGroups.map (symAtomG ψ))
    computableInPolyTime_muHcl
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : Formula × Formula) (G : AgentGroup) => symAtomG q.2 G)
      (computableInPolyTime_explicitGroups.comp
        (ComputableInPolyTime.fst encFormula encFormula)) h1)

private theorem computableInPolyTime_muEqA :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.map (rwLD φ.freshAgent)).flatMap fun ψ =>
        (φ.freshAgent :: φ.agentsList).map (eqAtomA φ.freshAgent ψ))
      encFormula (encList encFormula) := by
  let encFF := encPair encFormula encFormula
  have h1 : ComputableInPolyTime
      (fun q : (Formula × Formula) × ℕ => eqAtomA q.1.1.freshAgent q.1.2 q.2)
      (encPair encFF encNat) encFormula :=
    (computableInPolyTime_eqAtomA.comp
      ((((computableInPolyTime_freshAgent.comp
        (ComputableInPolyTime.fst encFormula encFormula)).prod
        (ComputableInPolyTime.snd encFormula encFormula)).comp
        (ComputableInPolyTime.fst encFF encNat)).prod
        (ComputableInPolyTime.snd encFF encNat))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (φ ψ : Formula) => (φ.freshAgent :: φ.agentsList).map (eqAtomA φ.freshAgent ψ))
    computableInPolyTime_muHcl
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : Formula × Formula) (a : ℕ) => eqAtomA q.1.freshAgent q.2 a)
      (computableInPolyTime_muHags.comp (ComputableInPolyTime.fst encFormula encFormula)) h1)

private theorem computableInPolyTime_muEqG :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.map (rwLD φ.freshAgent)).flatMap fun ψ =>
        φ.explicitGroups.map (eqAtomG φ.freshAgent ψ)) encFormula (encList encFormula) := by
  let encFF := encPair encFormula encFormula
  let encG := encPair encNat (encList encNat)
  have h1 : ComputableInPolyTime
      (fun q : (Formula × Formula) × AgentGroup => eqAtomG q.1.1.freshAgent q.1.2 q.2)
      (encPair encFF encG) encFormula :=
    (computableInPolyTime_eqAtomG.comp
      ((((computableInPolyTime_freshAgent.comp
        (ComputableInPolyTime.fst encFormula encFormula)).prod
        (ComputableInPolyTime.snd encFormula encFormula)).comp
        (ComputableInPolyTime.fst encFF encG)).prod
        (ComputableInPolyTime.snd encFF encG))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (φ ψ : Formula) => φ.explicitGroups.map (eqAtomG φ.freshAgent ψ))
    computableInPolyTime_muHcl
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : Formula × Formula) (G : AgentGroup) => eqAtomG q.1.freshAgent q.2 G)
      (computableInPolyTime_explicitGroups.comp
        (ComputableInPolyTime.fst encFormula encFormula)) h1)

private theorem computableInPolyTime_muDtoKDAlt :
    ComputableInPolyTime muDtoKDAlt encFormula (encList encFormula) := by
  have h1 := (ComputableInPolyTime.listAppend encFormula).comp
    (computableInPolyTime_muSymA.prod computableInPolyTime_muSymG)
  have h2 := (ComputableInPolyTime.listAppend encFormula).comp
    (h1.prod computableInPolyTime_muEqA)
  exact ((ComputableInPolyTime.listAppend encFormula).comp
    (h2.prod computableInPolyTime_muEqG)).of_enc_eq fun _ => congrArg (encList encFormula) rfl

private theorem computableInPolyTime_redDtoKD :
    ComputableInPolyTime redDtoKD encFormula encFormula := by
  have hconj : ComputableInPolyTime (fun φ : Formula => Formula.bigAnd (muDtoKDAlt φ))
      encFormula encFormula := computableInPolyTime_formula_bigAnd computableInPolyTime_muDtoKDAlt
  have hiters : ComputableInPolyTime (fun φ : Formula =>
      (List.range (φ.tokens.length + 1)).map fun i =>
        Formula.iterK φ.freshAgent i (Formula.bigAnd (muDtoKDAlt φ)))
      encFormula (encList encFormula) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (φ : Formula) (i : ℕ) =>
        Formula.iterK φ.freshAgent i (Formula.bigAnd (muDtoKDAlt φ)))
      (by polytime : ComputableInPolyTime (fun φ : Formula => List.range (φ.tokens.length + 1))
        encFormula (encList encUnary))
      (computableInPolyTime_formula_iterK
        (computableInPolyTime_freshAgent.comp (ComputableInPolyTime.fst encFormula encUnary))
        (ComputableInPolyTime.snd encFormula encUnary)
        (hconj.comp (ComputableInPolyTime.fst encFormula encUnary)))
  have hfull := ComputableInPolyTime.ite (computableInPolyTime_inLang LangMask.LD)
    (computableInPolyTime_formula_and
      (computableInPolyTime_rwLD.comp
        (computableInPolyTime_freshAgent.prod ComputableInPolyTime.id'))
      (computableInPolyTime_formula_bigAnd hiters))
    (ComputableInPolyTime.const Formula.bot)
  refine hfull.of_enc_eq fun φ => congrArg encFormula ?_
  unfold redDtoKD
  cases hL : φ.inLang LangMask.LD with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    rw [rewriteDtoKD_def, muDtoKD_def]
    unfold muDtoKDAlt
    have hmap : φ.closure.map (rwLD φ.freshAgent) = φ.closure.map (rewriteDtoKD' φ.freshAgent) :=
      List.map_congr_left fun ψ hψ => by
        unfold rwLD; simp [Formula.inLang_of_mem_closure hL hψ]
    have hrw0 : rwLD φ.freshAgent φ = rewriteDtoKD' φ.freshAgent φ := by unfold rwLD; simp [hL]
    dsimp only [Function.comp_def]
    simp only [hrw0, hmap]
    rfl

/-- Lemma `lem:sat-DtoKD` (2) (`main.tex:1435-1487`): `SatProblem LangMask.LD` reduces in
polynomial time to `KDnSat`. -/
theorem lem_sat_DtoKD :
    PolyTimeReducible encFormula encFormula (SatProblem LangMask.LD) KDnSat := by
  refine ⟨redDtoKD, computableInPolyTime_redDtoKD, fun φ => ?_⟩
  unfold redDtoKD
  cases hL : φ.inLang LangMask.LD with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨h1, _⟩; rw [hL] at h1; exact absurd h1 (by decide)
    · rintro ⟨_, W, N, w, hbot⟩
      simp [Formula.bot_def, KripkeModels_neg, KripkeModels_imp, KripkeModels_atom] at hbot
  | true =>
    simp only [↓reduceIte]
    constructor
    · rintro ⟨_, hsat⟩; exact (lem_sat_DtoKD_equiv hL).mp hsat
    · intro hkd; exact ⟨hL, (lem_sat_DtoKD_equiv hL).mpr hkd⟩

/-! ### Lemma `lem:red-toD`: `SatProblem LangMask.LDEF ≤p SatProblem LangMask.LD` -/

private theorem tokens_rewriteToD23 (c : ℕ) (grps : List AgentGroup) {φ : Formula}
    (h : φ.inLang LangMask.LDEF = true) :
    (rewriteToD23 c grps φ).tokens =
      φ.tokens.map fun t =>
        if t.1 == .know && !(t.2.1 == c) then (.distrib, c, [desigAgent c grps 0 (t.2.1, [])])
        else if t.1 == .distrib then (.distrib, c, [desigAgent c grps 1 (t.2.1, t.2.2)])
        else if t.1 == .every then (.distrib, c, [desigAgent c grps 2 (t.2.1, t.2.2)])
        else if t.1 == .field then (.distrib, c, [desigAgent c grps 3 (t.2.1, t.2.2)])
        else t := by
  induction φ with
  | atom _ => simp
  | neg ψ ih =>
    simpa using ih (by simpa using h)
  | imp ψ χ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at h
    simp [ih₁ h.1, ih₂ h.2]
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LDEF = true := by simpa using h
    rw [rewriteToD23_know]
    by_cases heq : a = c <;> simp [heq, ih hψ]
  | distrib G ψ ih | every G ψ ih | field G ψ ih =>
    have hψ : ψ.inLang LangMask.LDEF = true := by simpa [LangMask.LDEF_def] using h
    simp [ih hψ]
  | common _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LDEF_def] at h

/-- Token-level map implementing `rewriteToD23 c grps` on `L_DEF` formulas. -/
@[expose] def rewriteToD23Tok (c : ℕ) (grps : List AgentGroup) (t : FormulaToken) : FormulaToken :=
  if t.1 == .know && !(t.2.1 == c) then (.distrib, c, [desigAgent c grps 0 (t.2.1, [])])
  else if t.1 == .distrib then (.distrib, c, [desigAgent c grps 1 (t.2.1, t.2.2)])
  else if t.1 == .every then (.distrib, c, [desigAgent c grps 2 (t.2.1, t.2.2)])
  else if t.1 == .field then (.distrib, c, [desigAgent c grps 3 (t.2.1, t.2.2)])
  else t

/-- Guarded reduction `SatProblem LangMask.LDEF → SatProblem LangMask.LD`. -/
@[expose] def redToD (φ : Formula) : Formula :=
  if φ.inLang LangMask.LDEF then rewriteToD φ else Formula.bot

@[fun_prop]
private theorem computableInPolyTime_formula_every {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AgentGroup} {φ : γ → Formula}
    (hG : ComputableInPolyTime G encIn (encPair encNat (encList encNat)))
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.every (G x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.every, (G x).1, (G x).2) :: (φ x).tokens) (by polytime) fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_formula_field {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → AgentGroup} {φ : γ → Formula}
    (hG : ComputableInPolyTime G encIn (encPair encNat (encList encNat)))
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.field (G x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.field, (G x).1, (G x).2) :: (φ x).tokens) (by polytime) fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_groupSubset :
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
private theorem computableInPolyTime_groupInter :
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

@[fun_prop]
private theorem computableInPolyTime_desigAgent (op : ℕ) :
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
    idxOf_poly ((ComputableInPolyTime.snd encNat (encList encG)).comp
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

@[fun_prop]
private theorem computableInPolyTime_rewriteToD23Tok :
    ComputableInPolyTime
      (fun p : (ℕ × List AgentGroup) × FormulaToken => rewriteToD23Tok p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList (encPair encNat (encList encNat)))) encFormulaToken)
      encFormulaToken := by
  unfold rewriteToD23Tok
  let encG := encPair encNat (encList encNat)
  let P := (ℕ × List AgentGroup) × FormulaToken
  let encP := encPair (encPair encNat (encList encG)) encFormulaToken
  have hcg : ComputableInPolyTime (fun p : P => p.1) encP (encPair encNat (encList encG)) :=
    ComputableInPolyTime.fst _ encFormulaToken
  have hc : ComputableInPolyTime (fun p : P => p.1.1) encP encNat := by
    dsimp only [P, encP]; polytime
  have ht : ComputableInPolyTime (fun p : P => p.2) encP encFormulaToken :=
    ComputableInPolyTime.snd _ encFormulaToken
  have hk : ComputableInPolyTime (fun p : P => p.2.1) encP encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind _).comp ht
  have ha : ComputableInPolyTime (fun p : P => p.2.2.1) encP encNat :=
    (ComputableInPolyTime.fst encNat _).comp ((ComputableInPolyTime.snd encFormulaKind _).comp ht)
  have hG : ComputableInPolyTime (fun p : P => (p.2.2.1, p.2.2.2)) encP encG :=
    (ComputableInPolyTime.snd encFormulaKind _).comp ht
  have hGa : ComputableInPolyTime (fun p : P => (p.2.2.1, ([] : List ℕ))) encP encG :=
    ha.prod (ComputableInPolyTime.const [])
  have hmk : ∀ (op : ℕ) {g : P → AgentGroup}, ComputableInPolyTime g encP encG →
      ComputableInPolyTime
        (fun p : P => (.distrib, p.1.1, [desigAgent p.1.1 p.1.2 op (g p)]))
        encP encFormulaToken := fun op _ hg =>
    (ComputableInPolyTime.const FormulaKind.distrib).prod
      (hc.prod ((ComputableInPolyTime.cons encNat).comp
        (((computableInPolyTime_desigAgent op).comp (hcg.prod hg)).prod
          (ComputableInPolyTime.const []))))
  have hcK : ComputableInPolyTime
      (fun p : P => p.2.1 == .know && !(p.2.2.1 == p.1.1)) encP encBool :=
    (by polytime : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encPair encBool encBool) encBool).comp
      (((fkindPred_poly (· == .know)).comp hk).prod
        ((by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
          (ComputableInPolyTime.beq ha hc)))
  have hcD : ComputableInPolyTime (fun p : P => p.2.1 == .distrib) encP encBool :=
    (fkindPred_poly (· == .distrib)).comp hk
  have hcE : ComputableInPolyTime (fun p : P => p.2.1 == .every) encP encBool :=
    (fkindPred_poly (· == .every)).comp hk
  have hcF : ComputableInPolyTime (fun p : P => p.2.1 == .field) encP encBool :=
    (fkindPred_poly (· == .field)).comp hk
  exact ComputableInPolyTime.ite hcK (hmk 0 hGa)
    (ComputableInPolyTime.ite hcD (hmk 1 hG)
      (ComputableInPolyTime.ite hcE (hmk 2 hG)
        (ComputableInPolyTime.ite hcF (hmk 3 hG) ht)))

private theorem computableInPolyTime_muToD_1ab :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
        G.toList.map fun a => (Formula.field G ψ).imp (Formula.know a ψ)) ++
      (φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
        G.toList.map fun a => (Formula.know a ψ).imp (Formula.distrib G ψ)))
      encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have h1a : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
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
      computableInPolyTime_closure hmid2
  have h1b : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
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
      computableInPolyTime_closure hmid2
  exact (ComputableInPolyTime.listAppend encFormula).comp (h1a.prod h1b)

private theorem computableInPolyTime_muToD_1cde :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
        (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.field H ψ).imp (Formula.field G ψ)) ++
      (φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
        (φ.groupsList.filter fun H => groupSubset G H).map fun H =>
          (Formula.distrib G ψ).imp (Formula.distrib H ψ)) ++
      (φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun I =>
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
      ((computableInPolyTime_groupSubset.comp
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
      ((computableInPolyTime_groupInter.comp
        (((ComputableInPolyTime.snd (encPair encFormula encFormula) encG).comp
          (ComputableInPolyTime.fst _ encG)).prod (ComputableInPolyTime.snd _ encG))).of_enc_eq
        fun _ => rfl)
  have h1c : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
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
      computableInPolyTime_closure hmid2
  have h1d : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun G =>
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
      computableInPolyTime_closure hmid2
  have h1e : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.groupsList.flatMap fun I =>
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
      computableInPolyTime_closure hmid2
  exact (ComputableInPolyTime.listAppend encFormula).comp
    (((ComputableInPolyTime.listAppend encFormula).comp (h1c.prod h1d)).prod h1e)

private theorem computableInPolyTime_muToD_1fg :
    ComputableInPolyTime (fun φ : Formula =>
      (φ.closure.flatMap fun ψ => φ.groupsList.map fun I =>
        (Formula.every I ψ).iff (Formula.bigAnd (I.toList.map fun b => Formula.know b ψ))) ++
      (φ.closure.flatMap fun ψ => φ.agentsList.map fun a =>
        ((Formula.distrib (a, []) ψ).iff (Formula.know a ψ)).and
          (((Formula.every (a, []) ψ).iff (Formula.know a ψ)).and
            ((Formula.field (a, []) ψ).iff (Formula.know a ψ)))))
      encFormula (encList encFormula) := by
  let encG := encPair encNat (encList encNat)
  have h1f : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.groupsList.map fun I =>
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
      computableInPolyTime_closure hmid
  have h1g : ComputableInPolyTime (fun φ : Formula =>
      φ.closure.flatMap fun ψ => φ.agentsList.map fun a =>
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
      computableInPolyTime_closure hmid
  exact (ComputableInPolyTime.listAppend encFormula).comp (h1f.prod h1g)

@[fun_prop]
private theorem computableInPolyTime_muToD :
    ComputableInPolyTime muToD encFormula (encList encFormula) := by
  have h := (ComputableInPolyTime.listAppend encFormula).comp
    (((ComputableInPolyTime.listAppend encFormula).comp
      (computableInPolyTime_muToD_1ab.prod computableInPolyTime_muToD_1cde)).prod
      computableInPolyTime_muToD_1fg)
  refine h.of_enc_eq fun φ => congrArg (encList encFormula) ?_
  dsimp only [Function.comp_def]
  simp only [muToD_def, List.append_assoc]

@[fun_prop]
private theorem computableInPolyTime_rewriteToD1 :
    ComputableInPolyTime rewriteToD1 encFormula encFormula := by
  have hconj : ComputableInPolyTime (fun φ : Formula => Formula.bigAnd (muToD φ))
      encFormula encFormula := computableInPolyTime_formula_bigAnd computableInPolyTime_muToD
  have hiters : ComputableInPolyTime
      (fun φ : Formula =>
        (List.range (φ.tokens.length + 1)).map fun i =>
          Formula.iterK φ.freshAgent i (Formula.bigAnd (muToD φ)))
      encFormula (encList encFormula) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (φ : Formula) (i : ℕ) => Formula.iterK φ.freshAgent i (Formula.bigAnd (muToD φ)))
      (by polytime : ComputableInPolyTime (fun φ : Formula => List.range (φ.tokens.length + 1))
        encFormula (encList encUnary))
      (computableInPolyTime_formula_iterK
        (computableInPolyTime_freshAgent.comp (ComputableInPolyTime.fst encFormula encUnary))
        (ComputableInPolyTime.snd encFormula encUnary)
        (hconj.comp (ComputableInPolyTime.fst encFormula encUnary)))
  exact (computableInPolyTime_formula_and ComputableInPolyTime.id'
    (computableInPolyTime_formula_bigAnd hiters)).of_enc_eq fun φ =>
      congrArg encFormula (rewriteToD1_def φ).symm

private theorem computableInPolyTime_redToD :
    ComputableInPolyTime redToD encFormula encFormula := by
  have hstep : ComputableInPolyTime
      (fun p : Formula × FormulaToken => rewriteToD23Tok p.1.freshAgent p.1.groupsList p.2)
      (encPair encFormula encFormulaToken) encFormulaToken :=
    (computableInPolyTime_rewriteToD23Tok.comp
      (((computableInPolyTime_freshAgent.comp
          (ComputableInPolyTime.fst encFormula encFormulaToken)).prod
        (computableInPolyTime_groupsList.comp
          (ComputableInPolyTime.fst encFormula encFormulaToken))).prod
        (ComputableInPolyTime.snd encFormula encFormulaToken))).of_enc_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun φ : Formula => (rewriteToD1 φ).tokens.map (rewriteToD23Tok φ.freshAgent φ.groupsList))
      encFormula (encList encFormulaToken) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (φ : Formula) (t : FormulaToken) => rewriteToD23Tok φ.freshAgent φ.groupsList t)
      (computableInPolyTime_formulaTokens.comp computableInPolyTime_rewriteToD1)
      hstep
  refine computableInPolyTime_of_formulaTokens
    (l := fun φ : Formula =>
      if φ.inLang LangMask.LDEF then
        (rewriteToD1 φ).tokens.map (rewriteToD23Tok φ.freshAgent φ.groupsList)
      else Formula.bot.tokens)
    (ComputableInPolyTime.ite (computableInPolyTime_inLang LangMask.LDEF) hmap
      (ComputableInPolyTime.const Formula.bot.tokens))
    fun φ => ?_
  unfold redToD
  cases hL : φ.inLang LangMask.LDEF with
  | false => simp
  | true =>
    simp only [↓reduceIte, rewriteToD_def]
    exact tokens_rewriteToD23 φ.freshAgent φ.groupsList (rewriteToD1_inLang hL)

/-- Lemma `lem:red-toD` (`main.tex:1635-1642`): `SatProblem LangMask.LDEF` reduces in polynomial
time to `SatProblem LangMask.LD`. -/
theorem lem_red_toD :
    PolyTimeReducible encFormula encFormula
      (SatProblem LangMask.LDEF) (SatProblem LangMask.LD) := by
  refine ⟨redToD, computableInPolyTime_redToD, fun φ => ?_⟩
  unfold redToD; cases hL : φ.inLang LangMask.LDEF with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h1, _⟩ => absurd (hL ▸ h1) (by decide),
      fun ⟨_, _, _, _, hbot⟩ => by
        simp [Formula.bot_def, Models_neg, Models_imp, Models_atom] at hbot⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨rewriteToD_inLang hL, (lem_sat_toD hL).mp hsat⟩,
      fun ⟨_, hsat⟩ => ⟨hL, (lem_sat_toD hL).mpr hsat⟩⟩

/-! ### Theorem `thm:complexity-satpsp`: PSPACE-completeness for `L` through `L_DEF` -/

/-- Inclusion reduction between satisfiability problems when `m₁ ⊆ m₂`. -/
theorem satProblem_polyTimeReducible_of_subset {m₁ m₂ : LangMask} (hsub : m₁.subset m₂) :
    PolyTimeReducible encFormula encFormula (SatProblem m₁) (SatProblem m₂) := by
  refine ⟨fun φ => if φ.inLang m₁ then φ else Formula.bot,
    ComputableInPolyTime.ite (computableInPolyTime_inLang m₁) ComputableInPolyTime.id'
      (ComputableInPolyTime.const Formula.bot), fun φ => ?_⟩
  dsimp only; cases h1 : φ.inLang m₁ with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h, _⟩ => absurd (h1 ▸ h) (by decide),
      fun ⟨_, _, _, _, hbot⟩ => by
        simp [Formula.bot_def, Models_neg, Models_imp, Models_atom] at hbot⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun ⟨_, hsat⟩ => ⟨Formula.inLang_mono hsub h1, hsat⟩, fun ⟨_, hsat⟩ => ⟨h1, hsat⟩⟩

/-- Theorem `thm:complexity-satpsp` (`main.tex:1646-1648`): the satisfiability problem for every
logic between `L` and `L_DEF` (i.e., `m.subset LangMask.LDEF`) is PSPACE-complete. -/
theorem thm_complexity_satpsp (m : LangMask) (hsub : m.subset LangMask.LDEF) :
    PSPACEComplete encFormula (SatProblem m) := by
  have hLm : LangMask.L.subset m := by cases m; simp [LangMask.L_def, LangMask.subset_def]
  exact ⟨(((satProblem_polyTimeReducible_of_subset hsub).trans lem_red_toD).trans
      lem_sat_DtoKD).mem_PSPACE KDnSat_mem_PSPACE,
    (KB1Sat_pspaceHard.trans lem_sat_KBtoL).trans (satProblem_polyTimeReducible_of_subset hLm)⟩

end Papers.arxiv_2504_01733
