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

public import Papers.arxiv_2504_01733.SatKripke
public import Papers.arxiv_2504_01733.ModelCheckingPSPACEGame

import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Unconditional `PSPACE` Upper Bound for `K^D_n` Satisfiability (Section 4.1)

This module proves `KDnSat_mem_PSPACE : KDnSat ∈ PSPACE encFormula` unconditionally via a
Halpern–Moses alternating tableau game verifier (`IsGameVerifier.mem_PSPACE`) operating directly
on the prefix-order token list `φ.tokens` of an `L_D`-formula `φ`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section KDnTableau

/-! ### Bottom-up token subtree lengths and modal depths -/

/-- One bottom-up step computing `(min subtreeTokenLen lim, modalDepth)` for each token index. -/
@[expose] def kdInfoStep (lim : ℕ) (t : FormulaToken) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if t.1 == .atom then (1, 0) :: acc
  else if t.1 == .neg then
    let c := acc.headD (1, 0)
    (min (1 + c.1) lim, c.2) :: acc
  else if t.1 == .imp then
    let c1 := acc.headD (1, 0)
    let c2 := acc.getD c1.1 (1, 0)
    (min (1 + c1.1 + c2.1) lim, max c1.2 c2.2) :: acc
  else
    let c := acc.headD (1, 0)
    (min (1 + c.1) lim, c.2 + 1) :: acc

/-- Auxiliary bottom-up table with explicit subtree-length clamp `lim`. -/
@[expose] def kdTokenInfoAux (lim : ℕ) (toks : List FormulaToken) : List (ℕ × ℕ) :=
  toks.foldr (kdInfoStep lim) []

/-- Bottom-up table mapping each token position `i` of `toks` to `(subtreeLen i, modalDepth i)`. -/
@[expose] def kdTokenInfo (toks : List FormulaToken) : List (ℕ × ℕ) :=
  kdTokenInfoAux (toks.length + 1) toks

theorem kdTokenInfoAux_length (lim : ℕ) (toks : List FormulaToken) :
    (kdTokenInfoAux lim toks).length = toks.length := by
  induction toks with
  | nil => rfl
  | cons t ts ih =>
    simp only [kdTokenInfoAux, List.foldr_cons, kdInfoStep]
    split_ifs <;> simp [kdTokenInfoAux] at ih ⊢ <;> omega

private theorem tokens_length_pos (φ : Formula) : 0 < φ.tokens.length := by
  cases φ <;> simp

private theorem kdTokenInfoAux_append_formula {lim : ℕ} {φ : Formula}
    (hlang : φ.inLang LangMask.LD = true) (hlim : φ.tokens.length ≤ lim)
    (rest : List FormulaToken) :
    ∃ pre : List (ℕ × ℕ),
      kdTokenInfoAux lim (φ.tokens ++ rest) = pre ++ kdTokenInfoAux lim rest ∧
      pre.length = φ.tokens.length ∧
      pre.headD (1, 0) = (φ.tokens.length, φ.modalDepth) := by
  induction φ generalizing rest with
  | atom p =>
    refine ⟨[(1, 0)], ?_, rfl, rfl⟩
    simp [kdTokenInfoAux, kdInfoStep]
  | neg ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa using hlang
    have hlim' : ψ.tokens.length ≤ lim := by simp at hlim; omega
    rcases ih hψ hlim' rest with ⟨pre, heq, hlen, hhead⟩
    cases pre with
    | nil => exact absurd hlen.symm (Nat.ne_of_gt (tokens_length_pos ψ))
    | cons hd tl =>
      simp only [List.headD_cons] at hhead
      have hmin : min (1 + hd.1) lim = 1 + hd.1 := by
        have h1 : hd.1 = ψ.tokens.length := by rw [hhead]
        simp at hlim; omega
      refine ⟨(min (1 + hd.1) lim, hd.2) :: hd :: tl, ?_, ?_, ?_⟩
      · simp only [Formula.tokens_neg, List.cons_append, kdTokenInfoAux, List.foldr_cons]
        change kdInfoStep lim (.neg, 0, []) (kdTokenInfoAux lim (ψ.tokens ++ rest)) = _
        rw [heq]
        simp only [kdInfoStep, reduceCtorEq, beq_iff_eq, ↓reduceIte, beq_self_eq_true,
          List.cons_append, List.headD_cons, kdTokenInfoAux]
      · simp only [Formula.tokens_neg, List.length_cons] at hlen ⊢; omega
      · rw [List.headD_cons, hmin, hhead]
        simp only [Formula.tokens_neg, Formula.modalDepth_neg, List.length_cons, Prod.mk.injEq,
          and_true]
        omega
  | imp ψ χ ih₁ ih₂ =>
    have hboth : ψ.inLang LangMask.LD = true ∧ χ.inLang LangMask.LD = true := by
      simpa using hlang
    have hlim₁ : ψ.tokens.length ≤ lim := by simp at hlim; omega
    have hlim₂ : χ.tokens.length ≤ lim := by simp at hlim; omega
    rcases ih₂ hboth.2 hlim₂ rest with ⟨pre₂, heq₂, hlen₂, hhead₂⟩
    rcases ih₁ hboth.1 hlim₁ (χ.tokens ++ rest) with ⟨pre₁, heq₁, hlen₁, hhead₁⟩
    cases pre₁ with
    | nil =>
      exact absurd hlen₁.symm (Nat.ne_of_gt (tokens_length_pos ψ))
    | cons hd₁ tl₁ =>
      cases pre₂ with
      | nil =>
        exact absurd hlen₂.symm (Nat.ne_of_gt (tokens_length_pos χ))
      | cons hd₂ tl₂ =>
        simp only [List.headD_cons] at hhead₁ hhead₂
        have hmin : min (1 + hd₁.1 + hd₂.1) lim = 1 + hd₁.1 + hd₂.1 := by
          have h1 : hd₁.1 = ψ.tokens.length := by rw [hhead₁]
          have h2 : hd₂.1 = χ.tokens.length := by rw [hhead₂]
          simp at hlim; omega
        have hget : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ kdTokenInfoAux lim rest).getD hd₁.1 (1, 0) =
            hd₂ := by
          have h1 : hd₁.1 = (hd₁ :: tl₁).length := by rw [hlen₁, hhead₁]
          rw [h1, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl _), Nat.sub_self]
          simp
        refine ⟨(min (1 + hd₁.1 + hd₂.1) lim, max hd₁.2 hd₂.2) :: ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)),
          ?_, ?_, ?_⟩
        · simp only [Formula.tokens_imp, List.cons_append, List.append_assoc, kdTokenInfoAux,
            List.foldr_cons]
          change kdInfoStep lim (.imp, 0, [])
            (kdTokenInfoAux lim (ψ.tokens ++ (χ.tokens ++ rest))) = _
          rw [heq₁, heq₂, ← List.append_assoc]
          have hhd : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ kdTokenInfoAux lim rest).headD (1, 0) = hd₁ :=
            rfl
          simp only [kdInfoStep, reduceCtorEq, beq_iff_eq, ↓reduceIte, beq_self_eq_true]
          rw [hhd, hget]
          simp only [List.cons_append, List.append_assoc, kdTokenInfoAux]
        · simp only [Formula.tokens_imp, List.length_cons, List.length_append] at hlen₁ hlen₂ ⊢
          omega
        · rw [List.headD_cons, hmin, hhead₁, hhead₂]
          simp only [Formula.tokens_imp, Formula.modalDepth_imp, List.length_cons,
            List.length_append, Prod.mk.injEq, and_true]
          omega
  | know a ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa using hlang
    have hlim' : ψ.tokens.length ≤ lim := by simp at hlim; omega
    rcases ih hψ hlim' rest with ⟨pre, heq, hlen, hhead⟩
    cases pre with
    | nil => exact absurd hlen.symm (Nat.ne_of_gt (tokens_length_pos ψ))
    | cons hd tl =>
      simp only [List.headD_cons] at hhead
      have hmin : min (1 + hd.1) lim = 1 + hd.1 := by
        have h1 : hd.1 = ψ.tokens.length := by rw [hhead]
        simp at hlim; omega
      refine ⟨(min (1 + hd.1) lim, hd.2 + 1) :: hd :: tl, ?_, ?_, ?_⟩
      · simp only [Formula.tokens_know, List.cons_append, kdTokenInfoAux, List.foldr_cons]
        change kdInfoStep lim (.know, a, []) (kdTokenInfoAux lim (ψ.tokens ++ rest)) = _
        rw [heq]
        simp only [kdInfoStep, reduceCtorEq, beq_iff_eq, ↓reduceIte,
          List.cons_append, List.headD_cons, kdTokenInfoAux]
      · simp only [Formula.tokens_know, List.length_cons] at hlen ⊢; omega
      · rw [List.headD_cons, hmin, hhead]
        simp only [Formula.tokens_know, Formula.modalDepth_know, List.length_cons, Prod.mk.injEq,
          and_true]
        omega
  | distrib G ψ ih =>
    have hψ : ψ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hlang
    have hlim' : ψ.tokens.length ≤ lim := by simp at hlim; omega
    rcases ih hψ hlim' rest with ⟨pre, heq, hlen, hhead⟩
    cases pre with
    | nil => exact absurd hlen.symm (Nat.ne_of_gt (tokens_length_pos ψ))
    | cons hd tl =>
      simp only [List.headD_cons] at hhead
      have hmin : min (1 + hd.1) lim = 1 + hd.1 := by
        have h1 : hd.1 = ψ.tokens.length := by rw [hhead]
        simp at hlim; omega
      refine ⟨(min (1 + hd.1) lim, hd.2 + 1) :: hd :: tl, ?_, ?_, ?_⟩
      · simp only [Formula.tokens_distrib, List.cons_append, kdTokenInfoAux, List.foldr_cons]
        change kdInfoStep lim (.distrib, G.1, G.2) (kdTokenInfoAux lim (ψ.tokens ++ rest)) = _
        rw [heq]
        simp only [kdInfoStep, reduceCtorEq, beq_iff_eq, ↓reduceIte,
          List.cons_append, List.headD_cons, kdTokenInfoAux]
      · simp only [Formula.tokens_distrib, List.length_cons] at hlen ⊢; omega
      · rw [List.headD_cons, hmin, hhead]
        simp only [Formula.tokens_distrib, Formula.modalDepth_distrib, List.length_cons,
          Prod.mk.injEq, and_true]
        omega
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at hlang

theorem kdTokenInfo_getD_at {toks pre suf : List FormulaToken} {ψ : Formula}
    (hlang : ψ.inLang LangMask.LD = true) (hsplit : toks = pre ++ ψ.tokens ++ suf) :
    (kdTokenInfo toks).getD pre.length (1, 0) = (ψ.tokens.length, ψ.modalDepth) := by
  unfold kdTokenInfo
  set lim := toks.length + 1
  have hlim : ψ.tokens.length ≤ lim := by
    have : toks.length = pre.length + ψ.tokens.length + suf.length := by
      rw [hsplit]; simp [Nat.add_assoc]
    omega
  have h1 : kdTokenInfoAux lim toks =
      (kdTokenInfoAux lim toks).take pre.length ++ kdTokenInfoAux lim (ψ.tokens ++ suf) := by
    rw [hsplit, List.append_assoc]
    clear hsplit hlim
    induction pre with
    | nil => simp
    | cons t ts ih =>
      simp only [List.cons_append, List.length_cons, kdTokenInfoAux, List.foldr_cons]
      change kdInfoStep lim t (kdTokenInfoAux lim (ts ++ (ψ.tokens ++ suf))) =
        (kdInfoStep lim t (kdTokenInfoAux lim (ts ++ (ψ.tokens ++ suf)))).take (ts.length + 1) ++
          kdTokenInfoAux lim (ψ.tokens ++ suf)
      have hstep : ∀ (x : ℕ × ℕ) (l : List (ℕ × ℕ)),
          (x :: l).take (ts.length + 1) = x :: l.take ts.length := fun _ _ => rfl
      simp only [kdInfoStep]
      split_ifs <;> rw [hstep, List.cons_append, ← ih]
  rcases kdTokenInfoAux_append_formula hlang hlim suf with ⟨p, heq, hlen, hhead⟩
  have htake_len : ((kdTokenInfoAux lim toks).take pre.length).length = pre.length := by
    rw [List.length_take, kdTokenInfoAux_length, hsplit]
    simp
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htake_len,
    Nat.sub_self, heq]
  cases p with
  | nil => exact absurd hlen.symm (Nat.ne_of_gt (tokens_length_pos ψ))
  | cons hd tl => simpa using hhead

/-! ### Local consistency and modal witness checking -/

/-- Agents required along the edge for a modal challenge token (`[a]` for `K_a`, `G` for `D_G`). -/
@[expose] def kdChallengeAgents (t : FormulaToken) : List ℕ :=
  if t.1 == .know then [t.2.1] else t.2.1 :: t.2.2

/-- Propositional local consistency of a world-type `τ` indexed by `toks`. -/
@[expose] def kdLocalOk (toks : List FormulaToken) (info : List (ℕ × ℕ)) (τ : List Bool) : Bool :=
  (List.range toks.length).all fun i =>
    let t := toks.getD i (.atom, 0, [])
    if t.1 == .atom then
      (List.range toks.length).all fun j =>
        let tj := toks.getD j (.atom, 0, [])
        !(tj.1 == .atom && tj.2.1 == t.2.1) || (τ.getD j false == τ.getD i false)
    else if t.1 == .neg then
      τ.getD i false == !(τ.getD (i + 1) false)
    else if t.1 == .imp then
      let r := i + 1 + (info.getD (i + 1) (1, 0)).1
      τ.getD i false == (!(τ.getD (i + 1) false) || τ.getD r false)
    else true

/-- Whether token index `c` is a valid modal diamond challenge at depth budget `d`. -/
@[expose] def kdValidChallenge (toks : List FormulaToken) (info : List (ℕ × ℕ))
    (d : ℕ) (τ : List Bool) (c : ℕ) : Bool :=
  let t := toks.getD c (.atom, 0, [])
  decide (c < toks.length) && !(τ.getD c false) &&
    decide ((info.getD c (1, 0)).2 ≤ d) &&
    (t.1 == .know || t.1 == .distrib)

/-- Whether world-type `τ'` witnesses falsity of the challenged modal formula `c` while satisfying
every true `K_b` / `D_H` box at `τ` (within depth budget `d`) whose agent set is contained in
`kdChallengeAgents (toks[c])`. -/
@[expose] def kdWitnessOk (toks : List FormulaToken) (info : List (ℕ × ℕ))
    (d : ℕ) (τ : List Bool) (c : ℕ) (τ' : List Bool) : Bool :=
  let req := kdChallengeAgents (toks.getD c (.atom, 0, []))
  !(τ'.getD (c + 1) false) &&
  (List.range toks.length).all fun j =>
    let tj := toks.getD j (.atom, 0, [])
    if τ.getD j false && decide ((info.getD j (1, 0)).2 ≤ d) then
      if tj.1 == .know then !(req.elem tj.2.1) || τ'.getD (j + 1) false
      else if tj.1 == .distrib then
        !((tj.2.1 :: tj.2.2).all fun b => req.elem b) || τ'.getD (j + 1) false
      else true
    else true

/-- Winning predicate of the depth-`d` Halpern–Moses tableau game from world-type `τ`. -/
@[expose] def KDWin (toks : List FormulaToken) (info : List (ℕ × ℕ)) : ℕ → List Bool → Prop
  | 0, _ => True
  | d + 1, τ =>
    ∀ c < toks.length, kdValidChallenge toks info (d + 1) τ c = true →
      ∃ τ' : List Bool, τ'.length = toks.length ∧
        kdLocalOk toks info τ' = true ∧
        kdWitnessOk toks info (d + 1) τ c τ' = true ∧
        KDWin toks info d τ'

/-! ### Soundness and completeness of `KDWin` -/

private structure KDState (toks : List FormulaToken) (info : List (ℕ × ℕ)) where
  rem : ℕ
  lastChal : Option ℕ
  val : List Bool
  hlen : val.length = toks.length
  hloc : kdLocalOk toks info val = true
  hwin : KDWin toks info rem val

private theorem kdState_truth {φ : Formula} (_hlang : φ.inLang LangMask.LD = true) :
    let toks := φ.tokens
    let info := kdTokenInfo toks
    let M : KripkeModel (KDState toks info) :=
      { R := fun b s₁ s₂ => ∃ d c, s₁.rem = d + 1 ∧ s₂.rem = d ∧ s₂.lastChal = some c ∧
          kdValidChallenge toks info (d + 1) s₁.val c = true ∧
          b ∈ kdChallengeAgents (toks.getD c (.atom, 0, [])) ∧
          kdWitnessOk toks info (d + 1) s₁.val c s₂.val = true
        V := fun s p => ∃ i < toks.length,
          (toks.getD i (.atom, 0, [])).1 = .atom ∧
          (toks.getD i (.atom, 0, [])).2.1 = p ∧
          s.val.getD i false = true }
    ∀ (ψ : Formula) (pre suf : List FormulaToken),
      ψ.inLang LangMask.LD = true →
      toks = pre ++ ψ.tokens ++ suf →
      ∀ (s : KDState toks info), ψ.modalDepth ≤ s.rem →
        (KripkeModels M s ψ ↔ s.val.getD pre.length false = true) := by
  intro toks info M ψ
  induction ψ with
  | atom p =>
    intro pre suf _ hsplit s _
    have hlt : pre.length < toks.length := by rw [hsplit]; simp
    have htok : toks.getD pre.length (.atom, 0, []) = (.atom, p, []) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp
    constructor
    · rintro ⟨i, hi, hk, hp, hval⟩
      have hloc := s.hloc
      unfold kdLocalOk at hloc
      rw [List.all_eq_true] at hloc
      have hi_ok := hloc i (List.mem_range.mpr hi)
      simp only [hk, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hi_ok
      have hpre_ok := hi_ok pre.length (List.mem_range.mpr hlt)
      simp only [htok, hp, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        beq_iff_eq] at hpre_ok
      exact hpre_ok.trans hval
    · intro hval
      exact ⟨pre.length, hlt, by rw [htok], by rw [htok], hval⟩
  | neg χ ih =>
    intro pre suf hψ hsplit s hmd
    have hχ : χ.inLang LangMask.LD = true := by simpa using hψ
    have hlt : pre.length < toks.length := by rw [hsplit]; simp
    have htok : toks.getD pre.length (.atom, 0, []) = (.neg, 0, []) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp
    have hsplit' : toks = (pre ++ [(.neg, 0, [])]) ++ χ.tokens ++ suf := by
      simpa [List.append_assoc] using hsplit
    have hloc := s.hloc
    unfold kdLocalOk at hloc
    rw [List.all_eq_true] at hloc
    have hpre_ok := hloc pre.length (List.mem_range.mpr hlt)
    simp only [htok, reduceCtorEq, beq_iff_eq, ↓reduceIte, beq_self_eq_true] at hpre_ok
    have hih := ih (pre ++ [(.neg, 0,
      [])]) suf hχ hsplit' s (by simpa using hmd)
    simp only [List.length_append, List.length_singleton] at hih
    simp only [KripkeModels_neg, hih, hpre_ok, Bool.not_eq_true', Bool.eq_false_iff]
  | imp χ₁ χ₂ ih₁ ih₂ =>
    intro pre suf hψ hsplit s hmd
    have hboth : χ₁.inLang LangMask.LD = true ∧ χ₂.inLang LangMask.LD = true := by
      simpa using hψ
    have hlt : pre.length < toks.length := by rw [hsplit]; simp
    have htok : toks.getD pre.length (.atom, 0, []) = (.imp, 0, []) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp
    have hsplit₁ : toks = (pre ++ [(.imp, 0, [])]) ++ χ₁.tokens ++ (χ₂.tokens ++ suf) := by
      simpa [List.append_assoc] using hsplit
    have hsplit₂ : toks = (pre ++ [(.imp, 0, [])] ++ χ₁.tokens) ++ χ₂.tokens ++ suf := by
      simpa [List.append_assoc] using hsplit
    have hinfo₁ : info.getD (pre.length + 1) (1, 0) = (χ₁.tokens.length, χ₁.modalDepth) := by
      have := kdTokenInfo_getD_at hboth.1 hsplit₁
      simpa [info] using this
    have hloc := s.hloc
    unfold kdLocalOk at hloc
    rw [List.all_eq_true] at hloc
    have hpre_ok := hloc pre.length (List.mem_range.mpr hlt)
    simp only [htok, reduceCtorEq, beq_iff_eq, ↓reduceIte, beq_self_eq_true, hinfo₁] at hpre_ok
    have hmd1 : χ₁.modalDepth ≤ s.rem := by simp at hmd; omega
    have hmd2 : χ₂.modalDepth ≤ s.rem := by simp at hmd; omega
    have h1 := ih₁ (pre ++ [(.imp, 0, [])]) (χ₂.tokens ++ suf) hboth.1 hsplit₁ s hmd1
    have h2 := ih₂ (pre ++ [(.imp, 0, [])] ++ χ₁.tokens) suf hboth.2 hsplit₂ s hmd2
    simp only [List.length_append, List.length_singleton] at h1 h2
    simp only [KripkeModels_imp, h1, h2, hpre_ok, Bool.or_eq_true, Bool.not_eq_true']
    cases s.val.getD (pre.length + 1) false <;> cases s.val.getD (pre.length + 1 +
      χ₁.tokens.length) false <;> simp
  | know a χ ih =>
    intro pre suf hψ hsplit s hmd
    have hχ : χ.inLang LangMask.LD = true := by simpa using hψ
    have hlt : pre.length < toks.length := by rw [hsplit]; simp
    have htok : toks.getD pre.length (.atom, 0, []) = (.know, a, []) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp
    have hsplit' : toks = (pre ++ [(.know, a, [])]) ++ χ.tokens ++ suf := by
      simpa [List.append_assoc] using hsplit
    have hinfo0 : info.getD pre.length (1, 0) =
      ((Formula.know a χ).tokens.length, χ.modalDepth + 1) := by
      simpa [info] using kdTokenInfo_getD_at hψ hsplit
    constructor
    · intro hknow
      by_contra hfalse
      have hvalF : s.val.getD pre.length false = false := Bool.eq_false_iff.mpr hfalse
      cases hd_eq : s.rem with
      | zero => simp [hd_eq] at hmd
      | succ d =>
        have hvc : kdValidChallenge toks info (d + 1) s.val pre.length = true := by
          unfold kdValidChallenge
          simp only [htok, hvalF, hinfo0, Bool.not_false, beq_self_eq_true, Bool.true_or,
            Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hlt, ?_⟩
          simp [hd_eq] at hmd; omega
        have hwin := s.hwin
        rw [hd_eq] at hwin
        rcases hwin pre.length hlt hvc with ⟨τ', hlen', hloc', hwit', hwin'⟩
        let s' : KDState toks info := ⟨d, some pre.length, τ', hlen', hloc', hwin'⟩
        have hr : M.R a s s' := ⟨d, pre.length, hd_eq, rfl, rfl, hvc, by
          rw [kdChallengeAgents, htok]; simp, hwit'⟩
        have hχs' := hknow s' hr
        have hih := ih (pre ++ [(.know, a, [])]) suf hχ hsplit' s' (by
          simp [hd_eq] at hmd; simp [s']; omega)
        simp only [List.length_append, List.length_singleton] at hih
        have htrue := hih.mp hχs'
        unfold kdWitnessOk at hwit'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwit'
        exact Bool.false_ne_true (hwit'.1.symm.trans htrue)
    · intro hval s' hr
      rcases hr with ⟨d, c, hsrem, hs'rem, _, _, hmem, hwit⟩
      have hih := ih (pre ++ [(.know, a, [])]) suf hχ hsplit' s' (by
        simp [hsrem] at hmd; rw [hs'rem]; omega)
      simp only [List.length_append, List.length_singleton] at hih
      rw [hih]
      unfold kdWitnessOk at hwit
      simp only [Bool.and_eq_true, List.all_eq_true] at hwit
      have hj := hwit.2 pre.length (List.mem_range.mpr hlt)
      have hle : χ.modalDepth + 1 ≤ d + 1 := by simp [hsrem] at hmd; omega
      rw [htok, hval, hinfo0] at hj
      simp only [hle, decide_true, and_self, ↓reduceIte, beq_self_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at hj
      exact hj.resolve_left (not_not.mpr hmem)
  | distrib G χ ih =>
    intro pre suf hψ hsplit s hmd
    have hχ : χ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hψ
    have hlt : pre.length < toks.length := by rw [hsplit]; simp
    have htok : toks.getD pre.length (.atom, 0, []) = (.distrib, G.1, G.2) := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp
    have hsplit' : toks = (pre ++ [(.distrib, G.1, G.2)]) ++ χ.tokens ++ suf := by
      simpa [List.append_assoc] using hsplit
    have hinfo0 : info.getD pre.length (1, 0) =
        ((Formula.distrib G χ).tokens.length, χ.modalDepth + 1) := by
      simpa [info] using kdTokenInfo_getD_at hψ hsplit
    constructor
    · intro hdist
      by_contra hfalse
      have hvalF : s.val.getD pre.length false = false := Bool.eq_false_iff.mpr hfalse
      cases hd_eq : s.rem with
      | zero => simp [hd_eq] at hmd
      | succ d =>
        have hvc : kdValidChallenge toks info (d + 1) s.val pre.length = true := by
          unfold kdValidChallenge
          simp only [htok, hvalF, hinfo0, Bool.not_false, beq_self_eq_true, Bool.or_true,
            Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hlt, ?_⟩
          simp [hd_eq] at hmd; omega
        have hwin := s.hwin
        rw [hd_eq] at hwin
        rcases hwin pre.length hlt hvc with ⟨τ', hlen', hloc', hwit', hwin'⟩
        let s' : KDState toks info := ⟨d, some pre.length, τ', hlen', hloc', hwin'⟩
        have hr : ∀ b ∈ G.toList, M.R b s s' := fun b hb =>
          ⟨d, pre.length, hd_eq, rfl, rfl, hvc, by
            rw [kdChallengeAgents, htok]
            simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]; exact hb,
            hwit'⟩
        have hχs' := hdist s' hr
        have hih := ih (pre ++ [(.distrib, G.1, G.2)]) suf hχ hsplit' s' (by
          simp [hd_eq] at hmd; simp [s']; omega)
        simp only [List.length_append, List.length_singleton] at hih
        have htrue := hih.mp hχs'
        unfold kdWitnessOk at hwit'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwit'
        exact Bool.false_ne_true (hwit'.1.symm.trans htrue)
    · intro hval s' hall
      rcases hall G.1 (by simp [AgentGroup.toList_def]) with
        ⟨d, c, hsrem, hs'rem, hchal, _, _, hwit⟩
      have hsub : ∀ b ∈ G.toList, b ∈ kdChallengeAgents (toks.getD c (.atom, 0, [])) := by
        intro b hb
        rcases hall b hb with ⟨_, c', _, _, hchal', _, hmem', _⟩
        have : c' = c := Option.some.inj (hchal'.symm.trans hchal)
        rwa [← this]
      have hih := ih (pre ++ [(.distrib, G.1, G.2)]) suf hχ hsplit' s' (by
        simp [hsrem] at hmd; rw [hs'rem]; omega)
      simp only [List.length_append, List.length_singleton] at hih
      rw [hih]
      unfold kdWitnessOk at hwit
      simp only [Bool.and_eq_true, List.all_eq_true] at hwit
      have hj := hwit.2 pre.length (List.mem_range.mpr hlt)
      have hle : χ.modalDepth + 1 ≤ d + 1 := by simp [hsrem] at hmd; omega
      rw [htok, hval, hinfo0] at hj
      simp only [hle, decide_true, and_self, ↓reduceIte, reduceCtorEq, beq_iff_eq,
        beq_self_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hj
      refine hj.resolve_left ?_
      intro hall_f
      have hall_t : ((G.1 :: G.2).all fun b =>
          (kdChallengeAgents (toks.getD c (.atom, 0, []))).elem b) = true := by
        rw [List.all_eq_true]
        intro b hb
        simp only [List.elem_eq_mem, decide_eq_true_eq]
        exact hsub b (by simpa [AgentGroup.toList_def] using hb)
      exact Bool.false_ne_true (hall_f.symm.trans hall_t)
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    intro _ _ hψ; simp [LangMask.LD_def] at hψ

theorem kdWin_sound {φ : Formula} (hlang : φ.inLang LangMask.LD = true)
    {τ₀ : List Bool} (hlen : τ₀.length = φ.tokens.length)
    (hloc : kdLocalOk φ.tokens (kdTokenInfo φ.tokens) τ₀ = true)
    (h0 : τ₀.getD 0 false = true)
    (hwin : KDWin φ.tokens (kdTokenInfo φ.tokens) φ.modalDepth τ₀) :
    φ ∈ KDnSat := by
  let toks := φ.tokens
  let info := kdTokenInfo toks
  let M : KripkeModel (KDState toks info) :=
    { R := fun b s₁ s₂ => ∃ d c, s₁.rem = d + 1 ∧ s₂.rem = d ∧ s₂.lastChal = some c ∧
        kdValidChallenge toks info (d + 1) s₁.val c = true ∧
        b ∈ kdChallengeAgents (toks.getD c (.atom, 0, [])) ∧
        kdWitnessOk toks info (d + 1) s₁.val c s₂.val = true
      V := fun s p => ∃ i < toks.length,
        (toks.getD i (.atom, 0, [])).1 = .atom ∧
        (toks.getD i (.atom, 0, [])).2.1 = p ∧
        s.val.getD i false = true }
  refine ⟨hlang, KDState toks info, M, ⟨φ.modalDepth, none, τ₀, hlen, hloc, hwin⟩, ?_⟩
  exact (kdState_truth hlang φ [] [] hlang (by simp) ⟨φ.modalDepth, none, τ₀, hlen, hloc, hwin⟩
    (le_refl _)).mpr h0

/-- Locate the unique subformula of `φ` starting at token position `i`. -/
theorem token_subformula {φ : Formula} (hlang : φ.inLang LangMask.LD = true) :
    ∀ (i : ℕ), i < φ.tokens.length →
      ∃ (pre suf : List FormulaToken) (ψ : Formula),
        ψ.inLang LangMask.LD = true ∧
        pre.length = i ∧
        φ.tokens = pre ++ ψ.tokens ++ suf := by
  induction φ with
  | atom p =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact ⟨[], [], .atom p, hlang, rfl, by simp⟩
  | neg ψ ih =>
    intro i hi
    have hψ : ψ.inLang LangMask.LD = true := by simpa using hlang
    cases i with
    | zero => exact ⟨[], [], .neg ψ, hlang, rfl, by simp⟩
    | succ i =>
      rcases ih hψ i (by simpa using hi) with ⟨pre, suf, χ, hχ, hlen, hsp⟩
      exact ⟨(.neg, 0, []) :: pre, suf, χ, hχ, by simp [hlen], by
        simp [hsp, List.append_assoc]⟩
  | imp ψ χ ih₁ ih₂ =>
    intro i hi
    have hboth : ψ.inLang LangMask.LD = true ∧ χ.inLang LangMask.LD = true := by
      simpa using hlang
    cases i with
    | zero => exact ⟨[], [], .imp ψ χ, hlang, rfl, by simp⟩
    | succ i =>
      by_cases hlt : i < ψ.tokens.length
      · rcases ih₁ hboth.1 i hlt with ⟨pre, suf, θ, hθ, hlen, hsp⟩
        exact ⟨(.imp, 0, []) :: pre, suf ++ χ.tokens, θ, hθ, by simp [hlen], by
          simp [hsp, List.append_assoc]⟩
      · have hlt2 : i - ψ.tokens.length < χ.tokens.length := by
          simp at hi; omega
        rcases ih₂ hboth.2 (i - ψ.tokens.length) hlt2 with ⟨pre, suf, θ, hθ, hlen, hsp⟩
        exact ⟨(.imp, 0, []) :: (ψ.tokens ++ pre), suf, θ, hθ, by simp [hlen]; omega, by
          simp [hsp, List.append_assoc]⟩
  | know a ψ ih =>
    intro i hi
    have hψ : ψ.inLang LangMask.LD = true := by simpa using hlang
    cases i with
    | zero => exact ⟨[], [], .know a ψ, hlang, rfl, by simp⟩
    | succ i =>
      rcases ih hψ i (by simpa using hi) with ⟨pre, suf, χ, hχ, hlen, hsp⟩
      exact ⟨(.know, a, []) :: pre, suf, χ, hχ, by simp [hlen], by
        simp [hsp, List.append_assoc]⟩
  | distrib G ψ ih =>
    intro i hi
    have hψ : ψ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hlang
    cases i with
    | zero => exact ⟨[], [], .distrib G ψ, hlang, rfl, by simp⟩
    | succ i =>
      rcases ih hψ i (by simpa using hi) with ⟨pre, suf, χ, hχ, hlen, hsp⟩
      exact ⟨(.distrib, G.1, G.2) :: pre, suf, χ, hχ, by simp [hlen], by
        simp [hsp, List.append_assoc]⟩
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at hlang

private theorem tokens_prefix_unique {ψ₁ ψ₂ : Formula} {suf₁ suf₂ : List FormulaToken}
    (h1 : ψ₁.inLang LangMask.LD = true) (h2 : ψ₂.inLang LangMask.LD = true)
    (heq : ψ₁.tokens ++ suf₁ = ψ₂.tokens ++ suf₂) : ψ₁ = ψ₂ ∧ suf₁ = suf₂ := by
  induction ψ₁ generalizing ψ₂ suf₁ suf₂ with
  | atom p =>
    cases ψ₂ with
    | atom q =>
      simp only [Formula.tokens_atom, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq, true_and, and_true] at heq
      exact ⟨congrArg _ heq.1, heq.2⟩
    | _ => simp at heq
  | neg χ₁ ih =>
    cases ψ₂ with
    | neg χ₂ =>
      simp only [Formula.tokens_neg, List.cons_append, List.cons.injEq, true_and] at heq
      have h := ih (by simpa using h1) (by simpa using h2) heq
      exact ⟨congrArg _ h.1, h.2⟩
    | _ => simp at heq
  | imp a₁ b₁ ih₁ ih₂ =>
    cases ψ₂ with
    | imp a₂ b₂ =>
      simp only [Formula.tokens_imp, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at heq
      have h1' : a₁.inLang LangMask.LD = true ∧ b₁.inLang LangMask.LD = true := by
        simpa using h1
      have h2' : a₂.inLang LangMask.LD = true ∧ b₂.inLang LangMask.LD = true := by
        simpa using h2
      rcases ih₁ h1'.1 h2'.1 heq with ⟨rfl, hrest⟩
      rcases ih₂ h1'.2 h2'.2 hrest with ⟨rfl, hsuf⟩
      exact ⟨rfl, hsuf⟩
    | _ => simp at heq
  | know a₁ χ₁ ih =>
    cases ψ₂ with
    | know a₂ χ₂ =>
      simp only [Formula.tokens_know, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true] at heq
      rcases heq with ⟨rfl, hrest⟩
      have h := ih (by simpa using h1) (by simpa using h2) hrest
      exact ⟨congrArg _ h.1, h.2⟩
    | _ => simp at heq
  | distrib G₁ χ₁ ih =>
    rcases G₁ with ⟨a₁, l₁⟩
    cases ψ₂ with
    | distrib G₂ χ₂ =>
      rcases G₂ with ⟨a₂, l₂⟩
      simp only [Formula.tokens_distrib, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        true_and] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, hrest⟩
      have h := ih (by simpa [LangMask.LD_def] using h1)
        (by simpa [LangMask.LD_def] using h2) hrest
      exact ⟨congrArg _ h.1, h.2⟩
    | _ => simp at heq
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at h1

/-- Truth vector of all token-indexed subformulas of `φ` at world `w` of a Kripke model `M`. -/
@[expose] noncomputable def worldTruthVec {W : Type} (M : KripkeModel W) (φ : Formula) (w : W) :
    List Bool :=
  (List.range φ.tokens.length).map fun i =>
    if h : i < φ.tokens.length then
      if hlang : φ.inLang LangMask.LD = true then
        @decide (KripkeModels M w (token_subformula hlang i h).choose_spec.choose_spec.choose)
          (Classical.propDecidable _)
      else false
    else false

theorem worldTruthVec_getD {W : Type} (M : KripkeModel W) {φ : Formula}
    (hlang : φ.inLang LangMask.LD = true) (w : W) {pre suf : List FormulaToken} {ψ : Formula}
    (hψ : ψ.inLang LangMask.LD = true) (hsplit : φ.tokens = pre ++ ψ.tokens ++ suf) :
    (worldTruthVec M φ w).getD pre.length false = true ↔ KripkeModels M w ψ := by
  classical
  have hlt : pre.length < φ.tokens.length := by
    rw [hsplit]; simp only [List.length_append]
    have := tokens_length_pos ψ; omega
  have hspec := (token_subformula hlang pre.length hlt).choose_spec.choose_spec.choose_spec
  set pre' := (token_subformula hlang pre.length hlt).choose
  set suf' := (token_subformula hlang pre.length hlt).choose_spec.choose
  set ψ' := (token_subformula hlang pre.length hlt).choose_spec.choose_spec.choose
  have hdrop : ψ.tokens ++ suf = ψ'.tokens ++ suf' := by
    have h1 : φ.tokens.drop pre.length = ψ.tokens ++ suf := by
      rw [hsplit, List.append_assoc, List.drop_left]
    have h2 : φ.tokens.drop pre.length = ψ'.tokens ++ suf' := by
      have hlen : pre'.length = pre.length := hspec.2.1
      rw [← hlen, hspec.2.2, List.append_assoc, List.drop_left]
    exact h1.symm.trans h2
  have hψeq : ψ = ψ' := (tokens_prefix_unique hψ hspec.1 hdrop).1
  simp only [worldTruthVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some, hlt, ↓reduceDIte, hlang,
    decide_eq_true_eq]
  change KripkeModels M w ψ' ↔ KripkeModels M w ψ
  rw [hψeq]

theorem worldTruthVec_localOk {W : Type} (M : KripkeModel W) {φ : Formula}
    (hlang : φ.inLang LangMask.LD = true) (w : W) :
    kdLocalOk φ.tokens (kdTokenInfo φ.tokens) (worldTruthVec M φ w) = true := by
  unfold kdLocalOk
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rcases token_subformula hlang i hi with ⟨pre, suf, ψ, hψ, hlen, hsp⟩
  subst hlen
  have htok : φ.tokens.getD pre.length (.atom, 0, []) = ψ.tokens.headD (.atom, 0, []) := by
    rw [hsp, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (le_refl _), Nat.sub_self]
    cases h : ψ.tokens with
    | nil => exact absurd (congrArg List.length h) (Nat.ne_of_gt (tokens_length_pos ψ))
    | cons t ts => simp
  dsimp only
  rw [htok]
  cases ψ with
  | atom p =>
    simp only [Formula.tokens_atom, List.headD_cons, beq_self_eq_true, ↓reduceIte, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rcases token_subformula hlang j hj with ⟨pre', suf', χ, hχ, hlen', hsp'⟩
    subst hlen'
    have htok' : φ.tokens.getD pre'.length (.atom, 0, []) = χ.tokens.headD (.atom, 0, []) := by
      rw [hsp', List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      cases h : χ.tokens with
      | nil => exact absurd (congrArg List.length h) (Nat.ne_of_gt (tokens_length_pos χ))
      | cons t ts => simp
    rw [htok']
    cases χ with
    | atom q =>
      simp only [Formula.tokens_atom, List.headD_cons, beq_self_eq_true, Bool.true_and,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      by_cases hpq : q = p
      · subst hpq; right
        have h1 := worldTruthVec_getD M hlang w hψ hsp
        have h2 := worldTruthVec_getD M hlang w hχ hsp'
        exact Bool.eq_iff_iff.mpr (h2.trans h1.symm)
      · left; exact Bool.eq_false_iff.mpr (by simp [hpq])
    | _ => simp
  | neg χ =>
    have hχ : χ.inLang LangMask.LD = true := by simpa using hψ
    have hsp' : φ.tokens = (pre ++ [(.neg, 0, [])]) ++ χ.tokens ++ suf := by
      simpa [List.append_assoc] using hsp
    have h1 := worldTruthVec_getD M hlang w hψ hsp
    have h2 := worldTruthVec_getD M hlang w hχ hsp'
    simp only [List.length_append, List.length_singleton] at h2
    simp only [Formula.tokens_neg, List.headD_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte,
      beq_self_eq_true]
    exact Bool.eq_iff_iff.mpr (by
      rw [h1, KripkeModels_neg, Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr h2.symm)
  | imp χ₁ χ₂ =>
    have hboth : χ₁.inLang LangMask.LD = true ∧ χ₂.inLang LangMask.LD = true := by
      simpa using hψ
    have hsp₁ : φ.tokens = (pre ++ [(.imp, 0, [])]) ++ χ₁.tokens ++ (χ₂.tokens ++ suf) := by
      simpa [List.append_assoc] using hsp
    have hsp₂ : φ.tokens = (pre ++ [(.imp, 0, [])] ++ χ₁.tokens) ++ χ₂.tokens ++ suf := by
      simpa [List.append_assoc] using hsp
    have hinfo₁ : (kdTokenInfo φ.tokens).getD (pre.length + 1) (1, 0) =
        (χ₁.tokens.length, χ₁.modalDepth) := by
      simpa using kdTokenInfo_getD_at hboth.1 hsp₁
    have h0 := worldTruthVec_getD M hlang w hψ hsp
    have h1 := worldTruthVec_getD M hlang w hboth.1 hsp₁
    have h2 := worldTruthVec_getD M hlang w hboth.2 hsp₂
    simp only [List.length_append, List.length_singleton] at h1 h2
    simp only [Formula.tokens_imp, List.headD_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte,
      beq_self_eq_true, hinfo₁]
    exact Bool.eq_iff_iff.mpr (by
      simp only [h0, KripkeModels_imp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        ← h1, ← h2]
      tauto)
  | know _ _ => simp
  | distrib _ _ => simp
  | common _ _ | every _ _ | field _ _ | upskill _ _ _ | downskill _ _ _ | reskill _ _ _
  | learn _ _ _ | boxPlus _ _ | boxMinus _ _ | boxReskill _ _ | univ _ =>
    simp [LangMask.LD_def] at hψ

theorem kdWin_complete {W : Type} (M : KripkeModel W) {φ : Formula}
    (hlang : φ.inLang LangMask.LD = true) :
    ∀ (d : ℕ) (w : W), KDWin φ.tokens (kdTokenInfo φ.tokens) d (worldTruthVec M φ w) := by
  intro d
  induction d with
  | zero => intro _; trivial
  | succ d ih =>
    intro w c hc hvc
    rcases token_subformula hlang c hc with ⟨pre, suf, ψ, hψ, hlen, hsp⟩
    subst hlen
    have htok : φ.tokens.getD pre.length (.atom, 0, []) = ψ.tokens.headD (.atom, 0, []) := by
      rw [hsp, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      cases h : ψ.tokens with
      | nil => exact absurd (congrArg List.length h) (Nat.ne_of_gt (tokens_length_pos ψ))
      | cons t ts => simp
    have hfalse : ¬ KripkeModels M w ψ := by
      unfold kdValidChallenge at hvc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvc
      intro hm
      exact Bool.false_ne_true (hvc.1.1.2.symm.trans ((worldTruthVec_getD M hlang w hψ hsp).mpr hm))
    obtain ⟨u, hreq, hnu⟩ : ∃ u : W,
        (∀ b ∈ kdChallengeAgents (φ.tokens.getD pre.length (.atom, 0, [])), M.R b w u) ∧
        (worldTruthVec M φ u).getD (pre.length + 1) false = false := by
      cases ψ with
      | know a χ =>
        have hχ : χ.inLang LangMask.LD = true := by simpa using hψ
        have hsp' : φ.tokens = (pre ++ [(.know, a, [])]) ++ χ.tokens ++ suf := by
          simpa [List.append_assoc] using hsp
        simp only [KripkeModels_know, not_forall] at hfalse
        rcases hfalse with ⟨u, hru, hnu⟩
        refine ⟨u, ?_, Bool.eq_false_iff.mpr fun ht => hnu ?_⟩
        · intro b hb; rw [kdChallengeAgents, htok] at hb
          simp only [Formula.tokens_know, List.headD_cons, beq_self_eq_true, ↓reduceIte,
            List.mem_singleton] at hb
          subst hb; exact hru
        · have := worldTruthVec_getD M hlang u hχ hsp'
          simp only [List.length_append, List.length_singleton] at this
          exact this.mp ht
      | distrib G χ =>
        have hχ : χ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hψ
        have hsp' : φ.tokens = (pre ++ [(.distrib, G.1, G.2)]) ++ χ.tokens ++ suf := by
          simpa [List.append_assoc] using hsp
        simp only [KripkeModels_distrib, not_forall] at hfalse
        rcases hfalse with ⟨u, hru, hnu⟩
        refine ⟨u, ?_, Bool.eq_false_iff.mpr fun ht => hnu ?_⟩
        · intro b hb; rw [kdChallengeAgents, htok] at hb
          simp only [Formula.tokens_distrib, List.headD_cons, reduceCtorEq, beq_iff_eq,
            ↓reduceIte] at hb
          exact hru b (by simpa [AgentGroup.toList_def] using hb)
        · have := worldTruthVec_getD M hlang u hχ hsp'
          simp only [List.length_append, List.length_singleton] at this
          exact this.mp ht
      | _ =>
        unfold kdValidChallenge at hvc
        rw [htok] at hvc
        simp at hvc
    refine ⟨worldTruthVec M φ u, by simp [worldTruthVec], worldTruthVec_localOk M hlang u, ?_, ih u⟩
    unfold kdWitnessOk
    simp only [hnu, Bool.not_false, Bool.true_and, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rcases token_subformula hlang j hj with ⟨pre', suf', θ, hθ, hlen', hsp'⟩
    subst hlen'
    have htok' : φ.tokens.getD pre'.length (.atom, 0, []) = θ.tokens.headD (.atom, 0, []) := by
      rw [hsp', List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      cases h : θ.tokens with
      | nil => exact absurd (congrArg List.length h) (Nat.ne_of_gt (tokens_length_pos θ))
      | cons t ts => simp
    rw [htok']
    by_cases hcond : ((worldTruthVec M φ w).getD pre'.length false &&
        decide (((kdTokenInfo φ.tokens).getD pre'.length (1, 0)).2 ≤ d + 1)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true] at hcond
      have hmodθ := (worldTruthVec_getD M hlang w hθ hsp').mp hcond.1
      cases θ with
      | know b χ =>
        have hχ : χ.inLang LangMask.LD = true := by simpa using hθ
        have hsp'' : φ.tokens = (pre' ++ [(.know, b, [])]) ++ χ.tokens ++ suf' := by
          simpa [List.append_assoc] using hsp'
        simp only [Formula.tokens_know, List.headD_cons, beq_self_eq_true, ↓reduceIte,
          Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not]
        by_cases hmem : b ∈ kdChallengeAgents (φ.tokens.getD pre.length (.atom, 0, []))
        · right
          have hget := worldTruthVec_getD M hlang u hχ hsp''
          simp only [List.length_append, List.length_singleton] at hget
          exact hget.mpr (hmodθ u (hreq b hmem))
        · exact Or.inl hmem
      | distrib H χ =>
        have hχ : χ.inLang LangMask.LD = true := by simpa [LangMask.LD_def] using hθ
        have hsp'' : φ.tokens = (pre' ++ [(.distrib, H.1, H.2)]) ++ χ.tokens ++ suf' := by
          simpa [List.append_assoc] using hsp'
        simp only [Formula.tokens_distrib, List.headD_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte,
          beq_self_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        by_cases hsub : ∀ b ∈ H.1 :: H.2, b ∈ kdChallengeAgents (φ.tokens.getD pre.length (.atom, 0,
          []))
        · right
          have hget := worldTruthVec_getD M hlang u hχ hsp''
          simp only [List.length_append, List.length_singleton] at hget
          exact hget.mpr (hmodθ u fun b hb =>
            hreq b (hsub b (by simpa [AgentGroup.toList_def] using hb)))
        · left
          refine Bool.eq_false_iff.mpr fun hall => hsub fun b hb => ?_
          rw [List.all_eq_true] at hall
          simpa [List.elem_eq_mem] using hall b hb
      | _ => simp
    · have hcf : ((worldTruthVec M φ w).getD pre'.length false &&
          decide (((kdTokenInfo φ.tokens).getD pre'.length (1, 0)).2 ≤ d + 1)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]

/-! ### Alternating game verifier and `KDnSat ∈ PSPACE` -/

/-- Suffix check for `k` remaining rounds starting from world-type `τ` and transcript `z`. -/
@[expose] def kdSuffixCheck (toks : List FormulaToken) (info : List (ℕ × ℕ)) (k : ℕ)
    (τ : List Bool) (z : List Bool) : Bool :=
  let L := toks.length
  let tau := fun r => if r == 0 then τ else playerBits true L (z.drop (2 * ((2 * r - 1) * L)))
  let chal := fun r => (playerBits false L (z.drop (4 * r * L))).idxOf true
  (List.range k).all fun r =>
    !((List.range r).all fun s => kdValidChallenge toks info (k - s) (tau s) (chal s)) ||
    !(kdValidChallenge toks info (k - r) (tau r) (chal r)) ||
    (kdLocalOk toks info (tau (r + 1)) &&
      kdWitnessOk toks info (k - r) (tau r) (chal r) (tau (r + 1)))

/-- Polynomial-time alternating game verifier for `K^D_n` satisfiability. -/
@[expose] def kdVerifier (p : Formula × List Bool) : Bool :=
  let φ := p.1
  let z := p.2
  let toks := φ.tokens
  let L := toks.length
  let info := kdTokenInfo toks
  let D := (info.headD (1, 0)).2
  let τ₀ := playerBits true L z
  φ.inLang LangMask.LD &&
  kdLocalOk toks info τ₀ && τ₀.getD 0 false &&
  kdSuffixCheck toks info D τ₀ (z.drop (2 * L))

private theorem list_all_eq_of_eq {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem kdSuffixCheck_take (toks : List FormulaToken) (info : List (ℕ × ℕ))
    (k : ℕ) (τ z : List Bool) :
    kdSuffixCheck toks info k τ (z.take (2 * (2 * k * toks.length))) =
      kdSuffixCheck toks info k τ z := by
  unfold kdSuffixCheck
  dsimp only
  refine list_all_eq_of_eq fun r hr => ?_
  rw [List.mem_range] at hr
  have hdrop_pb : ∀ (pl : Bool) (off : ℕ), off + 2 * toks.length ≤ 2 * (2 * k * toks.length) →
      playerBits pl toks.length ((z.take (2 * (2 * k * toks.length))).drop off) =
        playerBits pl toks.length (z.drop off) := by
    intro pl off hoff
    simp only [playerBits_def]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take_of_lt
      (by split_ifs <;> omega : off + (if pl = true then 2 * i else 2 * i + 1) <
        2 * (2 * k * toks.length))]
  have h1 : ∀ s ≤ r + 1,
      (if s == 0 then τ else playerBits true toks.length
        ((z.take (2 * (2 * k * toks.length))).drop (2 * ((2 * s - 1) * toks.length)))) =
      (if s == 0 then τ else playerBits true toks.length
        (z.drop (2 * ((2 * s - 1) * toks.length)))) := by
    intro s hs
    split_ifs with h0
    · rfl
    · have hspos : 1 ≤ s := by
        cases s with | zero => simp at h0 | succ _ => omega
      exact hdrop_pb true (2 * ((2 * s - 1) * toks.length)) (by
        have : 2 * s - 1 + 1 ≤ 2 * k := by omega
        nlinarith)
  have h2 : ∀ s ≤ r,
      (playerBits false toks.length
        ((z.take (2 * (2 * k * toks.length))).drop (4 * s * toks.length))).idxOf true =
      (playerBits false toks.length (z.drop (4 * s * toks.length))).idxOf true := by
    intro s hs
    congr 1
    exact hdrop_pb false (4 * s * toks.length) (by nlinarith)
  have hall : ((List.range r).all fun s => kdValidChallenge toks info (k - s)
        (if s == 0 then τ else playerBits true toks.length
          ((z.take (2 * (2 * k * toks.length))).drop (2 * ((2 * s - 1) * toks.length))))
        ((playerBits false toks.length
          ((z.take (2 * (2 * k * toks.length))).drop (4 * s * toks.length))).idxOf true)) =
      ((List.range r).all fun s => kdValidChallenge toks info (k - s)
        (if s == 0 then τ else playerBits true toks.length
          (z.drop (2 * ((2 * s - 1) * toks.length))))
        ((playerBits false toks.length (z.drop (4 * s * toks.length))).idxOf true)) := by
    refine list_all_eq_of_eq fun s hs => ?_
    rw [List.mem_range] at hs
    rw [h1 s (by omega), h2 s (by omega)]
  rw [hall, h1 r (by omega), h2 r (le_refl _), h1 (r + 1) (le_refl _)]

theorem alternation_kdSuffixCheck (toks : List FormulaToken) (info : List (ℕ × ℕ)) :
    ∀ (k : ℕ) (τ : List Bool),
      Alternation true (List.replicate (2 * (2 * k * toks.length)) 1)
        (fun z => kdSuffixCheck toks info k τ z = true) ↔
      KDWin toks info k τ := by
  intro k
  induction k with
  | zero =>
    intro τ; simp [kdSuffixCheck, KDWin]
  | succ k ih =>
    intro τ
    set L := toks.length
    have hsplit1 : 2 * (k + 1) * L = L + (L + 2 * k * L) := by ring
    rw [hsplit1]
    have hstep : ∀ z : List Bool,
        kdSuffixCheck toks info (k + 1) τ z =
          let c := (playerBits false L (z.take (2 * L))).idxOf true
          let z' := z.drop (2 * L)
          let τ' := playerBits true L (z'.take (2 * L))
          let z'' := z'.drop (2 * L)
          if kdValidChallenge toks info (k + 1) τ c then
            kdLocalOk toks info τ' && kdWitnessOk toks info (k + 1) τ c τ' &&
              kdSuffixCheck toks info k τ' z''
          else true := by
      intro z
      have hpb_take : ∀ pl (v : List Bool),
          playerBits pl L (v.take (2 * L)) = playerBits pl L v := by
        intro pl v; simp only [playerBits_def]
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt
          (by split_ifs <;> omega : (if pl = true then 2 * i else 2 * i + 1) < 2 * L)]
      unfold kdSuffixCheck
      dsimp only
      rw [List.range_succ_eq_map, List.all_cons]
      have h0L : 4 * 0 * L = 0 := by omega
      have h1L : 2 * ((2 * (0 + 1) - 1) * L) = 2 * L := by omega
      simp only [show toks.length = L from rfl, List.range_zero, List.all_nil, Bool.not_true,
        Bool.false_or, Nat.sub_zero, beq_self_eq_true, ↓reduceIte, h0L, List.drop_zero,
        show (0 + 1 == 0) = false from rfl, Bool.false_eq_true, h1L, hpb_take]
      cases hc : kdValidChallenge toks info (k + 1) τ ((playerBits false L z).idxOf true) with
      | false =>
        simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          List.all_map, List.all_eq_true, Function.comp_apply]
        intro r _
        have h0 : ((List.range (r + 1)).all fun s =>
            kdValidChallenge toks info (k + 1 - s)
              (if s == 0 then τ else playerBits true L (z.drop (2 * ((2 * s - 1) * L))))
              ((playerBits false L (z.drop (4 * s * L))).idxOf true)) = false := by
          rw [List.range_succ_eq_map, List.all_cons]
          simp [hc]
        simp only [h0, Bool.not_false, Bool.true_or]
      | true =>
        simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
        congr 1
        rw [List.all_map]
        refine list_all_eq_of_eq fun r _ => ?_
        have htau : ∀ s : ℕ,
            (if s + 1 == 0 then τ else playerBits true L (z.drop (2 * ((2 * (s + 1) - 1) * L)))) =
            (if s == 0 then playerBits true L (z.drop (2 * L))
              else playerBits true L
                (((z.drop (2 * L)).drop (2 * L)).drop (2 * ((2 * s - 1) * L)))) := by
          intro s
          cases s with
          | zero => simp
          | succ s =>
            simp only [show (s + 1 + 1 == 0) = false from rfl, show (s + 1 == 0) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.drop_drop]
            congr 2
            have h1 : 2 * (s + 1 + 1) - 1 = (2 * (s + 1) - 1) + 2 := by omega
            rw [h1]; ring
        have hchal : ∀ s : ℕ,
            (playerBits false L (z.drop (4 * (s + 1) * L))).idxOf true =
            (playerBits false L (((z.drop (2 * L)).drop (2 * L)).drop (4 * s * L))).idxOf true := by
          intro s; simp only [List.drop_drop]; congr 3; ring
        have hpref : ((List.range (r + 1)).all fun s =>
            kdValidChallenge toks info (k + 1 - s)
              (if s == 0 then τ else playerBits true L (z.drop (2 * ((2 * s - 1) * L))))
              ((playerBits false L (z.drop (4 * s * L))).idxOf true)) =
            ((List.range r).all fun s =>
            kdValidChallenge toks info (k - s)
              (if s == 0 then playerBits true L (z.drop (2 * L))
                else playerBits true L
                  (((z.drop (2 * L)).drop (2 * L)).drop (2 * ((2 * s - 1) * L))))
              ((playerBits false L
                (((z.drop (2 * L)).drop (2 * L)).drop (4 * s * L))).idxOf true)) := by
          rw [List.range_succ_eq_map, List.all_cons]
          simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, Nat.zero_mul,
            List.drop_zero, hc, Bool.true_and, List.all_map]
          refine list_all_eq_of_eq fun s _ => ?_
          simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right,
            htau s, hchal s]
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right, hpref, htau r,
          hchal r, htau (r + 1)]
    simp_rw [hstep]
    rw [alternation_take_split (k := L) (m := L + 2 * k * L)
      (P := fun chunk z' =>
        (if kdValidChallenge toks info (k + 1) τ ((playerBits false L chunk).idxOf true) then
          kdLocalOk toks info (playerBits true L (z'.take (2 * L))) &&
          kdWitnessOk toks info (k + 1) τ ((playerBits false L chunk).idxOf true)
            (playerBits true L (z'.take (2 * L))) &&
          kdSuffixCheck toks info k (playerBits true L (z'.take (2 * L))) (z'.drop (2 * L))
        else true) = true)]
    rw [alternation_playerBits_false (k := L) (R := L) (le_refl _)
      (P := fun bs => Alternation true (List.replicate (2 * (L + 2 * k * L)) 1)
        (fun z' =>
          (if kdValidChallenge toks info (k + 1) τ (bs.idxOf true) then
            kdLocalOk toks info (playerBits true L (z'.take (2 * L))) &&
            kdWitnessOk toks info (k + 1) τ (bs.idxOf true)
              (playerBits true L (z'.take (2 * L))) &&
            kdSuffixCheck toks info k (playerBits true L (z'.take (2 * L))) (z'.drop (2 * L))
          else true) = true))]
    have hsplit2 : ∀ bs : List Bool,
        Alternation true (List.replicate (2 * (L + 2 * k * L)) 1)
          (fun z' =>
            (if kdValidChallenge toks info (k + 1) τ (bs.idxOf true) then
              kdLocalOk toks info (playerBits true L (z'.take (2 * L))) &&
              kdWitnessOk toks info (k + 1) τ (bs.idxOf true)
                (playerBits true L (z'.take (2 * L))) &&
              kdSuffixCheck toks info k (playerBits true L (z'.take (2 * L))) (z'.drop (2 * L))
            else true) = true) ↔
        (kdValidChallenge toks info (k + 1) τ (bs.idxOf true) = true →
          ∃ τ' : List Bool, τ'.length = L ∧
            kdLocalOk toks info τ' = true ∧
            kdWitnessOk toks info (k + 1) τ (bs.idxOf true) τ' = true ∧
            KDWin toks info k τ') := by
      intro bs
      cases hvc : kdValidChallenge toks info (k + 1) τ (bs.idxOf true) with
      | false => simp [alternation_const]
      | true =>
        simp only [↓reduceIte, true_implies]
        rw [alternation_take_split (k := L) (m := 2 * k * L)
          (P := fun chunk z'' =>
            (kdLocalOk toks info (playerBits true L chunk) &&
              kdWitnessOk toks info (k + 1) τ (bs.idxOf true) (playerBits true L chunk) &&
              kdSuffixCheck toks info k (playerBits true L chunk) z'') = true)]
        rw [alternation_playerBits_true (k := L) (R := L) (le_refl _)
          (P := fun τ' => Alternation true (List.replicate (2 * (2 * k * L)) 1)
            (fun z'' =>
              (kdLocalOk toks info τ' &&
                kdWitnessOk toks info (k + 1) τ (bs.idxOf true) τ' &&
                kdSuffixCheck toks info k τ' z'') = true))]
        refine exists_congr fun τ' => and_congr_right fun _ => ?_
        cases hok : kdLocalOk toks info τ' &&
            kdWitnessOk toks info (k + 1) τ (bs.idxOf true) τ' with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, alternation_const, false_iff, not_and]
          intro h1 h2; rw [h1, h2] at hok; simp at hok
        | true =>
          simp only [Bool.and_eq_true] at hok
          simp only [Bool.true_and, hok.1, hok.2, true_and]
          exact ih τ'
    simp_rw [hsplit2]
    change _ ↔
      (∀ c < L, kdValidChallenge toks info (k + 1) τ c = true →
        ∃ τ' : List Bool, τ'.length = L ∧ kdLocalOk toks info τ' = true ∧
          kdWitnessOk toks info (k + 1) τ c τ' = true ∧ KDWin toks info k τ')
    constructor
    · intro h c hc hvc
      let bs : List Bool := List.replicate c false ++ [true] ++ List.replicate (L - 1 - c) false
      have hblen : bs.length = L := by simp [bs]; omega
      have hidx : bs.idxOf true = c := by
        have h1 : ∀ n (l : List Bool), (List.replicate n false ++ true :: l).idxOf true = n := by
          intro n
          induction n with
          | zero => intro l; simp
          | succ n ihn => intro l; simp [List.replicate_succ, ihn]
        simpa [bs, List.append_assoc] using h1 c (List.replicate (L - 1 - c) false)
      have := h bs hblen
      rw [hidx] at this
      exact this hvc
    · intro h bs hblen hvc
      have hlt : bs.idxOf true < L := by
        unfold kdValidChallenge at hvc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
        exact hvc.1.1.1
      exact h (bs.idxOf true) hlt hvc

end KDnTableau

/-! ### Public equation API -/

section SatKDnAPI

theorem kdTokenInfoAux_def (lim : ℕ) (toks : List FormulaToken) :
    kdTokenInfoAux lim toks = toks.foldr (kdInfoStep lim) [] := rfl
theorem kdTokenInfo_def (toks : List FormulaToken) :
    kdTokenInfo toks = kdTokenInfoAux (toks.length + 1) toks := rfl
theorem kdChallengeAgents_def (t : FormulaToken) :
    kdChallengeAgents t = if t.1 == .know then [t.2.1] else t.2.1 :: t.2.2 := rfl
theorem kdValidChallenge_def (toks : List FormulaToken) (info : List (ℕ × ℕ))
    (d : ℕ) (τ : List Bool) (c : ℕ) :
    kdValidChallenge toks info d τ c =
      let t := toks.getD c (.atom, 0, [])
      (decide (c < toks.length) && !(τ.getD c false) &&
        decide ((info.getD c (1, 0)).2 ≤ d) && (t.1 == .know || t.1 == .distrib)) := rfl

theorem kdInfoStep_def (lim : ℕ) (t : FormulaToken) (acc : List (ℕ × ℕ)) :
    kdInfoStep lim t acc =
      if t.1 == .atom then (1, 0) :: acc
      else if t.1 == .neg then
        let c := acc.headD (1, 0)
        (min (1 + c.1) lim, c.2) :: acc
      else if t.1 == .imp then
        let c1 := acc.headD (1, 0)
        let c2 := acc.getD c1.1 (1, 0)
        (min (1 + c1.1 + c2.1) lim, max c1.2 c2.2) :: acc
      else
        let c := acc.headD (1, 0)
        (min (1 + c.1) lim, c.2 + 1) :: acc := rfl
theorem kdVerifier_def (p : Formula × List Bool) :
    kdVerifier p =
      let φ := p.1
      let z := p.2
      let toks := φ.tokens
      let L := toks.length
      let info := kdTokenInfo toks
      let D := (info.headD (1, 0)).2
      let τ₀ := playerBits true L z
      (φ.inLang LangMask.LD &&
        kdLocalOk toks info τ₀ && τ₀.getD 0 false &&
        kdSuffixCheck toks info D τ₀ (z.drop (2 * L))) := rfl
theorem worldTruthVec_length {W : Type} (M : KripkeModel W) (φ : Formula) (w : W) :
    (worldTruthVec M φ w).length = φ.tokens.length := by
  simp [worldTruthVec]

end SatKDnAPI

end Papers.arxiv_2504_01733
