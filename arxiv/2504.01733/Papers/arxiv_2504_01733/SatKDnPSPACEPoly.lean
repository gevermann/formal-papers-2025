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

public import Papers.arxiv_2504_01733.SatKDnPSPACE

import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Polynomial-Time Verifier & Unconditional `PSPACE` Upper Bound for `K^D_n` Satisfiability

This module proves `computableInPolyTime_kdVerifier` and the unconditional `PSPACE` upper bound
`KDnSat_mem_PSPACE : KDnSat ∈ PSPACE encFormula` for the alternating tableau game defined in
`SatKDnPSPACE.lean`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing.MultiTapeTM

section KDnPoly

private abbrev KDInfoEnc := encList (encPair encUnary encUnary)

@[fun_prop]
private theorem computableInPolyTime_min_unary {α : Type} {encA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encA encUnary :=
  ComputableInPolyTime.of_enc_eq
    (f := fun x => if decide (f x ≤ g x) then f x else g x)
    (by polytime) (fun x => congrArg encUnary (by simp [Nat.min_def]))

@[fun_prop]
private theorem computableInPolyTime_max_unary {α : Type} {encA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encA encUnary :=
  ComputableInPolyTime.of_enc_eq
    (f := fun x => if decide (f x ≤ g x) then g x else f x)
    (by polytime) (fun x => congrArg encUnary (by simp [Nat.max_def]))

@[fun_prop]
private theorem computableInPolyTime_kdInfoStep :
    ComputableInPolyTime (fun p : ℕ × FormulaToken × List (ℕ × ℕ) => kdInfoStep p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encFormulaToken KDInfoEnc)) KDInfoEnc := by
  let P := ℕ × FormulaToken × List (ℕ × ℕ)
  let encP := encPair encUnary (encPair encFormulaToken KDInfoEnc)
  have hlim : ComputableInPolyTime (fun p : P => p.1) encP encUnary :=
    ComputableInPolyTime.fst encUnary _
  have hacc : ComputableInPolyTime (fun p : P => p.2.2) encP KDInfoEnc :=
    (ComputableInPolyTime.snd encFormulaToken KDInfoEnc).comp (ComputableInPolyTime.snd encUnary _)
  have htk : ComputableInPolyTime (fun p : P => p.2.1.1) encP encFormulaKind :=
    (ComputableInPolyTime.fst encFormulaKind _).comp
      ((ComputableInPolyTime.fst encFormulaToken KDInfoEnc).comp
        (ComputableInPolyTime.snd encUnary _))
  have hcA : ComputableInPolyTime (fun p : P => p.2.1.1 == FormulaKind.atom) encP encBool :=
    ComputableInPolyTime.beq htk (ComputableInPolyTime.const FormulaKind.atom)
  have hcN : ComputableInPolyTime (fun p : P => p.2.1.1 == FormulaKind.neg) encP encBool :=
    ComputableInPolyTime.beq htk (ComputableInPolyTime.const FormulaKind.neg)
  have hcI : ComputableInPolyTime (fun p : P => p.2.1.1 == FormulaKind.imp) encP encBool :=
    ComputableInPolyTime.beq htk (ComputableInPolyTime.const FormulaKind.imp)
  have hhd : ComputableInPolyTime (fun p : P => p.2.2.headD (1, 0)) encP
      (encPair encUnary encUnary) :=
    ComputableInPolyTime.listHeadDWithInput hacc (ComputableInPolyTime.const (1, 0))
  have hc2 : ComputableInPolyTime (fun p : P => p.2.2.getD (p.2.2.headD (1, 0)).1 (1, 0)) encP
      (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hacc
      ((ComputableInPolyTime.fst encUnary encUnary).comp hhd) (1, 0)
  have hbA :=
    (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      ((ComputableInPolyTime.const (1, 0)).prod hacc)
  have hadd1 : ComputableInPolyTime (fun n : ℕ => 1 + n) encUnary encUnary := by polytime
  have hadd2 : ComputableInPolyTime (fun q : ℕ × ℕ => 1 + q.1 + q.2)
      (encPair encUnary encUnary) encUnary := by polytime
  have hsucc : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by polytime
  have hbN :=
    let hf1 := computableInPolyTime_min_unary
      (hadd1.comp ((ComputableInPolyTime.fst encUnary encUnary).comp hhd)) hlim
    let hf2 := (ComputableInPolyTime.snd encUnary encUnary).comp hhd
    (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp ((hf1.prod hf2).prod hacc)
  have hbI :=
    let h1 := (ComputableInPolyTime.fst encUnary encUnary).comp hhd
    let h2 := (ComputableInPolyTime.fst encUnary encUnary).comp hc2
    let hd1 := (ComputableInPolyTime.snd encUnary encUnary).comp hhd
    let hd2 := (ComputableInPolyTime.snd encUnary encUnary).comp hc2
    let hsum := hadd2.comp (h1.prod h2)
    (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      (((computableInPolyTime_min_unary hsum hlim).prod
        (computableInPolyTime_max_unary hd1 hd2)).prod hacc)
  have hbM :=
    let hf1 := computableInPolyTime_min_unary
      (hadd1.comp ((ComputableInPolyTime.fst encUnary encUnary).comp hhd)) hlim
    let hf2 := hsucc.comp ((ComputableInPolyTime.snd encUnary encUnary).comp hhd)
    (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp ((hf1.prod hf2).prod hacc)
  exact ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.ite hcA hbA
      (ComputableInPolyTime.ite hcN hbN (ComputableInPolyTime.ite hcI hbI hbM)))
    (fun p => congrArg KDInfoEnc (by simp [kdInfoStep_def]))

private theorem kdTokenInfoAux_bound (lim : ℕ) (ts : List FormulaToken) :
    ∀ c ∈ kdTokenInfoAux lim ts, c.1 ≤ max 1 lim ∧ c.2 ≤ ts.length := by
  induction ts with
  | nil => intro c hc; simp [kdTokenInfoAux_def] at hc
  | cons t ts ih =>
    intro c hc
    simp only [kdTokenInfoAux_def, List.foldr_cons, kdInfoStep_def] at hc
    have hhd : ((kdTokenInfoAux lim ts).headD (1, 0)).2 ≤ ts.length := by
      cases h : kdTokenInfoAux lim ts with
      | nil => simp
      | cons a as =>
        simp only [List.headD_cons]
        exact (ih a (h ▸ List.mem_cons_self ..)).2
    have hget : ∀ k, ((kdTokenInfoAux lim ts).getD k (1, 0)).2 ≤ ts.length := by
      intro k
      rw [List.getD_eq_getElem?_getD]
      cases h : (kdTokenInfoAux lim ts)[k]? with
      | none => simp
      | some a =>
        simp only [Option.getD_some]
        exact (ih a (List.mem_of_getElem? h)).2
    split_ifs at hc <;> simp only [List.mem_cons] at hc
    all_goals rcases hc with rfl | hmem
    · exact ⟨le_max_left _ _, Nat.zero_le _⟩
    · exact ⟨(ih c hmem).1, Nat.le_succ_of_le (ih c hmem).2⟩
    · exact ⟨(Nat.min_le_right _ _).trans (le_max_right _ _), Nat.le_succ_of_le hhd⟩
    · exact ⟨(ih c hmem).1, Nat.le_succ_of_le (ih c hmem).2⟩
    · exact ⟨(Nat.min_le_right _ _).trans (le_max_right _ _),
        Nat.le_succ_of_le (Nat.max_le.mpr ⟨hhd, hget _⟩)⟩
    · exact ⟨(ih c hmem).1, Nat.le_succ_of_le (ih c hmem).2⟩
    · exact ⟨(Nat.min_le_right _ _).trans (le_max_right _ _), Nat.succ_le_succ hhd⟩
    · exact ⟨(ih c hmem).1, Nat.le_succ_of_le (ih c hmem).2⟩

private theorem length_kdInfoEnc_le (l : List (ℕ × ℕ)) {M1 M2 : ℕ}
    (hb : ∀ c ∈ l, c.1 ≤ M1 ∧ c.2 ≤ M2) :
    (KDInfoEnc l).length ≤ l.length * (4 * M1 + 2 * M2 + 6) := by
  induction l with
  | nil => simp [KDInfoEnc, encList_nil]
  | cons a as ih =>
    have ha := hb a (List.mem_cons_self ..)
    have has := ih (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    simp only [KDInfoEnc, encList_cons, List.length_append, length_frame, encPair_apply,
      encUnary_apply, List.length_replicate, List.length_cons] at has ⊢
    nlinarith

@[fun_prop]
private theorem computableInPolyTime_kdTokenInfo :
    ComputableInPolyTime kdTokenInfo (encList encFormulaToken) KDInfoEnc := by
  let stepFn : List FormulaToken → ℕ × List (ℕ × ℕ) → ℕ × List (ℕ × ℕ) :=
    fun toks st =>
      (st.1 + 1,
        kdInfoStep (toks.length + 1) (toks.getD (toks.length - 1 - st.1) (.atom, 0, [])) st.2)
  have hstep_poly : ComputableInPolyTime
      (fun p : List FormulaToken × (ℕ × List (ℕ × ℕ)) => stepFn p.1 p.2)
      (encPair (encList encFormulaToken) (encPair encUnary KDInfoEnc))
      (encPair encUnary KDInfoEnc) := by
    let Q := List FormulaToken × (ℕ × List (ℕ × ℕ))
    let encQ := encPair (encList encFormulaToken) (encPair encUnary KDInfoEnc)
    have h1 : ComputableInPolyTime (fun p : Q => p.2.1 + 1) encQ encUnary := by
      dsimp only [Q, encQ]; unfold KDInfoEnc; polytime
    have hlim : ComputableInPolyTime (fun p : Q => p.1.length + 1) encQ encUnary := by
      dsimp only [Q, encQ]; unfold KDInfoEnc; polytime
    have hidx : ComputableInPolyTime (fun p : Q => p.1.length - 1 - p.2.1) encQ encUnary := by
      dsimp only [Q, encQ]; unfold KDInfoEnc; polytime
    have htok : ComputableInPolyTime
        (fun p : Q => p.1.getD (p.1.length - 1 - p.2.1) (FormulaKind.atom, 0, []))
        encQ encFormulaToken :=
      ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.fst (encList encFormulaToken) _) hidx (FormulaKind.atom, 0, [])
    have hacc : ComputableInPolyTime (fun p : Q => p.2.2) encQ KDInfoEnc :=
      (ComputableInPolyTime.snd encUnary KDInfoEnc).comp
        (ComputableInPolyTime.snd (encList encFormulaToken) _)
    exact h1.prod (computableInPolyTime_kdInfoStep.comp (hlim.prod (htok.prod hacc)))
  have hiter_eq : ∀ (toks : List FormulaToken) (i : ℕ), i ≤ toks.length →
      (stepFn toks)^[i] (0, []) =
        (i, kdTokenInfoAux (toks.length + 1) (toks.drop (toks.length - i))) := by
    intro toks i
    induction i with
    | zero => intro _; simp [kdTokenInfoAux_def]
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [stepFn, Prod.mk.injEq, true_and]
      have hlt : toks.length - 1 - i < toks.length := by omega
      have hdrop : toks.drop (toks.length - (i + 1)) =
          toks[toks.length - 1 - i]'hlt :: toks.drop (toks.length - i) := by
        rw [show toks.length - (i + 1) = toks.length - 1 - i by omega,
          List.drop_eq_getElem_cons hlt, show toks.length - 1 - i + 1 = toks.length - i by omega]
      simp only [hdrop, kdTokenInfoAux_def, List.foldr_cons]
      have hget : toks.getD (toks.length - 1 - i) (.atom, 0, []) =
          toks[toks.length - 1 - i]'hlt := by
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [hget]
  have hpar : ComputableInPolyTime (fun toks : List FormulaToken => toks)
      (encList encFormulaToken) (encList encFormulaToken) := ComputableInPolyTime.id'
  have hcnt : ComputableInPolyTime (List.length (α := FormulaToken))
      (encList encFormulaToken) encUnary := ComputableInPolyTime.length_list encFormulaToken
  have hinit : ComputableInPolyTime (fun _ : List FormulaToken => ((0 : ℕ), ([] : List (ℕ × ℕ))))
      (encList encFormulaToken) (encPair encUnary KDInfoEnc) := ComputableInPolyTime.const (0, [])
  have hbound : PolyBounded (fun toks : List FormulaToken => (encList encFormulaToken toks).length)
      (fun toks => 2 * toks.length + 2 + toks.length * (6 * toks.length + 10)) :=
    (((PolyBounded.const 2).mul hcnt.polyBounded).add (.const 2)).add
      (hcnt.polyBounded.mul (((PolyBounded.const 6).mul hcnt.polyBounded).add (.const 10)))
  have hiter : ComputableInPolyTime
      (fun toks : List FormulaToken => (stepFn toks)^[toks.length] (0, []))
      (encList encFormulaToken) (encPair encUnary KDInfoEnc) := by
    refine ComputableInPolyTime.iterateWith hpar hcnt hinit hstep_poly hbound ?_
    intro toks i hi
    rw [hiter_eq toks i hi]
    set acc := kdTokenInfoAux (toks.length + 1) (toks.drop (toks.length - i))
    have hacc_len : acc.length ≤ toks.length := by
      simp only [acc, kdTokenInfoAux_length, List.length_drop]; omega
    have hacc_b : ∀ c ∈ acc, c.1 ≤ toks.length + 1 ∧ c.2 ≤ toks.length := by
      intro c hc
      have hb := kdTokenInfoAux_bound (toks.length + 1) (toks.drop (toks.length - i)) c hc
      refine ⟨by have := hb.1; omega, by have := hb.2; simp at this; omega⟩
    have hkd := length_kdInfoEnc_le acc hacc_b
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    have hmul : acc.length * (4 * (toks.length + 1) + 2 * toks.length + 6) ≤
        toks.length * (6 * toks.length + 10) := by
      have : 4 * (toks.length + 1) + 2 * toks.length + 6 = 6 * toks.length + 10 := by omega
      rw [this]
      exact Nat.mul_le_mul_right _ hacc_len
    omega
  refine ((ComputableInPolyTime.snd encUnary KDInfoEnc).comp hiter).of_enc_eq fun toks => ?_
  simp only [Function.comp_def, hiter_eq toks toks.length (le_refl _), Nat.sub_self, List.drop_zero,
    kdTokenInfo_def]

@[fun_prop]
private theorem computableInPolyTime_kdChallengeAgents :
    ComputableInPolyTime kdChallengeAgents encFormulaToken (encList encNat) :=
  (show ComputableInPolyTime
    (fun t : FormulaToken => if t.1 == .know then [t.2.1] else t.2.1 :: t.2.2)
    encFormulaToken (encList encNat) from by polytime).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_kdLocalOk :
    ComputableInPolyTime
      (fun p : List FormulaToken × List (ℕ × ℕ) × List Bool => kdLocalOk p.1 p.2.1 p.2.2)
      (encPair (encList encFormulaToken) (encPair KDInfoEnc (encList encBool))) encBool := by
  let P := List FormulaToken × List (ℕ × ℕ) × List Bool
  let encP := encPair (encList encFormulaToken) (encPair KDInfoEnc (encList encBool))
  let encPI := encPair encP encUnary
  let encPIJ := encPair encPI encUnary
  have hti : ComputableInPolyTime (fun q : P × ℕ => q.1.1.getD q.2 (FormulaKind.atom, 0, []))
      encPI encFormulaToken :=
    ComputableInPolyTime.listGetDWithInput
      (by dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime)
      (ComputableInPolyTime.snd encP encUnary) (FormulaKind.atom, 0, [])
  have hki := (ComputableInPolyTime.fst encFormulaKind _).comp hti
  have hcA := (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .atom)
    encFormulaKind encBool).comp hki
  have hcN := (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .neg)
    encFormulaKind encBool).comp hki
  have hcI := (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .imp)
    encFormulaKind encBool).comp hki
  have hatomInner : ComputableInPolyTime
      (fun r : (P × ℕ) × ℕ =>
        let tj := r.1.1.1.getD r.2 (FormulaKind.atom, 0, [])
        let ti := r.1.1.1.getD r.1.2 (FormulaKind.atom, 0, [])
        !(tj.1 == .atom && tj.2.1 == ti.2.1) ||
          (r.1.1.2.2.getD r.2 false == r.1.1.2.2.getD r.1.2 false)) encPIJ encBool := by
    have htj : ComputableInPolyTime
        (fun r : (P × ℕ) × ℕ => r.1.1.1.getD r.2 (FormulaKind.atom, 0, []))
        encPIJ encFormulaToken :=
      ComputableInPolyTime.listGetDWithInput
        (by dsimp only [P, encPIJ, encPI, encP]; unfold KDInfoEnc; polytime)
        (ComputableInPolyTime.snd encPI encUnary) (FormulaKind.atom, 0, [])
    have hti' := hti.comp (ComputableInPolyTime.fst encPI encUnary)
    have h1 := (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .atom)
      encFormulaKind encBool).comp ((ComputableInPolyTime.fst encFormulaKind _).comp htj)
    have h2 := ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encNat _).comp
        ((ComputableInPolyTime.snd encFormulaKind _).comp htj))
      ((ComputableInPolyTime.fst encNat _).comp
        ((ComputableInPolyTime.snd encFormulaKind _).comp hti'))
    have h3 : ComputableInPolyTime
        (fun r : (P × ℕ) × ℕ => r.1.1.2.2.getD r.2 false == r.1.1.2.2.getD r.1.2 false)
        encPIJ encBool := by dsimp only [P, encPIJ, encPI, encP]; unfold KDInfoEnc; polytime
    exact (by polytime : ComputableInPolyTime
      (fun x : (Bool × Bool) × Bool => !(x.1.1 && x.1.2) || x.2)
      (encPair (encPair encBool encBool) encBool) encBool).comp ((h1.prod h2).prod h3)
  have hbA : ComputableInPolyTime
      (fun q : P × ℕ => (List.range q.1.1.length).all fun j =>
        let tj := q.1.1.getD j (FormulaKind.atom, 0, [])
        let ti := q.1.1.getD q.2 (FormulaKind.atom, 0, [])
        !(tj.1 == .atom && tj.2.1 == ti.2.1) || (q.1.2.2.getD j false == q.1.2.2.getD q.2 false))
      encPI encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (q : P × ℕ) (j : ℕ) =>
        let tj := q.1.1.getD j (FormulaKind.atom, 0, [])
        let ti := q.1.1.getD q.2 (FormulaKind.atom, 0, [])
        !(tj.1 == .atom && tj.2.1 == ti.2.1) || (q.1.2.2.getD j false == q.1.2.2.getD q.2 false))
      (by dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime) hatomInner
  have hbN : ComputableInPolyTime
      (fun q : P × ℕ => q.1.2.2.getD q.2 false == !(q.1.2.2.getD (q.2 +
        1) false)) encPI encBool := by
    dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime
  have hbI : ComputableInPolyTime
      (fun q : P × ℕ =>
        q.1.2.2.getD q.2 false ==
          (!(q.1.2.2.getD (q.2 + 1) false) ||
            q.1.2.2.getD (q.2 + 1 + (q.1.2.1.getD (q.2 + 1) (1, 0)).1) false)) encPI encBool := by
    have hinfo := ComputableInPolyTime.listGetDWithInput
      (by dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime :
        ComputableInPolyTime (fun q : P × ℕ => q.1.2.1) encPI KDInfoEnc)
      (by dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime :
        ComputableInPolyTime (fun q : P × ℕ => q.2 + 1) encPI encUnary) (1, 0)
    have hidx2 : ComputableInPolyTime
        (fun q : P × ℕ => q.2 + 1 + (q.1.2.1.getD (q.2 + 1) (1, 0)).1) encPI encUnary :=
      (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + 1 + x.2)
        (encPair encUnary encUnary) encUnary).comp
        ((ComputableInPolyTime.snd encP encUnary).prod
          ((ComputableInPolyTime.fst encUnary encUnary).comp hinfo))
    have htau : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2) encPI (encList encBool) := by
      dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime
    have h0 : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.getD q.2 false) encPI encBool := by
      dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime
    have h1 : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.getD (q.2 +
      1) false) encPI encBool := by
      dsimp only [P, encPI, encP]; unfold KDInfoEnc; polytime
    have h2 := ComputableInPolyTime.listGetDWithInput htau hidx2 false
    exact (by polytime :
      ComputableInPolyTime (fun x : (Bool × Bool) × Bool => x.1.1 == (!x.1.2 || x.2))
        (encPair (encPair encBool encBool) encBool) encBool).comp ((h0.prod h1).prod h2)
  have hbody : ComputableInPolyTime _ (encPair encP encUnary) encBool :=
    ComputableInPolyTime.ite hcA hbA
      (ComputableInPolyTime.ite hcN hbN
        (ComputableInPolyTime.ite hcI hbI (ComputableInPolyTime.const true)))
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : P) (i : ℕ) =>
      let ti := p.1.getD i (FormulaKind.atom, 0, [])
      if ti.1 == .atom then
        (List.range p.1.length).all fun j =>
          let tj := p.1.getD j (FormulaKind.atom, 0, [])
          !(tj.1 == .atom && tj.2.1 == ti.2.1) || (p.2.2.getD j false == p.2.2.getD i false)
      else if ti.1 == .neg then
        p.2.2.getD i false == !(p.2.2.getD (i + 1) false)
      else if ti.1 == .imp then
        p.2.2.getD i false ==
          (!(p.2.2.getD (i + 1) false) ||
            p.2.2.getD (i + 1 + (p.2.1.getD (i + 1) (1, 0)).1) false)
      else true)
    ((by polytime : ComputableInPolyTime (fun l : List FormulaToken => List.range l.length)
        (encList encFormulaToken) (encList encUnary)).comp
      (ComputableInPolyTime.fst (encList encFormulaToken) _)) hbody

@[fun_prop]
private theorem computableInPolyTime_kdValidChallenge :
    ComputableInPolyTime
      (fun p : List FormulaToken × List (ℕ × ℕ) × ℕ × List Bool × ℕ =>
        kdValidChallenge p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encList encFormulaToken)
        (encPair KDInfoEnc (encPair encUnary (encPair (encList encBool) encUnary)))) encBool := by
  let P := List FormulaToken × List (ℕ × ℕ) × ℕ × List Bool × ℕ
  let encP := encPair (encList encFormulaToken)
    (encPair KDInfoEnc (encPair encUnary (encPair (encList encBool) encUnary)))
  have h1 : ComputableInPolyTime
      (fun p : P => decide (p.2.2.2.2 < p.1.length) && !(p.2.2.2.1.getD p.2.2.2.2 false))
      encP encBool := by dsimp only [P, encP]; unfold KDInfoEnc; polytime
  have hinfo : ComputableInPolyTime (fun p : P => (p.2.1.getD p.2.2.2.2 (1, 0)).2) encP encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.listGetDWithInput
        (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
        (by dsimp only [P, encP]; unfold KDInfoEnc; polytime) (1, 0))
  have h2 : ComputableInPolyTime
      (fun p : P => decide ((p.2.1.getD p.2.2.2.2 (1, 0)).2 ≤ p.2.2.1)) encP encBool :=
    (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 ≤ x.2))
      (encPair encUnary encUnary) encBool).comp
      (hinfo.prod (by dsimp only [P, encP]; unfold KDInfoEnc; polytime))
  have htok : ComputableInPolyTime (fun p : P => p.1.getD p.2.2.2.2 (FormulaKind.atom, 0, []))
      encP encFormulaToken :=
    ComputableInPolyTime.listGetDWithInput
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime) (FormulaKind.atom, 0, [])
  have h3 : ComputableInPolyTime
      (fun p : P => (p.1.getD p.2.2.2.2 (FormulaKind.atom, 0, [])).1 == FormulaKind.know ||
        (p.1.getD p.2.2.2.2 (FormulaKind.atom, 0, [])).1 == FormulaKind.distrib) encP encBool :=
    (by polytime : ComputableInPolyTime
      (fun k : FormulaKind => k == .know || k == .distrib) encFormulaKind encBool).comp
      ((ComputableInPolyTime.fst encFormulaKind _).comp htok)
  simp only [kdValidChallenge_def]
  exact (by polytime : ComputableInPolyTime (fun x : (Bool × Bool) × Bool => x.1.1 && x.1.2 && x.2)
    (encPair (encPair encBool encBool) encBool) encBool).comp ((h1.prod h2).prod h3)

@[fun_prop]
private theorem computableInPolyTime_kdWitnessOk :
    ComputableInPolyTime
      (fun p : List FormulaToken × List (ℕ × ℕ) × ℕ × List Bool × ℕ × List Bool =>
        kdWitnessOk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair (encList encFormulaToken)
        (encPair KDInfoEnc (encPair encUnary
          (encPair (encList encBool) (encPair encUnary (encList encBool)))))) encBool := by
  let P := List FormulaToken × List (ℕ × ℕ) × ℕ × List Bool × ℕ × List Bool
  let encP := encPair (encList encFormulaToken)
    (encPair KDInfoEnc (encPair encUnary
      (encPair (encList encBool) (encPair encUnary (encList encBool)))))
  let encPJ := encPair encP encUnary
  have helem : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.elem x.2)
      (encPair (encList encNat) encNat) encBool :=
    ComputableInPolyTime.of_enc_eq
      (f := fun x : List ℕ × ℕ => x.1.any fun b => b == x.2)
      (ComputableInPolyTime.anyWithInput (test := fun x b => b == x.2)
        (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ encNat)
          ((ComputableInPolyTime.snd (encList encNat) encNat).comp
            (ComputableInPolyTime.fst _ encNat))))
      (fun x => congrArg encBool (by
        cases h : x.1.elem x.2 with
        | true =>
          have hm : x.2 ∈ x.1 := by simpa [List.elem_eq_mem] using h
          have ha : (x.1.any fun b => b == x.2) = true :=
            List.any_eq_true.mpr ⟨x.2, hm, beq_self_eq_true x.2⟩
          exact ha.symm
        | false =>
          refine (Bool.eq_false_iff.mpr fun ha => ?_).symm
          rw [List.any_eq_true] at ha
          rcases ha with ⟨b, hb, hbeq⟩
          have hbe : b = x.2 := beq_iff_eq.mp hbeq
          subst hbe
          have hm : x.1.elem x.2 = true := by simp [hb]
          rw [h] at hm; exact Bool.false_ne_true hm))
  have h1 : ComputableInPolyTime (fun p : P => !(p.2.2.2.2.2.getD (p.2.2.2.2.1 + 1) false))
      encP encBool := by dsimp only [P, encP]; unfold KDInfoEnc; polytime
  have hag : ComputableInPolyTime
      (fun q : P × ℕ => kdChallengeAgents (q.1.1.getD q.1.2.2.2.2.1 (FormulaKind.atom, 0, [])))
      encPJ (encList encNat) :=
    computableInPolyTime_kdChallengeAgents.comp
      (ComputableInPolyTime.listGetDWithInput
        (by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime)
        (by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime) (FormulaKind.atom, 0, []))
  have htj : ComputableInPolyTime
      (fun q : P × ℕ => q.1.1.getD q.2 (FormulaKind.atom, 0, [])) encPJ encFormulaToken :=
    ComputableInPolyTime.listGetDWithInput
      (by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime)
      (ComputableInPolyTime.snd encP encUnary) (FormulaKind.atom, 0, [])
  have hinfoj : ComputableInPolyTime (fun q : P × ℕ => (q.1.2.1.getD q.2 (1, 0)).2)
      encPJ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.listGetDWithInput
        (by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime)
        (ComputableInPolyTime.snd encP encUnary) (1, 0))
  have hcond : ComputableInPolyTime
      (fun q : P × ℕ =>
        q.1.2.2.2.1.getD q.2 false && decide ((q.1.2.1.getD q.2 (1, 0)).2 ≤ q.1.2.2.1))
      encPJ encBool :=
    (by polytime : ComputableInPolyTime (fun x : Bool × (ℕ × ℕ) => x.1 && decide (x.2.1 ≤ x.2.2))
      (encPair encBool (encPair encUnary encUnary)) encBool).comp
      ((by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime :
          ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.2.1.getD q.2 false) encPJ encBool).prod
        (hinfoj.prod (by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime)))
  have hkj := (ComputableInPolyTime.fst encFormulaKind _).comp htj
  have hcK := (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .know)
    encFormulaKind encBool).comp hkj
  have hcD := (by polytime : ComputableInPolyTime (fun k : FormulaKind => k == .distrib)
    encFormulaKind encBool).comp hkj
  have hnext : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.2.2.2.getD (q.2 + 1) false)
      encPJ encBool := by dsimp only [P, encPJ, encP]; unfold KDInfoEnc; polytime
  have hja := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd encFormulaKind _).comp htj)
  have hjl := (ComputableInPolyTime.snd encNat _).comp
    ((ComputableInPolyTime.snd encFormulaKind _).comp htj)
  have hbK : ComputableInPolyTime
      (fun q : P × ℕ =>
        !(kdChallengeAgents (q.1.1.getD q.1.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem
          (q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.1 || q.1.2.2.2.2.2.getD (q.2 + 1) false)
      encPJ encBool :=
    (by polytime : ComputableInPolyTime (fun x : Bool × Bool => !x.1 || x.2)
      (encPair encBool encBool) encBool).comp ((helem.comp (hag.prod hja)).prod hnext)
  have hG : ComputableInPolyTime
      (fun q : P × ℕ =>
        (q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.1 ::
          (q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.2) encPJ (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hja.prod hjl)
  have hmemTest : ComputableInPolyTime
      (fun r : (P × ℕ) × ℕ =>
        (kdChallengeAgents (r.1.1.1.getD r.1.1.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem r.2)
      (encPair encPJ encNat) encBool :=
    helem.comp ((hag.comp (ComputableInPolyTime.fst encPJ encNat)).prod
      (ComputableInPolyTime.snd encPJ encNat))
  have hallMem : ComputableInPolyTime
      (fun q : P × ℕ =>
        ((q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.1 ::
          (q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.2).all fun b =>
          (kdChallengeAgents (q.1.1.getD q.1.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem b)
      encPJ encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (q : P × ℕ) (b : ℕ) =>
        (kdChallengeAgents (q.1.1.getD q.1.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem b)
      hG hmemTest
  have hbD : ComputableInPolyTime
      (fun q : P × ℕ =>
        !(((q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.1 ::
            (q.1.1.getD q.2 (FormulaKind.atom, 0, [])).2.2).all fun b =>
            (kdChallengeAgents (q.1.1.getD q.1.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem b) ||
          q.1.2.2.2.2.2.getD (q.2 + 1) false) encPJ encBool :=
    (by polytime : ComputableInPolyTime (fun x : Bool × Bool => !x.1 || x.2)
      (encPair encBool encBool) encBool).comp (hallMem.prod hnext)
  have hbody : ComputableInPolyTime _ (encPair encP encUnary) encBool :=
    ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.ite hcK hbK
        (ComputableInPolyTime.ite hcD hbD (ComputableInPolyTime.const true)))
      (ComputableInPolyTime.const true)
  have h2 := ComputableInPolyTime.allWithInput
    (test := fun (p : P) (j : ℕ) =>
      if p.2.2.2.1.getD j false && decide ((p.2.1.getD j (1, 0)).2 ≤ p.2.2.1) then
        let tj := p.1.getD j (FormulaKind.atom, 0, [])
        if tj.1 == .know then
          !(kdChallengeAgents (p.1.getD p.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem tj.2.1 ||
            p.2.2.2.2.2.getD (j + 1) false
        else if tj.1 == .distrib then
          !((tj.2.1 :: tj.2.2).all fun b =>
              (kdChallengeAgents (p.1.getD p.2.2.2.2.1 (FormulaKind.atom, 0, []))).elem b) ||
            p.2.2.2.2.2.getD (j + 1) false
        else true
      else true)
    ((by polytime : ComputableInPolyTime (fun l : List FormulaToken => List.range l.length)
        (encList encFormulaToken) (encList encUnary)).comp
      (ComputableInPolyTime.fst (encList encFormulaToken) _)) hbody
  exact (by polytime : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2)
    (encPair encBool encBool) encBool).comp (h1.prod h2)

@[fun_prop]
private theorem computableInPolyTime_kdPlayerBits :
    ComputableInPolyTime (fun p : Bool × ℕ × List Bool => playerBits p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encUnary encBits)) (encList encBool) := by
  simp only [playerBits_def]
  let P := Bool × ℕ × List Bool
  let encP := encPair encBool (encPair encUnary encBits)
  have hidx : ComputableInPolyTime
      (fun q : P × ℕ => if q.1.1 = true then 2 * q.2 else 2 * q.2 + 1)
      (encPair encP encUnary) encUnary := by dsimp only [P, encP]; polytime
  have hbits : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2)
      (encPair encP encUnary) encBits := by dsimp only [P, encP]; polytime
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : P) (i : ℕ) => p.2.2.getD (if p.1 = true then 2 * i else 2 * i + 1) false)
    (by dsimp only [P, encP]; polytime)
    (ComputableInPolyTime.bitsGetDWithInput hbits hidx false)

@[fun_prop]
private theorem computableInPolyTime_kdIdxOfBool {α : Type} {encA : α ↪ List Bool}
    {f : α → List Bool} {g : α → Bool}
    (hf : ComputableInPolyTime f encA (encList encBool))
    (hg : ComputableInPolyTime g encA encBool) :
    ComputableInPolyTime (fun x => (f x).idxOf (g x)) encA encUnary :=
  (ComputableInPolyTime.idxOf encBool).comp (hf.prod hg)

@[fun_prop]
private theorem computableInPolyTime_kdSuffixCheck :
    ComputableInPolyTime
      (fun p : List FormulaToken × List (ℕ × ℕ) × ℕ × List Bool × List Bool =>
        kdSuffixCheck p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encList encFormulaToken)
        (encPair KDInfoEnc (encPair encUnary (encPair (encList encBool) encBits)))) encBool := by
  let P := List FormulaToken × List (ℕ × ℕ) × ℕ × List Bool × List Bool
  let encP := encPair (encList encFormulaToken)
    (encPair KDInfoEnc (encPair encUnary (encPair (encList encBool) encBits)))
  have hq1 : ComputableInPolyTime (fun q : P × ℕ => q.1.1)
      (encPair encP encUnary) (encList encFormulaToken) := by
    dsimp only [P, encP]; unfold KDInfoEnc; polytime
  have hq2 : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1)
      (encPair encP encUnary) KDInfoEnc := by
    dsimp only [P, encP]; unfold KDInfoEnc; polytime
  have hqd : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.1 - q.2)
      (encPair encP encUnary) encUnary := by
    dsimp only [P, encP]; unfold KDInfoEnc; polytime
  have htauFn : ComputableInPolyTime
      (fun q : P × ℕ =>
        if q.2 == 0 then q.1.2.2.2.1
        else playerBits true q.1.1.length (q.1.2.2.2.2.drop (2 * ((2 * q.2 - 1) * q.1.1.length))))
      (encPair encP encUnary) (encList encBool) :=
    ComputableInPolyTime.ite
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
  have hchalFn : ComputableInPolyTime
      (fun q : P × ℕ =>
        (playerBits false q.1.1.length (q.1.2.2.2.2.drop (4 * q.2 * q.1.1.length))).idxOf true)
      (encPair encP encUnary) encUnary := by
    dsimp only [P, encP]; unfold KDInfoEnc; polytime
  have hvcAt : ComputableInPolyTime
      (fun q : P × ℕ =>
        kdValidChallenge q.1.1 q.1.2.1 (q.1.2.2.1 - q.2)
          (if q.2 == 0 then q.1.2.2.2.1
           else playerBits true q.1.1.length (q.1.2.2.2.2.drop (2 * ((2 * q.2 -
             1) * q.1.1.length))))
          ((playerBits false q.1.1.length (q.1.2.2.2.2.drop (4 * q.2 * q.1.1.length))).idxOf true))
      (encPair encP encUnary) encBool :=
    computableInPolyTime_kdValidChallenge.comp
      (hq1.prod (hq2.prod (hqd.prod (htauFn.prod hchalFn))))
  have hpref : ComputableInPolyTime
      (fun q : P × ℕ =>
        (List.range q.2).all fun s =>
          kdValidChallenge q.1.1 q.1.2.1 (q.1.2.2.1 - s)
            (if s == 0 then q.1.2.2.2.1
             else playerBits true q.1.1.length (q.1.2.2.2.2.drop (2 * ((2 * s -
               1) * q.1.1.length))))
            ((playerBits false q.1.1.length (q.1.2.2.2.2.drop (4 * s * q.1.1.length))).idxOf true))
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (q : P × ℕ) (s : ℕ) =>
        kdValidChallenge q.1.1 q.1.2.1 (q.1.2.2.1 - s)
          (if s == 0 then q.1.2.2.2.1
           else playerBits true q.1.1.length (q.1.2.2.2.2.drop (2 * ((2 * s - 1) * q.1.1.length))))
          ((playerBits false q.1.1.length (q.1.2.2.2.2.drop (4 * s * q.1.1.length))).idxOf true))
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
      (hvcAt.comp (((ComputableInPolyTime.fst encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encP encUnary) encUnary)))
  have htauNext : ComputableInPolyTime
      (fun q : P × ℕ =>
        if q.2 + 1 == 0 then q.1.2.2.2.1
        else playerBits true q.1.1.length
          (q.1.2.2.2.2.drop (2 * ((2 * (q.2 + 1) - 1) * q.1.1.length))))
      (encPair encP encUnary) (encList encBool) :=
    htauFn.comp ((ComputableInPolyTime.fst encP encUnary).prod
      (by dsimp only [P, encP]; unfold KDInfoEnc; polytime))
  have hloc : ComputableInPolyTime
      (fun q : P × ℕ =>
        kdLocalOk q.1.1 q.1.2.1
          (if q.2 + 1 == 0 then q.1.2.2.2.1
           else playerBits true q.1.1.length
             (q.1.2.2.2.2.drop (2 * ((2 * (q.2 + 1) - 1) * q.1.1.length)))))
      (encPair encP encUnary) encBool :=
    computableInPolyTime_kdLocalOk.comp (hq1.prod (hq2.prod htauNext))
  have hwit : ComputableInPolyTime
      (fun q : P × ℕ =>
        kdWitnessOk q.1.1 q.1.2.1 (q.1.2.2.1 - q.2)
          (if q.2 == 0 then q.1.2.2.2.1
           else playerBits true q.1.1.length (q.1.2.2.2.2.drop (2 * ((2 * q.2 -
             1) * q.1.1.length))))
          ((playerBits false q.1.1.length (q.1.2.2.2.2.drop (4 * q.2 * q.1.1.length))).idxOf true)
          (if q.2 + 1 == 0 then q.1.2.2.2.1
           else playerBits true q.1.1.length
             (q.1.2.2.2.2.drop (2 * ((2 * (q.2 + 1) - 1) * q.1.1.length)))))
      (encPair encP encUnary) encBool :=
    computableInPolyTime_kdWitnessOk.comp
      (hq1.prod (hq2.prod (hqd.prod (htauFn.prod (hchalFn.prod htauNext)))))
  have hcomb : ComputableInPolyTime
      (fun x : (Bool × Bool) × (Bool × Bool) => !x.1.1 || !x.1.2 || (x.2.1 && x.2.2))
      (encPair (encPair encBool encBool) (encPair encBool encBool)) encBool := by polytime
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : P) (r : ℕ) =>
      !((List.range r).all fun s =>
          kdValidChallenge p.1 p.2.1 (p.2.2.1 - s)
            (if s == 0 then p.2.2.2.1
             else playerBits true p.1.length (p.2.2.2.2.drop (2 * ((2 * s - 1) * p.1.length))))
            ((playerBits false p.1.length (p.2.2.2.2.drop (4 * s * p.1.length))).idxOf true)) ||
      !(kdValidChallenge p.1 p.2.1 (p.2.2.1 - r)
          (if r == 0 then p.2.2.2.1
           else playerBits true p.1.length (p.2.2.2.2.drop (2 * ((2 * r - 1) * p.1.length))))
          ((playerBits false p.1.length (p.2.2.2.2.drop (4 * r * p.1.length))).idxOf true)) ||
      (kdLocalOk p.1 p.2.1
          (if r + 1 == 0 then p.2.2.2.1
           else playerBits true p.1.length (p.2.2.2.2.drop (2 * ((2 * (r +
             1) - 1) * p.1.length)))) &&
        kdWitnessOk p.1 p.2.1 (p.2.2.1 - r)
          (if r == 0 then p.2.2.2.1
           else playerBits true p.1.length (p.2.2.2.2.drop (2 * ((2 * r - 1) * p.1.length))))
          ((playerBits false p.1.length (p.2.2.2.2.drop (4 * r * p.1.length))).idxOf true)
          (if r + 1 == 0 then p.2.2.2.1
           else playerBits true p.1.length
             (p.2.2.2.2.drop (2 * ((2 * (r + 1) - 1) * p.1.length))))))
    (by dsimp only [P, encP]; unfold KDInfoEnc; polytime)
    (hcomb.comp ((hpref.prod hvcAt).prod (hloc.prod hwit)))

theorem computableInPolyTime_kdVerifier :
    ComputableInPolyTime kdVerifier (encPair encFormula encBits) encBool := by
  let encP := encPair encFormula encBits
  have htoks : ComputableInPolyTime (fun p : Formula × List Bool => p.1.tokens)
      encP (encList encFormulaToken) :=
    computableInPolyTime_formulaTokens.comp (ComputableInPolyTime.fst encFormula encBits)
  have hinfo : ComputableInPolyTime (fun p : Formula × List Bool => kdTokenInfo p.1.tokens)
      encP KDInfoEnc :=
    computableInPolyTime_kdTokenInfo.comp htoks
  have hL : ComputableInPolyTime (fun p : Formula × List Bool => p.1.tokens.length)
      encP encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FormulaToken => l.length)
      (encList encFormulaToken) encUnary).comp htoks
  have htau : ComputableInPolyTime
      (fun p : Formula × List Bool => playerBits true p.1.tokens.length p.2)
      encP (encList encBool) :=
    computableInPolyTime_kdPlayerBits.comp
      ((ComputableInPolyTime.const true).prod
        (hL.prod (ComputableInPolyTime.snd encFormula encBits)))
  have hlang : ComputableInPolyTime
      (fun p : Formula × List Bool => Formula.inLang LangMask.LD p.1) encP encBool :=
    (computableInPolyTime_inLang LangMask.LD).comp (ComputableInPolyTime.fst encFormula encBits)
  have hloc : ComputableInPolyTime
      (fun p : Formula × List Bool =>
        kdLocalOk p.1.tokens (kdTokenInfo p.1.tokens) (playerBits true p.1.tokens.length p.2))
      encP encBool :=
    computableInPolyTime_kdLocalOk.comp (htoks.prod (hinfo.prod htau))
  have hroot : ComputableInPolyTime
      (fun p : Formula × List Bool => (playerBits true p.1.tokens.length p.2).getD 0 false)
      encP encBool :=
    ComputableInPolyTime.listGetDWithInput htau (ComputableInPolyTime.const 0) false
  have hdepth : ComputableInPolyTime
      (fun p : Formula × List Bool => ((kdTokenInfo p.1.tokens).headD (1, 0)).2)
      encP encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.listHeadDWithInput hinfo (ComputableInPolyTime.const (1, 0)))
  have hrest : ComputableInPolyTime
      (fun p : Formula × List Bool => p.2.drop (2 * p.1.tokens.length)) encP encBits := by
    dsimp only [encP]; polytime
  have hsuf : ComputableInPolyTime
      (fun p : Formula × List Bool =>
        kdSuffixCheck p.1.tokens (kdTokenInfo p.1.tokens) ((kdTokenInfo p.1.tokens).headD (1, 0)).2
          (playerBits true p.1.tokens.length p.2) (p.2.drop (2 * p.1.tokens.length)))
      encP encBool :=
    computableInPolyTime_kdSuffixCheck.comp
      (htoks.prod (hinfo.prod (hdepth.prod (htau.prod hrest))))
  have hand4 : ComputableInPolyTime
      (fun x : ((Bool × Bool) × Bool) × Bool => x.1.1.1 && x.1.1.2 && x.1.2 && x.2)
      (encPair (encPair (encPair encBool encBool) encBool) encBool) encBool := by polytime
  exact hand4.comp (((hlang.prod hloc).prod hroot).prod hsuf)

/-- **Unconditional `PSPACE` upper bound for `K^D_n` satisfiability**:
`KDnSat ∈ PSPACE encFormula`. -/
theorem KDnSat_mem_PSPACE : KDnSat ∈ PSPACE encFormula := by
  have hrounds : ComputableInPolyTime
      (fun φ : Formula => φ.tokens.length * (2 * φ.tokens.length + 1)) encFormula encUnary := by
    have hL : ComputableInPolyTime (fun φ : Formula => φ.tokens.length) encFormula encUnary := by
      polytime
    exact (by polytime : ComputableInPolyTime (fun n : ℕ => n * (2 * n + 1))
      encUnary encUnary).comp hL
  obtain ⟨p, hp⟩ := hrounds.polyBounded_length.exists_polynomial
  have hp' : ∀ φ : Formula,
      φ.tokens.length * (2 * φ.tokens.length + 1) ≤ p.eval (encFormula φ).length := by
    intro φ
    simpa [encUnary_apply, List.length_replicate] using hp φ
  refine IsGameVerifier.mem_PSPACE computableInPolyTime_kdVerifier (p := p) ?_
  intro φ
  set toks := φ.tokens
  set L := toks.length
  set info := kdTokenInfo toks
  set D := (info.headD (1, 0)).2
  have hD_le : D ≤ L := by
    change ((kdTokenInfoAux (L + 1) toks).headD (1, 0)).2 ≤ L
    cases h : kdTokenInfoAux (L + 1) toks with
    | nil => simp
    | cons a as =>
      simp only [List.headD_cons]
      exact (kdTokenInfoAux_bound (L + 1) toks a (h ▸ List.mem_cons_self ..)).2
  have htotal_le : L + 2 * D * L ≤ p.eval (encFormula φ).length := by
    have h1 : L + 2 * D * L ≤ L * (2 * L + 1) := by nlinarith
    exact h1.trans (hp' φ)
  have hpad : List.replicate (2 * p.eval (encFormula φ).length) 1 =
      List.replicate (2 * (L + 2 * D * L)) 1 ++
        List.replicate (2 * p.eval (encFormula φ).length - 2 * (L + 2 * D * L)) 1 := by
    rw [← List.replicate_add]; congr 1; omega
  have htake : ∀ z : List Bool,
      kdVerifier (φ, z.take (2 * (L + 2 * D * L))) = kdVerifier (φ, z) := by
    intro z
    rw [kdVerifier_def, kdVerifier_def]
    have hpb : playerBits true L (z.take (2 * (L + 2 * D * L))) = playerBits true L z := by
      simp only [playerBits_def]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : 2 * i < 2 * (L + 2 * D * L))]
    have hdrop : (z.take (2 * (L + 2 * D * L))).drop (2 * L) =
        (z.drop (2 * L)).take (2 * (2 * D * L)) := by
      rw [List.drop_take]; congr 1; omega
    dsimp only
    change (φ.inLang LangMask.LD &&
        kdLocalOk toks info (playerBits true L (z.take (2 * (L + 2 * D * L)))) &&
        (playerBits true L (z.take (2 * (L + 2 * D * L)))).getD 0 false &&
        kdSuffixCheck toks info D (playerBits true L (z.take (2 * (L + 2 * D * L))))
          ((z.take (2 * (L + 2 * D * L))).drop (2 * L))) =
      (φ.inLang LangMask.LD && kdLocalOk toks info (playerBits true L z) &&
        (playerBits true L z).getD 0 false &&
        kdSuffixCheck toks info D (playerBits true L z) (z.drop (2 * L)))
    rw [hpb, hdrop, kdSuffixCheck_take]
  rw [hpad, alternation_append_iff (h := fun z => by
    simp only [List.sum_replicate, smul_eq_mul, mul_one]
    exact Iff.of_eq (congrArg (· = true) (htake z).symm))]
  have hpb0 : ∀ z : List Bool, playerBits true L (z.take (2 * L)) = playerBits true L z := by
    intro z; simp only [playerBits_def]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : 2 * i < 2 * L)]
  have hrew : ∀ z : List Bool, (kdVerifier (φ, z) = true) ↔
      (φ.inLang LangMask.LD && kdLocalOk toks info (playerBits true L (z.take (2 * L))) &&
        (playerBits true L (z.take (2 * L))).getD 0 false &&
        kdSuffixCheck toks info D (playerBits true L (z.take (2 * L))) (z.drop (2 * L))) =
          true := by
    intro z; rw [kdVerifier_def]; dsimp only; rw [hpb0 z]
  rw [alternation_congr hrew, alternation_take_split (k := L) (m := 2 * D * L)
    (P := fun chunk z' =>
      (φ.inLang LangMask.LD && kdLocalOk toks info (playerBits true L chunk) &&
        (playerBits true L chunk).getD 0 false &&
        kdSuffixCheck toks info D (playerBits true L chunk) z') = true)]
  rw [alternation_playerBits_true (k := L) (R := L) (le_refl _)
    (P := fun τ => Alternation true (List.replicate (2 * (2 * D * L)) 1) fun z' =>
      (φ.inLang LangMask.LD && kdLocalOk toks info τ && τ.getD 0 false &&
        kdSuffixCheck toks info D τ z') = true)]
  by_cases hlang : φ.inLang LangMask.LD = true
  · have hD_eq : D = φ.modalDepth := by
      have h0 := kdTokenInfo_getD_at (toks := toks) (pre := []) (suf := []) hlang (by simp [toks])
      simp only [List.length_nil] at h0
      have : info.headD (1, 0) = info.getD 0 (1, 0) := by cases info <;> rfl
      rw [show D = (info.headD (1, 0)).2 from rfl, this, h0]
    have hiff : (∃ τ : List Bool, τ.length = L ∧
        Alternation true (List.replicate (2 * (2 * D * L)) 1) fun z' =>
          (φ.inLang LangMask.LD && kdLocalOk toks info τ && τ.getD 0 false &&
            kdSuffixCheck toks info D τ z') = true) ↔
        ∃ τ : List Bool, τ.length = L ∧ kdLocalOk toks info τ = true ∧
          τ.getD 0 false = true ∧ KDWin toks info φ.modalDepth τ := by
      refine exists_congr fun τ => and_congr_right fun _ => ?_
      cases hpre : kdLocalOk toks info τ && τ.getD 0 false with
      | false =>
        simp only [hlang, Bool.true_and, hpre, Bool.false_and, Bool.false_eq_true,
          alternation_const, false_iff, not_and]
        intro h1 h2; rw [h1, h2] at hpre; simp at hpre
      | true =>
        simp only [Bool.and_eq_true] at hpre
        simp only [hlang, Bool.true_and, hpre.1, hpre.2, true_and, hD_eq]
        exact alternation_kdSuffixCheck toks info φ.modalDepth τ
    rw [hiff]
    constructor
    · rintro ⟨_, W, M, w, hmod⟩
      refine ⟨worldTruthVec M φ w, by simp [worldTruthVec_length, L, toks],
        worldTruthVec_localOk M hlang w, ?_, kdWin_complete M hlang φ.modalDepth w⟩
      exact (worldTruthVec_getD M hlang w hlang (pre := []) (suf := []) (by simp)).mpr hmod
    · rintro ⟨τ, hlen, hloc, h0, hwin⟩
      exact kdWin_sound hlang hlen hloc h0 hwin
  · simp only [Bool.eq_false_iff.mpr hlang, Bool.false_and, Bool.false_eq_true,
      alternation_const, and_false, exists_false, iff_false]
    rintro ⟨hl, _⟩
    exact hlang hl

end KDnPoly

end Papers.arxiv_2504_01733
