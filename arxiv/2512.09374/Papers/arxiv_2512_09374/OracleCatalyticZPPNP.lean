module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDefs
import Papers.arxiv_2512_09374.OracleCatalyticBisect
import Papers.arxiv_2512_09374.OracleCatalyticSim
import Papers.arxiv_2512_09374.OracleCatalyticZPPBase
import Papers.arxiv_2512_09374.OracleCatalyticZPP
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Census Binary-Search Simulation of `CL^{NP}_{k-round}` (Remark 2, `oracle.tex:229-235`)

This module proves Remark 2 of `oracle.tex`:

* `CLNonAdaptiveRoundsNP_subset_ZPPWithNPLog`:
  `CL^{NP}_{k-round} ⊆ ZPP^{NP[O(k · log n)]}` for every `k : ℕ`, using `k` adaptive binary
  searches for the exact `true`-answer count of each non-adaptive `NP` round followed by `2` final
  verdict queries to a single tagged `NP` language.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

section Remark2NPLog

attribute [local irreducible] ComputableInPolyTime nonAdaptiveSimStage

private abbrev R2Q := Bool × List Bool × List Bool × ℕ × List ℕ × ℕ

private abbrev encR2Q : R2Q ↪ List Bool :=
  encPair encBool
    (encPair encBits (encPair encBits (encPair encNat (encPair (encList encNat) encNat))))

private def decR2Q : Decoder encR2Q :=
  .pair .bool (.pair .bits (.pair .bits (.pair .nat (.pair (.list .nat) .nat))))

private abbrev R2W := List (List Bool) × List (List (List Bool))

private abbrev encR2W : R2W ↪ List Bool :=
  encPair (encList encBits) (encList (encList encBits))

private def decR2W : Decoder encR2W := .pair (.list .bits) (.list (.list .bits))

private def decR2WPad : Decoder (encPair encR2W encBits) := .pair decR2W .bits

private def r2CheckRoundAns (pA : Polynomial ℕ) (V_A : List Bool × List Bool → Bool)
    (qs : List (List Bool)) (ans : List Bool) (wits : List (List Bool)) : Bool :=
  (ans.length == qs.length) && (wits.length == qs.length) &&
    ((List.range qs.length).all fun i =>
      let b := ans.getD i false
      let q := qs.getD i []
      let w := wits.getD i []
      !b || ((w.length == pA.eval q.length) && V_A (q, w)))

private theorem r2CheckRoundAns_poly (pA : Polynomial ℕ) {V_A : List Bool × List Bool → Bool}
    (hV_A_poly : ComputableInPolyTime V_A (encPair encBits encBits) encBool) :
    ComputableInPolyTime
      (fun p : List (List Bool) × List Bool × List (List Bool) =>
        r2CheckRoundAns pA V_A p.1 p.2.1 p.2.2)
      (encPair (encList encBits) (encPair encBits (encList encBits))) encBool := by
  unfold r2CheckRoundAns
  let encD := encPair (encList encBits) (encPair encBits (encList encBits))
  have hall : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool × List (List Bool) =>
        (List.range p.1.length).all fun i =>
          let b := p.2.1.getD i false
          let q := p.1.getD i []
          let w := p.2.2.getD i []
          !b || ((w.length == pA.eval q.length) && V_A (q, w)))
      encD encBool := by
    refine ComputableInPolyTime.allWithInput (encIn := encD) (encA := encUnary)
      (list := fun p : List (List Bool) × List Bool × List (List Bool) => List.range p.1.length)
      (by fun_prop) ?_
    have hVA' : ComputableInPolyTime
        (fun z : (List (List Bool) × List Bool × List (List Bool)) × ℕ =>
          V_A (z.1.1.getD z.2 [], z.1.2.2.getD z.2 []))
        (encPair encD encUnary) encBool :=
      hV_A_poly.comp (by fun_prop)
    have hpA' : ComputableInPolyTime
        (fun z : (List (List Bool) × List Bool × List (List Bool)) × ℕ =>
          pA.eval (z.1.1.getD z.2 []).length)
        (encPair encD encUnary) encUnary :=
      (ComputableInPolyTime.unary_eval pA).comp (by fun_prop)
    fun_prop
  fun_prop

private def r2CheckRounds {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pCat pTime pA : Polynomial ℕ)
    (V_A : List Bool × List Bool → Bool) :
    ℕ → R2Q → R2W → Bool × List Bool × List Bool
  | 0, q, _ => (q.2.2.1.length == pCat.eval q.2.1.length, [], q.2.2.1)
  | j + 1, q, w =>
    let prev := r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j q w
    if hj : j < k then
      let tag := q.1
      let x := q.2.1
      let r := q.2.2.2.1
      let cs := q.2.2.2.2.1
      let t := q.2.2.2.2.2
      let uBound := cu₁ * Nat.log 2 x.length + cu₂
      if !prev.1 then prev
      else if !tag && r < j then prev
      else
        let stStage :=
          nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ x prev.2.1 prev.2.2
        if !stStage.1 || !(decide (stStage.2.1.length ≤ uBound)) then (false, [], prev.2.2)
        else
          let qs := (M'.round ⟨j, hj⟩).qGen ((x, stStage.2.1), stStage.2.2)
          let ans := w.1.getD j []
          let wits := w.2.getD j []
          if !r2CheckRoundAns pA V_A qs ans wits then (false, [], prev.2.2)
          else
            let cnt := ans.count true
            let okCnt := if tag || j < r then cnt == cs.getD j 0 else t ≤ cnt
            if !okCnt then (false, [], prev.2.2)
            else if !tag && j == r then (true, [], prev.2.2)
            else guardedProcessAnswers (M'.round ⟨j, hj⟩) x uBound
              stStage.2.1 stStage.2.2 ans
    else prev

private theorem r2CheckRounds_false_prop {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pCat pTime pA : Polynomial ℕ) (V_A : List Bool × List Bool → Bool)
    (j₁ j₂ : ℕ) (hj₁ : j₁ ≤ j₂) (q : R2Q) (w : R2W)
    (hfalse : (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j₁ q w).1 = false) :
    (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j₂ q w).1 = false := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj₁
  induction d with
  | zero => simpa using hfalse
  | succ d ih =>
    rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
    unfold r2CheckRounds; dsimp only
    by_cases hj : j₁ + d < k
    · simp only [hj, ↓reduceDIte, ih (Nat.le_add_right j₁ d), Bool.not_false, ↓reduceIte]
    · simp only [hj, ↓reduceDIte]
      exact ih (Nat.le_add_right j₁ d)

private theorem r2CheckRounds_poly {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pCat pTime pA : Polynomial ℕ) {V_A : List Bool × List Bool → Bool}
    (hV_A_poly : ComputableInPolyTime V_A (encPair encBits encBits) encBool) (j : ℕ) :
    ComputableInPolyTime
      (fun p : R2Q × R2W => r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2)
      (encPair encR2Q encR2W) (encPair encBool (encPair encBits encBits)) := by
  let encD := encPair encR2Q encR2W
  let encSt := encPair encBool (encPair encBits encBits)
  induction j with
  | zero =>
    unfold r2CheckRounds
    have hpCat : ComputableInPolyTime (fun p : R2Q × R2W => pCat.eval p.1.2.1.length)
        encD encUnary :=
      (ComputableInPolyTime.unary_eval pCat).comp (by fun_prop)
    fun_prop
  | succ j ih =>
    unfold r2CheckRounds
    by_cases hj : j < k
    · simp only [hj, ↓reduceDIte]
      have hprev1 := ih.fst'
      have hprev21 := ih.snd'.fst'
      have hprev22 := ih.snd'.snd'
      have hsimJ := computableInPolyTime_nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime
        ⟨j, by omega⟩
      have hx : ComputableInPolyTime (fun p : R2Q × R2W => p.1.2.1) encD encBits := by fun_prop
      have hstStage : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ p.1.2.1
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.1
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2)
          encD encSt :=
        hsimJ.comp (hx.prod (hprev21.prod hprev22))
      have hst1 := hstStage.fst'
      have hst21 := hstStage.snd'.fst'
      have hst22 := hstStage.snd'.snd'
      have hlog : ComputableInPolyTime (fun p : R2Q × R2W => Nat.log 2 p.1.2.1.length)
          encD encUnary := ComputableInPolyTime.unary_log_two.comp (by fun_prop)
      have huP : ComputableInPolyTime (fun p : R2Q × R2W => cu₁ * Nat.log 2 p.1.2.1.length + cu₂)
          encD encUnary := by fun_prop
      have hqs := (M'.round ⟨j, hj⟩).qGen_poly.comp ((hx.prod hst21).prod hst22)
      have hans : ComputableInPolyTime (fun p : R2Q × R2W => p.2.1.getD j []) encD encBits :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const j) []
      have hwits : ComputableInPolyTime (fun p : R2Q × R2W => p.2.2.getD j [])
          encD (encList encBits) :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const j) []
      have hchk := (r2CheckRoundAns_poly pA hV_A_poly).comp (hqs.prod (hans.prod hwits))
      have hcnt : ComputableInPolyTime (fun p : R2Q × R2W => (p.2.1.getD j []).count true)
          encD encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.bitsCountWithInput hans (ComputableInPolyTime.const true))
      have hcsj : ComputableInPolyTime (fun p : R2Q × R2W => p.1.2.2.2.2.1.getD j 0)
          encD encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const j) 0
      have hproc := (computableInPolyTime_guardedProcessAnswers (M'.round ⟨j, hj⟩)).comp
        ((hx.prod huP).prod (hst21.prod (hst22.prod hans)))
      have hlt_r : ComputableInPolyTime (fun p : R2Q × R2W => decide (p.1.2.2.2.1 < j))
          encD encBool :=
        ComputableInPolyTime.binary_lt' (by fun_prop) (ComputableInPolyTime.const j)
      have hj_lt_r : ComputableInPolyTime (fun p : R2Q × R2W => decide (j < p.1.2.2.2.1))
          encD encBool :=
        ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const j) (by fun_prop)
      have hj_eq_r : ComputableInPolyTime (fun p : R2Q × R2W => j == p.1.2.2.2.1)
          encD encBool :=
        ComputableInPolyTime.beq (ComputableInPolyTime.const j) (by fun_prop)
      have hcnt_eq : ComputableInPolyTime
          (fun p : R2Q × R2W => (p.2.1.getD j []).count true == p.1.2.2.2.2.1.getD j 0)
          encD encBool :=
        ComputableInPolyTime.beq hcnt hcsj
      have htle : ComputableInPolyTime
          (fun p : R2Q × R2W => decide (p.1.2.2.2.2.2 ≤ (p.2.1.getD j []).count true))
          encD encBool :=
        ComputableInPolyTime.binary_le' (by fun_prop) hcnt
      have htag : ComputableInPolyTime (fun p : R2Q × R2W => p.1.1) encD encBool := by fun_prop
      have hnotTag : ComputableInPolyTime (fun p : R2Q × R2W => !p.1.1) encD encBool :=
        ComputableInPolyTime.bool_not.comp htag
      have hcond1 : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            !(r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).1)
          encD encBool :=
        ComputableInPolyTime.bool_not.comp hprev1
      have hcond2 : ComputableInPolyTime
          (fun p : R2Q × R2W => !p.1.1 && decide (p.1.2.2.2.1 < j)) encD encBool :=
        ComputableInPolyTime.bool_and.comp (hnotTag.prod hlt_r)
      have hstLen : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            decide ((nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ p.1.2.1
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.1
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2).2.1.length
                ≤ cu₁ * Nat.log 2 p.1.2.1.length + cu₂))
          encD encBool :=
        ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hst21) huP
      have hcond3 : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            !(nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ p.1.2.1
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.1
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2).1 ||
              !decide ((nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ p.1.2.1
                (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.1
                (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j
                  p.1 p.2).2.2).2.1.length ≤
                  cu₁ * Nat.log 2 p.1.2.1.length + cu₂))
          encD encBool :=
        ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.bool_not.comp hst1).prod
            (ComputableInPolyTime.bool_not.comp hstLen))
      have hcond4 : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            !r2CheckRoundAns pA V_A
              ((M'.round ⟨j, hj⟩).qGen
                ((p.1.2.1,
                  (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ p.1.2.1
                    (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.1
                    (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2).2.1),
                  (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨j, by omega⟩ p.1.2.1
                    (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.1
                    (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2).2.2))
              (p.2.1.getD j []) (p.2.2.getD j []))
          encD encBool :=
        ComputableInPolyTime.bool_not.comp hchk
      have hokCnt := ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_or.comp (htag.prod hj_lt_r)) hcnt_eq htle
      have hcond5 := ComputableInPolyTime.bool_not.comp hokCnt
      have hcond6 := ComputableInPolyTime.bool_and.comp (hnotTag.prod hj_eq_r)
      have hfail : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            (false, ([] : List Bool),
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2))
          encD encSt :=
        (ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const []).prod hprev22)
      have hdone : ComputableInPolyTime
          (fun p : R2Q × R2W =>
            (true, ([] : List Bool),
              (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j p.1 p.2).2.2))
          encD encSt :=
        (ComputableInPolyTime.const true).prod ((ComputableInPolyTime.const []).prod hprev22)
      exact ComputableInPolyTime.ite' hcond1 ih
        (ComputableInPolyTime.ite' hcond2 ih
          (ComputableInPolyTime.ite' hcond3 hfail
            (ComputableInPolyTime.ite' hcond4 hfail
              (ComputableInPolyTime.ite' hcond5 hfail
                (ComputableInPolyTime.ite' hcond6 hdone hproc)))))
    · simp only [hj, ↓reduceDIte]; exact ih

private def r2V_O_struct {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pCat pTime pA : Polynomial ℕ) (V_A : List Bool × List Bool → Bool)
    (q : R2Q) (w : R2W) : Bool :=
  let st := r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k q w
  if !st.1 then false
  else if !q.1 then decide (q.2.2.2.1 < k)
  else
    let res := nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩
      q.2.1 st.2.1 st.2.2
    res.1 && (res.2.1 == encBool (decide (q.2.2.2.2.2 ≠ 0)))

private theorem r2V_O_poly {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pCat pTime pA : Polynomial ℕ) {V_A : List Bool × List Bool → Bool}
    (hV_A_poly : ComputableInPolyTime V_A (encPair encBits encBits) encBool) :
    ComputableInPolyTime
      (fun p : R2Q × List Bool =>
        r2V_O_struct hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A p.1 (decR2WPad.decode p.2).1)
      (encPair encR2Q encBits) encBool := by
  unfold r2V_O_struct
  have hdec : ComputableInPolyTime (fun p : R2Q × List Bool => (decR2WPad.decode p.2).1)
      (encPair encR2Q encBits) encR2W :=
    (decR2WPad.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)).fst'
  have hst := (r2CheckRounds_poly hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA hV_A_poly k).comp
    ((ComputableInPolyTime.fst _ _).prod hdec)
  have hst1 := hst.fst'
  have hst21 := hst.snd'.fst'
  have hst22 := hst.snd'.snd'
  have hx : ComputableInPolyTime (fun p : R2Q × List Bool => p.1.2.1)
      (encPair encR2Q encBits) encBits := by fun_prop
  have hres := (computableInPolyTime_nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime
      ⟨k, Nat.lt_succ_self k⟩).comp (hx.prod (hst21.prod hst22))
  have hres1 := hres.fst'
  have hres21 := hres.snd'.fst'
  have hrlt : ComputableInPolyTime (fun p : R2Q × List Bool => decide (p.1.2.2.2.1 < k))
      (encPair encR2Q encBits) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (ComputableInPolyTime.const k)
  have htne : ComputableInPolyTime (fun p : R2Q × List Bool => decide (p.1.2.2.2.2.2 ≠ 0))
      (encPair encR2Q encBits) encBool := by
    have : (fun p : R2Q × List Bool => decide (p.1.2.2.2.2.2 ≠ 0)) =
        fun p => !(p.1.2.2.2.2.2 == 0) := by
      funext p; cases p.1.2.2.2.2.2 <;> simp
    rw [this]
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.beq (by fun_prop) (ComputableInPolyTime.const 0))
  have hencB : ComputableInPolyTime (fun b : Bool => encBool b) encBool encBits :=
    ComputableInPolyTime.of_finite _
  have hnotSt : ComputableInPolyTime
      (fun p : R2Q × List Bool =>
        !(r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k p.1
          (decR2WPad.decode p.2).1).1)
      (encPair encR2Q encBits) encBool :=
    ComputableInPolyTime.bool_not.comp hst1
  have hnotTag : ComputableInPolyTime (fun p : R2Q × List Bool => !p.1.1)
      (encPair encR2Q encBits) encBool :=
    ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.fst encR2Q encBits).fst')
  have hresEq : ComputableInPolyTime
      (fun p : R2Q × List Bool =>
        (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ p.1.2.1
            (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k p.1
              (decR2WPad.decode p.2).1).2.1
            (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k p.1
              (decR2WPad.decode p.2).1).2.2).2.1 ==
          encBool (decide (p.1.2.2.2.2.2 ≠ 0)))
      (encPair encR2Q encBits) encBool :=
    ComputableInPolyTime.beq hres21 (hencB.comp htne)
  have hresAnd := ComputableInPolyTime.bool_and.comp (hres1.prod hresEq)
  exact ComputableInPolyTime.ite' hnotSt (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' hnotTag hrlt hresAnd)

private def r2FindCounts (pQ : Polynomial ℕ) :
    ℕ → List Bool → List Bool → List ℕ → WordQueryComp Unit (List ℕ)
  | 0, _, _, cs => pure cs
  | r + 1, x, τ₀, cs => do
    let cs' ← r2FindCounts pQ r x τ₀ cs
    let nextC ← r2BisectProgram
      (fun p : List Bool × List Bool × List ℕ => fun t : ℕ =>
        encR2Q (false, p.1, p.2.1, r, p.2.2, t))
      (fun _ => 1)
      (fun p => pQ.eval p.1.length + 1)
      (x, τ₀, cs')
    pure (cs' ++ [nextC - 1])

private theorem r2FindCounts_ppt (pQ : Polynomial ℕ) (r : ℕ) :
    IsOraclePPTOn (encPair encBits (encPair encBits (encList encNat))) (encList encNat)
      (fun p => OracleComp.interpret ProbOracleComp.query
        (r2FindCounts pQ r p.1 p.2.1 p.2.2)) := by
  let encSt := encPair encBits (encPair encBits (encList encNat))
  induction r with
  | zero =>
    change IsOraclePPTOn encSt (encList encNat) (fun p => pure p.2.2)
    exact ((ComputableInPolyTime.snd encBits (encList encNat)).comp
      (ComputableInPolyTime.snd encBits (encPair encBits (encList encNat)))).isOraclePPTOn
  | succ r ih =>
    let reqFn : (List Bool × List Bool × List ℕ) → ℕ → List Bool :=
      fun p t => encR2Q (false, p.1, p.2.1, r, p.2.2, t)
    have hreqP : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List ℕ) × ℕ => reqFn q.1 q.2)
        (encPair encSt encNat) encBits := by
      unfold reqFn
      have hi : ComputableInPolyTime (fun q : (List Bool × List Bool × List ℕ) × ℕ => q.1)
          (encPair encSt encNat) encSt := ComputableInPolyTime.fst _ _
      have ht : ComputableInPolyTime (fun q : (List Bool × List Bool × List ℕ) × ℕ => q.2)
          (encPair encSt encNat) encNat := ComputableInPolyTime.snd _ _
      have hi1 := hi.fst'
      have hi21 := hi.snd'.fst'
      have hi22 := hi.snd'.snd'
      have hq : ComputableInPolyTime
          (fun q : (List Bool × List Bool × List ℕ) × ℕ =>
            (false, q.1.1, q.1.2.1, r, q.1.2.2, q.2))
          (encPair encSt encNat) encR2Q :=
        (ComputableInPolyTime.const false).prod
          (hi1.prod (hi21.prod ((ComputableInPolyTime.const r).prod (hi22.prod ht))))
      exact ComputableInPolyTime.encoding_comp hq
    have hhiP : ComputableInPolyTime
        (fun p : List Bool × List Bool × List ℕ => pQ.eval p.1.length + 1) encSt encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.unary_eval pQ).comp
            (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _))))
        (ComputableInPolyTime.const 1)
    have hbis := isOraclePPTOn_r2BisectProgram (encA := encSt) hreqP
      (ComputableInPolyTime.const 1) hhiP
    have hprep : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List ℕ) × List ℕ => (q.1.1, q.1.2.1, q.2))
        (encPair encSt (encList encNat)) encSt :=
      ((ComputableInPolyTime.fst encSt (encList encNat)).fst').prod
        (((ComputableInPolyTime.fst encSt (encList encNat)).snd'.fst').prod
          (ComputableInPolyTime.snd encSt (encList encNat)))
    have happend : ComputableInPolyTime
        (fun z : ((List Bool × List Bool × List ℕ) × List ℕ) × ℕ => z.1.2 ++ [z.2 - 1])
        (encPair (encPair encSt (encList encNat)) encNat) (encList encNat) := by
      have hsub : ComputableInPolyTime
          (fun z : ((List Bool × List Bool × List ℕ) × List ℕ) × ℕ => z.2 - 1)
          (encPair (encPair encSt (encList encNat)) encNat) encNat :=
        ComputableInPolyTime.binary_sub' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 1)
      have hsing : ComputableInPolyTime
          (fun z : ((List Bool × List Bool × List ℕ) × List ℕ) × ℕ => [z.2 - 1])
          (encPair (encPair encSt (encList encNat)) encNat) (encList encNat) :=
        (ComputableInPolyTime.cons encNat).comp (hsub.prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.listAppend encNat).comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod hsing)
    let secondFn (p : List Bool × List Bool × List ℕ) (cs' : List ℕ) :=
      (fun nextC => cs' ++ [nextC - 1]) <$>
        OracleComp.interpret ProbOracleComp.query
          (r2BisectProgram reqFn (fun _ => 1) (fun p => pQ.eval p.1.length + 1)
            (p.1, p.2.1, cs'))
    have hstep : IsOraclePPTOn (encPair encSt (encList encNat)) (encList encNat)
        (fun q => secondFn q.1 q.2) :=
      (hbis.preprocess hprep).map_with happend
    refine (ih.bind_with hstep).congr fun p St oracle s => ?_
    refine congrArg (fun c => ProbOracleComp.runWith oracle c s) ?_
    conv_rhs => unfold r2FindCounts
    unfold secondFn
    rw [OracleComp.interpret_bind]
    refine congrArg (fun f => OracleComp.interpret ProbOracleComp.query _ >>= f)
      (funext fun cs' => ?_)
    rw [OracleComp.interpret_bind, map_eq_pure_bind]
    rfl

/-- **Remark 2 (`oracle.tex:229-235`)**: `CL^{NP}_{k-round} ⊆ ZPP^{NP[O(k · log n)]}` for every
`k : ℕ`. Each of the `k` non-adaptive `NP` rounds is simulated by binary search (`r2BisectProgram`)
for the exact count of `true` oracle answers (`≤ O(log n)` queries per round), followed by `2`
final verdict queries to a single tagged `NP` language. -/
theorem CLNonAdaptiveRoundsNP_subset_ZPPWithNPLog (k : ℕ) {α : Type} (enc : α ↪ List Bool) :
    CLNonAdaptiveRoundsNP k enc ⊆ ZPPWithNPLog k enc := by
  classical
  rintro L hL
  obtain ⟨A, hA_NP, hLA⟩ := mem_CLNonAdaptiveRoundsNP.mp hL
  obtain ⟨pA, V_A, hV_A_poly, hV_A⟩ := mem_NP.mp hA_NP
  obtain ⟨f, pc, kWork, State, hfin, M, cs₁, cs₂, cu₁, cu₂, cc₁, cc₂, hLf, hM⟩ :=
    CLNonAdaptiveRounds_subset_Strong k A enc hLA
  let _ : Finite State := hfin
  let _ : Fintype State := Fintype.ofFinite State
  let nQ := Fintype.card State
  let eQ : State ≃ Fin nQ := Fintype.equivFin State
  have hnQ : 0 < nQ := Fin.pos (eQ (M.stage ⟨0, Nat.zero_lt_succ k⟩).q₀)
  let stage' : Fin (k + 1) → CatalyticTM kWork (Fin nQ) := fun j => reindexTM eQ (M.stage j)
  let M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ) :=
    { stage := stage', round := M.round }
  have hM' : ∀ a, M'.ValidOn A (enc a) (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂) (cu₁ * Nat.log2 (enc a).length + cu₂)
      (· = encBool (f a)) := by
    intro a
    obtain ⟨stTime, hst⟩ := hM a
    refine ⟨stTime, fun τ₀ => ?_⟩
    have hsr : ∀ j (hj : j ≤ k + 1),
        M'.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀ j hj =
        M.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀ j hj := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
        rw [ih (by omega)]
        dsimp only [M', stage']
        rw [run_reindexTM]; rfl
    refine ⟨fun j => ?_, by rw [hsr]; exact (hst τ₀).2.1, by rw [hsr]; exact (hst τ₀).2.2⟩
    have hj := (hst τ₀).1 j
    dsimp only [M', stage']
    rw [hsr j.val (by omega), run_reindexTM, workSpace_reindexTM]
    refine ⟨hj.1, by dsimp only [CatalyticCfg.mapState_eq, Cfg.mapState]; rw [hj.2.1]; rfl,
      hj.2.2.1,
      fun hl => hj.2.2.2 hl⟩
  let pCat : Polynomial ℕ := Polynomial.C cc₁ * pc + Polynomial.C cc₂
  have hpCat_eval : ∀ n, pCat.eval n = cc₁ * pc.eval n + cc₂ := fun n => by simp [pCat]
  have hex_pQ : ∀ r : Fin k, ∃ pQr : Polynomial ℕ, ∀ (x u τ : List Bool),
      u.length ≤ cu₁ * Nat.log2 x.length + cu₂ →
      τ.length = pCat.eval x.length →
      let qs := (M'.round r).qGen ((x, u), τ)
      qs.length ≤ pQr.eval x.length ∧ ∀ q ∈ qs, q.length ≤ pQr.eval x.length := fun r => by
    obtain ⟨pQr, hpQr⟩ := exists_poly_qGen_bound (M'.round r) cu₁ cu₂ cc₁ cc₂ pc
    exact ⟨pQr, fun x u τ hu hτ => hpQr x u τ hu (by rwa [hpCat_eval] at hτ)⟩
  choose pQr hpQr using hex_pQ
  let pQ : Polynomial ℕ := ∑ r : Fin k, pQr r
  have hpQ : ∀ (r : Fin k) (x u τ : List Bool),
      u.length ≤ cu₁ * Nat.log2 x.length + cu₂ → τ.length = pCat.eval x.length →
      let qs := (M'.round r).qGen ((x, u), τ)
      qs.length ≤ pQ.eval x.length ∧ ∀ q ∈ qs, q.length ≤ pQ.eval x.length := by
    intro r x u τ hu hτ
    have hle : (pQr r).eval x.length ≤ pQ.eval x.length := by
      have hsum : pQ.eval x.length = ∑ r' : Fin k, (pQr r').eval x.length :=
        map_sum (Polynomial.evalRingHom x.length) pQr Finset.univ
      rw [hsum]
      exact Finset.single_le_sum (f := fun r' : Fin k => (pQr r').eval x.length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    exact ⟨(hpQr r x u τ hu hτ).1.trans hle,
      fun q hq => ((hpQr r x u τ hu hτ).2 q hq).trans hle⟩
  let pTime := nonAdaptivePTime k kWork nQ cs₁ cs₂ cu₁ cu₂ pCat
  let sFn (n : ℕ) : ℕ := cs₁ * Nat.log 2 n + cs₂
  let uFn (n : ℕ) : ℕ := cu₁ * Nat.log 2 n + cu₂
  have hsFn_eq : ∀ n, sFn n = cs₁ * Nat.log2 n + cs₂ := fun n => by
    unfold sFn; by_cases hn : n = 0; · subst hn; simp
    · rw [Nat.log2_eq_log_two]
  have huFn_eq : ∀ n, uFn n = cu₁ * Nat.log2 n + cu₂ := fun n => by
    unfold uFn; by_cases hn : n = 0; · subst hn; simp
    · rw [Nat.log2_eq_log_two]
  let simStage := nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime
  let checkRoundAns := r2CheckRoundAns pA V_A
  have hcheckRoundAns_sound : ∀ (qs : List (List Bool)) (ans : List Bool)
      (wits : List (List Bool)),
      checkRoundAns qs ans wits = true →
      ∃ hlen : ans.length = qs.length,
      ∀ i (hi : i < ans.length), ans[i]'hi = true →
        qs[i]'(hlen ▸ hi) ∈ A := by
    intro qs ans wits hchk
    unfold checkRoundAns r2CheckRoundAns at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
    obtain ⟨⟨hlenA, hlenW⟩, hall⟩ := hchk
    refine ⟨hlenA, fun i hi hbi => ?_⟩
    have hiq : i < qs.length := by omega
    have hspec := hall i hiq
    have hgetA : ans.getD i false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hbi
    have hgetQ : qs.getD i [] = qs[i]'hiq := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiq]; rfl
    rw [hgetA, hgetQ] at hspec
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hspec
    exact (hV_A (qs[i]'hiq)).2 ⟨wits.getD i [], hspec.1, hspec.2⟩
  let checkRounds (j : ℕ) (_ : j ≤ k) (q : R2Q) (w : R2W) : Bool × List Bool × List Bool :=
    r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A j q w
  have hcheckRounds_zero : ∀ (q : R2Q) (w : R2W),
      checkRounds 0 (Nat.zero_le k) q w = (q.2.2.1.length == pCat.eval q.2.1.length, [], q.2.2.1) :=
    fun _ _ => rfl
  have hcheckRounds_succ : ∀ (j : ℕ) (hj : j + 1 ≤ k) (q : R2Q) (w : R2W),
      checkRounds (j + 1) hj q w =
        let prev := checkRounds j (by omega) q w
        let tag := q.1
        let x := q.2.1
        let r := q.2.2.2.1
        let cs := q.2.2.2.2.1
        let t := q.2.2.2.2.2
        if !prev.1 then prev
        else if !tag && r < j then prev
        else
          let stStage := simStage ⟨j, by omega⟩ x prev.2.1 prev.2.2
          if !stStage.1 || !(decide (stStage.2.1.length ≤ uFn x.length)) then (false, [], prev.2.2)
          else
            let qs := (M'.round ⟨j, by omega⟩).qGen ((x, stStage.2.1), stStage.2.2)
            let ans := w.1.getD j []
            let wits := w.2.getD j []
            if !checkRoundAns qs ans wits then (false, [], prev.2.2)
            else
              let cnt := ans.count true
              let okCnt :=
                if tag || j < r then cnt == cs.getD j 0
                else t ≤ cnt
              if !okCnt then (false, [], prev.2.2)
              else if !tag && j == r then (true, [], prev.2.2)
              else guardedProcessAnswers (M'.round ⟨j, by omega⟩) x (uFn x.length)
                stStage.2.1 stStage.2.2 ans := by
    intro j hj q w
    have hjlt : j < k := by omega
    simp only [checkRounds, r2CheckRounds, hjlt, ↓reduceDIte]
    rfl
  have hcheckRounds_false_prop : ∀ (j₁ j₂ : ℕ) (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ k) (q : R2Q) (w : R2W),
      (checkRounds j₁ (hj₁.trans hj₂) q w).1 = false →
      (checkRounds j₂ hj₂ q w).1 = false :=
    fun j₁ j₂ hj₁ _ q w hf => r2CheckRounds_false_prop hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A
      j₁ j₂ hj₁ q w hf
  let V_O_struct (q : R2Q) (w : R2W) : Bool :=
    r2V_O_struct hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A q w
  let V_O (p : R2Q × List Bool) : Bool := V_O_struct p.1 (decR2WPad.decode p.2).1
  have hV_O_poly : ComputableInPolyTime V_O (encPair encR2Q encBits) encBool :=
    r2V_O_poly hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA hV_A_poly
  let pWit : Polynomial ℕ :=
    Polynomial.C (8 * k + 10) * (pQ + Polynomial.C 1) * (pA.comp pQ + Polynomial.C 2) +
      Polynomial.C (8 * k + 20)
  let O_raw : Set R2Q :=
    { q | ∃ w : List Bool, w.length = pWit.eval (encR2Q q).length ∧ V_O (q, w) = true }
  have hO_raw_NP : O_raw ∈ NP encR2Q := ⟨pWit, V_O, hV_O_poly, fun _ => Iff.rfl⟩
  let O : Set (List Bool) := encR2Q '' O_raw
  have hO_NP : O ∈ NP encBits := mem_NP_image decR2Q hO_raw_NP
  have hmem_O_iff : ∀ q : R2Q, encR2Q q ∈ O ↔ q ∈ O_raw := fun q =>
    ⟨fun ⟨q', hq', heq⟩ => encR2Q.injective heq ▸ hq', fun hq => ⟨q, hq, rfl⟩⟩
  have hmem_O_of_struct : ∀ (q : R2Q) (w : R2W),
      V_O_struct q w = true →
      2 * (encR2W w).length + 1 ≤ pWit.eval q.2.1.length →
      encR2Q q ∈ O := by
    intro q w hV hlen
    have hx_le : q.2.1.length ≤ (encR2Q q).length := by
      simp only [encR2Q, encPair_apply, List.length_append, length_frame, encBits_apply]
      omega
    have hle_wit : 2 * (encR2W w).length + 1 ≤ pWit.eval (encR2Q q).length :=
      hlen.trans (poly_eval_mono pWit hx_le)
    let pad := List.replicate (pWit.eval (encR2Q q).length - (2 * (encR2W w).length + 1)) false
    let rawW := encPair encR2W encBits (w, pad)
    refine (hmem_O_iff q).mpr ⟨rawW, ?_, ?_⟩
    · dsimp only [rawW, pad]
      rw [length_encPair]
      dsimp only
      rw [encBits_apply, List.length_replicate]
      omega
    · unfold V_O
      have hdec : decR2WPad.decode rawW = (w, pad) := decR2WPad.decode_enc (w, pad)
      rw [hdec]; exact hV
  -- Adaptive binary-search oracle program finding the `k` round counts `cs`.
  let findCounts (r : ℕ) (_ : r ≤ k) (x τ₀ : List Bool) (cs : List ℕ) :
      WordQueryComp Unit (List ℕ) :=
    r2FindCounts pQ r x τ₀ cs
  have hfindCounts_ppt : ∀ (r : ℕ) (hr : r ≤ k),
      IsOraclePPTOn (encPair encBits (encPair encBits (encList encNat))) (encList encNat)
        (fun p => OracleComp.interpret ProbOracleComp.query
          (findCounts r hr p.1 p.2.1 p.2.2)) :=
    fun r _ => r2FindCounts_ppt pQ r
  have hfindCounts_queries : ∀ (r : ℕ) (hr : r ≤ k) (x τ₀ : List Bool) (cs : List ℕ),
      (OracleComp.queriesWith (languageOracle O) (findCounts r hr x τ₀ cs)).length ≤
        r * (pQ.eval x.length).size := by
    intro r hr x τ₀ cs
    induction r with
    | zero =>
      change (OracleComp.queriesWith (languageOracle O) (pure cs)).length ≤ _
      simp
    | succ r ih =>
      let reqFn : (List Bool × List Bool × List ℕ) → ℕ → List Bool :=
        fun p t => encR2Q (false, p.1, p.2.1, r, p.2.2, t)
      change (OracleComp.queriesWith (languageOracle O)
        (findCounts r (by omega) x τ₀ cs >>= fun cs' =>
          r2BisectProgram reqFn (fun _ => 1) (fun p => pQ.eval p.1.length + 1) (x, τ₀, cs') >>=
            fun nextC => pure (cs' ++ [nextC - 1]))).length ≤ _
      rw [OracleComp.queriesWith_bind, List.length_append, OracleComp.queriesWith_bind,
        List.length_append, OracleComp.queriesWith_pure, List.length_nil, add_zero]
      have h1 := ih (by omega)
      have h2 := length_queriesWith_r2BisectProgram_le (languageOracle O) reqFn
        (fun _ => 1) (fun p => pQ.eval p.1.length + 1)
        (x, τ₀, OracleComp.interpret (m := Id) (languageOracle O)
          (findCounts r (by omega) x τ₀ cs))
      simp only [Nat.add_sub_cancel] at h2
      rw [Nat.succ_mul]
      exact Nat.add_le_add h1 h2
  -- Full `ZPP^{NP[O(k · log n)]}` program.
  let prog (p : α × List Bool) : WordQueryComp Unit (Option Bool) := do
    let cs ← findCounts k le_rfl (enc p.1) p.2 []
    let b1 ← queryBit (encR2Q (true, enc p.1, p.2, 0, cs, 1))
    let b0 ← queryBit (encR2Q (true, enc p.1, p.2, 0, cs, 0))
    pure (if b1 && !b0 then some true else if b0 && !b1 then some false else none)
  let V (p : α × List Bool) : Option Bool :=
    OracleComp.interpret (m := Id) (languageOracle O) (prog p)
  have hppt : IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (prog p)) := by
    let encIn := encPair enc encBits
    let encC := encPair encIn (encList encNat)
    let encCB := encPair encC encBool
    have hprep : ComputableInPolyTime (fun p : α × List Bool => (enc p.1, p.2, ([] : List ℕ)))
        encIn (encPair encBits (encPair encBits (encList encNat))) := by
      have henc1 := ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
      fun_prop
    have hcs := (hfindCounts_ppt k le_rfl).preprocess hprep
    have hq1 : ComputableInPolyTime
        (fun q : (α × List Bool) × List ℕ => encR2Q (true, enc q.1.1, q.1.2, 0, q.2, 1))
        encC encBits := by
      have henc1 : ComputableInPolyTime (fun q : (α × List Bool) × List ℕ => enc q.1.1)
          encC encBits :=
        ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.encoding_comp (by fun_prop : ComputableInPolyTime
        (fun q : (α × List Bool) × List ℕ => (true, enc q.1.1, q.1.2, 0, q.2, 1)) encC encR2Q)
    have hq0 : ComputableInPolyTime
        (fun z : ((α × List Bool) × List ℕ) × Bool =>
          encR2Q (true, enc z.1.1.1, z.1.1.2, 0, z.1.2, 0))
        encCB encBits := by
      have henc1 : ComputableInPolyTime
          (fun z : ((α × List Bool) × List ℕ) × Bool => enc z.1.1.1) encCB encBits :=
        ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.fst enc encBits).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      exact ComputableInPolyTime.encoding_comp (by fun_prop : ComputableInPolyTime
        (fun z : ((α × List Bool) × List ℕ) × Bool =>
          (true, enc z.1.1.1, z.1.1.2, 0, z.1.2, 0)) encCB encR2Q)
    have hstep0 : IsOraclePPTOn encCB (encOption encBool)
        (fun z =>
          (fun b0 => if z.2 && !b0 then some true else if b0 && !z.2 then some false else none) <$>
            OracleComp.interpret ProbOracleComp.query
              (queryBit (encR2Q (true, enc z.1.1.1, z.1.1.2, 0, z.1.2, 0)))) :=
      (isOraclePPTOn_queryBit hq0).map_with (by fun_prop)
    let secondFn (p : α × List Bool) (cs : List ℕ) :=
      OracleComp.interpret ProbOracleComp.query
          (queryBit (encR2Q (true, enc p.1, p.2, 0, cs, 1))) >>= fun b1 =>
        (fun b0 => if b1 && !b0 then some true else if b0 && !b1 then some false else none) <$>
          OracleComp.interpret ProbOracleComp.query
            (queryBit (encR2Q (true, enc p.1, p.2, 0, cs, 0)))
    have hstep1 : IsOraclePPTOn encC (encOption encBool) (fun q => secondFn q.1 q.2) :=
      (isOraclePPTOn_queryBit hq1).bind_with hstep0
    refine (hcs.bind_with hstep1).congr fun p St oracle s => ?_
    refine congrArg (fun c => ProbOracleComp.runWith oracle c s) ?_
    unfold prog secondFn
    dsimp only
    rw [OracleComp.interpret_bind]
    refine congrArg (fun f => OracleComp.interpret ProbOracleComp.query _ >>= f)
      (funext fun cs => ?_)
    rw [OracleComp.interpret_bind]
    refine congrArg (fun f => OracleComp.interpret ProbOracleComp.query _ >>= f)
      (funext fun b1 => ?_)
    rw [OracleComp.interpret_bind, map_eq_pure_bind]
    rfl
  obtain ⟨cQ, hcQ⟩ := nat_size_poly_le pQ
  let c : ℕ := max 2 cQ
  refine mem_ZPPWithNPLog.mpr ⟨O, hO_NP, c, pCat, V, prog, hppt, fun _ => rfl, ?_, ?_⟩
  · -- Query-count bound `≤ c * (k * (Nat.log 2 n + 1)) + c`.
    intro a w
    unfold prog
    rw [OracleComp.queriesWith_bind, List.length_append, OracleComp.queriesWith_bind,
      List.length_append, OracleComp.queriesWith_bind, List.length_append,
      OracleComp.queriesWith_pure, List.length_nil, add_zero]
    have hfc := hfindCounts_queries k le_rfl (enc a) (List.ofFn w) []
    have hq1 : ∀ cs : List ℕ, (OracleComp.queriesWith (languageOracle O)
        (queryBit (encR2Q (true, enc a, List.ofFn w, 0, cs, 1)))).length = 1 := fun _ => by
      simp [queryBit]
    have hq0 : ∀ cs : List ℕ, (OracleComp.queriesWith (languageOracle O)
        (queryBit (encR2Q (true, enc a, List.ofFn w, 0, cs, 0)))).length = 1 := fun _ => by
      simp [queryBit]
    rw [hq1, hq0]
    have hsz := hcQ (enc a).length
    have hc1 : cQ ≤ c := le_max_right 2 cQ
    have hc2 : 2 ≤ c := le_max_left 2 cQ
    calc (OracleComp.queriesWith (languageOracle O)
            (findCounts k le_rfl (enc a) (List.ofFn w) [])).length + (1 + 1)
        ≤ k * (pQ.eval (enc a).length).size + 2 := by omega
      _ ≤ k * (cQ * (Nat.log 2 (enc a).length + 1)) + 2 := by gcongr
      _ = cQ * (k * (Nat.log 2 (enc a).length + 1)) + 2 := by ring
      _ ≤ c * (k * (Nat.log 2 (enc a).length + 1)) + c := by gcongr
  · -- Zero-error correctness and `≥ 1/2` success probability.
    intro a
    set n := (enc a).length
    set catLen := pCat.eval n
    have hcatLen : catLen = cc₁ * pc.eval n + cc₂ := hpCat_eval n
    set s := sFn n
    set uBound := uFn n
    have hs_eq : s = cs₁ * Nat.log2 n + cs₂ := hsFn_eq n
    have hu_eq : uBound = cu₁ * Nat.log2 n + cu₂ := huFn_eq n
    have hM'_a : M'.ValidOn A (enc a) catLen s uBound (· = encBool (f a)) := by
      rw [hcatLen, hs_eq, hu_eq]; exact hM' a
    obtain ⟨stTime, hst_valid, hst_min, hsum⟩ := sum_stageHaltTime_le hM'_a
      (fun out hout => by rw [hout]; simp)
    have hsim_exact := nonAdaptiveSimStage_exact (pTime := pTime) hnQ hst_valid (by simp) hst_min
    -- Helper: construct the canonical honest witness `(trueAnsList τ₀, trueWitList τ₀)` for any
    -- `τ₀`.
    let stageCfg (τ₀ : Fin catLen → Bool) (j : Fin (k + 1)) :=
      let prev := M'.stageRun A (enc a) catLen stTime τ₀ j.val (by omega)
      (M'.stage j).run (encPair encBits encBits (enc a, prev.1)) prev.2 (stTime j τ₀)
    let trueQs (τ₀ : Fin catLen → Bool) (r : Fin k) : List (List Bool) :=
      let cfg := stageCfg τ₀ ⟨r.val, by omega⟩
      (M'.round r).qGen ((enc a, cfg.tapes.output), List.ofFn cfg.catTape)
    let trueAns (τ₀ : Fin catLen → Bool) (r : Fin k) : List Bool :=
      (trueQs τ₀ r).map fun q => decide (q ∈ A)
    let trueCnt (τ₀ : Fin catLen → Bool) (r : Fin k) : ℕ := (trueAns τ₀ r).count true
    let witOf (q : List Bool) : List Bool :=
      if h : q ∈ A then Classical.choose ((hV_A q).1 h) else []
    let trueWits (τ₀ : Fin catLen → Bool) (r : Fin k) : List (List Bool) :=
      (trueQs τ₀ r).map witOf
    let trueW (τ₀ : Fin catLen → Bool) : R2W :=
      (List.ofFn (trueAns τ₀), List.ofFn (trueWits τ₀))
    have htrueQs_bd : ∀ (τ₀ : Fin catLen → Bool) (r : Fin k),
        (trueQs τ₀ r).length ≤ pQ.eval n ∧ ∀ q ∈ trueQs τ₀ r, q.length ≤ pQ.eval n := by
      intro τ₀ r
      have hlen_u : (stageCfg τ₀ ⟨r.val, by omega⟩).tapes.output.length ≤
          cu₁ * Nat.log2 n + cu₂ := by
        rw [← hu_eq]; exact (((hst_valid τ₀).1 ⟨r.val, by omega⟩).2.2.2 r.isLt).1
      exact hpQ r (enc a) _ _ hlen_u (by simp [catLen, n])
    have htrueAns_chk : ∀ (τ₀ : Fin catLen → Bool) (r : Fin k),
        checkRoundAns (trueQs τ₀ r) (trueAns τ₀ r) (trueWits τ₀ r) = true := by
      intro τ₀ r
      unfold checkRoundAns r2CheckRoundAns
      simp only [trueAns, trueWits, List.length_map, beq_self_eq_true, Bool.true_and,
        List.all_eq_true, List.mem_range]
      intro i hi
      have hgetA : ((trueQs τ₀ r).map fun q => decide (q ∈ A)).getD i false =
          decide ((trueQs τ₀ r)[i]'hi ∈ A) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
      have hgetQ : (trueQs τ₀ r).getD i [] = (trueQs τ₀ r)[i]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hgetW : ((trueQs τ₀ r).map witOf).getD i [] = witOf ((trueQs τ₀ r)[i]'hi) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
      rw [hgetA, hgetQ, hgetW]
      by_cases hm : (trueQs τ₀ r)[i]'hi ∈ A
      · have hspec := Classical.choose_spec ((hV_A ((trueQs τ₀ r)[i]'hi)).1 hm)
        simp only [hm, decide_true, Bool.not_true, Bool.false_or, witOf, ↓reduceDIte,
          Bool.and_eq_true, beq_iff_eq]
        exact hspec
      · simp [hm]
    have htrueW_len : ∀ τ₀ : Fin catLen → Bool,
        2 * (encR2W (trueW τ₀)).length + 1 ≤ pWit.eval n := by
      intro τ₀
      set Q := pQ.eval n
      set Ap := pA.eval Q
      have h1 : (encList encBits (List.ofFn (trueAns τ₀))).length ≤ k * (2 * Q + 1) := by
        have hb := length_encList_le encBits (List.ofFn (trueAns τ₀)) (b := Q) (fun l hl => by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
          simp only [encBits_apply, trueAns, List.length_map]
          exact (htrueQs_bd τ₀ r).1)
        simpa [List.length_ofFn] using hb
      have h2 : (encList (encList encBits) (List.ofFn (trueWits τ₀))).length ≤
          k * (2 * (Q * (2 * Ap + 1)) + 1) := by
        have hb := length_encList_le (encList encBits) (List.ofFn (trueWits τ₀))
          (b := Q * (2 * Ap + 1)) (fun ws hws => by
            obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hws
            have hb2 := length_encList_le encBits (trueWits τ₀ r) (b := Ap) (fun w hw => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
              simp only [encBits_apply, witOf]
              split_ifs with hm
              · exact (Classical.choose_spec ((hV_A q).1 hm)).1.le.trans
                  (poly_eval_mono pA ((htrueQs_bd τ₀ r).2 q hq))
              · simp)
            have hlenW : (trueWits τ₀ r).length ≤ Q := by
              simp only [trueWits, List.length_map]; exact (htrueQs_bd τ₀ r).1
            exact hb2.trans (Nat.mul_le_mul_right _ hlenW))
        simpa [List.length_ofFn] using hb
      have hpair : (encR2W (trueW τ₀)).length =
          2 * (encList encBits (List.ofFn (trueAns τ₀))).length + 1 +
            (encList (encList encBits) (List.ofFn (trueWits τ₀))).length := by
        simp [encR2W, trueW]
      have hpWit_eq : pWit.eval n =
          (8 * k + 10) * (Q + 1) * (Ap + 2) + (8 * k + 20) := by
        simp [pWit, Polynomial.eval_comp, Q, Ap]
      rw [hpair, hpWit_eq]
      nlinarith
    -- Soundness induction: if stages `0 .. j - 1` halt and `cs` matches `trueCnt` on `0 .. j - 1`,
    -- then any `w` with `checkRounds j` succeeding reaches the exact true state `stageRun j`.
    have hcheck_sound : ∀ (τ₀ : Fin catLen → Bool) (tag : Bool) (rTarget t : ℕ) (cs : List ℕ)
        (w : R2W) (j : ℕ) (hj : j ≤ k),
        (tag = true ∨ j ≤ rTarget) →
        (∀ i : Fin k, i.val < j → stTime ⟨i.val, by omega⟩ τ₀ ≤ pTime.eval n) →
        (∀ i : Fin k, i.val < j → cs.getD i.val 0 = trueCnt τ₀ i) →
        (checkRounds j hj (tag, enc a, List.ofFn τ₀, rTarget, cs, t) w).1 = true →
        checkRounds j hj (tag, enc a, List.ofFn τ₀, rTarget, cs, t) w =
          (true, (M'.stageRun A (enc a) catLen stTime τ₀ j (by omega)).1,
            List.ofFn (M'.stageRun A (enc a) catLen stTime τ₀ j (by omega)).2) := by
      intro τ₀ tag rTarget t cs w j hj hmode hhalt hcs hok
      induction j with
      | zero =>
        rw [hcheckRounds_zero, CatalyticNonAdaptiveStrongMachine.stageRun_zero]; simp [catLen, n]
      | succ j ih =>
        have hjlt : j < k := by omega
        have hmode_j : tag = true ∨ j < rTarget := by
          rcases hmode with rfl | hle
          · exact Or.inl rfl
          · exact Or.inr (by omega)
        have hprev_ok :
            (checkRounds j (by omega) (tag, enc a, List.ofFn τ₀, rTarget, cs, t) w).1 = true := by
          by_contra hf
          have hbf :
              (checkRounds j (by omega) (tag, enc a, List.ofFn τ₀, rTarget, cs, t) w).1 = false :=
            Bool.eq_false_iff.mpr hf
          have := hcheckRounds_false_prop j (j + 1) (Nat.le_succ j) hj _ w hbf
          rw [hok] at this; exact Bool.noConfusion this
        have hprev := ih (by omega)
          (hmode_j.imp id Nat.le_of_lt)
          (fun i hi => hhalt i (by omega)) (fun i hi => hcs i (by omega)) hprev_ok
        have hnot_skip : (!tag && decide (rTarget < j)) = false := by
          rcases hmode_j with rfl | h <;> simp; omega
        have hcond_cnt : (tag || decide (j < rTarget)) = true := by
          rcases hmode_j with rfl | h
          · simp
          · simp [h]
        have hnot_stop : (!tag && (j == rTarget)) = false := by
          rcases hmode_j with rfl | h <;> simp; omega
        have hsim := (hsim_exact τ₀ ⟨j, by omega⟩).1 (hhalt ⟨j, hjlt⟩ (Nat.lt_succ_self j))
        have hu_le : (stageCfg τ₀ ⟨j, by omega⟩).tapes.output.length ≤ uBound :=
          (((hst_valid τ₀).1 ⟨j, by omega⟩).2.2.2 hjlt).1
        dsimp only [stageCfg, uBound, n] at hu_le
        have hstep_eq : checkRounds (j + 1) hj (tag, enc a, List.ofFn τ₀, rTarget, cs, t) w =
            let qs := trueQs τ₀ ⟨j, hjlt⟩
            let ans := w.1.getD j []
            let wits := w.2.getD j []
            if !checkRoundAns qs ans wits then
              (false, [], List.ofFn (M'.stageRun A (enc a) catLen stTime τ₀ j (by omega)).2)
            else if !(ans.count true == cs.getD j 0) then
              (false, [], List.ofFn (M'.stageRun A (enc a) catLen stTime τ₀ j (by omega)).2)
            else guardedProcessAnswers (M'.round ⟨j, hjlt⟩) (enc a) uBound
              (stageCfg τ₀ ⟨j, by omega⟩).tapes.output
              (List.ofFn (stageCfg τ₀ ⟨j, by omega⟩).catTape) ans := by
          rw [hcheckRounds_succ j hj]
          dsimp only [simStage]
          rw [hprev]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_skip]
          rw [hsim]
          simp only [Bool.not_true, Bool.false_or, hu_le, decide_true, Bool.false_eq_true,
            ↓reduceIte, hcond_cnt, hnot_stop]
          rfl
        rw [hstep_eq] at hok ⊢
        dsimp only at hok ⊢
        by_cases hchkT : checkRoundAns (trueQs τ₀ ⟨j, hjlt⟩) (w.1.getD j []) (w.2.getD j []) = true
        · by_cases hcntT : (w.1.getD j []).count true = cs.getD j 0
          · obtain ⟨hlenA, himpA⟩ := hcheckRoundAns_sound _ _ _ hchkT
            have hans_eq : w.1.getD j [] = trueAns τ₀ ⟨j, hjlt⟩ := by
              refine list_bool_eq_of_imp_and_count_eq (by rw [hlenA]; simp [trueAns]) ?_ ?_
              · intro i hi hbi
                have hm := himpA i hi hbi
                simp only [trueAns, List.getElem_map, decide_eq_true_eq]
                exact hm
              · rw [hcntT, hcs ⟨j, hjlt⟩ (Nat.lt_succ_self j)]
            simp only [hchkT, hcntT, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
            rw [hans_eq]
            have hbd := (((hst_valid τ₀).1 ⟨j, by omega⟩).2.2.2 hjlt).2
            rw [guardedProcessAnswers_eq_of_bounded _ _ _ _ _ _ hbd]
            conv_rhs => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
            dsimp only
            simp only [hjlt, ↓reduceDIte, NonAdaptiveStrongRound.exec_eq]
            rw [ofFn_listToTape (by simp [NonAdaptiveStrongRound.processAnswers_snd_length])]
          · have hbe : ((w.1.getD j []).count true == cs.getD j 0) = false :=
              beq_false_of_ne hcntT
            simp only [hchkT, hbe, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte] at hok
        · have hcf := Bool.eq_false_iff.mpr hchkT
          simp only [hcf, Bool.not_false, ↓reduceIte] at hok
          exact Bool.noConfusion hok
    -- Completeness induction for the honest witness `trueW τ₀`.
    have hcheck_honest : ∀ (τ₀ : Fin catLen → Bool) (tag : Bool) (rTarget t : ℕ) (cs : List ℕ)
        (j : ℕ) (hj : j ≤ k),
        (tag = true ∨ j ≤ rTarget) →
        (∀ i : Fin k, i.val < j → stTime ⟨i.val, by omega⟩ τ₀ ≤ pTime.eval n) →
        (∀ i : Fin k, i.val < j → cs.getD i.val 0 = trueCnt τ₀ i) →
        checkRounds j hj (tag, enc a, List.ofFn τ₀, rTarget, cs, t) (trueW τ₀) =
          (true, (M'.stageRun A (enc a) catLen stTime τ₀ j (by omega)).1,
            List.ofFn (M'.stageRun A (enc a) catLen stTime τ₀ j (by omega)).2) := by
      intro τ₀ tag rTarget t cs j hj hmode hhalt hcs
      induction j with
      | zero =>
        rw [hcheckRounds_zero, CatalyticNonAdaptiveStrongMachine.stageRun_zero]; simp [catLen, n]
      | succ j ih =>
        have hjlt : j < k := by omega
        have hmode_j : tag = true ∨ j < rTarget := by
          rcases hmode with rfl | hle
          · exact Or.inl rfl
          · exact Or.inr (by omega)
        have hprev := ih (by omega)
          (hmode_j.imp id Nat.le_of_lt)
          (fun i hi => hhalt i (by omega)) (fun i hi => hcs i (by omega))
        have hnot_skip : (!tag && decide (rTarget < j)) = false := by
          rcases hmode_j with rfl | h <;> simp; omega
        have hcond_cnt : (tag || decide (j < rTarget)) = true := by
          rcases hmode_j with rfl | h
          · simp
          · simp [h]
        have hnot_stop : (!tag && (j == rTarget)) = false := by
          rcases hmode_j with rfl | h <;> simp; omega
        have hsim := (hsim_exact τ₀ ⟨j, by omega⟩).1 (hhalt ⟨j, hjlt⟩ (Nat.lt_succ_self j))
        have hu_le : (stageCfg τ₀ ⟨j, by omega⟩).tapes.output.length ≤ uBound :=
          (((hst_valid τ₀).1 ⟨j, by omega⟩).2.2.2 hjlt).1
        dsimp only [stageCfg, uBound, n] at hu_le
        have hgetA : (trueW τ₀).1.getD j [] = trueAns τ₀ ⟨j, hjlt⟩ := by
          simp [trueW, List.getD_eq_getElem?_getD, hjlt]
        have hgetW : (trueW τ₀).2.getD j [] = trueWits τ₀ ⟨j, hjlt⟩ := by
          simp [trueW, List.getD_eq_getElem?_getD, hjlt]
        rw [hcheckRounds_succ j hj]
        dsimp only [simStage]
        rw [hprev]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_skip]
        rw [hsim]
        have hchk_j : checkRoundAns (trueQs τ₀ ⟨j, hjlt⟩) (trueAns τ₀ ⟨j, hjlt⟩)
            (trueWits τ₀ ⟨j, hjlt⟩) = true := htrueAns_chk τ₀ ⟨j, hjlt⟩
        have hcs_j : (trueAns τ₀ ⟨j, hjlt⟩).count true = cs.getD j 0 :=
          (hcs ⟨j, hjlt⟩ (Nat.lt_succ_self j)).symm
        dsimp only [trueQs, stageCfg] at hchk_j
        simp only [Bool.not_true, Bool.false_or, hu_le, decide_true, Bool.false_eq_true,
          ↓reduceIte, hgetA, hgetW, hchk_j, hcond_cnt, hcs_j, beq_self_eq_true, hnot_stop]
        have hbd := (((hst_valid τ₀).1 ⟨j, by omega⟩).2.2.2 hjlt).2
        rw [guardedProcessAnswers_eq_of_bounded _ _ _ _ _ _ hbd]
        conv_rhs => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
        dsimp only
        simp only [hjlt, ↓reduceDIte, NonAdaptiveStrongRound.exec_eq]
        rw [ofFn_listToTape (by simp [NonAdaptiveStrongRound.processAnswers_snd_length])]
    -- Exact characterization of round-`r` census queries (`tag = false`).
    have hcensus_iff : ∀ (τ₀ : Fin catLen → Bool) (r : Fin k) (cs : List ℕ) (t : ℕ),
        (∀ i : Fin k, i.val ≤ r.val → stTime ⟨i.val, by omega⟩ τ₀ ≤ pTime.eval n) →
        (∀ i : Fin k, i.val < r.val → cs.getD i.val 0 = trueCnt τ₀ i) →
        (encR2Q (false, enc a, List.ofFn τ₀, r.val, cs, t) ∈ O ↔ t ≤ trueCnt τ₀ r) := by
      intro τ₀ r cs t hhalt hcs
      constructor
      · intro hmem
        obtain ⟨rawW, _, hV⟩ := (hmem_O_iff _).mp hmem
        unfold V_O V_O_struct r2V_O_struct at hV
        dsimp only at hV
        set w := (decR2WPad.decode rawW).1
        have hk_ok :
            (checkRounds k le_rfl (false, enc a, List.ofFn τ₀, r.val, cs, t) w).1 = true := by
          by_contra hf
          have hbf := Bool.eq_false_iff.mpr hf
          change (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k
            (false, enc a, List.ofFn τ₀, r.val, cs, t) w).1 = false at hbf
          rw [hbf] at hV; simp at hV
        have hr1_ok :
            (checkRounds (r.val + 1) (by omega)
              (false, enc a, List.ofFn τ₀, r.val, cs, t) w).1 = true := by
          by_contra hf
          have := hcheckRounds_false_prop (r.val + 1) k (by omega) le_rfl _ w
            (Bool.eq_false_iff.mpr hf)
          rw [hk_ok] at this; exact Bool.noConfusion this
        have hr_ok :
            (checkRounds r.val (by omega)
              (false, enc a, List.ofFn τ₀, r.val, cs, t) w).1 = true := by
          by_contra hf
          have := hcheckRounds_false_prop r.val (r.val + 1) (Nat.le_succ _) (by omega) _ w
            (Bool.eq_false_iff.mpr hf)
          rw [hr1_ok] at this; exact Bool.noConfusion this
        have hprev := hcheck_sound τ₀ false r.val t cs w r.val (by omega) (Or.inr le_rfl)
          (fun i hi => hhalt i (by omega)) hcs hr_ok
        have hsim := (hsim_exact τ₀ ⟨r.val, by omega⟩).1 (hhalt r le_rfl)
        have hu_le : (stageCfg τ₀ ⟨r.val, by omega⟩).tapes.output.length ≤ uBound :=
          (((hst_valid τ₀).1 ⟨r.val, by omega⟩).2.2.2 r.isLt).1
        dsimp only [stageCfg, uBound, n] at hu_le
        rw [hcheckRounds_succ r.val r.isLt] at hr1_ok
        dsimp only [simStage] at hr1_ok
        rw [hprev] at hr1_ok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Nat.lt_irrefl, decide_false, Bool.true_and, Bool.false_or] at hr1_ok
        rw [hsim] at hr1_ok
        simp only [Bool.not_true, Bool.false_or, hu_le, decide_true, Bool.false_eq_true,
          ↓reduceIte] at hr1_ok
        by_cases hchkT : checkRoundAns (trueQs τ₀ r) (w.1.getD r.val []) (w.2.getD r.val []) = true
        · by_cases htle : t ≤ (w.1.getD r.val []).count true
          · obtain ⟨hlenA, himpA⟩ := hcheckRoundAns_sound _ _ _ hchkT
            have hle_true := list_bool_count_le_of_imp (a := w.1.getD r.val []) (b := trueAns τ₀ r)
              (by rw [hlenA]; simp [trueAns]) (fun i hi hbi => by
                simp only [trueAns, List.getElem_map, decide_eq_true_eq]
                exact himpA i hi hbi)
            exact htle.trans hle_true
          · dsimp only [trueQs, stageCfg] at hchkT
            simp only [hchkT, htle, decide_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hr1_ok
        · have hcf := Bool.eq_false_iff.mpr hchkT
          dsimp only [trueQs, stageCfg] at hcf
          simp only [hcf, Bool.not_false, ↓reduceIte] at hr1_ok
          exact Bool.noConfusion hr1_ok
      · intro htle
        refine hmem_O_of_struct _ (trueW τ₀) ?_ (htrueW_len τ₀)
        have hprev := hcheck_honest τ₀ false r.val t cs r.val (by omega) (Or.inr le_rfl)
          (fun i hi => hhalt i (by omega)) hcs
        have hsim := (hsim_exact τ₀ ⟨r.val, by omega⟩).1 (hhalt r le_rfl)
        have hu_le : (stageCfg τ₀ ⟨r.val, by omega⟩).tapes.output.length ≤ uBound :=
          (((hst_valid τ₀).1 ⟨r.val, by omega⟩).2.2.2 r.isLt).1
        dsimp only [stageCfg, uBound, n] at hu_le
        have hgetA : (trueW τ₀).1.getD r.val [] = trueAns τ₀ r := by
          simp [trueW, List.getD_eq_getElem?_getD, r.isLt]
        have hgetW : (trueW τ₀).2.getD r.val [] = trueWits τ₀ r := by
          simp [trueW, List.getD_eq_getElem?_getD, r.isLt]
        have hr1 : checkRounds (r.val + 1) (by omega)
            (false, enc a, List.ofFn τ₀, r.val, cs, t) (trueW τ₀) =
            (true, [], List.ofFn (M'.stageRun A (enc a) catLen stTime τ₀ r.val (by omega)).2) := by
          rw [hcheckRounds_succ r.val r.isLt]
          dsimp only [simStage]
          rw [hprev]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Nat.lt_irrefl, decide_false, Bool.true_and, Bool.false_or]
          rw [hsim]
          have hchk_r := htrueAns_chk τ₀ r
          dsimp only [trueQs, stageCfg] at hchk_r
          have htle' : t ≤ (trueAns τ₀ r).count true := htle
          simp only [Bool.not_true, Bool.false_or, hu_le, decide_true, Bool.false_eq_true,
            ↓reduceIte, hgetA, hgetW, hchk_r, htle', beq_self_eq_true]
        have hskip : ∀ j (hj1 : r.val + 1 ≤ j) (hj2 : j ≤ k),
            (checkRounds j hj2 (false, enc a, List.ofFn τ₀, r.val, cs, t) (trueW τ₀)).1 = true := by
          intro j hj1 hj2
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
          induction d with
          | zero => simp [hr1]
          | succ d ih =>
            have hp := ih (by omega) (by omega)
            have heq_add : r.val + 1 + (d + 1) = (r.val + 1 + d) + 1 := by omega
            have hstep := hcheckRounds_succ (r.val + 1 + d) (by omega)
              (false, enc a, List.ofFn τ₀, r.val, cs, t) (trueW τ₀)
            change (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A
              (r.val + 1 + (d + 1)) _ _).1 = true
            rw [heq_add]
            change (checkRounds ((r.val + 1 + d) + 1) (by omega) _ _).1 = true
            rw [hstep]; dsimp only
            simp only [hp, Bool.not_true, Bool.false_eq_true, Bool.not_false, Bool.true_and,
              show r.val < r.val + 1 + d by omega, decide_true, ↓reduceIte]
        unfold V_O_struct r2V_O_struct
        have hkT : (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k
            (false, enc a, List.ofFn τ₀, r.val, cs, t) (trueW τ₀)).1 = true := hskip k r.isLt le_rfl
        dsimp only
        simp only [hkT, Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          r.isLt, decide_true]
    -- Helper for `Id`-monad `OracleComp.interpret_bind`.
    have hbindId : ∀ {β₁ β₂ : Type} (c : WordQueryComp Unit β₁) (f : β₁ → WordQueryComp Unit β₂),
        (OracleComp.interpret (m := Id) (languageOracle O) (c >>= f) : β₂) =
          OracleComp.interpret (m := Id) (languageOracle O)
            (f (OracleComp.interpret (m := Id) (languageOracle O) c)) :=
      fun c f => by rw [OracleComp.interpret_bind]; rfl
    -- Exact behavior of `findCounts m` whenever stages `0 .. m - 1` halt in time `≤ pTime.eval n`.
    have hfind_exact : ∀ (τ₀ : Fin catLen → Bool) (m : ℕ) (hm : m ≤ k),
        (∀ i : Fin k, i.val < m → stTime ⟨i.val, by omega⟩ τ₀ ≤ pTime.eval n) →
        let cs := OracleComp.interpret (m := Id) (languageOracle O)
          (findCounts m hm (enc a) (List.ofFn τ₀) [])
        cs.length = m ∧ ∀ i : Fin k, i.val < m → cs.getD i.val 0 = trueCnt τ₀ i := by
      intro τ₀ m hm hhalt
      induction m with
      | zero => exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ m ih =>
        have ih' := ih (by omega) fun i hi => hhalt i (by omega)
        set csPrev : List ℕ := OracleComp.interpret (m := Id) (languageOracle O)
          (findCounts m (by omega) (enc a) (List.ofFn τ₀) [])
        have hstep_val : (OracleComp.interpret (m := Id) (languageOracle O)
            (findCounts (m + 1) hm (enc a) (List.ofFn τ₀) []) : List ℕ) =
            csPrev ++ [((r2BisectStep (fun t =>
              decide (encR2Q (false, enc a, List.ofFn τ₀, m, csPrev, t) ∈ O)))^[
                ((pQ.eval n + 1) - 1).size] ⟨1, pQ.eval n + 1⟩).lo - 1] := by
          let reqFn : (List Bool × List Bool × List ℕ) → ℕ → List Bool :=
            fun p t => encR2Q (false, p.1, p.2.1, m, p.2.2, t)
          change (OracleComp.interpret (m := Id) (languageOracle O)
            (findCounts m (by omega) (enc a) (List.ofFn τ₀) [] >>= fun cs' =>
              r2BisectProgram reqFn (fun _ => 1) (fun p => pQ.eval p.1.length + 1)
                (enc a, List.ofFn τ₀, cs') >>= fun nextC => pure (cs' ++ [nextC - 1])) :
            List ℕ) = _
          rw [hbindId, hbindId, interpret_r2BisectProgram]
          rfl
        have htest_eq : ∀ t : ℕ,
            decide (encR2Q (false, enc a, List.ofFn τ₀, m, csPrev, t) ∈ O) =
              decide (t ≤ trueCnt τ₀ ⟨m, by omega⟩) := fun t =>
          decide_eq_decide.mpr (hcensus_iff τ₀ ⟨m, by omega⟩ csPrev t
            (fun i hi => hhalt i (by dsimp only at hi; omega)) ih'.2)
        have hbis_spec := iterate_r2BisectStep_spec (lo := 1) (hi := pQ.eval n + 1) (by omega)
          (test := fun t => decide (encR2Q (false, enc a, List.ofFn τ₀, m, csPrev, t) ∈ O))
          (fun t₁ t₂ _ h12 _ ht2 => by
            rw [htest_eq] at ht2 ⊢
            exact decide_eq_true (h12.trans (of_decide_eq_true ht2)))
        set kRes := ((r2BisectStep (fun t =>
          decide (encR2Q (false, enc a, List.ofFn τ₀, m, csPrev, t) ∈ O)))^[
            ((pQ.eval n + 1) - 1).size] ⟨1, pQ.eval n + 1⟩).lo
        have hcnt_le_pQ : trueCnt τ₀ ⟨m, by omega⟩ ≤ pQ.eval n := by
          calc trueCnt τ₀ ⟨m, by omega⟩ ≤ (trueAns τ₀ ⟨m, by omega⟩).length := List.count_le_length
            _ = (trueQs τ₀ ⟨m, by omega⟩).length := List.length_map _
            _ ≤ pQ.eval n := (htrueQs_bd τ₀ ⟨m, by omega⟩).1
        have hkRes_eq : kRes - 1 = trueCnt τ₀ ⟨m, by omega⟩ := by
          obtain ⟨hlo, hhi, htrue, hfalse⟩ := hbis_spec
          have h1 : kRes - 1 ≤ trueCnt τ₀ ⟨m, by omega⟩ := by
            by_cases hk1 : kRes = 1
            · omega
            · have ht := htrue (kRes - 1) (by omega) (by omega)
              rw [htest_eq] at ht
              exact of_decide_eq_true ht
          have h2 : trueCnt τ₀ ⟨m, by omega⟩ < kRes := by
            by_contra hge; push Not at hge
            have hf := hfalse (trueCnt τ₀ ⟨m, by omega⟩) hge (by omega)
            rw [htest_eq] at hf
            exact Bool.noConfusion ((decide_eq_true le_rfl).symm.trans hf)
          omega
        rw [hstep_val, hkRes_eq]
        refine ⟨by simp [ih'.1], fun i hi => ?_⟩
        by_cases him : i.val < m
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          simpa [List.getD_eq_getElem?_getD] using ih'.2 i him
        · have hival : i.val = m := by omega
          have hieq : i = ⟨m, by omega⟩ := Fin.ext hival
          rw [List.getD_eq_getElem?_getD, hival, List.getElem?_append_right (by omega), ih'.1,
            Nat.sub_self, hieq]
          rfl
    -- Final verdict evaluation for any `τ₀`.
    have hV_eval : ∀ (τ₀ : Fin catLen → Bool),
        let cs := OracleComp.interpret (m := Id) (languageOracle O)
          (findCounts k le_rfl (enc a) (List.ofFn τ₀) [])
        let b1 := decide (encR2Q (true, enc a, List.ofFn τ₀, 0, cs, 1) ∈ O)
        let b0 := decide (encR2Q (true, enc a, List.ofFn τ₀, 0, cs, 0) ∈ O)
        V (a, List.ofFn τ₀) =
          if b1 && !b0 then some true else if b0 && !b1 then some false else none := by
      intro τ₀
      unfold V prog
      rw [hbindId, hbindId, hbindId, interpret_queryBit, interpret_queryBit,
        OracleComp.interpret_pure]
      rfl
    constructor
    · -- Zero-error soundness on every `τ₀ : Fin catLen → Bool`.
      intro τ₀ b hb
      rw [hV_eval τ₀] at hb
      set cs : List ℕ := OracleComp.interpret (m := Id) (languageOracle O)
        (findCounts k le_rfl (enc a) (List.ofFn τ₀) [])
      by_cases hall : ∀ j : Fin (k + 1), stTime j τ₀ ≤ pTime.eval n
      · have hfc := hfind_exact τ₀ k le_rfl fun i _ => hall ⟨i.val, by omega⟩
        have hverdict : ∀ t : ℕ, encR2Q (true, enc a, List.ofFn τ₀, 0, cs, t) ∈ O →
            f a = decide (t ≠ 0) := by
          intro t hmem
          obtain ⟨rawW, _, hV⟩ := (hmem_O_iff _).mp hmem
          unfold V_O V_O_struct r2V_O_struct at hV; dsimp only at hV
          set w := (decR2WPad.decode rawW).1
          have hk_ok : (checkRounds k le_rfl (true, enc a, List.ofFn τ₀, 0, cs, t) w).1 = true := by
            by_contra hf
            have hbf := Bool.eq_false_iff.mpr hf
            change (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ w).1 = false at hbf
            rw [hbf] at hV; simp at hV
          have hst := hcheck_sound τ₀ true 0 t cs w k le_rfl (Or.inl rfl)
            (fun i _ => hall ⟨i.val, by omega⟩) (fun i _ => hfc.2 i i.isLt) hk_ok
          change r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ w = _ at hst
          rw [hst] at hV
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hV
          rw [(hsim_exact τ₀ ⟨k, Nat.lt_succ_self k⟩).1 (hall ⟨k, Nat.lt_succ_self k⟩)] at hV
          simp only [Bool.true_and, beq_iff_eq] at hV
          have hout_eq : (stageCfg τ₀ ⟨k, Nat.lt_succ_self k⟩).tapes.output = encBool (f a) := by
            have hfin := (hst_valid τ₀).2.2
            conv_lhs at hfin => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
            simpa only [Nat.lt_irrefl, ↓reduceDIte] using hfin
          rw [hout_eq] at hV
          exact encBool.injective hV
        split_ifs at hb with h1 h0
        · cases hb
          have hfa := hverdict 1 (of_decide_eq_true ((Bool.and_eq_true _ _).mp h1).1)
          simp [hLf a, hfa]
        · cases hb
          have hfa := hverdict 0 (of_decide_eq_true ((Bool.and_eq_true _ _).mp h0).1)
          simp [hLf a, hfa]
      · -- Some stage fails to halt within `pTime.eval n`: both verdict queries return `false`.
        push Not at hall
        have hex : ∃ j : ℕ, ∃ hj : j < k + 1, pTime.eval n < stTime ⟨j, hj⟩ τ₀ := by
          obtain ⟨j, hj⟩ := hall; exact ⟨j.val, j.isLt, hj⟩
        let j₀ := Nat.find hex
        have hj₀_spec := Nat.find_spec hex
        obtain ⟨hj₀_lt, hj₀_gt⟩ := hj₀_spec
        have hlt_j₀ : ∀ i : Fin k, i.val < j₀ → stTime ⟨i.val, by omega⟩ τ₀ ≤ pTime.eval n := by
          intro i hi
          by_contra hgt; push Not at hgt
          exact Nat.find_min hex hi ⟨by omega, hgt⟩
        have hcs_j₀ : ∀ i : Fin k, i.val < j₀ → cs.getD i.val 0 = trueCnt τ₀ i := by
          have hm : min j₀ k ≤ k := Nat.min_le_right _ _
          have hfc := hfind_exact τ₀ (min j₀ k) hm fun i hi => hlt_j₀ i (by omega)
          -- Note `cs` is obtained by appending `k - min j₀ k` elements to `findCounts (min j₀ k)`.
          have hprefix : ∀ (r₁ r₂ : ℕ) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ k) (i : ℕ),
              i < r₁ →
              (OracleComp.interpret (m := Id) (languageOracle O)
                (findCounts r₂ h2 (enc a) (List.ofFn τ₀) [])).getD i 0 =
              (OracleComp.interpret (m := Id) (languageOracle O)
                (findCounts r₁ (h12.trans h2) (enc a) (List.ofFn τ₀) [])).getD i 0 := by
            intro r₁ r₂ h12 h2 i hi
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
            induction d with
            | zero => rfl
            | succ d ih =>
              have hpureId : ∀ {β : Type} (v : β),
                  (OracleComp.interpret (m := Id) (languageOracle O)
                    (pure v : WordQueryComp Unit β) : β) = v :=
                fun _ => rfl
              have hlen_ge : ∀ (r : ℕ) (hr : r ≤ k) (init : List ℕ),
                  init.length + r = (OracleComp.interpret (m := Id) (languageOracle O)
                    (findCounts r hr (enc a) (List.ofFn τ₀) init)).length := by
                intro r hr init
                induction r generalizing init with
                | zero => rfl
                | succ r ihr =>
                  let reqFn : (List Bool × List Bool × List ℕ) → ℕ → List Bool :=
                    fun p t => encR2Q (false, p.1, p.2.1, r, p.2.2, t)
                  change init.length + (r + 1) = (OracleComp.interpret (m := Id) (languageOracle O)
                    (findCounts r (by omega) (enc a) (List.ofFn τ₀) init >>= fun cs' =>
                      r2BisectProgram reqFn (fun _ => 1) (fun p => pQ.eval p.1.length + 1)
                        (enc a, List.ofFn τ₀, cs') >>=
                        fun nextC => pure (cs' ++ [nextC - 1]))).length
                  rw [hbindId, hbindId, hpureId, List.length_append, List.length_singleton]
                  have := ihr (by omega) init; omega
              have hlen_cur : r₁ + d = (OracleComp.interpret (m := Id) (languageOracle O)
                  (findCounts (r₁ + d) (by omega) (enc a) (List.ofFn τ₀) [])).length := by
                simpa using hlen_ge (r₁ + d) (by omega) []
              let reqFn : (List Bool × List Bool × List ℕ) → ℕ → List Bool :=
                fun p t => encR2Q (false, p.1, p.2.1, r₁ + d, p.2.2, t)
              change (OracleComp.interpret (m := Id) (languageOracle O)
                (findCounts (r₁ + d) (by omega) (enc a) (List.ofFn τ₀) [] >>= fun cs' =>
                  r2BisectProgram reqFn (fun _ => 1) (fun p => pQ.eval p.1.length + 1)
                    (enc a, List.ofFn τ₀, cs') >>=
                    fun nextC => pure (cs' ++ [nextC - 1]))).getD i 0 = _
              rw [hbindId, hbindId, hpureId, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
              simpa [List.getD_eq_getElem?_getD] using ih (by omega) (by omega)
          intro i hi
          have hi' : i.val < min j₀ k := by omega
          rw [hprefix (min j₀ k) k hm le_rfl i.val hi']
          exact hfc.2 i hi'
        have hnot_mem : ∀ t : ℕ, encR2Q (true, enc a, List.ofFn τ₀, 0, cs, t) ∉ O := by
          intro t hmem
          obtain ⟨rawW, _, hV⟩ := (hmem_O_iff _).mp hmem
          unfold V_O V_O_struct r2V_O_struct at hV; dsimp only at hV
          set w := (decR2WPad.decode rawW).1
          have hk_ok : (checkRounds k le_rfl (true, enc a, List.ofFn τ₀, 0, cs, t) w).1 = true := by
            by_contra hf
            have hbf := Bool.eq_false_iff.mpr hf
            change (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ w).1 = false at hbf
            rw [hbf] at hV; simp at hV
          by_cases hj₀k : j₀ < k
          · have hj₀_ok :
                (checkRounds j₀ hj₀k.le (true, enc a, List.ofFn τ₀, 0, cs, t) w).1 = true := by
              by_contra hf
              have := hcheckRounds_false_prop j₀ k hj₀k.le le_rfl _ w (Bool.eq_false_iff.mpr hf)
              rw [hk_ok] at this; exact Bool.noConfusion this
            have hprev := hcheck_sound τ₀ true 0 t cs w j₀ hj₀k.le (Or.inl rfl) hlt_j₀ hcs_j₀ hj₀_ok
            have hfail := (hsim_exact τ₀ ⟨j₀, hj₀_lt⟩).2 hj₀_gt
            dsimp only at hfail
            have hj₀1_false :
                (checkRounds (j₀ + 1) hj₀k (true, enc a, List.ofFn τ₀, 0, cs, t) w).1 = false := by
              rw [hcheckRounds_succ j₀ hj₀k]; dsimp only [simStage]
              rw [hprev]
              simp only [Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
              rw [hfail]; simp
            have := hcheckRounds_false_prop (j₀ + 1) k hj₀k le_rfl _ w hj₀1_false
            rw [hk_ok] at this; exact Bool.noConfusion this
          · have hj₀_eq : j₀ = k := by omega
            have hst := hcheck_sound τ₀ true 0 t cs w k le_rfl (Or.inl rfl)
              (fun i _ => hlt_j₀ i (by omega)) (fun i _ => hcs_j₀ i (by omega)) hk_ok
            change r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ w = _ at hst
            rw [hst] at hV
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hV
            have hj₀_fin : (⟨j₀, hj₀_lt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj₀_eq
            have hfail := (hsim_exact τ₀ ⟨k, Nat.lt_succ_self k⟩).2 (hj₀_fin ▸ hj₀_gt)
            rw [hfail] at hV; simp at hV
        rw [decide_eq_false (hnot_mem 1), decide_eq_false (hnot_mem 0)] at hb
        simp at hb
    · -- At least half of `τ₀ : Fin catLen → Bool` satisfy `∑ j, stTime j τ₀ ≤ pTime.eval n`.
      have hmarkov := markov_fin_bool (fun r => ∑ j : Fin (k + 1), stTime j r) hsum
      have hB_le : 2 * ((k + 1) * 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1) *
          (2 * n + uBound + 3) * storageBound Bool (Fin nQ) kWork (kWork * s) * (catLen + 2)) ≤
          pTime.eval n := by
        rw [hs_eq, hu_eq]; exact nonAdaptivePTime_ge k kWork nQ cs₁ cs₂ cu₁ cu₂ pCat n
      refine hmarkov.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun τ₀ hτ₀ => ?_))
      have hall : ∀ j : Fin (k + 1), stTime j τ₀ ≤ pTime.eval n := fun j =>
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
          (Finset.mem_filter.mp hτ₀).2).trans hB_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hV_eval τ₀]
      set cs := OracleComp.interpret (m := Id) (languageOracle O)
        (findCounts k le_rfl (enc a) (List.ofFn τ₀) [])
      have hfc := hfind_exact τ₀ k le_rfl fun i _ => hall ⟨i.val, by omega⟩
      have hverdict_iff : ∀ t : ℕ,
          encR2Q (true, enc a, List.ofFn τ₀, 0, cs, t) ∈ O ↔ f a = decide (t ≠ 0) := by
        intro t
        constructor
        · intro hmem
          obtain ⟨rawW, _, hV⟩ := (hmem_O_iff _).mp hmem
          unfold V_O V_O_struct r2V_O_struct at hV; dsimp only at hV
          set w := (decR2WPad.decode rawW).1
          have hk_ok : (checkRounds k le_rfl (true, enc a, List.ofFn τ₀, 0, cs, t) w).1 = true := by
            by_contra hf
            have hbf := Bool.eq_false_iff.mpr hf
            change (r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ w).1 = false at hbf
            rw [hbf] at hV; simp at hV
          have hst := hcheck_sound τ₀ true 0 t cs w k le_rfl (Or.inl rfl)
            (fun i _ => hall ⟨i.val, by omega⟩) (fun i _ => hfc.2 i i.isLt) hk_ok
          change r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ w = _ at hst
          rw [hst] at hV
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hV
          rw [(hsim_exact τ₀ ⟨k, Nat.lt_succ_self k⟩).1 (hall ⟨k, Nat.lt_succ_self k⟩)] at hV
          simp only [Bool.true_and, beq_iff_eq] at hV
          have hout_eq : (stageCfg τ₀ ⟨k, Nat.lt_succ_self k⟩).tapes.output = encBool (f a) := by
            have hfin := (hst_valid τ₀).2.2
            conv_lhs at hfin => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
            simpa only [Nat.lt_irrefl, ↓reduceDIte] using hfin
          rw [hout_eq] at hV
          exact encBool.injective hV
        · intro hfeq
          refine hmem_O_of_struct _ (trueW τ₀) ?_ (htrueW_len τ₀)
          unfold V_O_struct r2V_O_struct
          have hhon := hcheck_honest τ₀ true 0 t cs k le_rfl (Or.inl rfl)
            (fun i _ => hall ⟨i.val, by omega⟩) (fun i _ => hfc.2 i i.isLt)
          change r2CheckRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pCat pTime pA V_A k _ (trueW τ₀) = _ at hhon
          dsimp only
          rw [hhon]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [(hsim_exact τ₀ ⟨k, Nat.lt_succ_self k⟩).1 (hall ⟨k, Nat.lt_succ_self k⟩)]
          have hout_eq : (stageCfg τ₀ ⟨k, Nat.lt_succ_self k⟩).tapes.output = encBool (f a) := by
            have hfin := (hst_valid τ₀).2.2
            conv_lhs at hfin => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
            simpa only [Nat.lt_irrefl, ↓reduceDIte] using hfin
          rw [hout_eq, hfeq]; simp
      have hb1 : decide (encR2Q (true, enc a, List.ofFn τ₀, 0, cs, 1) ∈ O) = f a := by
        cases hfa : f a
        · exact decide_eq_false (by rw [hverdict_iff 1, hfa]; decide)
        · exact decide_eq_true ((hverdict_iff 1).mpr (by rw [hfa]; decide))
      have hb0 : decide (encR2Q (true, enc a, List.ofFn τ₀, 0, cs, 0) ∈ O) = !f a := by
        cases hfa : f a
        · exact decide_eq_true ((hverdict_iff 0).mpr (by rw [hfa]; decide))
        · exact decide_eq_false (by rw [hverdict_iff 0, hfa]; decide)
      rw [hb1, hb0]
      cases f a <;> simp

end Remark2NPLog

end Papers.arxiv_2512_09374
