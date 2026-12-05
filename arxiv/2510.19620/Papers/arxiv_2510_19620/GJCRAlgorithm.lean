module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.Complexity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Droop-GJCR Committee Computation (Theorem 4.5)

This module formalizes the algorithmic half of Theorem 4.5 (`theorem:droop_existence`,
`arxiv_v2.tex:324-326, 1344-1410`) of Becker and Frank (`arXiv:2510.19620`): for any rational
`α > k / (k + 1)`, the executable greedy justified candidate representation algorithm
`computeGJCRCommittee` runs in polynomial time in `(I, α)` and produces a well-formed committee
of size `k` satisfying `α`-EJR+.

## Main definitions

- `Papers.arxiv_2510_19620.setCommitteeBit`: sets candidate bit `c` in a length-`m` mask.
- `Papers.arxiv_2510_19620.gjcrLevelStepExec`: single level-`ℓ` greedy GJCR step.
- `Papers.arxiv_2510_19620.padCommitteeStep`: pads a partial committee mask up to size `k`.
- `Papers.arxiv_2510_19620.computeGJCRCommittee`: executable Droop-GJCR algorithm.

## Main results

- `Papers.arxiv_2510_19620.computableInPolyTime_computeGJCRCommittee`:
  polynomial-time computability jointly in `(I, α)`.
- `Papers.arxiv_2510_19620.computeGJCRCommittee_correct`:
  exactness and `α`-EJR+ guarantee for every well-formed `I` and rational `α > k / (k + 1)`.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open scoped BigOperators

/-- Set bit `c` of a length-`m` bit-mask to `true`. -/
def setCommitteeBit (m : ℕ) (W : List Bool) (c : ℕ) : List Bool :=
  (List.range m).map (fun j ↦ decide (j = c) || W.getD j false)

private theorem length_setCommitteeBit (m : ℕ) (W : List Bool) (c : ℕ) :
    (setCommitteeBit m W c).length = m := by
  simp [setCommitteeBit]

private theorem getD_setCommitteeBit (m : ℕ) (W : List Bool) (c j : ℕ) (hj : j < m) :
    (setCommitteeBit m W c).getD j false = (decide (j = c) || W.getD j false) := by
  simp [setCommitteeBit, List.getD_eq_getElem?_getD, hj]

/-- One greedy step of GJCR at level `ℓ` with rational quota `a / b`: add the first candidate
`c ∉ W` whose active support satisfies `a * (ℓ * n) ≤ |N_ℓ(c)| * (b * k)`. -/
def gjcrLevelStepExec (x : EncodedElection) (a b ℓ : ℕ) (W : List Bool) : List Bool :=
  let m := x.numCandidates
  let n := x.ballots.length
  let k := min m x.k
  match (List.range m).find? (fun c ↦
    !(W.getD c false) &&
      decide (a * (ℓ * n) ≤
        (x.ballots.countP (fun bl ↦
          bl.getD c false &&
            decide ((List.range m).countP (fun j ↦ bl.getD j false && W.getD j false) < ℓ))) *
          (b * k))) with
  | some c => setCommitteeBit m W c
  | none => W

/-- Pad a committee bit-mask `W` of length `m` up to `k` set bits by setting the first `false`
entries to `true`. -/
def padCommitteeStep (m k : ℕ) (W : List Bool) : List Bool :=
  if W.count true < k then
    match (List.range m).find? (fun c ↦ !(W.getD c false)) with
    | some c => setCommitteeBit m W c
    | none => W
  else W

/-- Executable polynomial-time GJCR committee computation for rational `α > k / (k + 1)`
(Theorem 4.5, `arxiv_v2.tex:324-326`). -/
def computeGJCRCommittee (x : EncodedElection) (α : ℚ) : List Bool :=
  let m := x.numCandidates
  let k := min m x.k
  let a := α.num.toNat
  let b := α.den
  let W0 := ((List.range k).map (fun i ↦ k - i)).foldl
    (fun W ℓ ↦ (gjcrLevelStepExec x a b ℓ)^[m] W)
    (List.replicate m false)
  (padCommitteeStep m k)^[k] W0

private theorem length_gjcrLevelStepExec (x : EncodedElection) (a b ℓ : ℕ) (W : List Bool)
    (hW : W.length = x.numCandidates) :
    (gjcrLevelStepExec x a b ℓ W).length = x.numCandidates := by
  unfold gjcrLevelStepExec
  dsimp only
  cases (List.range x.numCandidates).find? _ with
  | none => exact hW
  | some c => exact length_setCommitteeBit _ _ _

private theorem length_padCommitteeStep (m k : ℕ) (W : List Bool) (hW : W.length = m) :
    (padCommitteeStep m k W).length = m := by
  unfold padCommitteeStep
  split_ifs
  · cases (List.range m).find? (fun c ↦ !(W.getD c false)) with
    | none => exact hW
    | some c => exact length_setCommitteeBit _ _ _
  · exact hW

private theorem count_true_eq_countP_range (l : List Bool) :
    l.count true = (List.range l.length).countP (fun j ↦ l.getD j false) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.count_cons, List.countP_cons,
      List.countP_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih]
    cases a <;> simp [Nat.add_comm]

private theorem count_true_setCommitteeBit (m : ℕ) (W : List Bool) (c : ℕ) (hW : W.length = m)
    (hcm : c < m) (hc : W.getD c false = false) :
    (setCommitteeBit m W c).count true = W.count true + 1 := by
  rw [count_true_eq_countP_range (setCommitteeBit m W c), count_true_eq_countP_range W,
    length_setCommitteeBit, hW]
  have hdiff : ∀ j ∈ List.range m,
      ((setCommitteeBit m W c).getD j false) = (decide (j = c) || W.getD j false) :=
    fun j hj ↦ getD_setCommitteeBit m W c j (List.mem_range.mp hj)
  rw [List.countP_congr (fun j hj ↦ by rw [hdiff j hj]), ← card_filter_fin_eq_countP_range,
    ← card_filter_fin_eq_countP_range]
  have hEq : Finset.univ.filter (fun j : Fin m ↦ (decide (j.val = c) || W.getD j.val false) =
    true) =
      insert ⟨c, hcm⟩ (Finset.univ.filter (fun j : Fin m ↦ W.getD j.val false = true)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_insert, Fin.ext_iff]
  rw [hEq, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, Bool.false_eq_true,
    not_false_eq_true]

private theorem computableInPolyTime_gjcrLevelStepExec :
    ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦
        gjcrLevelStepExec q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encEncodedElection (encPair encNat encNat)) encUnary) encBits)
      encBits := by
  unfold gjcrLevelStepExec
  let encQ :=
    encPair (encPair (encPair encEncodedElection (encPair encNat encNat)) encUnary) encBits
  have hE : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.1.1) encQ encEncodedElection :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hM : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.1.1.numCandidates)
      encQ encUnary :=
    encEncodedElection_numCandidates_polyTime hE
  have hB : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.1.1.ballots)
      encQ (encList encBits) :=
    encEncodedElection_ballots_polyTime hE
  have hK : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.1.1.k) encQ encNat :=
    encEncodedElection_k_polyTime hE
  have hA : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.1.2.1) encQ encNat :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hDen : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.1.2.2) encQ encNat :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hL : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.1.2) encQ encUnary :=
    (snd _ _).comp (fst _ _)
  have hW : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦ q.2) encQ encBits :=
    snd _ _
  have hfind : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦
        (List.range q.1.1.1.numCandidates).find? (fun c ↦
          !(q.2.getD c false) &&
            decide (q.1.1.2.1 * (q.1.2 * q.1.1.1.ballots.length) ≤
              (q.1.1.1.ballots.countP (fun bl ↦
                bl.getD c false &&
                  decide ((List.range q.1.1.1.numCandidates).countP
                    (fun j ↦ bl.getD j false && q.2.getD j false) < q.1.2))) *
                (q.1.1.2.2 * min q.1.1.1.numCandidates q.1.1.1.k))))
      encQ (encOption encUnary) := by
    refine findWithInput (range.comp hM) ?_
    have hnot : ComputableInPolyTime
        (fun p : (((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ ↦
          !(p.1.2.getD p.2 false))
        (encPair encQ encUnary) encBool :=
      bool_not.comp (bitsGetDWithInput (hW.comp (fst _ _)) (snd _ _) false)
    have hact : ComputableInPolyTime
        (fun p : (((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ ↦
          p.1.1.1.1.ballots.countP (fun bl ↦
            bl.getD p.2 false &&
              decide ((List.range p.1.1.1.1.numCandidates).countP
                (fun j ↦ bl.getD j false && p.1.2.getD j false) < p.1.1.2)))
        (encPair encQ encUnary) encUnary := by
      refine countPWithInput (hB.comp (fst _ _)) ?_
      have h1 : ComputableInPolyTime
          (fun r : ((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × List Bool ↦
            r.2.getD r.1.2 false)
          (encPair (encPair encQ encUnary) encBits) encBool :=
        bitsGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) false
      have h2 : ComputableInPolyTime
          (fun r : ((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × List Bool ↦
            (List.range r.1.1.1.1.1.numCandidates).countP
              (fun j ↦ r.2.getD j false && r.1.1.2.getD j false))
          (encPair (encPair encQ encUnary) encBits) encUnary := by
        refine countPWithInput (range.comp ((hM.comp (fst _ _)).comp (fst _ _))) ?_
        have hbl : ComputableInPolyTime
            (fun s : (((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × List Bool) × ℕ ↦
              s.1.2.getD s.2 false)
            (encPair (encPair (encPair encQ encUnary) encBits) encUnary) encBool :=
          bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false
        have hwj : ComputableInPolyTime
            (fun s : (((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × List Bool) × ℕ ↦
              s.1.1.1.2.getD s.2 false)
            (encPair (encPair (encPair encQ encUnary) encBits) encUnary) encBool :=
          bitsGetDWithInput (((hW.comp (fst _ _)).comp (fst _ _)).comp (fst _ _)) (snd _ _) false
        exact bool_and' hbl hwj
      exact bool_and' h1 (unary_lt' h2 ((hL.comp (fst _ _)).comp (fst _ _)))
    have hlhs : ComputableInPolyTime
        (fun p : (((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ ↦
          p.1.1.1.2.1 * (p.1.1.2 * p.1.1.1.1.ballots.length))
        (encPair encQ encUnary) encNat :=
      binary_mul' (hA.comp (fst _ _))
        (unary_to_binary.comp (unary_mul' (hL.comp (fst _ _))
          (((length_list encBits).comp hB).comp (fst _ _))))
    have hrhs : ComputableInPolyTime
        (fun p : (((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ ↦
          (p.1.1.1.1.ballots.countP (fun bl ↦
            bl.getD p.2 false &&
              decide ((List.range p.1.1.1.1.numCandidates).countP
                (fun j ↦ bl.getD j false && p.1.2.getD j false) < p.1.1.2))) *
            (p.1.1.1.2.2 * min p.1.1.1.1.numCandidates p.1.1.1.1.k))
        (encPair encQ encUnary) encNat :=
      binary_mul' (unary_to_binary.comp hact)
        (binary_mul' (hDen.comp (fst _ _))
          (unary_to_binary.comp (binary_min_unary' (hM.comp (fst _ _)) (hK.comp (fst _ _)))))
    exact bool_and' hnot (binary_le' hlhs hrhs)
  have hset : ComputableInPolyTime
      (fun p : ((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) ↦
        setCommitteeBit p.1.1.1.1.numCandidates p.1.2 p.2)
      (encPair encQ encUnary) encBits := by
    unfold setCommitteeBit
    have hmap : ComputableInPolyTime
        (fun p : ((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) ↦
          (List.range p.1.1.1.1.numCandidates).map
            (fun j ↦ decide (j = p.2) || p.1.2.getD j false))
        (encPair encQ encUnary) (encList encBool) := by
      refine mapWithInput (range.comp (hM.comp (fst _ _))) ?_
      have heq : ComputableInPolyTime
          (fun r : ((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × ℕ ↦
            decide (r.2 = r.1.2))
          (encPair (encPair encQ encUnary) encUnary) encBool :=
        decide_eq' (snd _ _) ((snd _ _).comp (fst _ _))
      have hget : ComputableInPolyTime
          (fun r : ((((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × ℕ ↦
            r.1.1.2.getD r.2 false)
          (encPair (encPair encQ encUnary) encUnary) encBool :=
        bitsGetDWithInput ((hW.comp (fst _ _)).comp (fst _ _)) (snd _ _) false
      exact bool_or' heq hget
    exact (bits_encList_polyTime encBool).2.comp hmap
  have hmatch : (fun q : ((EncodedElection × (ℕ × ℕ)) × ℕ) × List Bool ↦
      match (List.range q.1.1.1.numCandidates).find? (fun c ↦
        !(q.2.getD c false) &&
          decide (q.1.1.2.1 * (q.1.2 * q.1.1.1.ballots.length) ≤
            (q.1.1.1.ballots.countP (fun bl ↦
              bl.getD c false &&
                decide ((List.range q.1.1.1.numCandidates).countP
                  (fun j ↦ bl.getD j false && q.2.getD j false) < q.1.2))) *
              (q.1.1.2.2 * min q.1.1.1.numCandidates q.1.1.1.k))) with
      | some c => setCommitteeBit q.1.1.1.numCandidates q.2 c
      | none => q.2) =
      fun q ↦
        let opt := (List.range q.1.1.1.numCandidates).find? (fun c ↦
          !(q.2.getD c false) &&
            decide (q.1.1.2.1 * (q.1.2 * q.1.1.1.ballots.length) ≤
              (q.1.1.1.ballots.countP (fun bl ↦
                bl.getD c false &&
                  decide ((List.range q.1.1.1.numCandidates).countP
                    (fun j ↦ bl.getD j false && q.2.getD j false) < q.1.2))) *
                (q.1.1.2.2 * min q.1.1.1.numCandidates q.1.1.1.k)))
        if opt.isSome then setCommitteeBit q.1.1.1.numCandidates q.2 (opt.getD 0) else q.2 := by
    funext q; cases (List.range q.1.1.1.numCandidates).find? _ <;> rfl
  rw [hmatch]
  exact ite' (optionIsSome hfind)
    (hset.comp (ComputableInPolyTime.pair (enc₁ := encQ) (enc₂ := encUnary) id'
      (optionGetDWithInput hfind (const 0))))
    hW

/-- Theorem 4.5 (Turing-machine complexity): `computeGJCRCommittee` is computable in polynomial
time jointly in `(I, α)`. -/
theorem computableInPolyTime_computeGJCRCommittee :
    ComputableInPolyTime (fun p : EncodedElection × ℚ ↦ computeGJCRCommittee p.1 p.2)
      (encPair encEncodedElection encRat) encBits := by
  unfold computeGJCRCommittee
  have hab : ComputableInPolyTime
      (fun p : EncodedElection × ℚ ↦ (p.1, (p.2.num.toNat, p.2.den)))
      (encPair encEncodedElection encRat)
      (encPair encEncodedElection (encPair encNat encNat)) := by
    have hnum : ComputableInPolyTime (fun p : EncodedElection × ℚ ↦ p.2.num.toNat)
        (encPair encEncodedElection encRat) encNat :=
      intBin_toNat.comp (rat_num.comp (snd _ _))
    have hden : ComputableInPolyTime (fun p : EncodedElection × ℚ ↦ p.2.den)
        (encPair encEncodedElection encRat) encNat :=
      rat_den.comp (snd _ _)
    exact ComputableInPolyTime.pair (enc₁ := encEncodedElection) (enc₂ := encPair encNat encNat)
      (fst _ _) (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat) hnum hden)
  have hinner : ComputableInPolyTime
      (fun q : ((EncodedElection × (ℕ × ℕ)) × List Bool) × ℕ ↦
        (gjcrLevelStepExec q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2)^[q.1.1.1.numCandidates] q.1.2)
      (encPair (encPair (encPair encEncodedElection (encPair encNat encNat)) encBits) encUnary)
      encBits := by
    have hpar : ComputableInPolyTime
        (fun q : ((EncodedElection × (ℕ × ℕ)) × List Bool) × ℕ ↦ (q.1.1, q.2))
        (encPair (encPair (encPair encEncodedElection (encPair encNat encNat)) encBits) encUnary)
        (encPair (encPair encEncodedElection (encPair encNat encNat)) encUnary) :=
      ComputableInPolyTime.pair (enc₁ := encPair encEncodedElection (encPair encNat encNat))
        (enc₂ := encUnary) ((fst _ _).comp (fst _ _)) (snd _ _)
    have hcnt : ComputableInPolyTime
        (fun q : ((EncodedElection × (ℕ × ℕ)) × List Bool) × ℕ ↦ q.1.1.1.numCandidates)
        (encPair (encPair (encPair encEncodedElection (encPair encNat encNat)) encBits) encUnary)
        encUnary :=
      encEncodedElection_numCandidates_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hinit : ComputableInPolyTime
        (fun q : ((EncodedElection × (ℕ × ℕ)) × List Bool) × ℕ ↦ q.1.2)
        (encPair (encPair (encPair encEncodedElection (encPair encNat encNat)) encBits) encUnary)
        encBits :=
      (snd _ _).comp (fst _ _)
    refine iterateWith (step := fun par W ↦ gjcrLevelStepExec par.1.1 par.1.2.1 par.1.2.2 par.2 W)
      hpar hcnt hinit computableInPolyTime_gjcrLevelStepExec
      (bound := fun q ↦ q.1.1.1.numCandidates + q.1.2.length)
      (PolyBounded.add hcnt.polyBounded (length_bits.comp hinit).polyBounded) ?_
    intro q i _
    simp only [encBits_apply]
    have hstep_le : ∀ W : List Bool,
        (gjcrLevelStepExec q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 W).length ≤
          max q.1.1.1.numCandidates W.length := by
      intro W
      unfold gjcrLevelStepExec
      dsimp only
      cases (List.range q.1.1.1.numCandidates).find? _ with
      | none => exact le_max_right _ _
      | some c => rw [length_setCommitteeBit]; exact le_max_left _ _
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h := hstep_le ((fun W ↦ gjcrLevelStepExec q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 W)^[i] q.1.2)
      omega
  have hW0 : ComputableInPolyTime
      (fun p : EncodedElection × ℚ ↦
        ((List.range (min p.1.numCandidates p.1.k)).map
          (fun i ↦ min p.1.numCandidates p.1.k - i)).foldl
          (fun W ℓ ↦ (gjcrLevelStepExec p.1 p.2.num.toNat p.2.den ℓ)^[p.1.numCandidates] W)
          (List.replicate p.1.numCandidates false))
      (encPair encEncodedElection encRat) encBits := by
    have hk_u : ComputableInPolyTime
        (fun p : EncodedElection × ℚ ↦ min p.1.numCandidates p.1.k)
        (encPair encEncodedElection encRat) encUnary :=
      binary_min_unary' (by fun_prop) (by fun_prop)
    have hlist : ComputableInPolyTime
        (fun p : EncodedElection × ℚ ↦
          (List.range (min p.1.numCandidates p.1.k)).map
            (fun i ↦ min p.1.numCandidates p.1.k - i))
        (encPair encEncodedElection encRat) (encList encUnary) := by
      refine mapWithInput (range.comp hk_u) ?_
      exact unary_sub' (hk_u.comp (fst _ _)) (snd _ _)
    have hinit : ComputableInPolyTime
        (fun p : EncodedElection × ℚ ↦ List.replicate p.1.numCandidates false)
        (encPair encEncodedElection encRat) encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate (by fun_prop) (const false))
    refine foldlWith
      (step := fun par W ℓ ↦ (gjcrLevelStepExec par.1 par.2.1 par.2.2 ℓ)^[par.1.numCandidates] W)
      hab hlist hinit hinner
      (B := fun p ↦ p.1.numCandidates)
      (encEncodedElection_numCandidates_polyTime (fst _ _)).polyBounded ?_
    intro p i _
    simp only [encBits_apply]
    have hlen_inv : ∀ (l : List ℕ) (W : List Bool), W.length = p.1.numCandidates →
        (l.foldl (fun W ℓ ↦ (gjcrLevelStepExec p.1 p.2.num.toNat p.2.den ℓ)^[p.1.numCandidates] W)
          W).length = p.1.numCandidates := by
      intro l
      induction l with
      | nil => intro W hW; exact hW
      | cons ℓ t ih =>
        intro W hW
        simp only [List.foldl_cons]
        apply ih
        have hstep_len : ∀ j, ((gjcrLevelStepExec p.1 p.2.num.toNat p.2.den ℓ)^[j] W).length =
            p.1.numCandidates := by
          intro j; induction j with
          | zero => exact hW
          | succ j ihj =>
            rw [Function.iterate_succ_apply']; exact length_gjcrLevelStepExec _ _ _ _ _ ihj
        exact hstep_len p.1.numCandidates
    rw [hlen_inv _ _ (List.length_replicate ..)]
  have hpad_step : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool ↦ padCommitteeStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
    unfold padCommitteeStep
    have hcnt : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool ↦ q.2.count true)
        (encPair (encPair encUnary encUnary) encBits) encUnary := by
      have hcp : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × List Bool ↦ q.2.countP (fun b ↦ b == true))
          (encPair (encPair encUnary encUnary) encBits) encUnary :=
        countPWith (encA := encBool) (encL := encBits) (encP := encBool)
          (test := fun p : Bool × Bool ↦ p.2 == p.1) (by fun_prop) (const true) (snd _ _)
      refine hcp.of_enc_eq fun q ↦ ?_
      simp [List.count_eq_countP]
    have hfind : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool ↦ (List.range q.1.1).find? (fun c ↦ !(q.2.getD c false)))
        (encPair (encPair encUnary encUnary) encBits) (encOption encUnary) := by
      refine findWithInput (range.comp ((fst _ _).comp (fst _ _))) ?_
      exact bool_not.comp (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false)
    have hset : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ ↦ setCommitteeBit p.1.1.1 p.1.2 p.2)
        (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encBits := by
      unfold setCommitteeBit
      refine (bits_encList_polyTime encBool).2.comp ?_
      refine mapWithInput (range.comp (((fst _ _).comp (fst _ _)).comp (fst _ _))) ?_
      have heq : ComputableInPolyTime
          (fun r : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ decide (r.2 = r.1.2))
          (encPair (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encUnary)
          encBool :=
        decide_eq' (snd _ _) ((snd _ _).comp (fst _ _))
      have hget : ComputableInPolyTime
          (fun r : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.2.getD r.2 false)
          (encPair (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encUnary)
          encBool :=
        bitsGetDWithInput (((snd _ _).comp (fst _ _)).comp (fst _ _)) (snd _ _) false
      exact bool_or' heq hget
    have hmatch : (fun q : (ℕ × ℕ) × List Bool ↦
        if q.2.count true < q.1.2 then
          match (List.range q.1.1).find? (fun c ↦ !(q.2.getD c false)) with
          | some c => setCommitteeBit q.1.1 q.2 c
          | none => q.2
        else q.2) =
        fun q ↦
          if decide (q.2.count true < q.1.2) then
            let opt := (List.range q.1.1).find? (fun c ↦ !(q.2.getD c false))
            if opt.isSome then setCommitteeBit q.1.1 q.2 (opt.getD 0) else q.2
          else q.2 := by
      funext q
      by_cases hlt : q.2.count true < q.1.2
      · simp only [hlt, decide_true, ↓reduceIte]
        cases (List.range q.1.1).find? (fun c ↦ !(q.2.getD c false)) <;> rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hmatch]
    refine ite' (unary_lt' hcnt ((snd _ _).comp (fst _ _)))
      (ite' (optionIsSome hfind)
        (hset.comp (ComputableInPolyTime.pair (enc₁ := encPair (encPair encUnary encUnary) encBits)
          (enc₂ := encUnary) id' (optionGetDWithInput hfind (const 0))))
        (snd _ _))
      (snd _ _)
  have hk_u : ComputableInPolyTime
      (fun p : EncodedElection × ℚ ↦ min p.1.numCandidates p.1.k)
      (encPair encEncodedElection encRat) encUnary :=
    binary_min_unary' (by fun_prop) (by fun_prop)
  have hpar_pad : ComputableInPolyTime
      (fun p : EncodedElection × ℚ ↦ (p.1.numCandidates, min p.1.numCandidates p.1.k))
      (encPair encEncodedElection encRat) (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair (enc₁ := encUnary) (enc₂ := encUnary)
      (by fun_prop : ComputableInPolyTime (fun p : EncodedElection × ℚ ↦ p.1.numCandidates)
        _ encUnary) hk_u
  refine iterateWith (step :=
    fun par W ↦ padCommitteeStep par.1 par.2 W) hpar_pad hk_u hW0 hpad_step
    (bound := fun p ↦ p.1.numCandidates)
    (encEncodedElection_numCandidates_polyTime (fst _ _)).polyBounded ?_
  intro p i _
  simp only [encBits_apply]
  let W0_p : List Bool := ((List.range (min p.1.numCandidates p.1.k)).map
      (fun i ↦ min p.1.numCandidates p.1.k - i)).foldl
      (fun W ℓ ↦ (gjcrLevelStepExec p.1 p.2.num.toNat p.2.den ℓ)^[p.1.numCandidates] W)
      (List.replicate p.1.numCandidates false)
  have hW0_len : W0_p.length = p.1.numCandidates := by
    have hlen_inv : ∀ (l : List ℕ) (W : List Bool), W.length = p.1.numCandidates →
        (l.foldl (fun W ℓ ↦ (gjcrLevelStepExec p.1 p.2.num.toNat p.2.den ℓ)^[p.1.numCandidates] W)
          W).length = p.1.numCandidates := by
      intro l
      induction l with
      | nil => intro W hW; exact hW
      | cons ℓ t ih =>
        intro W hW
        simp only [List.foldl_cons]
        apply ih
        have hstep_len : ∀ j, ((gjcrLevelStepExec p.1 p.2.num.toNat p.2.den ℓ)^[j] W).length =
            p.1.numCandidates := by
          intro j; induction j with
          | zero => exact hW
          | succ j ihj =>
            rw [Function.iterate_succ_apply']; exact length_gjcrLevelStepExec _ _ _ _ _ ihj
        exact hstep_len p.1.numCandidates
    exact hlen_inv _ _ (List.length_replicate ..)
  have hpad_len : ∀ j, ((padCommitteeStep p.1.numCandidates
      (min p.1.numCandidates p.1.k))^[j] W0_p).length = p.1.numCandidates := by
    intro j; induction j with
    | zero => exact hW0_len
    | succ j ihj => rw [Function.iterate_succ_apply']; exact length_padCommitteeStep _ _ _ ihj
  exact le_of_eq (hpad_len i)

/-- Pricing invariant for the executable GJCR state on `x.toElection hx`. -/
private def ExecGJCRInv (x : EncodedElection) (hx : x.WellFormed) (α : ℝ) (curLevel : ℕ)
    (W : List Bool) (price : Fin x.ballots.length → ℝ) : Prop :=
  let E := x.toElection hx
  let Wset : Finset (Fin x.numCandidates) :=
    Finset.univ.filter (fun c ↦ W.getD c.val false = true)
  W.length = x.numCandidates ∧
  (∑ v : Fin x.ballots.length, price v = (Wset.card : ℝ)) ∧
  (∀ v, 0 ≤ price v) ∧
  (∀ v, ∃ r : ℕ, r ≤ (E.approvals v ∩ Wset).card ∧
    (r = 0 → price v = 0) ∧
    (∀ m : ℕ, 0 < r → r ≤ m → m ≤ curLevel →
      price v ≤ (r : ℝ) / (α * (m : ℝ) * ((Fintype.card (Fin x.ballots.length) : ℝ) /
        (E.size : ℝ))))) ∧
  (∀ v, curLevel < (E.approvals v ∩ Wset).card →
    price v ≤ (E.size : ℝ) / (α * (Fintype.card (Fin x.ballots.length) : ℝ))) ∧
  (∀ ℓ : ℕ, curLevel < ℓ → ℓ ≤ E.size →
    ∀ c : Fin x.numCandidates, c ∉ Wset →
      ((E.activeSupporters Wset ℓ c).card : ℝ) <
        α * (ℓ : ℝ) * ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)))

private theorem execGJCR_step_inv (x : EncodedElection) (hx : x.WellFormed) (α : ℚ)
    (hαpos : 0 < α) {ℓ : ℕ} (hℓpos : 0 < ℓ) (hℓle : ℓ ≤ x.k)
    {W : List Bool} {price : Fin x.ballots.length → ℝ}
    (hinv : ExecGJCRInv x hx (α : ℝ) ℓ W price) :
    ∃ price',
      (∀ v, price v ≤ price' v) ∧
      (gjcrLevelStepExec x α.num.toNat α.den ℓ W = W →
        ExecGJCRInv x hx (α : ℝ) (ℓ - 1) W price) ∧
      (gjcrLevelStepExec x α.num.toNat α.den ℓ W ≠ W →
        ExecGJCRInv x hx (α : ℝ) ℓ (gjcrLevelStepExec x α.num.toNat α.den ℓ W) price' ∧
        (Finset.univ.filter (fun c : Fin x.numCandidates ↦
          (gjcrLevelStepExec x α.num.toNat α.den ℓ W).getD c.val false = true)).card =
          (Finset.univ.filter (fun c : Fin x.numCandidates ↦ W.getD c.val false = true)).card + 1)
    := by
  let E := x.toElection hx
  let Wset : Finset (Fin x.numCandidates) :=
    Finset.univ.filter (fun c ↦ W.getD c.val false = true)
  have hαr : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hαpos
  have ha_pos : (0 : ℤ) < α.num := Rat.num_pos.mpr hαpos
  have hb_pos : 0 < α.den := α.den_pos
  have hαeq : (α : ℝ) = (α.num.toNat : ℝ) / (α.den : ℝ) := by
    have hnum : (α.num.toNat : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt ha_pos)
    have hq : α = (α.num.toNat : ℚ) / (α.den : ℚ) := by
      calc α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
        _ = (α.num.toNat : ℚ) / (α.den : ℚ) := by rw [← hnum]; rfl
    have hr : (α : ℝ) = ((α.num.toNat : ℚ) / (α.den : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hr
  have hk_min : min x.numCandidates x.k = x.k := Nat.min_eq_right hx.k_le
  have hcond_iff : ∀ c : Fin x.numCandidates,
      (α.num.toNat * (ℓ * x.ballots.length) ≤
        (x.ballots.countP (fun bl ↦
          bl.getD c.val false &&
            decide ((List.range x.numCandidates).countP
              (fun j ↦ bl.getD j false && W.getD j false) < ℓ))) *
          (α.den * x.k)) ↔
      (α : ℝ) * (ℓ : ℝ) * ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) ≤
        ((E.activeSupporters Wset ℓ c).card : ℝ) := by
    intro c
    have hcnt : x.ballots.countP (fun bl ↦
        bl.getD c.val false &&
          decide ((List.range x.numCandidates).countP
            (fun j ↦ bl.getD j false && W.getD j false) < ℓ)) =
        (E.activeSupporters Wset ℓ c).card := by
      rw [list_countP_eq_range _ []]
      have h2 : (E.activeSupporters Wset ℓ c).card =
          (Finset.univ.filter (fun v : Fin x.ballots.length ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ Wset).card < ℓ)).card := by
        congr 1; ext v
        rw [E.mem_activeSupporters_iff (W := Wset) (ℓ := ℓ) (c := c), Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      rw [h2]
      symm
      refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
      have hinter : (E.approvals v ∩ Wset).card =
          (List.range x.numCandidates).countP
            (fun j ↦ (x.ballots.getD v.val []).getD j false && W.getD j false) := by
        rw [← card_filter_fin_eq_countP_range]
        congr 1; ext j
        dsimp only [E, Wset]
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_toElection_approvals_iff, Bool.and_eq_true]
      dsimp only [E]
      simp only [Bool.and_eq_true, decide_eq_true_eq, mem_toElection_approvals_iff]
      rw [hinter]
    rw [hcnt, hαeq, Fintype.card_fin]
    have hEsize : E.size = x.k := x.toElection_size hx
    have hbkr : (0 : ℝ) < (α.den : ℝ) * (x.k : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hx.k_pos)
    rw [hEsize]
    constructor
    · intro h
      have hr : ((α.num.toNat * (ℓ * x.ballots.length) : ℕ) : ℝ) ≤
          (((E.activeSupporters Wset ℓ c).card * (α.den * x.k) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hr
      have hdiv : ((α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.ballots.length : ℝ))) /
          ((α.den : ℝ) * (x.k : ℝ)) ≤ ((E.activeSupporters Wset ℓ c).card : ℝ) :=
        (div_le_iff₀ hbkr).mpr hr
      have hEq : (α.num.toNat : ℝ) / (α.den : ℝ) * (ℓ : ℝ) *
          ((x.ballots.length : ℝ) / (x.k : ℝ)) =
          (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.ballots.length : ℝ)) /
            ((α.den : ℝ) * (x.k : ℝ)) := by
        have hbr : (α.den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hb_pos)
        have hkr : (x.k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hx.k_pos)
        field_simp [hbr, hkr]
      linarith
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hbkr)
      have hcancel : (α.num.toNat : ℝ) / (α.den : ℝ) * (ℓ : ℝ) *
          ((x.ballots.length : ℝ) / (x.k : ℝ)) * ((α.den : ℝ) * (x.k : ℝ)) =
          (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.ballots.length : ℝ)) := by
        have hbr : (α.den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hb_pos)
        have hkr : (x.k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hx.k_pos)
        field_simp [hbr, hkr]
      have hr : (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.ballots.length : ℝ)) ≤
          ((E.activeSupporters Wset ℓ c).card : ℝ) * ((α.den : ℝ) * (x.k : ℝ)) := by
        linarith
      exact_mod_cast hr
  dsimp only [ExecGJCRInv] at hinv
  rcases hinv with ⟨hWlen, hsum, hnonneg, hlow, hhigh, hdone⟩
  unfold gjcrLevelStepExec
  dsimp only
  simp only [hk_min]
  cases hfind : (List.range x.numCandidates).find? (fun c ↦
    !(W.getD c false) &&
      decide (α.num.toNat * (ℓ * x.ballots.length) ≤
        (x.ballots.countP (fun bl ↦
          bl.getD c false &&
            decide ((List.range x.numCandidates).countP
              (fun j ↦ bl.getD j false && W.getD j false) < ℓ))) *
          (α.den * x.k))) with
  | none =>
    refine ⟨price, fun _ ↦ le_rfl, fun _ ↦ ?_, fun hne ↦ (hne rfl).elim⟩
    have hnone := List.find?_eq_none.mp hfind
    refine ⟨hWlen, hsum, hnonneg, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
      exact ⟨r, hrle, hr0, fun m hrpos hrm hm ↦ hrbd m hrpos hrm (by omega)⟩
    · intro v hgt
      by_cases hgt' : ℓ < (E.approvals v ∩ Wset).card
      · exact hhigh v hgt'
      · obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
        by_cases hr0' : r = 0
        · rw [hr0 hr0']
          exact div_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (le_of_lt hαr) (Nat.cast_nonneg _))
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0'
          have hr_le_ℓ : r ≤ ℓ := by dsimp only [E, Wset] at hrle hgt'; omega
          have hqpos : 0 < (α : ℝ) * (ℓ : ℝ) *
              ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) :=
            mul_pos (mul_pos hαr (Nat.cast_pos.mpr hℓpos)) E.hareQuota_pos
          have h := hrbd ℓ hrpos hr_le_ℓ le_rfl
          have hle1 : (r : ℝ) / ((α : ℝ) * (ℓ : ℝ) *
              ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) ≤
              (ℓ : ℝ) / ((α : ℝ) * (ℓ : ℝ) *
              ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hr_le_ℓ) (le_of_lt hqpos)
          have hEq : (ℓ : ℝ) / ((α : ℝ) * (ℓ : ℝ) *
              ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) =
              (E.size : ℝ) / ((α : ℝ) * (Fintype.card (Fin x.ballots.length) : ℝ)) := by
            have hℓr : (ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hℓpos)
            have hnr : (Fintype.card (Fin x.ballots.length) : ℝ) ≠ 0 :=
              ne_of_gt E.numVoters_pos_real
            have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
            field_simp [hℓr, hnr, hkr, ne_of_gt hαr]
          linarith
    · intro ℓ' hℓ' hℓ'k c hcW
      by_cases hℓ'gt : ℓ < ℓ'
      · exact hdone ℓ' hℓ'gt hℓ'k c hcW
      · have hℓ'eq : ℓ' = ℓ := by omega
        subst hℓ'eq
        by_contra hge
        push Not at hge
        have hfalse := hnone c.val (List.mem_range.mpr c.isLt)
        have hcw : W.getD c.val false = false := by
          cases h : W.getD c.val false
          · rfl
          · exfalso; exact hcW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hcond := (hcond_iff c).mpr hge
        rw [hcw] at hfalse
        simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hfalse
        exact hfalse hcond
  | some c =>
    have hpred := List.find?_some hfind
    have hcm : c < x.numCandidates := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpred
    have hcw : W.getD c false = false := hpred.1
    have hcW : (⟨c, hcm⟩ : Fin x.numCandidates) ∉ Wset := by
      dsimp only [Wset]
      rw [Finset.mem_filter]
      rintro ⟨_, h⟩
      rw [hcw] at h; cases h
    have hcard : (α : ℝ) * (ℓ : ℝ) *
        ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) ≤
        ((E.activeSupporters Wset ℓ ⟨c, hcm⟩).card : ℝ) :=
      (hcond_iff ⟨c, hcm⟩).mp hpred.2
    let Nc := E.activeSupporters Wset ℓ ⟨c, hcm⟩
    let price' : Fin x.ballots.length → ℝ :=
      fun v ↦ if v ∈ Nc then price v + 1 / (Nc.card : ℝ) else price v
    have hWset' : Finset.univ.filter (fun j : Fin x.numCandidates ↦
        (setCommitteeBit x.numCandidates W c).getD j.val false = true) =
        insert ⟨c, hcm⟩ Wset := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        getD_setCommitteeBit _ _ _ _ j.isLt, Bool.or_eq_true, decide_eq_true_eq,
        Finset.mem_insert, Fin.ext_iff, Wset]
    have hqpos : 0 < (α : ℝ) * (ℓ : ℝ) *
        ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) :=
      mul_pos (mul_pos hαr (Nat.cast_pos.mpr hℓpos)) E.hareQuota_pos
    have hNc_pos : (0 : ℝ) < (Nc.card : ℝ) := lt_of_lt_of_le hqpos hcard
    have hNc_ne : (Nc.card : ℝ) ≠ 0 := ne_of_gt hNc_pos
    refine ⟨price', fun v ↦ by
        dsimp [price']
        split_ifs
        · linarith [div_nonneg zero_le_one (le_of_lt hNc_pos)]
        · exact le_rfl,
      fun hEq ↦ by
        exfalso
        have hget := congrArg (fun l : List Bool ↦ l.getD c false) hEq
        rw [getD_setCommitteeBit _ _ _ _ hcm, hcw] at hget
        simp at hget,
      fun _ ↦ ⟨?_, by rw [hWset', Finset.card_insert_of_notMem hcW]⟩⟩
    refine ⟨length_setCommitteeBit _ _ _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hWset']
      have hsum_ite : ∑ v : Fin x.ballots.length,
          (if v ∈ Nc then price v + 1 / (Nc.card : ℝ) else price v) =
          (∑ v, price v) + ∑ v, (if v ∈ Nc then 1 / (Nc.card : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      rw [show ∑ v, price' v = ∑ v, (if v ∈ Nc then price v + 1 / (Nc.card : ℝ) else price v)
        from rfl, hsum_ite, hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one_div_cancel hNc_ne, Finset.card_insert_of_notMem hcW,
        Nat.cast_add, Nat.cast_one]
    · intro v
      dsimp only [price']
      split_ifs
      · exact add_nonneg (hnonneg v) (div_nonneg zero_le_one (le_of_lt hNc_pos))
      · exact hnonneg v
    · intro v
      rw [hWset']
      by_cases hv : v ∈ Nc
      · have hmem : (⟨c, hcm⟩ : Fin x.numCandidates) ∈ E.approvals v :=
          (E.mem_activeSupporters_iff.mp hv).1
        have hlt : (E.approvals v ∩ Wset).card < ℓ := (E.mem_activeSupporters_iff.mp hv).2
        obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
        have hcard_ins : (E.approvals v ∩ insert ⟨c, hcm⟩ Wset).card =
            (E.approvals v ∩ Wset).card + 1 := by
          rw [Finset.inter_insert_of_mem hmem, Finset.card_insert_of_notMem]
          intro hm; exact hcW (Finset.mem_inter.mp hm).2
        refine ⟨r + 1, by dsimp only [E, Wset] at hrle hcard_ins ⊢; omega, fun h ↦ by omega,
          fun m _ hrm hmℓ ↦ ?_⟩
        have hstep : 1 / (Nc.card : ℝ) ≤
            1 / ((α : ℝ) * (ℓ : ℝ) *
              ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) :=
          one_div_le_one_div_of_le hqpos hcard
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hqm_pos : 0 < (α : ℝ) * (m : ℝ) *
            ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) :=
          mul_pos (mul_pos hαr hmpos) E.hareQuota_pos
        have hqm_le : (α : ℝ) * (m : ℝ) *
            ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) ≤
            (α : ℝ) * (ℓ : ℝ) * ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ)) := by
          have h1 : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hmℓ
          have h2 : (α : ℝ) * (m : ℝ) ≤ (α : ℝ) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hαr)
          exact mul_le_mul_of_nonneg_right h2 (le_of_lt E.hareQuota_pos)
        have hstep_m : 1 / (Nc.card : ℝ) ≤
            1 / ((α : ℝ) * (m : ℝ) *
              ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) :=
          le_trans hstep (one_div_le_one_div_of_le hqm_pos hqm_le)
        dsimp only [price']
        simp only [hv, ↓reduceIte]
        by_cases hr_zero : r = 0
        · rw [hr0 hr_zero, zero_add, hr_zero]; simpa using hstep_m
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr_zero
          have hprev := hrbd m hrpos (by omega) hmℓ
          have hadd : (r : ℝ) / ((α : ℝ) * (m : ℝ) *
                ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) +
              1 / ((α : ℝ) * (m : ℝ) *
                ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) =
              ((r + 1 : ℕ) : ℝ) / ((α : ℝ) * (m : ℝ) *
                ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) := by
            push_cast; ring
          linarith
      · obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
        dsimp only [price']
        simp only [hv, ↓reduceIte]
        exact ⟨r, le_trans hrle (Finset.card_le_card
          (Finset.inter_subset_inter_left (Finset.subset_insert _ _))), hr0, hrbd⟩
    · intro v hgt
      rw [hWset'] at hgt
      by_cases hv : v ∈ Nc
      · have hlt : (E.approvals v ∩ Wset).card < ℓ := (E.mem_activeSupporters_iff.mp hv).2
        have hmem : (⟨c, hcm⟩ : Fin x.numCandidates) ∈ E.approvals v :=
          (E.mem_activeSupporters_iff.mp hv).1
        have hcard_ins : (E.approvals v ∩ insert ⟨c, hcm⟩ Wset).card =
            (E.approvals v ∩ Wset).card + 1 := by
          rw [Finset.inter_insert_of_mem hmem, Finset.card_insert_of_notMem]
          intro hm; exact hcW (Finset.mem_inter.mp hm).2
        dsimp only [E, Wset] at hgt hlt hcard_ins
        omega
      · dsimp only [price']
        simp only [hv, ↓reduceIte]
        by_cases hmem : (⟨c, hcm⟩ : Fin x.numCandidates) ∈ E.approvals v
        · have hge : ℓ ≤ (E.approvals v ∩ Wset).card := by
            by_contra hlt; push Not at hlt
            exact hv (E.mem_activeSupporters_iff.mpr ⟨hmem, hlt⟩)
          by_cases hgt' : ℓ < (E.approvals v ∩ Wset).card
          · exact hhigh v hgt'
          · obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
            by_cases hr_zero : r = 0
            · rw [hr0 hr_zero]
              exact div_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (le_of_lt hαr) (Nat.cast_nonneg _))
            · have hrpos : 0 < r := Nat.pos_of_ne_zero hr_zero
              have hr_le_ℓ : r ≤ ℓ := by dsimp only [E, Wset] at hrle hgt'; omega
              have h := hrbd ℓ hrpos hr_le_ℓ le_rfl
              have hle1 : (r : ℝ) / ((α : ℝ) * (ℓ : ℝ) *
                  ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) ≤
                  (ℓ : ℝ) / ((α : ℝ) * (ℓ : ℝ) *
                  ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hr_le_ℓ) (le_of_lt hqpos)
              have hEq : (ℓ : ℝ) / ((α : ℝ) * (ℓ : ℝ) *
                  ((Fintype.card (Fin x.ballots.length) : ℝ) / (E.size : ℝ))) =
                  (E.size : ℝ) / ((α : ℝ) * (Fintype.card (Fin x.ballots.length) : ℝ)) := by
                have hℓr : (ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hℓpos)
                have hnr : (Fintype.card (Fin x.ballots.length) : ℝ) ≠ 0 :=
                  ne_of_gt E.numVoters_pos_real
                have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
                field_simp [hℓr, hnr, hkr, ne_of_gt hαr]
              linarith
        · have hinter : E.approvals v ∩ insert ⟨c, hcm⟩ Wset = E.approvals v ∩ Wset :=
            Finset.inter_insert_of_notMem hmem
          rw [hinter] at hgt
          exact hhigh v hgt
    · intro ℓ' hℓ' hℓ'k c' hc'
      rw [hWset'] at hc'
      have hc'W : c' ∉ Wset := fun hm ↦ hc' (Finset.mem_insert_of_mem hm)
      have hsub : E.activeSupporters (insert ⟨c, hcm⟩ Wset) ℓ' c' ⊆
          E.activeSupporters Wset ℓ' c' := by
        intro v hv
        rw [E.mem_activeSupporters_iff] at hv ⊢
        exact ⟨hv.1, lt_of_le_of_lt
          (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert _ _))) hv.2⟩
      have hle_c : ((E.activeSupporters (insert ⟨c, hcm⟩ Wset) ℓ' c').card : ℝ) ≤
          ((E.activeSupporters Wset ℓ' c').card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [hWset']
      exact lt_of_le_of_lt hle_c (hdone ℓ' hℓ' hℓ'k c' hc'W)

/-- Theorem 4.5 (correctness of polynomial-time Droop-GJCR):
for every well-formed `x` and rational `α > k / (k + 1)`, `computeGJCRCommittee x α` produces a
well-formed size-`k` committee satisfying `α`-EJR+. -/
theorem computeGJCRCommittee_correct (x : EncodedElection) (hx : x.WellFormed) (α : ℚ)
    (hα : (x.k : ℝ) / ((x.k : ℝ) + 1) < (α : ℝ)) :
    let y : EncodedElectionCommittee := ⟨x, computeGJCRCommittee x α⟩
    y.WellFormed ∧ (x.toElection hx).SatisfiesAlphaEJRPlus (α : ℝ) y.toCommittee := by
  have hk_pos : 0 < x.k := hx.k_pos
  have hαr : (0 : ℝ) < (α : ℝ) := lt_trans (by positivity) hα
  have hαpos : (0 : ℚ) < α := by exact_mod_cast hαr
  have hk_min : min x.numCandidates x.k = x.k := Nat.min_eq_right hx.k_le
  let E := x.toElection hx
  -- Iterating `gjcrLevelStepExec` `fuel` times with `m - |W| ≤ fuel` always reaches `ExecGJCRInv (ℓ
  -- - 1)`.
  have hloop_inv : ∀ (ℓ : ℕ), 0 < ℓ → ℓ ≤ x.k →
      ∀ (fuel : ℕ) (W : List Bool) (price : Fin x.ballots.length → ℝ),
        ExecGJCRInv x hx (α : ℝ) ℓ W price →
        x.numCandidates -
          (Finset.univ.filter (fun c : Fin x.numCandidates ↦ W.getD c.val false = true)).card ≤
          fuel →
        ∃ price', ExecGJCRInv x hx (α : ℝ) (ℓ - 1)
          ((gjcrLevelStepExec x α.num.toNat α.den ℓ)^[fuel] W) price' := by
    intro ℓ hℓpos hℓle fuel
    induction fuel with
    | zero =>
      intro W price hinv hfuel
      have hcard_le : (Finset.univ.filter (fun c : Fin x.numCandidates ↦
          W.getD c.val false = true)).card ≤ x.numCandidates := by
        simpa [Fintype.card_fin] using Finset.card_le_univ
          (Finset.univ.filter (fun c : Fin x.numCandidates ↦ W.getD c.val false = true))
      have hfull : (Finset.univ.filter (fun c : Fin x.numCandidates ↦
          W.getD c.val false = true)).card = x.numCandidates := by omega
      have hall : ∀ c < x.numCandidates, W.getD c false = true := by
        have hEq := Finset.eq_univ_of_card
          (Finset.univ.filter (fun c : Fin x.numCandidates ↦ W.getD c.val false = true))
          (by rw [Fintype.card_fin]; exact hfull)
        intro c hc
        have hmem : (⟨c, hc⟩ : Fin x.numCandidates) ∈ Finset.univ.filter
            (fun c : Fin x.numCandidates ↦ W.getD c.val false = true) := by
          rw [hEq]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp hmem).2
      have hstep0 : gjcrLevelStepExec x α.num.toNat α.den ℓ W = W := by
        unfold gjcrLevelStepExec
        dsimp only
        have hnone : (List.range x.numCandidates).find? (fun c ↦
          !(W.getD c false) &&
            decide (α.num.toNat * (ℓ * x.ballots.length) ≤
              (x.ballots.countP (fun bl ↦
                bl.getD c false &&
                  decide ((List.range x.numCandidates).countP
                    (fun j ↦ bl.getD j false && W.getD j false) < ℓ))) *
                (α.den * min x.numCandidates x.k))) = none := by
          rw [List.find?_eq_none]
          intro c hc
          rw [hall c (List.mem_range.mp hc)]
          simp
        rw [hnone]
      obtain ⟨_, _, hstop, _⟩ := execGJCR_step_inv x hx α hαpos hℓpos hℓle hinv
      exact ⟨price, hstop hstep0⟩
    | succ fuel ih =>
      intro W price hinv hfuel
      rw [Function.iterate_succ_apply]
      obtain ⟨price', _, hstop, hgo⟩ := execGJCR_step_inv x hx α hαpos hℓpos hℓle hinv
      by_cases hEq : gjcrLevelStepExec x α.num.toNat α.den ℓ W = W
      · have hfix : ∀ t, (gjcrLevelStepExec x α.num.toNat α.den ℓ)^[t] W = W := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply, hEq, iht]
        rw [hEq, hfix]
        exact ⟨price, hstop hEq⟩
      · obtain ⟨hinv', hcard'⟩ := hgo hEq
        have hle_m : (Finset.univ.filter (fun c : Fin x.numCandidates ↦
            (gjcrLevelStepExec x α.num.toNat α.den ℓ W).getD c.val false = true)).card ≤
            x.numCandidates := by
          simpa [Fintype.card_fin] using Finset.card_le_univ
            (Finset.univ.filter (fun c : Fin x.numCandidates ↦
              (gjcrLevelStepExec x α.num.toNat α.den ℓ W).getD c.val false = true))
        exact ih _ price' hinv' (by omega)
  have hlevels_inv : ∀ (ℓ : ℕ), ℓ ≤ x.k →
      ∀ (W : List Bool) (price : Fin x.ballots.length → ℝ),
        ExecGJCRInv x hx (α : ℝ) ℓ W price →
        ∃ price', ExecGJCRInv x hx (α : ℝ) 0
          (((List.range ℓ).map (fun i ↦ ℓ - i)).foldl
            (fun W' ℓ' ↦ (gjcrLevelStepExec x α.num.toNat α.den ℓ')^[x.numCandidates] W') W)
          price' := by
    intro ℓ
    induction ℓ with
    | zero => intro _ W price hinv; exact ⟨price, hinv⟩
    | succ ℓ ih =>
      intro hℓle W price hinv
      have hmap : (List.range (ℓ + 1)).map (fun i ↦ ℓ + 1 - i) =
          (ℓ + 1) :: (List.range ℓ).map (fun i ↦ ℓ - i) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.sub_zero, Function.comp_def, Nat.succ_sub_succ_eq_sub]
      rw [hmap, List.foldl_cons]
      obtain ⟨price₁, hinv₁⟩ := hloop_inv (ℓ + 1) (Nat.succ_pos ℓ) hℓle x.numCandidates W price
        hinv (Nat.sub_le _ _)
      exact ih (by omega) _ price₁ (by simpa using hinv₁)
  -- Initial empty committee satisfies `ExecGJCRInv` at level `x.k`.
  let W_init : List Bool := List.replicate x.numCandidates false
  have hinit_inv : ExecGJCRInv x hx (α : ℝ) x.k W_init (fun _ ↦ 0) := by
    have hWset0 : Finset.univ.filter (fun c : Fin x.numCandidates ↦ W_init.getD c.val false =
        true) = ∅ := by
      ext c
      simp [W_init, List.getD_eq_getElem?_getD]
    dsimp only [ExecGJCRInv]
    refine ⟨List.length_replicate .., by rw [hWset0]; simp, fun _ ↦ le_rfl,
      fun _ ↦ ⟨0, Nat.zero_le _, fun _ ↦ rfl, fun _ h ↦ (Nat.lt_irrefl 0 h).elim⟩,
      fun v h ↦ by rw [hWset0] at h; simp at h,
      fun ℓ hℓ hℓk ↦ by rw [x.toElection_size hx] at hℓk; exact (not_lt_of_ge hℓk hℓ).elim⟩
  let W0 : List Bool := ((List.range x.k).map (fun i ↦ x.k - i)).foldl
    (fun W' ℓ' ↦ (gjcrLevelStepExec x α.num.toNat α.den ℓ')^[x.numCandidates] W') W_init
  obtain ⟨price0, hinv0⟩ := hlevels_inv x.k le_rfl W_init (fun _ ↦ 0) hinit_inv
  dsimp only [ExecGJCRInv] at hinv0
  rcases hinv0 with ⟨hW0len, hsum0, _, hlow0, hhigh0, hdone0⟩
  let W0set : Finset (Fin x.numCandidates) :=
    Finset.univ.filter (fun c ↦ W0.getD c.val false = true)
  -- From the pricing bound at level `0`, deduce `|W0set| ≤ x.k` and `α`-EJR+.
  have hW0_card_le : W0set.card ≤ x.k := by
    have hsum_le : ∑ v : Fin x.ballots.length, price0 v ≤
        (Fintype.card (Fin x.ballots.length) : ℝ) *
          ((E.size : ℝ) / ((α : ℝ) * (Fintype.card (Fin x.ballots.length) : ℝ))) := by
      calc ∑ v : Fin x.ballots.length, price0 v
          ≤ ∑ _v : Fin x.ballots.length,
              ((E.size : ℝ) / ((α : ℝ) * (Fintype.card (Fin x.ballots.length) : ℝ))) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            by_cases hpos : 0 < (E.approvals v ∩ W0set).card
            · exact hhigh0 v hpos
            · obtain ⟨r, hrle, hr0, _⟩ := hlow0 v
              have hr_zero : r = 0 := by dsimp only [E, W0set, W0] at hrle hpos; omega
              rw [hr0 hr_zero]
              exact div_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (le_of_lt hαr) (Nat.cast_nonneg _))
        _ = (Fintype.card (Fin x.ballots.length) : ℝ) *
              ((E.size : ℝ) / ((α : ℝ) * (Fintype.card (Fin x.ballots.length) : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlt_succ : (W0set.card : ℝ) < (x.k : ℝ) + 1 := by
      have hnr : (Fintype.card (Fin x.ballots.length) : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
      have hcancel : (Fintype.card (Fin x.ballots.length) : ℝ) *
          ((E.size : ℝ) / ((α : ℝ) * (Fintype.card (Fin x.ballots.length) : ℝ))) =
          (E.size : ℝ) / (α : ℝ) := by field_simp [hnr, ne_of_gt hαr]
      have hEsize : (E.size : ℝ) = (x.k : ℝ) := by exact_mod_cast x.toElection_size hx
      have hdiv_lt : (E.size : ℝ) / (α : ℝ) < (x.k : ℝ) + 1 := by
        rw [hEsize, div_lt_iff₀ hαr]
        have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (x.k : ℝ) + 1)).mp hα
        linarith
      have hsum0' : ∑ v : Fin x.ballots.length, price0 v = (W0set.card : ℝ) := hsum0
      linarith [hsum0', hsum_le, hcancel, hdiv_lt]
    have hnat_lt : W0set.card < x.k + 1 := by exact_mod_cast hlt_succ
    omega
  have hW0_ejrPlus : E.SatisfiesAlphaEJRPlus (α : ℝ) W0set := by
    dsimp only [E]
    rw [ApprovalElection.satisfiesAlphaEJRPlus_iff]
    rintro ⟨c, S, ℓ, hcW, hℓ1, hℓk, hScard, hcS, hSlt⟩
    have hsub : S ⊆ (x.toElection hx).activeSupporters W0set ℓ c := by
      intro v hv
      rw [ApprovalElection.mem_activeSupporters_iff]
      exact ⟨((x.toElection hx).mem_commonApprovals_iff.mp hcS) v hv, hSlt v hv⟩
    have hcard_le : (S.card : ℝ) ≤ (((x.toElection hx).activeSupporters W0set ℓ c).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hlt := hdone0 ℓ (by omega) hℓk c hcW
    linarith
  -- Padding step preserves length, monotonicity, and increases `count true` by 1 while `< k`.
  have hpad_inv : ∀ (t : ℕ) (W : List Bool),
      W.length = x.numCandidates →
      W.count true ≤ x.k →
      (∀ c < x.numCandidates, W0.getD c false = true → W.getD c false = true) →
      let Wt := (padCommitteeStep x.numCandidates x.k)^[t] W
      Wt.length = x.numCandidates ∧
      Wt.count true = min x.k (W.count true + t) ∧
      (∀ c < x.numCandidates, W0.getD c false = true → Wt.getD c false = true) := by
    intro t
    induction t with
    | zero =>
      intro W hlen hcnt hsub
      exact ⟨hlen, by simp only [Function.iterate_zero, id_eq, Nat.add_zero]; omega, hsub⟩
    | succ t ih =>
      intro W hlen hcnt hsub
      rw [Function.iterate_succ_apply]
      by_cases hlt : W.count true < x.k
      · have hcount_lt_m : W.count true < x.numCandidates := lt_of_lt_of_le hlt hx.k_le
        have hex_false : ∃ c ∈ List.range x.numCandidates, W.getD c false = false := by
          by_contra hall
          push Not at hall
          have hfull : W.count true = x.numCandidates := by
            rw [count_true_eq_countP_range, hlen]
            have hcongr : (List.range x.numCandidates).countP (fun j ↦ W.getD j false) =
                (List.range x.numCandidates).countP (fun _ ↦ true) := by
              refine List.countP_congr fun j hj ↦ ?_
              have hjf := hall j hj
              cases h : W.getD j false
              · exact (hjf h).elim
              · simp
            rw [hcongr]; simp
          omega
        cases hfind : (List.range x.numCandidates).find? (fun c ↦ !(W.getD c false)) with
        | none =>
          exfalso
          rcases hex_false with ⟨c, hc, hcf⟩
          have hfalse := List.find?_eq_none.mp hfind c hc
          rw [hcf] at hfalse
          exact hfalse rfl
        | some c =>
          have hcm : c < x.numCandidates := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hcf : W.getD c false = false := by
            have := List.find?_some hfind; simpa using this
          have hstep : padCommitteeStep x.numCandidates x.k W =
            setCommitteeBit x.numCandidates W c := by
            unfold padCommitteeStep; simp only [hlt, ↓reduceIte, hfind]
          rw [hstep]
          have hlen' : (setCommitteeBit x.numCandidates W c).length = x.numCandidates :=
            length_setCommitteeBit _ _ _
          have hcnt' : (setCommitteeBit x.numCandidates W c).count true = W.count true + 1 :=
            count_true_setCommitteeBit _ _ _ hlen hcm hcf
          have hsub' : ∀ j < x.numCandidates, W0.getD j false = true →
              (setCommitteeBit x.numCandidates W c).getD j false = true := by
            intro j hj h0
            rw [getD_setCommitteeBit _ _ _ _ hj, hsub j hj h0, Bool.or_true]
          rcases ih (setCommitteeBit x.numCandidates W c) hlen' (by omega) hsub' with
            ⟨h1, h2, h3⟩
          exact ⟨h1, by omega, h3⟩
      · have hstep : padCommitteeStep x.numCandidates x.k W = W := by
          unfold padCommitteeStep; simp only [hlt, ↓reduceIte]
        rw [hstep]
        rcases ih W hlen hcnt hsub with ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
  have hW0_count_eq : W0.count true = W0set.card := by
    rw [count_true_eq_countP_range, hW0len, ← card_filter_fin_eq_countP_range]
  have hpad_res := hpad_inv x.k W0 hW0len (by omega) (fun _ _ h ↦ h)
  rcases hpad_res with ⟨hres_len, hres_cnt, hres_sub⟩
  have hres_cnt_eq : ((padCommitteeStep x.numCandidates x.k)^[x.k] W0).count true = x.k := by
    omega
  dsimp only [computeGJCRCommittee]
  rw [hk_min]
  refine ⟨(EncodedElectionCommittee.wellFormed_iff _).mpr ⟨hx, hres_len, hres_cnt_eq⟩, ?_⟩
  have hsub_fin : W0set ⊆ (⟨x, (padCommitteeStep x.numCandidates x.k)^[x.k] W0⟩ :
      EncodedElectionCommittee).toCommittee := by
    intro c hc
    rw [mem_toCommittee_iff]
    exact hres_sub c.val c.isLt (Finset.mem_filter.mp hc).2
  exact hW0_ejrPlus.subset hsub_fin

end Papers.arxiv_2510_19620
