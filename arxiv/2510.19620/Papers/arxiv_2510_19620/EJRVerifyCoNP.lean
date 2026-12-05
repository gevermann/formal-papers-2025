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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# coNP Membership and Rescaling Reduction for Verifying `α`-EJR

This module provides the first two components of Theorem 5.4
(`theorem:EJR_hardness_given_committee`, `arxiv_v2.tex:654-656, 1658-1684`) of Becker and Frank
(`arXiv:2510.19620`):
- `alphaEJRVerify_mem_coNP`: `AlphaEJRVerify α ∈ coNP` for every rational `α`.
- `rescaleElectionCommittee`, `rescale_mem_iff`, `computableInPolyTime_rescaleElectionCommittee`:
  voter-duplication and empty-ballot rescaling reduction `AlphaEJRVerify 1 ≤_p AlphaEJRVerify α`
  for every rational `α = a / b ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open scoped BigOperators

/-! ### List-gadget helpers -/

private theorem length_flatMap_const {α : Type*} (a : ℕ) (l : List α) :
    ((List.range a).flatMap (fun _ ↦ l)).length = a * l.length := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      Nat.succ_mul]

private theorem getD_flatMap_const {α : Type*} (a : ℕ) (l : List α) (d : α) (v : ℕ)
    (hv : v < a * l.length) :
    ((List.range a).flatMap (fun _ ↦ l)).getD v d = l.getD (v % l.length) d := by
  induction a with
  | zero => simp at hv
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hv' : v < a * l.length
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [length_flatMap_const]; exact hv'),
        ← List.getD_eq_getElem?_getD]
      exact ih hv'
    · have hge : ((List.range a).flatMap (fun _ ↦ l)).length ≤ v := by
        rw [length_flatMap_const]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, length_flatMap_const,
        ← List.getD_eq_getElem?_getD]
      have hlt : v - a * l.length < l.length := by rw [Nat.succ_mul] at hv; omega
      have hmod : v % l.length = v - a * l.length := by
        have h1 : v = v - a * l.length + a * l.length := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]

private theorem getD_append_left_of_lt_aux {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ)
    (hj : j < l₁.length) : (l₁ ++ l₂).getD j d = l₁.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem getD_append_right_of_le_aux {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ)
    (hj : l₁.length ≤ j) : (l₁ ++ l₂).getD j d = l₂.getD (j - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

private theorem getD_replicate_of_lt_aux {α : Type*} (n : ℕ) (a d : α) (j : ℕ) (hj : j < n) :
    (List.replicate n a).getD j d = a := by
  simp [List.getD_eq_getElem?_getD, hj]

/-! ### Part 1: `AlphaEJRVerify α ∈ coNP` -/

/-- Executable verifier for `(AlphaEJRVerify α)ᶜ` (`α > 0`): given `(x, w)`, returns `true` iff
`x` is ill-formed or `S = w.take n` witnesses an `α`-EJR violation at some `ℓ ∈ [1, k]`. -/
def ejrViolationVerifier (α : ℚ) (p : EncodedElectionCommittee × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  let a := α.num.toNat
  let b := α.den
  let m := x.election.numCandidates
  let n := x.election.ballots.length
  let k := min m x.election.k
  let S := w.take n
  let sCard := (List.range n).countP (fun v ↦ S.getD v false)
  if !x.wellFormedBool then true
  else
    (List.range k).any (fun j ↦
      let ℓ : ℕ := j + 1
      let commonCard := (List.range m).countP (fun c ↦
        (List.range n).all (fun v ↦
          !(S.getD v false) || (x.election.ballots.getD v []).getD c false))
      let allUnder := (List.range n).all (fun v ↦
        !(S.getD v false) ||
          decide ((List.range m).countP (fun c ↦
            (x.election.ballots.getD v []).getD c false && x.committee.getD c false) < ℓ))
      decide (a * (ℓ * n) ≤ sCard * (b * k)) && decide (ℓ ≤ commonCard) && allUnder)

private theorem computableInPolyTime_ejrViolationVerifier (α : ℚ) :
    ComputableInPolyTime (ejrViolationVerifier α)
      (encPair encEncodedElectionCommittee encBits) encBool := by
  unfold ejrViolationVerifier
  set a := α.num.toNat
  set b := α.den
  let encP := encPair encEncodedElectionCommittee encBits
  have hX : ComputableInPolyTime (fun p : EncodedElectionCommittee × List Bool ↦ p.1)
      encP encEncodedElectionCommittee := fst _ _
  have hW_in : ComputableInPolyTime (fun p : EncodedElectionCommittee × List Bool ↦ p.2)
      encP encBits := snd _ _
  have hE : ComputableInPolyTime (fun p : EncodedElectionCommittee × List Bool ↦ p.1.election)
      encP encEncodedElection := encEncodedElectionCommittee_election_polyTime hX
  have hM : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦ p.1.election.numCandidates)
      encP encUnary := encEncodedElection_numCandidates_polyTime hE
  have hB : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦ p.1.election.ballots)
      encP (encList encBits) := encEncodedElection_ballots_polyTime hE
  have hN : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦ p.1.election.ballots.length)
      encP encUnary := (length_list encBits).comp hB
  have hK_bin : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦ p.1.election.k)
      encP encNat := encEncodedElection_k_polyTime hE
  have hK : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦
        min p.1.election.numCandidates p.1.election.k)
      encP encUnary := binary_min_unary' hM hK_bin
  have hComm : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦ p.1.committee)
      encP encBits := encEncodedElectionCommittee_committee_polyTime hX
  have hS : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦ p.2.take p.1.election.ballots.length)
      encP encBits := bitsTakeWithInput hW_in hN
  have hSCard : ComputableInPolyTime
      (fun p : EncodedElectionCommittee × List Bool ↦
        (List.range p.1.election.ballots.length).countP
          (fun v ↦ (p.2.take p.1.election.ballots.length).getD v false))
      encP encUnary := by
    refine countPWithInput (range.comp hN) ?_
    exact bitsGetDWithInput (hS.comp (fst _ _)) (snd _ _) false
  refine ite' (bool_not.comp (computableInPolyTime_wellFormedCommittee.comp hX)) (const true) ?_
  refine anyWithInput (range.comp hK) ?_
  let encPJ := encPair encP encUnary
  have hP1 : ComputableInPolyTime (fun q : (EncodedElectionCommittee × List Bool) × ℕ ↦ q.1)
      encPJ encP := fst _ _
  have hJ : ComputableInPolyTime (fun q : (EncodedElectionCommittee × List Bool) × ℕ ↦ q.2)
      encPJ encUnary := snd _ _
  have hL : ComputableInPolyTime (fun q : (EncodedElectionCommittee × List Bool) × ℕ ↦ q.2 + 1)
      encPJ encUnary := unary_add' hJ (const 1)
  have hCommCard : ComputableInPolyTime
      (fun q : (EncodedElectionCommittee × List Bool) × ℕ ↦
        (List.range q.1.1.election.numCandidates).countP (fun c ↦
          (List.range q.1.1.election.ballots.length).all (fun v ↦
            !((q.1.2.take q.1.1.election.ballots.length).getD v false) ||
              (q.1.1.election.ballots.getD v []).getD c false)))
      encPJ encUnary := by
    refine countPWithInput (range.comp (hM.comp hP1)) ?_
    refine allWith (encP := encPair encPJ encUnary) (encA := encUnary)
      (test := fun r : (((EncodedElectionCommittee × List Bool) × ℕ) × ℕ) × ℕ ↦
        !((r.1.1.1.2.take r.1.1.1.1.election.ballots.length).getD r.2 false) ||
          (r.1.1.1.1.election.ballots.getD r.2 []).getD r.1.2 false) ?_ id'
      (range.comp ((hN.comp hP1).comp (fst _ _)))
    have hns : ComputableInPolyTime
        (fun r : (((EncodedElectionCommittee × List Bool) × ℕ) × ℕ) × ℕ ↦
          !((r.1.1.1.2.take r.1.1.1.1.election.ballots.length).getD r.2 false))
        (encPair (encPair encPJ encUnary) encUnary) encBool :=
      bool_not.comp (bitsGetDWithInput
        (((hS.comp hP1).comp (fst encPJ encUnary)).comp (fst _ _)) (snd _ _) false)
    have hbc : ComputableInPolyTime
        (fun r : (((EncodedElectionCommittee × List Bool) × ℕ) × ℕ) × ℕ ↦
          (r.1.1.1.1.election.ballots.getD r.2 []).getD r.1.2 false)
        (encPair (encPair encPJ encUnary) encUnary) encBool :=
      bitsGetDWithInput
        (listGetDWithInput (((hB.comp hP1).comp (fst encPJ encUnary)).comp (fst _ _))
          (snd _ _) [])
        ((snd encPJ encUnary).comp (fst _ _)) false
    exact bool_or' hns hbc
  have hAllUnder : ComputableInPolyTime
      (fun q : (EncodedElectionCommittee × List Bool) × ℕ ↦
        (List.range q.1.1.election.ballots.length).all (fun v ↦
          !((q.1.2.take q.1.1.election.ballots.length).getD v false) ||
            decide ((List.range q.1.1.election.numCandidates).countP (fun c ↦
              (q.1.1.election.ballots.getD v []).getD c false && q.1.1.committee.getD c false) <
              q.2 + 1)))
      encPJ encBool := by
    refine allWith (encP := encPJ) (encA := encUnary)
      (test := fun r : ((EncodedElectionCommittee × List Bool) × ℕ) × ℕ ↦
        !((r.1.1.2.take r.1.1.1.election.ballots.length).getD r.2 false) ||
          decide ((List.range r.1.1.1.election.numCandidates).countP (fun c ↦
            (r.1.1.1.election.ballots.getD r.2 []).getD c false &&
              r.1.1.1.committee.getD c false) <
            r.1.2 + 1)) ?_ id' (range.comp (hN.comp hP1))
    have hns := bool_not.comp (bitsGetDWithInput ((hS.comp hP1).comp (fst _ _)) (snd _ _) false)
    have hcnt : ComputableInPolyTime
        (fun r : ((EncodedElectionCommittee × List Bool) × ℕ) × ℕ ↦
          (List.range r.1.1.1.election.numCandidates).countP (fun c ↦
            (r.1.1.1.election.ballots.getD r.2 []).getD c false && r.1.1.1.committee.getD c false))
        (encPair encPJ encUnary) encUnary := by
      refine countPWithInput (range.comp ((hM.comp hP1).comp (fst _ _))) ?_
      have h1 : ComputableInPolyTime
          (fun r : (((EncodedElectionCommittee × List Bool) × ℕ) × ℕ) × ℕ ↦
            (r.1.1.1.1.election.ballots.getD r.1.2 []).getD r.2 false)
          (encPair (encPair encPJ encUnary) encUnary) encBool :=
        bitsGetDWithInput
          (listGetDWithInput (((hB.comp hP1).comp (fst encPJ encUnary)).comp (fst _ _))
            ((snd encPJ encUnary).comp (fst _ _)) []) (snd _ _) false
      have h2 : ComputableInPolyTime
          (fun r : (((EncodedElectionCommittee × List Bool) × ℕ) × ℕ) × ℕ ↦
            r.1.1.1.1.committee.getD r.2 false)
          (encPair (encPair encPJ encUnary) encUnary) encBool :=
        bitsGetDWithInput
          (((hComm.comp hP1).comp (fst encPJ encUnary)).comp (fst _ _)) (snd _ _) false
      exact bool_and' h1 h2
    exact bool_or' hns (unary_lt' hcnt (hL.comp (fst _ _)))
  have hSize : ComputableInPolyTime
      (fun q : (EncodedElectionCommittee × List Bool) × ℕ ↦
        decide (a * ((q.2 + 1) * q.1.1.election.ballots.length) ≤
          (List.range q.1.1.election.ballots.length).countP
            (fun v ↦ (q.1.2.take q.1.1.election.ballots.length).getD v false) *
            (b * min q.1.1.election.numCandidates q.1.1.election.k)))
      encPJ encBool :=
    binary_le'
      (binary_mul' (const a) (unary_to_binary.comp (unary_mul' hL (hN.comp hP1))))
      (binary_mul' (unary_to_binary.comp (hSCard.comp hP1))
        (binary_mul' (const b) (unary_to_binary.comp (hK.comp hP1))))
  exact bool_and' (bool_and' hSize (unary_le' hL hCommCard)) hAllUnder

/-- `AlphaEJRVerify α ∈ coNP` for every rational `α`. -/
theorem alphaEJRVerify_mem_coNP (α : ℚ) :
    AlphaEJRVerify α ∈ coNP encEncodedElectionCommittee := by
  rw [mem_coNP]
  by_cases hα : 0 < α
  · refine mem_NP.mpr ⟨Polynomial.X, ejrViolationVerifier α,
      computableInPolyTime_ejrViolationVerifier α, ?_⟩
    have ha_pos : (0 : ℤ) < α.num := Rat.num_pos.mpr hα
    have hb_pos : 0 < α.den := α.den_pos
    have hαeq : (α : ℝ) = (α.num.toNat : ℝ) / (α.den : ℝ) := by
      have hnum : (α.num.toNat : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt ha_pos)
      have hq : α = (α.num.toNat : ℚ) / (α.den : ℚ) := by
        calc α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
          _ = (α.num.toNat : ℚ) / (α.den : ℚ) := by rw [← hnum]; rfl
      have hr : (α : ℝ) = ((α.num.toNat : ℚ) / (α.den : ℚ) : ℝ) := by exact_mod_cast hq
      simpa using hr
    refine IsVerifier.of_padding (fun x w _ hV ↦ ?_) (fun x hx ↦ ?_)
    · dsimp only [ejrViolationVerifier] at hV
      by_cases hwf : x.WellFormed
      · have hwb : x.wellFormedBool = true :=
          (EncodedElectionCommittee.wellFormedBool_eq_true_iff x).mpr hwf
        simp only [hwb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV
        rcases hV with ⟨j, hj, ⟨hsize, hcomm⟩, hall⟩
        intro hmem
        rw [mem_alphaEJRVerify_iff] at hmem
        rcases hmem with ⟨_, hsat⟩
        rw [ApprovalElection.satisfiesAlphaEJR_iff] at hsat
        let E := x.election.toElection hwf.election_wf
        have hk_min : min x.election.numCandidates x.election.k = x.election.k :=
          Nat.min_eq_right hwf.election_wf.k_le
        rw [hk_min] at hj hsize
        let S : Finset (Fin x.election.ballots.length) :=
          Finset.univ.filter (fun v ↦ (w.take x.election.ballots.length).getD v.val false = true)
        have hScard : S.card = (List.range x.election.ballots.length).countP
            (fun v ↦ (w.take x.election.ballots.length).getD v false) := by
          dsimp only [S]
          exact card_filter_fin_eq_countP_range x.election.ballots.length
            (fun v ↦ (w.take x.election.ballots.length).getD v false)
        have hcoh : E.IsAlphaCohesive (α : ℝ) (j + 1) S := by
          rw [ApprovalElection.isAlphaCohesive_iff]
          refine ⟨by omega, by rw [x.election.toElection_size hwf.election_wf]; omega, ?_, ?_⟩
          · rw [hScard, Fintype.card_fin, x.election.toElection_size hwf.election_wf, hαeq]
            have hbk : (0 : ℝ) < (α.den : ℝ) * (x.election.k : ℝ) :=
              mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hwf.election_wf.k_pos)
            have hr : ((α.num.toNat * ((j + 1) * x.election.ballots.length) : ℕ) : ℝ) ≤
                (((List.range x.election.ballots.length).countP
                  (fun v ↦ (w.take x.election.ballots.length).getD v false) *
                  (α.den * x.election.k) : ℕ) : ℝ) := by exact_mod_cast hsize
            push_cast at hr
            have hdiv : (α.num.toNat : ℝ) * (((j : ℝ) + 1) * (x.election.ballots.length : ℝ)) /
                ((α.den : ℝ) * (x.election.k : ℝ)) ≤
                ((List.range x.election.ballots.length).countP
                  (fun v ↦ (w.take x.election.ballots.length).getD v false) : ℝ) :=
              (div_le_iff₀ hbk).mpr hr
            have hEq : (α.num.toNat : ℝ) / (α.den : ℝ) * ((j : ℝ) + 1) *
                ((x.election.ballots.length : ℝ) / (x.election.k : ℝ)) =
                (α.num.toNat : ℝ) * (((j : ℝ) + 1) * (x.election.ballots.length : ℝ)) /
                  ((α.den : ℝ) * (x.election.k : ℝ)) := by
              have hbr : (α.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
              have hkr : (x.election.k : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (ne_of_gt hwf.election_wf.k_pos)
              field_simp [hbr, hkr]
            push_cast
            linarith
          · have hsub : Finset.univ.filter (fun c : Fin x.election.numCandidates ↦
                (List.range x.election.ballots.length).all (fun v ↦
                  !((w.take x.election.ballots.length).getD v false) ||
                    (x.election.ballots.getD v []).getD c.val false) = true) ⊆
                E.commonApprovals S := by
              intro c hc
              have hc' := List.all_eq_true.mp (Finset.mem_filter.mp hc).2
              rw [E.mem_commonApprovals_iff]
              intro v hv
              have hSv : (w.take x.election.ballots.length).getD v.val false = true :=
                (Finset.mem_filter.mp hv).2
              have hvv := hc' v.val (List.mem_range.mpr v.isLt)
              rw [Bool.or_eq_true, Bool.not_eq_true', hSv] at hvv
              rcases hvv with hf | ht
              · cases hf
              · exact (mem_toElection_approvals_iff _ _ _ _).mpr ht
            have hcard_eq := card_filter_fin_eq_countP_range x.election.numCandidates
              (fun c ↦ (List.range x.election.ballots.length).all (fun v ↦
                !((w.take x.election.ballots.length).getD v false) ||
                  (x.election.ballots.getD v []).getD c false))
            exact le_trans hcomm (hcard_eq ▸ Finset.card_le_card hsub)
        obtain ⟨v, hv, hge⟩ := hsat (j + 1) S hcoh
        have hSv : (w.take x.election.ballots.length).getD v.val false = true :=
          (Finset.mem_filter.mp hv).2
        have hvv := hall v.val v.isLt
        rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hSv] at hvv
        rcases hvv with hf | hlt
        · cases hf
        · rw [← card_inter_toCommittee_eq x hwf v] at hlt; omega
      · intro hmem; rw [mem_alphaEJRVerify_iff] at hmem; exact hwf hmem.1
    · by_cases hwf : x.WellFormed
      · have hnot : ¬(x.election.toElection hwf.election_wf).SatisfiesAlphaEJR (α : ℝ)
            x.toCommittee :=
          fun hs ↦ hx ((mem_alphaEJRVerify_iff α x).mpr ⟨hwf, hs⟩)
        rw [ApprovalElection.satisfiesAlphaEJR_iff] at hnot
        push Not at hnot
        rcases hnot with ⟨ℓ, S, hcoh, hbad⟩
        rw [ApprovalElection.isAlphaCohesive_iff] at hcoh
        have hℓ1 : 1 ≤ ℓ := hcoh.1
        have hℓk : ℓ ≤ (x.election.toElection hwf.election_wf).size := hcoh.2.1
        let E := x.election.toElection hwf.election_wf
        let u : List Bool := List.ofFn (fun v : Fin x.election.ballots.length ↦ decide (v ∈ S))
        have hu_len : u.length = x.election.ballots.length := List.length_ofFn
        refine ⟨u, ?_, fun pad ↦ ?_⟩
        · simp only [Polynomial.eval_X, hu_len]
          have h1 := length_encEncodedElection_ge_ballots x.election
          have h2 := encEncodedElectionCommittee_election_length_le x
          omega
        · have htake : (u ++ List.replicate pad false).take x.election.ballots.length = u := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          dsimp only [ejrViolationVerifier]
          rw [htake]
          have hwb : x.wellFormedBool = true :=
            (EncodedElectionCommittee.wellFormedBool_eq_true_iff x).mpr hwf
          have hk_min : min x.election.numCandidates x.election.k = x.election.k :=
            Nat.min_eq_right hwf.election_wf.k_le
          have hget_u : ∀ v : Fin x.election.ballots.length,
              u.getD v.val false = decide (v ∈ S) := fun v ↦ by
            simp [u, List.getD_eq_getElem?_getD, v.isLt]
          simp only [hwb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
            List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hk_min]
          rw [x.election.toElection_size hwf.election_wf] at hℓk
          refine ⟨ℓ - 1, by omega, ⟨?_, ?_⟩, ?_⟩
          · have hsucc : ℓ - 1 + 1 = ℓ := by omega
            rw [hsucc]
            have hSc : (List.range x.election.ballots.length).countP (fun v ↦ u.getD v false) =
                S.card := by
              rw [← card_filter_fin_eq_countP_range]
              congr 1; ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget_u v,
                decide_eq_true_eq]
            rw [hSc]
            rw [Fintype.card_fin, x.election.toElection_size hwf.election_wf, hαeq] at hcoh
            have hbk : (0 : ℝ) < (α.den : ℝ) * (x.election.k : ℝ) :=
              mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hwf.election_wf.k_pos)
            have hmul := mul_le_mul_of_nonneg_right hcoh.2.2.1 (le_of_lt hbk)
            have hcancel : (α.num.toNat : ℝ) / (α.den : ℝ) * (ℓ : ℝ) *
                ((x.election.ballots.length : ℝ) / (x.election.k : ℝ)) *
                ((α.den : ℝ) * (x.election.k : ℝ)) =
                (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.election.ballots.length : ℝ)) := by
              have hbr : (α.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
              have hkr : (x.election.k : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (ne_of_gt hwf.election_wf.k_pos)
              field_simp [hbr, hkr]
            have hr : (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.election.ballots.length : ℝ)) ≤
                (S.card : ℝ) * ((α.den : ℝ) * (x.election.k : ℝ)) := by linarith
            exact_mod_cast hr
          · have hsucc : ℓ - 1 + 1 = ℓ := by omega
            rw [hsucc]
            have hcard_eq : (List.range x.election.numCandidates).countP (fun c ↦
                (List.range x.election.ballots.length).all (fun v ↦
                  !(u.getD v false) || (x.election.ballots.getD v []).getD c false)) =
                (E.commonApprovals S).card := by
              symm
              have hEq : E.commonApprovals S =
                  Finset.univ.filter (fun c ↦ c ∈ E.commonApprovals S) := by
                ext c; simp
              rw [hEq]
              refine card_filter_fin_eq_countP_range_iff _ _ fun c ↦ ?_
              rw [E.mem_commonApprovals_iff, List.all_eq_true]
              constructor
              · intro hc v hv
                have hvlt : v < x.election.ballots.length := List.mem_range.mp hv
                rw [hget_u ⟨v, hvlt⟩, Bool.or_eq_true, Bool.not_eq_true']
                by_cases hvs : (⟨v, hvlt⟩ : Fin x.election.ballots.length) ∈ S
                · exact Or.inr ((mem_toElection_approvals_iff _ _ _ _).mp (hc _ hvs))
                · exact Or.inl (by simp [hvs])
              · intro hc v hvs
                have hv := hc v.val (List.mem_range.mpr v.isLt)
                rw [hget_u v, Bool.or_eq_true, Bool.not_eq_true'] at hv
                rcases hv with hf | ht
                · simp [hvs] at hf
                · exact (mem_toElection_approvals_iff _ _ _ _).mpr ht
            rw [hcard_eq]
            exact hcoh.2.2.2
          · intro v hv
            have hvlt : v < x.election.ballots.length := hv
            have hsucc : ℓ - 1 + 1 = ℓ := by omega
            rw [hsucc, hget_u ⟨v, hvlt⟩, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
            by_cases hvs : (⟨v, hvlt⟩ : Fin x.election.ballots.length) ∈ S
            · exact Or.inr ((card_inter_toCommittee_eq x hwf ⟨v, hvlt⟩).symm ▸ hbad _ hvs)
            · exact Or.inl (by simp [hvs])
      · refine ⟨[], by simp, fun _ ↦ ?_⟩
        have hwb : x.wellFormedBool = false := by
          cases h : x.wellFormedBool
          · rfl
          · exfalso; exact hwf ((EncodedElectionCommittee.wellFormedBool_eq_true_iff x).mp h)
        simp [ejrViolationVerifier, hwb]
  · refine mem_NP.mpr ⟨Polynomial.X, fun _ ↦ true, const true, ?_⟩
    refine IsVerifier.of_padding (fun x _ _ _ ↦ ?_) (fun _ _ ↦ ⟨[], by simp, fun _ ↦ rfl⟩)
    intro hmem
    rw [mem_alphaEJRVerify_iff] at hmem
    rcases hmem with ⟨hwf, hsat⟩
    have hle : (α : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hα)
    exact (x.election.toElection hwf.election_wf).not_satisfiesAlphaEJR_zero x.toCommittee
      (hsat.mono hle)

/-! ### Part 2: Rescaling reduction `AlphaEJRVerify 1 ≤_p AlphaEJRVerify α` (`0 < α < 1`) -/

/-- Voter-duplication and empty-ballot rescaling reduction (`arxiv_v2.tex:1665-1684`):
for `α = a / b ∈ (0, 1)`, duplicate all ballots `a` times and append `(b - a) * n` empty ballots. -/
def rescaleElectionCommittee (a b : ℕ) (x : EncodedElectionCommittee) :
    EncodedElectionCommittee :=
  if x.wellFormedBool then
    let n := x.election.ballots.length
    let m := x.election.numCandidates
    let ballots' :=
      (List.range a).flatMap (fun _ ↦ x.election.ballots) ++
        List.replicate ((b - a) * n) (List.replicate m false)
    ⟨⟨m, ballots', x.election.k⟩, x.committee⟩
  else
    ⟨⟨0, [], 0⟩, []⟩

/-- Exactness of `rescaleElectionCommittee` for `α = a / b ∈ (0, 1)`. -/
theorem rescale_mem_iff (α : ℚ) (a b : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hαeq : (α : ℝ) = (a : ℝ) / (b : ℝ)) (x : EncodedElectionCommittee) :
    x ∈ AlphaEJRVerify 1 ↔ rescaleElectionCommittee a b x ∈ AlphaEJRVerify α := by
  by_cases hwf : x.WellFormed
  · have hwb : x.wellFormedBool = true :=
      (EncodedElectionCommittee.wellFormedBool_eq_true_iff x).mpr hwf
    set n := x.election.ballots.length
    set m := x.election.numCandidates
    let y₀ : EncodedElectionCommittee :=
      ⟨⟨m, (List.range a).flatMap (fun _ ↦ x.election.ballots) ++
        List.replicate ((b - a) * n) (List.replicate m false), x.election.k⟩, x.committee⟩
    have hy_eq : rescaleElectionCommittee a b x = y₀ := by
      simp [y₀, rescaleElectionCommittee, hwb, n, m]
    rw [hy_eq]
    have hylen : y₀.election.ballots.length = b * n := by
      dsimp only [y₀]
      rw [List.length_append, length_flatMap_const, List.length_replicate]
      zify [show a ≤ b by omega]; ring
    have hywf : y₀.WellFormed := by
      rw [EncodedElectionCommittee.wellFormed_iff, EncodedElection.wellFormed_iff]
      refine ⟨⟨by rw [hylen]; exact Nat.mul_pos (by omega) hwf.election_wf.ballots_pos,
        hwf.election_wf.k_pos, hwf.election_wf.k_le, fun bl hbl ↦ ?_⟩,
        hwf.committee_length, hwf.committee_count⟩
      dsimp only [y₀] at hbl
      rcases List.mem_append.mp hbl with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨_, _, hbl'⟩
        exact hwf.election_wf.ballot_length hbl'
      · exact (List.eq_of_mem_replicate h2).symm ▸ List.length_replicate ..
    have hcomm_eq : ∀ c : Fin m, c ∈ y₀.toCommittee ↔ c ∈ x.toCommittee := fun c ↦ by
      rw [mem_toCommittee_iff, mem_toCommittee_iff]
    have hballot_copy : ∀ (v : Fin y₀.election.ballots.length), v.val < a * n → ∀ c : Fin m,
        c ∈ (y₀.election.toElection hywf.election_wf).approvals v ↔
          c ∈ (x.election.toElection hwf.election_wf).approvals
            ⟨v.val % n, Nat.mod_lt _ hwf.election_wf.ballots_pos⟩ := by
      intro v hv c
      rw [mem_toElection_approvals_iff, mem_toElection_approvals_iff]
      dsimp only [y₀]
      rw [getD_append_left_of_lt_aux _ _ _ _ (by rw [length_flatMap_const]; exact hv),
        getD_flatMap_const a x.election.ballots [] v.val hv]
    have hballot_dummy : ∀ (v : Fin y₀.election.ballots.length), a * n ≤ v.val →
        (y₀.election.toElection hywf.election_wf).approvals v = ∅ := by
      intro v hv
      ext c
      simp only [Finset.notMem_empty, iff_false]
      rw [mem_toElection_approvals_iff]; dsimp only [y₀]
      rw [getD_append_right_of_le_aux _ _ _ _ (by rw [length_flatMap_const]; exact hv),
        length_flatMap_const,
        getD_replicate_of_lt_aux _ _ _ _ (by
          have hlt : v.val < b * n := hylen ▸ v.isLt
          have hn_eq : x.election.ballots.length = n := rfl
          have : a * n + (b - a) * n = b * n := by zify [show a ≤ b by omega]; ring
          rw [hn_eq]; omega),
        getD_replicate_of_lt_aux _ _ _ _ c.isLt]
      simp
    have hinter_copy : ∀ (v : Fin y₀.election.ballots.length), v.val < a * n →
        ((y₀.election.toElection hywf.election_wf).approvals v ∩ y₀.toCommittee).card =
          ((x.election.toElection hwf.election_wf).approvals
            ⟨v.val % n, Nat.mod_lt _ hwf.election_wf.ballots_pos⟩ ∩ x.toCommittee).card := by
      intro v hv; congr 1; ext c
      simp only [Finset.mem_inter, hballot_copy v hv c, hcomm_eq c]
    have hquota_y : ∀ ℓ : ℕ,
        (α : ℝ) * (ℓ : ℝ) *
          ((Fintype.card (Fin y₀.election.ballots.length) : ℝ) /
            ((y₀.election.toElection hywf.election_wf).size : ℝ)) =
        (a : ℝ) * ((ℓ : ℝ) * ((n : ℝ) / (x.election.k : ℝ))) := by
      intro ℓ
      rw [Fintype.card_fin, y₀.election.toElection_size hywf.election_wf, hylen, hαeq]
      have hyk : y₀.election.k = x.election.k := rfl
      rw [hyk]
      have hbr : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkr : (x.election.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hwf.election_wf.k_pos)
      push_cast; field_simp [hbr, hkr]
    rw [mem_alphaEJRVerify_iff, mem_alphaEJRVerify_iff]
    constructor
    · rintro ⟨_, hsat⟩
      refine ⟨hywf, ?_⟩
      rw [ApprovalElection.satisfiesAlphaEJR_iff] at hsat ⊢
      intro ℓ S' hcoh
      rw [ApprovalElection.isAlphaCohesive_iff] at hcoh
      have hℓ1 := hcoh.1
      have hℓk := hcoh.2.1
      rw [hquota_y ℓ] at hcoh
      have hS'_lt : ∀ v ∈ S', v.val < a * n := by
        intro v hv
        by_contra hge; push Not at hge
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega :
          0 < ((y₀.election.toElection hywf.election_wf).commonApprovals S').card)
        have hcA := ((y₀.election.toElection hywf.election_wf).mem_commonApprovals_iff.mp hc) v hv
        rw [hballot_dummy v hge] at hcA
        exact Finset.notMem_empty c hcA
      let S : Finset (Fin n) :=
        S'.image (fun v ↦ ⟨v.val % n, Nat.mod_lt _ hwf.election_wf.ballots_pos⟩)
      have hcard_le : S'.card ≤ a * S.card := by
        let B : Finset (Fin y₀.election.ballots.length) :=
          S.biUnion (fun v₀ ↦ (Finset.range a).attach.map ⟨fun j ↦ ⟨j.1 * n + v₀.val, by
            rw [hylen]
            have hj := Finset.mem_range.mp j.2
            have h1 : j.1 * n + v₀.val < (j.1 + 1) * n := by
              have := v₀.isLt; calc j.1 * n + v₀.val < j.1 * n + n := by omega
                _ = (j.1 + 1) * n := by ring
            have h2 : (j.1 + 1) * n ≤ b * n := Nat.mul_le_mul_right n (by omega)
            omega⟩, fun j₁ j₂ h ↦ by
              have := congrArg Fin.val h; dsimp at this
              have h1 : (j₁.1 * n + v₀.val) / n = j₁.1 := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwf.election_wf.ballots_pos,
                  Nat.div_eq_of_lt v₀.isLt, Nat.zero_add]
              have h2 : (j₂.1 * n + v₀.val) / n = j₂.1 := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwf.election_wf.ballots_pos,
                  Nat.div_eq_of_lt v₀.isLt, Nat.zero_add]
              exact Subtype.ext (by rw [← h1, this, h2])⟩)
        have hsub : S' ⊆ B := by
          intro v hv
          refine Finset.mem_biUnion.mpr ⟨⟨v.val % n, Nat.mod_lt _ hwf.election_wf.ballots_pos⟩,
            Finset.mem_image_of_mem _ hv, ?_⟩
          have hdiv : v.val / n < a :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hS'_lt v hv)
          refine Finset.mem_map.mpr ⟨⟨v.val / n, Finset.mem_range.mpr hdiv⟩,
            Finset.mem_attach _ _, Fin.ext ?_⟩
          dsimp; have := Nat.div_add_mod v.val n; rw [Nat.mul_comm] at this; omega
        calc S'.card ≤ B.card := Finset.card_le_card hsub
          _ ≤ ∑ v₀ ∈ S, ((Finset.range a).attach.map _).card := Finset.card_biUnion_le
          _ = S.card * a := by simp
          _ = a * S.card := Nat.mul_comm _ _
      have hℓk_x : ℓ ≤ x.election.k := by
        rw [y₀.election.toElection_size hywf.election_wf] at hℓk; exact hℓk
      have hcoh_x : (x.election.toElection hwf.election_wf).IsAlphaCohesive ((1 : ℚ) : ℝ) ℓ S := by
        rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin,
          x.election.toElection_size hwf.election_wf, Rat.cast_one]
        refine ⟨hℓ1, hℓk_x, ?_, ?_⟩
        · have hle_r : (S'.card : ℝ) ≤ (a : ℝ) * (S.card : ℝ) := by exact_mod_cast hcard_le
          have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmul : (a : ℝ) * (1 * (ℓ : ℝ) * ((n : ℝ) / (x.election.k : ℝ))) ≤
              (a : ℝ) * (S.card : ℝ) := by linarith [hcoh.2.2.1]
          exact le_of_mul_le_mul_left hmul hapos
        · have hsub : (y₀.election.toElection hywf.election_wf).commonApprovals S' ⊆
              (x.election.toElection hwf.election_wf).commonApprovals S := by
            intro c hc
            rw [ApprovalElection.mem_commonApprovals_iff] at hc ⊢
            intro v₀ hv₀
            rcases Finset.mem_image.mp hv₀ with ⟨v, hv, rfl⟩
            exact (hballot_copy v (hS'_lt v hv) c).mp (hc v hv)
          exact le_trans hcoh.2.2.2 (Finset.card_le_card hsub)
      obtain ⟨v₀, hv₀, hge⟩ := hsat ℓ S hcoh_x
      rcases Finset.mem_image.mp hv₀ with ⟨v, hv, rfl⟩
      exact ⟨v, hv, by rw [hinter_copy v (hS'_lt v hv)]; exact hge⟩
    · rintro ⟨_, hsat⟩
      refine ⟨hwf, ?_⟩
      rw [ApprovalElection.satisfiesAlphaEJR_iff] at hsat ⊢
      intro ℓ S hcoh
      rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin,
        x.election.toElection_size hwf.election_wf, Rat.cast_one] at hcoh
      have hℓ1 := hcoh.1
      have hℓk := hcoh.2.1
      let emb (v₀ : Fin n) : { j : ℕ // j ∈ Finset.range a } ↪ Fin y₀.election.ballots.length :=
        ⟨fun j ↦ ⟨j.1 * n + v₀.val, by
          rw [hylen]
          have hj := Finset.mem_range.mp j.2
          have h1 : j.1 * n + v₀.val < (j.1 + 1) * n := by
            have := v₀.isLt; calc j.1 * n + v₀.val < j.1 * n + n := by omega
              _ = (j.1 + 1) * n := by ring
          have h2 : (j.1 + 1) * n ≤ b * n := Nat.mul_le_mul_right n (by omega)
          omega⟩, fun j₁ j₂ h ↦ by
            have hval := congrArg Fin.val h; dsimp only at hval
            have h1 : (j₁.1 * n + v₀.val) / n = j₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwf.election_wf.ballots_pos,
                Nat.div_eq_of_lt v₀.isLt, Nat.zero_add]
            have h2 : (j₂.1 * n + v₀.val) / n = j₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwf.election_wf.ballots_pos,
                Nat.div_eq_of_lt v₀.isLt, Nat.zero_add]
            exact Subtype.ext (by rw [← h1, hval, h2])⟩
      let S' : Finset (Fin y₀.election.ballots.length) :=
        S.biUnion (fun v₀ ↦ (Finset.range a).attach.map (emb v₀))
      have hS'_card : S'.card = a * S.card := by
        rw [Finset.card_biUnion]
        · simp [Nat.mul_comm]
        · intro v₁ _ v₂ _ hne
          change Disjoint ((Finset.range a).attach.map (emb v₁))
            ((Finset.range a).attach.map (emb v₂))
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases Finset.mem_map.mp hv₁ with ⟨j₁, _, h1⟩
          rcases Finset.mem_map.mp hv₂ with ⟨j₂, _, h2⟩
          have hEq : j₁.1 * n + v₁.val = j₂.1 * n + v₂.val :=
            (congrArg Fin.val h1).trans (congrArg Fin.val h2).symm
          have hm1 : (j₁.1 * n + v₁.val) % n = v₁.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v₁.isLt]
          have hm2 : (j₂.1 * n + v₂.val) % n = v₂.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v₂.isLt]
          exact hne (Fin.ext (by rw [← hm1, hEq, hm2]))
      have hℓk_y : ℓ ≤ (y₀.election.toElection hywf.election_wf).size := by
        rw [y₀.election.toElection_size hywf.election_wf]; exact hℓk
      have hcoh_y : (y₀.election.toElection hywf.election_wf).IsAlphaCohesive (α : ℝ) ℓ S' := by
        rw [ApprovalElection.isAlphaCohesive_iff, hquota_y ℓ, hS'_card]
        refine ⟨hℓ1, hℓk_y, ?_, ?_⟩
        · push_cast
          exact mul_le_mul_of_nonneg_left (by linarith [hcoh.2.2.1]) (Nat.cast_nonneg a)
        · have hsub : (x.election.toElection hwf.election_wf).commonApprovals S ⊆
              (y₀.election.toElection hywf.election_wf).commonApprovals S' := by
            intro c hc
            rw [ApprovalElection.mem_commonApprovals_iff] at hc ⊢
            intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨v₀, hv₀, hvj⟩
            rcases Finset.mem_map.mp hvj with ⟨j, _, rfl⟩
            have hjlt := Finset.mem_range.mp j.2
            have hvlt : (emb v₀ j).val < a * n := by
              dsimp only [emb, Function.Embedding.coeFn_mk]
              calc j.1 * n + v₀.val < j.1 * n + n := by have := v₀.isLt; omega
                _ = (j.1 + 1) * n := by ring
                _ ≤ a * n := Nat.mul_le_mul_right n hjlt
            rw [hballot_copy _ hvlt c]
            have hmod : (j.1 * n + v₀.val) % n = v₀.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v₀.isLt]
            have heq_v : (⟨(emb v₀ j).val % n, Nat.mod_lt _ hwf.election_wf.ballots_pos⟩ :
                Fin n) = v₀ := Fin.ext hmod
            rw [heq_v]; exact hc v₀ hv₀
          exact le_trans hcoh.2.2.2 (Finset.card_le_card hsub)
      obtain ⟨v, hv, hge⟩ := hsat ℓ S' hcoh_y
      rcases Finset.mem_biUnion.mp hv with ⟨v₀, hv₀, hvj⟩
      rcases Finset.mem_map.mp hvj with ⟨j, _, rfl⟩
      have hjlt := Finset.mem_range.mp j.2
      have hvlt : (emb v₀ j).val < a * n := by
        dsimp only [emb, Function.Embedding.coeFn_mk]
        calc j.1 * n + v₀.val < j.1 * n + n := by have := v₀.isLt; omega
          _ = (j.1 + 1) * n := by ring
          _ ≤ a * n := Nat.mul_le_mul_right n hjlt
      rw [hinter_copy _ hvlt] at hge
      have hmod : (j.1 * n + v₀.val) % n = v₀.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v₀.isLt]
      have heq_v : (⟨(emb v₀ j).val % n, Nat.mod_lt _ hwf.election_wf.ballots_pos⟩ :
          Fin n) = v₀ := Fin.ext hmod
      rw [heq_v] at hge
      exact ⟨v₀, hv₀, hge⟩
  · have hwb : x.wellFormedBool = false := by
      cases h : x.wellFormedBool
      · rfl
      · exfalso; exact hwf ((EncodedElectionCommittee.wellFormedBool_eq_true_iff x).mp h)
    have hy_eq : rescaleElectionCommittee a b x = ⟨⟨0, [], 0⟩, []⟩ := by
      simp [rescaleElectionCommittee, hwb]
    rw [hy_eq, mem_alphaEJRVerify_iff, mem_alphaEJRVerify_iff]
    exact ⟨fun h ↦ (hwf h.1).elim, fun h ↦ (Nat.lt_irrefl 0 h.1.election_wf.ballots_pos).elim⟩

/-- Polynomial-time computability of `rescaleElectionCommittee`. -/
theorem computableInPolyTime_rescaleElectionCommittee (a b : ℕ) :
    ComputableInPolyTime (rescaleElectionCommittee a b)
      encEncodedElectionCommittee encEncodedElectionCommittee := by
  unfold rescaleElectionCommittee
  have hE := encEncodedElectionCommittee_election_polyTime id'
  have hM := encEncodedElection_numCandidates_polyTime hE
  have hB := encEncodedElection_ballots_polyTime hE
  have hN := (length_list encBits).comp hB
  have hK := encEncodedElection_k_polyTime hE
  have hW := encEncodedElectionCommittee_committee_polyTime id'
  have hCopy : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦ (List.range a).flatMap (fun _ ↦ x.election.ballots))
      encEncodedElectionCommittee (encList encBits) :=
    flatMapWithInput (const (encOut := encList encUnary) (List.range a))
      (hB.comp (fst encEncodedElectionCommittee encUnary))
  have hEmpty : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        List.replicate ((b - a) * x.election.ballots.length)
          (List.replicate x.election.numCandidates false))
      encEncodedElectionCommittee (encList encBits) :=
    replicate (unary_mul' (const (b - a)) hN)
      ((bits_encList_polyTime encBool).2.comp (replicate hM (const false)))
  have hBallots : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        (List.range a).flatMap (fun _ ↦ x.election.ballots) ++
          List.replicate ((b - a) * x.election.ballots.length)
            (List.replicate x.election.numCandidates false))
      encEncodedElectionCommittee (encList encBits) :=
    (listAppend encBits).comp
      (ComputableInPolyTime.pair (enc₁ := encList encBits) (enc₂ := encList encBits) hCopy hEmpty)
  have hMain := encEncodedElectionCommittee_mk_polyTime
    (encEncodedElection_mk_polyTime hM hBallots hK) hW
  exact ite' computableInPolyTime_wellFormedCommittee hMain
    (const (⟨⟨0, [], 0⟩, []⟩ : EncodedElectionCommittee))

end Papers.arxiv_2510_19620
