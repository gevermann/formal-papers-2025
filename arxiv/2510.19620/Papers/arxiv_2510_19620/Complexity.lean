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

public import Papers.arxiv_2510_19620.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Verification and Binary ILP Characterization

This module formalizes the positive verification and ILP results from Section 5 of Becker and
Frank (`arXiv:2510.19620`):
- Proposition 5.1 (`proposition:JR_complexity_given_committee`, `arxiv_v2.tex:582-612`):
  exact polynomial-time computation of `α_JR^W(I)` in `O(nm)` operations and `AlphaJRVerify α ∈ P`.
- Proposition 5.5 (`proposition:ejrplus_complexity_with_committee`, `arxiv_v2.tex:670-672`):
  exact polynomial-time computation of `α_EJR+^W(I)` in `O(mnk)` operations and
  `AlphaEJRPlusVerify α ∈ P`.
- Theorem 5.3 (`arxiv_v2.tex:628-647, 1632-1655`): exactness of the binary ILP for `α`-JR.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open scoped BigOperators

/-! ### Helper bridges between `EncodedElection` / `EncodedElectionCommittee` and `Finset` -/

theorem card_filter_fin_eq_countP_range (n : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter (fun i : Fin n ↦ p i.val = true)).card = (List.range n).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ← ih]
    rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
    simp only [Fin.val_castSucc, Fin.val_last]

theorem card_filter_fin_eq_countP_range_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (q : ℕ → Bool) (hq : ∀ v : Fin n, P v ↔ q v.val = true) :
    (Finset.univ.filter P).card = (List.range n).countP q := by
  rw [← card_filter_fin_eq_countP_range]
  congr 1
  ext v
  simp [hq v]

theorem list_countP_eq_range {α : Type*} (l : List α) (d : α) (q : α → Bool) :
    l.countP q = (List.range l.length).countP (fun i ↦ q (l.getD i d)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons,
      List.countP_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [ih]

theorem mem_toElection_approvals_iff (x : EncodedElection) (hx : x.WellFormed)
    (v : Fin x.ballots.length) (c : Fin x.numCandidates) :
    c ∈ (x.toElection hx).approvals v ↔ (x.ballots.getD v.val []).getD c.val false = true :=
  x.mem_toElection_approvals_iff hx v c

theorem mem_toCommittee_iff (x : EncodedElectionCommittee)
    (c : Fin x.election.numCandidates) :
    c ∈ x.toCommittee ↔ x.committee.getD c.val false = true :=
  x.mem_toCommittee_iff c

theorem card_inter_toCommittee_eq (x : EncodedElectionCommittee) (hx : x.WellFormed)
    (v : Fin x.election.ballots.length) :
    ((x.election.toElection hx.election_wf).approvals v ∩ x.toCommittee).card =
      (List.range x.election.numCandidates).countP
        (fun c ↦ (x.election.ballots.getD v.val []).getD c false &&
          x.committee.getD c false) := by
  rw [← card_filter_fin_eq_countP_range]
  congr 1
  ext c
  simp [mem_toElection_approvals_iff, mem_toCommittee_iff, Bool.and_eq_true]

theorem foldl_max_mem_or_init {α : Type*} [LinearOrder α] (l : List α) (init : α) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      rcases max_choice init a with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by rw [hm]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem a h)

theorem foldl_max_ge_init {α : Type*} [LinearOrder α] (l : List α) (init : α) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init a) (ih (max init a))

theorem foldl_max_le_iff {α : Type*} [LinearOrder α] (l : List α) (init b : α) :
    l.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem le_foldl_max_of_mem {α : Type*} [LinearOrder α] {l : List α} {init a : α}
    (ha : a ∈ l) : a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact le_trans (le_max_right init a) (foldl_max_ge_init t (max init a))
    · exact ih ht

theorem length_encEncodedElection_ge_numCandidates (x : EncodedElection) :
    x.numCandidates ≤ (encEncodedElection x).length := by
  have h := encEncodedElection_numCandidates_length_le x
  simpa [encUnary_apply] using h

theorem length_encEncodedElection_ge_ballots (x : EncodedElection) :
    x.ballots.length ≤ (encEncodedElection x).length := by
  have h1 := length_le_length_encList encBits x.ballots
  have h2 := encEncodedElection_ballots_length_le x
  omega

theorem computableInPolyTime_wellFormedElection :
    ComputableInPolyTime EncodedElection.wellFormedBool encEncodedElection encBool := by
  have heq : EncodedElection.wellFormedBool = fun x ↦
      decide (0 < x.ballots.length) && decide (0 < x.k) && decide (x.k ≤ x.numCandidates) &&
        x.ballots.all (fun b ↦ decide (b.length = x.numCandidates)) := by
    funext x; exact x.wellFormedBool_eq
  rw [heq]
  have hk_bin : ComputableInPolyTime (fun x : EncodedElection ↦ x.k)
      encEncodedElection encNat := by fun_prop
  have hm_bin : ComputableInPolyTime (fun x : EncodedElection ↦ x.numCandidates)
      encEncodedElection encNat :=
    unary_to_binary.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun x : EncodedElection ↦ decide (0 < x.ballots.length))
      encEncodedElection encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x : EncodedElection ↦ decide (0 < x.k))
      encEncodedElection encBool :=
    binary_lt' (const 0) hk_bin
  have h3 : ComputableInPolyTime (fun x : EncodedElection ↦ decide (x.k ≤ x.numCandidates))
      encEncodedElection encBool :=
    binary_le' hk_bin hm_bin
  have h4 : ComputableInPolyTime
      (fun x : EncodedElection ↦ x.ballots.all (fun b ↦ decide (b.length = x.numCandidates)))
      encEncodedElection encBool := by
    refine allWith (encP := encUnary) (encA := encBits)
      (test := fun p : ℕ × List Bool ↦ decide (p.2.length = p.1)) ?_ (by fun_prop) (by fun_prop)
    exact decide_eq' (length_bits.comp (snd _ _)) (fst _ _)
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

theorem computableInPolyTime_wellFormedCommittee :
    ComputableInPolyTime EncodedElectionCommittee.wellFormedBool
      encEncodedElectionCommittee encBool := by
  have heq : EncodedElectionCommittee.wellFormedBool = fun x ↦
      x.election.wellFormedBool && decide (x.committee.length = x.election.numCandidates) &&
        decide (x.committee.count true = x.election.k) := by
    funext x; exact x.wellFormedBool_eq
  rw [heq]
  have h1 : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.election.wellFormedBool)
      encEncodedElectionCommittee encBool :=
    computableInPolyTime_wellFormedElection.comp (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦ decide (x.committee.length = x.election.numCandidates))
      encEncodedElectionCommittee encBool := by fun_prop
  have h3 : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦ decide (x.committee.count true = x.election.k))
      encEncodedElectionCommittee encBool := by
    have hcnt : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.committee.count true)
        encEncodedElectionCommittee encUnary := by
      have hcp := countPWith (encA := encBool) (encL := encBits) (encP := encBool)
        (test := fun p : Bool × Bool ↦ p.2 == p.1) (by fun_prop) (const true)
        (encEncodedElectionCommittee_committee_polyTime id')
      refine hcp.of_enc_eq fun x ↦ ?_
      simp [List.count_eq_countP]
    exact decide_eq' (unary_to_binary.comp hcnt) (by fun_prop)
  exact bool_and' (bool_and' h1 h2) h3

/-! ### Proposition 5.1: Computing `α_JR^W(I)` in `O(nm)` -/

/-- Executable `O(nm)` computation of `s_max = max_{c ∉ W} |{v ∈ N | A_v ∩ W = ∅ ∧ c ∈ A_v}|`. -/
def computeMaxUncoveredJR (x : EncodedElectionCommittee) : ℕ :=
  let m := x.election.numCandidates
  let uncovered : List (List Bool) :=
    x.election.ballots.filter (fun b ↦
      !(List.range m).any (fun c ↦ b.getD c false && x.committee.getD c false))
  ((List.range m).map (fun c ↦
    if x.committee.getD c false then 0
    else uncovered.countP (fun b ↦ b.getD c false))).foldl max 0

/-- Operation count (bit reads) of `computeMaxUncoveredJR`:
scanning all `n` ballots against `W` takes `n * m` reads, and counting uncovered support across
all `m` candidates takes `m * |uncovered| ≤ m * n` reads, for at most `2 * n * m` total. -/
def computeMaxUncoveredJR_ops (x : EncodedElectionCommittee) : ℕ :=
  let m := x.election.numCandidates
  let n := x.election.ballots.length
  let uncovered := x.election.ballots.filter (fun b ↦
    !(List.range m).any (fun c ↦ b.getD c false && x.committee.getD c false))
  n * m + m * uncovered.length

/-- Exact `O(nm)` bit-read bound for `computeMaxUncoveredJR`. -/
theorem computeMaxUncoveredJR_ops_le (x : EncodedElectionCommittee) :
    computeMaxUncoveredJR_ops x ≤ 2 * x.election.ballots.length * x.election.numCandidates := by
  unfold computeMaxUncoveredJR_ops
  have hle : (x.election.ballots.filter (fun b ↦
      !(List.range x.election.numCandidates).any
        (fun c ↦ b.getD c false && x.committee.getD c false))).length ≤
      x.election.ballots.length := List.length_filter_le _ _
  have hmul := Nat.mul_le_mul_left x.election.numCandidates hle
  have hcomm : x.election.numCandidates * x.election.ballots.length =
      x.election.ballots.length * x.election.numCandidates := Nat.mul_comm _ _
  linarith

/-- Executable `O(nm)` computation of `α_JR^W(I)` from Proposition 5.1. -/
def computeAlphaJR (x : EncodedElectionCommittee) : ℚ :=
  let k := min x.election.numCandidates x.election.k
  (computeMaxUncoveredJR x : ℚ) * ((k : ℚ) / (x.election.ballots.length : ℚ))

/-- Exactness of `computeMaxUncoveredJR` on well-formed `(I, W)` pairs. -/
theorem computeMaxUncoveredJR_eq (x : EncodedElectionCommittee) (hx : x.WellFormed) :
    computeMaxUncoveredJR x =
      (x.election.toElection hx.election_wf).maxUncoveredJR x.toCommittee := by
  let E := x.election.toElection hx.election_wf
  let W := x.toCommittee
  have hcnt_eq : ∀ c : Fin x.election.numCandidates,
      (x.election.ballots.filter (fun b ↦
        !(List.range x.election.numCandidates).any
          (fun j ↦ b.getD j false && x.committee.getD j false))).countP
        (fun b ↦ b.getD c.val false) =
      (Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
        E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card := by
    intro c
    rw [List.countP_filter, list_countP_eq_range _ []]
    symm
    refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
    have hcov : (!(List.range x.election.numCandidates).any
        (fun j ↦ (x.election.ballots.getD v.val []).getD j false && x.committee.getD j false)) =
        decide (E.approvals v ∩ W = ∅) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, not_and]
      rw [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h j hj
        rcases Finset.mem_inter.mp hj with ⟨hA, hW⟩
        exact h j.val j.isLt ((mem_toElection_approvals_iff _ _ _ _).mp hA)
          ((mem_toCommittee_iff _ _).mp hW)
      · intro h j hj hA hW
        exact h ⟨j, hj⟩ (Finset.mem_inter.mpr
          ⟨(mem_toElection_approvals_iff _ _ _ _).mpr hA, (mem_toCommittee_iff _ _).mpr hW⟩)
    dsimp only [E]
    simp only [Bool.and_eq_true, hcov, decide_eq_true_eq, mem_toElection_approvals_iff]
    tauto
  apply le_antisymm
  · unfold computeMaxUncoveredJR
    rw [foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
    have hcm : c < x.election.numCandidates := List.mem_range.mp hc
    split_ifs with hcw
    · exact Nat.zero_le _
    · have hcnot : (⟨c, hcm⟩ : Fin x.election.numCandidates) ∉ W := by
        rw [mem_toCommittee_iff]; exact hcw
      rw [hcnt_eq ⟨c, hcm⟩]
      exact E.le_maxUncoveredJR_of_notMem hcnot
  · rw [E.maxUncoveredJR_le_iff]
    intro c hcnot
    have hcw : x.committee.getD c.val false = false := by
      cases h : x.committee.getD c.val false
      · rfl
      · exfalso; exact hcnot ((mem_toCommittee_iff _ _).mpr h)
    have hmem : (x.election.ballots.filter (fun b ↦
        !(List.range x.election.numCandidates).any
          (fun j ↦ b.getD j false && x.committee.getD j false))).countP
        (fun b ↦ b.getD c.val false) ∈
        (List.range x.election.numCandidates).map (fun j ↦
          if x.committee.getD j false then 0
          else (x.election.ballots.filter (fun b ↦
            !(List.range x.election.numCandidates).any
              (fun i ↦ b.getD i false && x.committee.getD i false))).countP
            (fun b ↦ b.getD j false)) := by
      refine List.mem_map.mpr ⟨c.val, List.mem_range.mpr c.isLt, ?_⟩
      rw [hcw]
      rfl
    have hle := le_foldl_max_of_mem (init := 0) hmem
    rw [← hcnt_eq c]
    exact hle

/-- Proposition 5.1 correctness (`proposition:JR_complexity_given_committee`):
`computeAlphaJR x` equals `α_JR^W(I)` on every well-formed `(I, W)` pair. -/
theorem computeAlphaJR_eq (x : EncodedElectionCommittee) (hx : x.WellFormed) :
    computeAlphaJR x = (x.election.toElection hx.election_wf).alphaValueJRRat x.toCommittee ∧
    (computeAlphaJR x : ℝ) =
      (x.election.toElection hx.election_wf).alphaValueJR x.toCommittee := by
  have h1 : computeAlphaJR x =
      (x.election.toElection hx.election_wf).alphaValueJRRat x.toCommittee := by
    rw [computeAlphaJR, computeMaxUncoveredJR_eq x hx, ApprovalElection.alphaValueJRRat_eq]
    have hk : min x.election.numCandidates x.election.k = x.election.k :=
      Nat.min_eq_right hx.election_wf.k_le
    rw [hk, EncodedElection.toElection_size, Fintype.card_fin]
  exact ⟨h1, by rw [h1, ← ApprovalElection.alphaValueJR_eq_alphaValueJRRat]⟩

/-- `computeMaxUncoveredJR` is polynomial-time computable in unary. -/
theorem computableInPolyTime_computeMaxUncoveredJR :
    ComputableInPolyTime computeMaxUncoveredJR encEncodedElectionCommittee encUnary := by
  have hM : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.election.numCandidates)
      encEncodedElectionCommittee encUnary :=
    encEncodedElection_numCandidates_polyTime (encEncodedElectionCommittee_election_polyTime id')
  have hB : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.election.ballots)
      encEncodedElectionCommittee (encList encBits) :=
    encEncodedElection_ballots_polyTime (encEncodedElectionCommittee_election_polyTime id')
  have hW : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.committee)
      encEncodedElectionCommittee encBits :=
    encEncodedElectionCommittee_committee_polyTime id'
  have hunc : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        x.election.ballots.filter (fun b ↦
          !(List.range x.election.numCandidates).any
            (fun c ↦ b.getD c false && x.committee.getD c false)))
      encEncodedElectionCommittee (encList encBits) := by
    refine filterWithInput hB ?_
    refine bool_not.comp (anyWithInput (range.comp (hM.comp (fst _ _))) ?_)
    have hb_get : ComputableInPolyTime
        (fun r : (EncodedElectionCommittee × List Bool) × ℕ ↦ r.1.2.getD r.2 false)
        (encPair (encPair encEncodedElectionCommittee encBits) encUnary) encBool :=
      bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false
    have hw_get : ComputableInPolyTime
        (fun r : (EncodedElectionCommittee × List Bool) × ℕ ↦ r.1.1.committee.getD r.2 false)
        (encPair (encPair encEncodedElectionCommittee encBits) encUnary) encBool :=
      bitsGetDWithInput (hW.comp ((fst _ _).comp (fst _ _))) (snd _ _) false
    exact bool_and' hb_get hw_get
  have hlist : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        (List.range x.election.numCandidates).map (fun c ↦
          if x.committee.getD c false then 0
          else (x.election.ballots.filter (fun b ↦
            !(List.range x.election.numCandidates).any
              (fun j ↦ b.getD j false && x.committee.getD j false))).countP
            (fun b ↦ b.getD c false)))
      encEncodedElectionCommittee (encList encUnary) := by
    refine mapWithInput (range.comp hM) ?_
    refine ite' (bitsGetDWithInput (hW.comp (fst _ _)) (snd _ _) false) (const 0) ?_
    refine countPWithInput (hunc.comp (fst _ _)) ?_
    exact bitsGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) false
  have hfold := foldl' (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (step := max) hlist (const 0) unary_max
    (B := fun x ↦ x.election.ballots.length)
    ((length_list encBits).comp hB).polyBounded (by
      intro x i _
      simp only [encUnary_apply, List.length_replicate]
      rw [foldl_max_le_iff]
      refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
      have hmem := List.mem_of_mem_take hs
      rcases List.mem_map.mp hmem with ⟨c, _, rfl⟩
      split_ifs
      · exact Nat.zero_le _
      · exact (List.countP_le_length).trans (List.length_filter_le _ _))
  exact hfold

/-- Proposition 5.1 (Turing-machine complexity): `computeAlphaJR` is computable in polynomial
time. -/
theorem computableInPolyTime_computeAlphaJR :
    ComputableInPolyTime computeAlphaJR encEncodedElectionCommittee encRat := by
  unfold computeAlphaJR
  have hmax : ComputableInPolyTime (fun x ↦ (computeMaxUncoveredJR x : ℚ))
      encEncodedElectionCommittee encRat :=
    rat_natCast.comp (unary_to_binary.comp computableInPolyTime_computeMaxUncoveredJR)
  have hk : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦
      ((min x.election.numCandidates x.election.k : ℕ) : ℚ))
      encEncodedElectionCommittee encRat :=
    rat_natCast.comp (unary_to_binary.comp (binary_min_unary' (by fun_prop) (by fun_prop)))
  have hn : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦
      (x.election.ballots.length : ℚ)) encEncodedElectionCommittee encRat :=
    rat_natCast.comp (unary_to_binary.comp (by fun_prop))
  exact rat_mul' hmax (rat_div' hk hn)

/-- Proposition 5.1 (decision problem): for every rational `α`, `AlphaJRVerify α ∈ P`. -/
theorem alphaJRVerify_mem_P (α : ℚ) :
    AlphaJRVerify α ∈ P encEncodedElectionCommittee := by
  by_cases hα : 0 < α
  · refine ⟨fun x ↦ x.wellFormedBool && decide (computeAlphaJR x < α), ?_, fun x ↦ ?_⟩
    · exact bool_and' computableInPolyTime_wellFormedCommittee
        (rat_lt' computableInPolyTime_computeAlphaJR (const α))
    · rw [mem_alphaJRVerify_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        EncodedElectionCommittee.wellFormedBool_eq_true_iff]
      constructor
      · rintro ⟨hx, hsat⟩
        refine ⟨hx, ?_⟩
        have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
        rw [(computeAlphaJR_eq x hx).1]
        have hlt :=
          ((x.election.toElection hx.election_wf).satisfiesAlphaJR_iff_gt_alphaValueJRRat hpos).mp
            hsat
        exact_mod_cast hlt
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, ?_⟩
        have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
        rw [(x.election.toElection hx.election_wf).satisfiesAlphaJR_iff_gt_alphaValueJRRat hpos,
          ← (computeAlphaJR_eq x hx).1]
        exact_mod_cast hlt
  · refine ⟨fun _ ↦ false, const false, fun x ↦ ?_⟩
    rw [mem_alphaJRVerify_iff]
    simp only [Bool.false_eq_true, iff_false, not_exists]
    intro hx hsat
    have hle : (α : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hα)
    exact (x.election.toElection hx.election_wf).not_satisfiesAlphaJR_zero x.toCommittee
      (hsat.mono hle)

/-! ### Proposition 5.5: Computing `α_EJR+^W(I)` in `O(mnk)` -/

/-- Executable `O(mnk)` computation of `α_EJR+^W(I)` from Proposition 5.5
(`arxiv_v2.tex:670-672, 1689-1709`). -/
def computeAlphaEJRPlus (x : EncodedElectionCommittee) : ℚ :=
  let m := x.election.numCandidates
  let n := x.election.ballots.length
  let k := min m x.election.k
  let voterSats : List (List Bool × ℕ) :=
    x.election.ballots.map (fun b ↦
      (b, (List.range m).countP (fun j ↦ b.getD j false && x.committee.getD j false)))
  let vals : List ℚ :=
    (List.range m).flatMap (fun c ↦
      if x.committee.getD c false then []
      else (List.range k).map (fun j ↦
        let ℓ : ℕ := j + 1
        let cnt := voterSats.countP (fun p ↦ p.1.getD c false && decide (p.2 < ℓ))
        (cnt : ℚ) * ((k : ℚ) / ((ℓ : ℚ) * (n : ℚ)))))
  vals.foldl max 0

/-- Operation count (bit reads and comparisons) of `computeAlphaEJRPlus`:
precomputing `|A_v ∩ W|` for all `n` voters uses `n * m` reads, and scanning `(c, ℓ, v)` uses at
most `m * k * n` comparisons. -/
def computeAlphaEJRPlus_ops (x : EncodedElectionCommittee) : ℕ :=
  let m := x.election.numCandidates
  let n := x.election.ballots.length
  let k := min m x.election.k
  n * m + m * k * n

/-- Exact `O(mnk)` operation bound for `computeAlphaEJRPlus`. -/
theorem computeAlphaEJRPlus_ops_le (x : EncodedElectionCommittee) (hx : x.WellFormed) :
    computeAlphaEJRPlus_ops x ≤
      2 * x.election.numCandidates * x.election.ballots.length * x.election.k := by
  unfold computeAlphaEJRPlus_ops
  dsimp only
  have hk : min x.election.numCandidates x.election.k = x.election.k :=
    Nat.min_eq_right hx.election_wf.k_le
  rw [hk]
  have hk1 : 1 ≤ x.election.k := hx.election_wf.k_pos
  have h1 : x.election.ballots.length * x.election.numCandidates ≤
      x.election.numCandidates * x.election.ballots.length * x.election.k := by
    calc x.election.ballots.length * x.election.numCandidates
        = x.election.numCandidates * x.election.ballots.length * 1 := by ring
      _ ≤ x.election.numCandidates * x.election.ballots.length * x.election.k :=
          Nat.mul_le_mul_left _ hk1
  have h2 : x.election.numCandidates * x.election.k * x.election.ballots.length =
      x.election.numCandidates * x.election.ballots.length * x.election.k := by ring
  linarith

/-- Proposition 5.5 correctness (`proposition:ejrplus_complexity_with_committee`):
`computeAlphaEJRPlus x` equals `α_EJR+^W(I)` on every well-formed `(I, W)` pair. -/
theorem computeAlphaEJRPlus_eq (x : EncodedElectionCommittee) (hx : x.WellFormed) :
    computeAlphaEJRPlus x =
      (x.election.toElection hx.election_wf).alphaValueEJRPlusRat x.toCommittee ∧
    (computeAlphaEJRPlus x : ℝ) =
      (x.election.toElection hx.election_wf).alphaValueEJRPlus x.toCommittee := by
  let E := x.election.toElection hx.election_wf
  let W := x.toCommittee
  have hk : min x.election.numCandidates x.election.k = x.election.k :=
    Nat.min_eq_right hx.election_wf.k_le
  have hcnt_eq : ∀ (c : Fin x.election.numCandidates) (ℓ : ℕ),
      (x.election.ballots.map (fun b ↦
        (b, (List.range x.election.numCandidates).countP
          (fun j ↦ b.getD j false && x.committee.getD j false)))).countP
        (fun p ↦ p.1.getD c.val false && decide (p.2 < ℓ)) =
      (Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
        c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card := by
    intro c ℓ
    rw [List.countP_map, list_countP_eq_range _ []]
    symm
    refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
    dsimp only [E]
    simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq,
      mem_toElection_approvals_iff]
    rw [card_inter_toCommittee_eq x hx v]
  have h1 : computeAlphaEJRPlus x = E.alphaValueEJRPlusRat W := by
    apply le_antisymm
    · unfold computeAlphaEJRPlus
      rw [foldl_max_le_iff]
      refine ⟨?_, fun q hq ↦ ?_⟩
      · have h := E.alphaValueEJRPlus_nonneg W
        rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat] at h
        exact_mod_cast h
      · rcases List.mem_flatMap.mp hq with ⟨c, hc, hqc⟩
        have hcm : c < x.election.numCandidates := List.mem_range.mp hc
        split_ifs at hqc with hcw
        · cases hqc
        · rcases List.mem_map.mp hqc with ⟨j, hj, rfl⟩
          have hjlt : j < x.election.k := by rw [← hk]; exact List.mem_range.mp hj
          have hcnot : (⟨c, hcm⟩ : Fin x.election.numCandidates) ∉ W := by
            rw [mem_toCommittee_iff]; exact hcw
          dsimp only
          rw [hk, hcnt_eq ⟨c, hcm⟩ (j + 1)]
          have hnonneg : (0 : ℚ) ≤ E.alphaValueEJRPlusRat W := by
            have := E.alphaValueEJRPlus_nonneg W
            rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat] at this
            exact_mod_cast this
          have hle_iff :=
            (E.alphaValueEJRPlusRat_le_iff (q := E.alphaValueEJRPlusRat W) hnonneg).mp
              le_rfl ⟨c, hcm⟩ (j + 1) hcnot (by omega)
              (by rw [EncodedElection.toElection_size]; omega)
          rw [EncodedElection.toElection_size, Fintype.card_fin] at hle_iff
          exact hle_iff
    · have hnonneg : (0 : ℚ) ≤ computeAlphaEJRPlus x :=
        foldl_max_ge_init (α := ℚ) _ 0
      rw [E.alphaValueEJRPlusRat_le_iff hnonneg]
      intro c ℓ hcnot hℓ1 hℓ2
      have hcw : x.committee.getD c.val false = false := by
        cases h : x.committee.getD c.val false
        · rfl
        · exfalso; exact hcnot ((mem_toCommittee_iff _ _).mpr h)
      have hℓlt : ℓ - 1 < x.election.k := by
        rw [EncodedElection.toElection_size] at hℓ2
        omega
      have hmem : (((x.election.ballots.map (fun b ↦
          (b, (List.range x.election.numCandidates).countP
            (fun j ↦ b.getD j false && x.committee.getD j false)))).countP
          (fun p ↦ p.1.getD c.val false && decide (p.2 < ℓ)) : ℚ) *
          ((x.election.k : ℚ) / ((ℓ : ℚ) * (x.election.ballots.length : ℚ)))) ∈
          (List.range x.election.numCandidates).flatMap (fun c' ↦
            if x.committee.getD c' false then []
            else (List.range (min x.election.numCandidates x.election.k)).map (fun j ↦
              ((x.election.ballots.map (fun b ↦
                (b, (List.range x.election.numCandidates).countP
                  (fun i ↦ b.getD i false && x.committee.getD i false)))).countP
                (fun p ↦ p.1.getD c' false && decide (p.2 < j + 1)) : ℚ) *
                (((min x.election.numCandidates x.election.k : ℕ) : ℚ) /
                  (((j + 1 : ℕ) : ℚ) * (x.election.ballots.length : ℚ))))) := by
        refine List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.isLt, ?_⟩
        rw [hcw, ite_eq_right Bool.false_ne_true]
        refine List.mem_map.mpr ⟨ℓ - 1, List.mem_range.mpr (by rw [hk]; exact hℓlt), ?_⟩
        have hsucc : ℓ - 1 + 1 = ℓ := by omega
        rw [hk, hsucc]
      have hle := le_foldl_max_of_mem (init := (0 : ℚ)) hmem
      rw [hcnt_eq c ℓ] at hle
      rw [EncodedElection.toElection_size, Fintype.card_fin]
      exact hle
  exact ⟨h1, by rw [h1, ← E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat]⟩

/-- Proposition 5.5 (Turing-machine complexity): `computeAlphaEJRPlus` is computable in
polynomial time. -/
theorem computableInPolyTime_computeAlphaEJRPlus :
    ComputableInPolyTime computeAlphaEJRPlus encEncodedElectionCommittee encRat := by
  have hM : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.election.numCandidates)
      encEncodedElectionCommittee encUnary :=
    encEncodedElection_numCandidates_polyTime (encEncodedElectionCommittee_election_polyTime id')
  have hB : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.election.ballots)
      encEncodedElectionCommittee (encList encBits) :=
    encEncodedElection_ballots_polyTime (encEncodedElectionCommittee_election_polyTime id')
  have hW : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.committee)
      encEncodedElectionCommittee encBits :=
    encEncodedElectionCommittee_committee_polyTime id'
  have hK : ComputableInPolyTime (fun x : EncodedElectionCommittee ↦ x.election.k)
      encEncodedElectionCommittee encNat :=
    encEncodedElection_k_polyTime (encEncodedElectionCommittee_election_polyTime id')
  have hpair_enc : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        x.election.ballots.map (fun b ↦
          (b, (List.range x.election.numCandidates).countP
            (fun j ↦ b.getD j false && x.committee.getD j false))))
      encEncodedElectionCommittee (encList (encPair encBits encUnary)) := by
    refine mapWithInput hB ?_
    refine ComputableInPolyTime.pair (enc₁ := encBits) (enc₂ := encUnary) (snd _ _) ?_
    refine countPWithInput (range.comp (hM.comp (fst _ _))) ?_
    have hb_get := bitsGetDWithInput (encIn := encPair (encPair encEncodedElectionCommittee encBits)
      encUnary) ((snd _ _).comp (fst _ _)) (snd _ _) false
    have hw_get := bitsGetDWithInput (encIn := encPair (encPair encEncodedElectionCommittee encBits)
      encUnary) (hW.comp ((fst _ _).comp (fst _ _))) (snd _ _) false
    exact bool_and' hb_get hw_get
  have hk_u : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦ min x.election.numCandidates x.election.k)
      encEncodedElectionCommittee encUnary :=
    binary_min_unary' hM hK
  have hvals : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        (List.range x.election.numCandidates).flatMap (fun c ↦
          if x.committee.getD c false then []
          else (List.range (min x.election.numCandidates x.election.k)).map (fun j ↦
            let ℓ : ℕ := j + 1
            let cnt := (x.election.ballots.map (fun b ↦
              (b, (List.range x.election.numCandidates).countP
                (fun i ↦ b.getD i false && x.committee.getD i false)))).countP
              (fun p ↦ p.1.getD c false && decide (p.2 < ℓ))
            (cnt : ℚ) * (((min x.election.numCandidates x.election.k : ℕ) : ℚ) /
              ((ℓ : ℚ) * (x.election.ballots.length : ℚ))))))
      encEncodedElectionCommittee (encList encRat) := by
    refine flatMapWithInput (range.comp hM) ?_
    refine ite' (bitsGetDWithInput (hW.comp (fst _ _)) (snd _ _) false) (const []) ?_
    refine mapWithInput (range.comp (hk_u.comp (fst _ _))) ?_
    have hcnt : ComputableInPolyTime
        (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦
          ((p.1.1.election.ballots.map (fun b ↦
            (b, (List.range p.1.1.election.numCandidates).countP
              (fun i ↦ b.getD i false && p.1.1.committee.getD i false)))).countP
            (fun q ↦ q.1.getD p.1.2 false && decide (q.2 < p.2 + 1)) : ℚ))
        (encPair (encPair encEncodedElectionCommittee encUnary) encUnary) encRat := by
      refine rat_natCast.comp (unary_to_binary.comp ?_)
      refine countPWithInput (hpair_enc.comp ((fst _ _).comp (fst _ _))) ?_
      have hq1 : ComputableInPolyTime
          (fun r : ((EncodedElectionCommittee × ℕ) × ℕ) × (List Bool × ℕ) ↦
            r.2.1.getD r.1.1.2 false)
          (encPair (encPair (encPair encEncodedElectionCommittee encUnary) encUnary)
            (encPair encBits encUnary)) encBool :=
        bitsGetDWithInput ((fst _ _).comp (snd _ _)) ((snd _ _).comp ((fst _ _).comp (fst _ _)))
          false
      have hq2 : ComputableInPolyTime
          (fun r : ((EncodedElectionCommittee × ℕ) × ℕ) × (List Bool × ℕ) ↦
            decide (r.2.2 < r.1.2 + 1))
          (encPair (encPair (encPair encEncodedElectionCommittee encUnary) encUnary)
            (encPair encBits encUnary)) encBool :=
        unary_lt' ((snd _ _).comp (snd _ _))
          (unary_add' ((snd _ _).comp (fst _ _)) (const 1))
      exact bool_and' hq1 hq2
    have hk_q : ComputableInPolyTime
        (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦
          ((min p.1.1.election.numCandidates p.1.1.election.k : ℕ) : ℚ))
        (encPair (encPair encEncodedElectionCommittee encUnary) encUnary) encRat :=
      rat_natCast.comp (unary_to_binary.comp (hk_u.comp ((fst _ _).comp (fst _ _))))
    have hℓ_q : ComputableInPolyTime
        (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ ((p.2 + 1 : ℕ) : ℚ))
        (encPair (encPair encEncodedElectionCommittee encUnary) encUnary) encRat :=
      rat_natCast.comp (unary_to_binary.comp (unary_add' (snd _ _) (const 1)))
    have hn_q : ComputableInPolyTime
        (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦
          (p.1.1.election.ballots.length : ℚ))
        (encPair (encPair encEncodedElectionCommittee encUnary) encUnary) encRat :=
      rat_natCast.comp (unary_to_binary.comp
        (((length_list encBits).comp hB).comp ((fst _ _).comp (fst _ _))))
    exact rat_mul' hcnt (rat_div' hk_q (rat_mul' hℓ_q hn_q))
  have hstep : ComputableInPolyTime (fun p : ℚ × ℚ ↦ max p.1 p.2) (encPair encRat encRat) encRat :=
    (ite' (rat_le' (fst _ _) (snd _ _)) (snd _ _) (fst _ _)).of_enc_eq fun p ↦ by
      congr 1; simp [max_def]
  have hfold := foldl' (encA := encRat) (encB := encRat) (encL := encList encRat)
    (step := max) hvals (const 0) hstep
    (B := fun x ↦ (encRat 0).length + (encList encRat
      ((List.range x.election.numCandidates).flatMap (fun c ↦
        if x.committee.getD c false then []
        else (List.range (min x.election.numCandidates x.election.k)).map (fun j ↦
          let ℓ : ℕ := j + 1
          let cnt := (x.election.ballots.map (fun b ↦
            (b, (List.range x.election.numCandidates).countP
              (fun i ↦ b.getD i false && x.committee.getD i false)))).countP
            (fun p ↦ p.1.getD c false && decide (p.2 < ℓ))
          (cnt : ℚ) * (((min x.election.numCandidates x.election.k : ℕ) : ℚ) /
            ((ℓ : ℚ) * (x.election.ballots.length : ℚ))))))).length)
    (PolyBounded.add (.const _) hvals.polyBounded_length) (by
      intro x i _
      rcases foldl_max_mem_or_init _ (0 : ℚ) with h0 | hmem
      · rw [h0]; omega
      · have hm := List.mem_of_mem_take hmem
        have hlen := length_le_encList_of_mem encRat hm
        omega)
  exact hfold

/-- Proposition 5.5 (decision problem): for every rational `α`, `AlphaEJRPlusVerify α ∈ P`. -/
theorem alphaEJRPlusVerify_mem_P (α : ℚ) :
    AlphaEJRPlusVerify α ∈ P encEncodedElectionCommittee := by
  by_cases hα : 0 < α
  · refine ⟨fun x ↦ x.wellFormedBool && decide (computeAlphaEJRPlus x < α), ?_, fun x ↦ ?_⟩
    · exact bool_and' computableInPolyTime_wellFormedCommittee
        (rat_lt' computableInPolyTime_computeAlphaEJRPlus (const α))
    · rw [mem_alphaEJRPlusVerify_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        EncodedElectionCommittee.wellFormedBool_eq_true_iff]
      constructor
      · rintro ⟨hx, hsat⟩
        refine ⟨hx, ?_⟩
        have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
        rw [(computeAlphaEJRPlus_eq x hx).1]
        have hlt :=
          ((x.election.toElection hx.election_wf).satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat
            hpos).mp hsat
        exact_mod_cast hlt
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, ?_⟩
        have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
        rw [(x.election.toElection hx.election_wf).satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat
          hpos, ← (computeAlphaEJRPlus_eq x hx).1]
        exact_mod_cast hlt
  · -- When `α ≤ 0`, `α`-EJR+ holds iff `k = m` (so `C \ W = ∅`).
    refine ⟨fun x ↦ x.wellFormedBool && decide (x.election.k = x.election.numCandidates), ?_,
      fun x ↦ ?_⟩
    · exact bool_and' computableInPolyTime_wellFormedCommittee
        (decide_eq' (by fun_prop) (unary_to_binary.comp (by fun_prop)))
    · rw [mem_alphaEJRPlusVerify_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        EncodedElectionCommittee.wellFormedBool_eq_true_iff]
      constructor
      · rintro ⟨hx, hsat⟩
        refine ⟨hx, ?_⟩
        by_contra hne
        have hlt : x.toCommittee.card < Fintype.card (Fin x.election.numCandidates) := by
          rw [x.card_toCommittee hx, Fintype.card_fin]
          have := hx.election_wf.k_le; omega
        have h0 := hsat.mono (by exact_mod_cast (not_lt.mp hα) : (α : ℝ) ≤ 0)
        exact (x.election.toElection hx.election_wf).not_satisfiesAlphaEJRPlus_zero_of_lt hlt h0
      · rintro ⟨hx, hkm⟩
        refine ⟨hx, ?_⟩
        have hW : x.toCommittee = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [x.card_toCommittee hx, Fintype.card_fin, hkm]
        rw [hW]
        exact (x.election.toElection hx.election_wf).satisfiesAlphaEJRPlus_univ (α : ℝ)

/-! ### Theorem 5.3: Binary ILP Characterization of `α`-JR (`arxiv_v2.tex:628-647`) -/

/-- Feasibility predicate for the `α`-JR binary ILP (constraints (1)–(3) of
`arxiv_v2.tex:628-635`). -/
def IsJRILPSolution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) (α : ℝ) (x : C → ℤ) (y : V → ℤ) : Prop :=
  (∀ c : C, x c = 0 ∨ x c = 1) ∧
  (∀ v : V, y v = 0 ∨ y v = 1) ∧
  (∑ c : C, x c = (E.size : ℤ)) ∧
  (∀ v : V, y v ≤ ∑ c ∈ E.approvals v, x c) ∧
  (∀ c : C, ∑ v ∈ E.supporters c, (1 - y v) ≤
    ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ - 1)

/-- Theorem 5.3 (`arxiv_v2.tex:645-647, 1632-1655`):
the binary ILP is feasible if and only if there exists a size-`k` committee satisfying `α`-JR. -/
theorem theorem_ilp_correctness {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) (α : ℝ) :
    (∃ (x : C → ℤ) (y : V → ℤ), IsJRILPSolution E α x y) ↔
      ∃ W : Finset C, W.card = E.size ∧ E.SatisfiesAlphaJR α W := by
  constructor
  · rintro ⟨x, y, hx01, hy01, hsum, hcov, hunc⟩
    have hαpos : 0 < α := by
      by_contra hle
      have hceil_le : ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ ≤ 0 :=
        Int.ceil_le.mpr (by
          have : α * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt E.hareQuota_pos)
          simpa using this)
      obtain ⟨c₀⟩ : Nonempty C := by
        have hcard : 0 < Fintype.card C := lt_of_lt_of_le E.size_pos E.size_le
        exact Fintype.card_pos_iff.mp hcard
      have hnonneg : (0 : ℤ) ≤ ∑ v ∈ E.supporters c₀, (1 - y v) :=
        Finset.sum_nonneg fun v _ ↦ by rcases hy01 v with h | h <;> omega
      have := hunc c₀
      omega
    let W : Finset C := Finset.univ.filter (fun c ↦ x c = 1)
    have hWcard : W.card = E.size := by
      have hsum_eq : ∑ c : C, x c = (W.card : ℤ) := by
        calc ∑ c : C, x c = ∑ c : C, (if x c = 1 then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun c _ ↦ by rcases hx01 c with h | h <;> simp [h]
          _ = (W.card : ℤ) := by simp [W, Finset.sum_boole]
      omega
    refine ⟨W, hWcard, ?_⟩
    rw [E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos, E.alphaValueJRRat_eq]
    have hlt_q : (E.maxUncoveredJR W : ℝ) < α * ((Fintype.card V : ℝ) / (E.size : ℝ)) := by
      have hlt_int : (E.maxUncoveredJR W : ℤ) <
          ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ := by
        have hle_int : E.maxUncoveredJR W ≤
            (⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ - 1).toNat := by
          rw [E.maxUncoveredJR_le_iff]
          intro c _
          have hsub : Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v) ⊆
              (E.supporters c).filter (fun v ↦ y v = 0) := by
            intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hemp, hcA⟩
            refine Finset.mem_filter.mpr ⟨E.mem_supporters_iff.mpr hcA, ?_⟩
            have hsum0 : ∑ c' ∈ E.approvals v, x c' = 0 := by
              apply Finset.sum_eq_zero
              intro c' hc'
              rcases hx01 c' with h0 | h1
              · exact h0
              · exfalso
                have : c' ∈ E.approvals v ∩ W :=
                  Finset.mem_inter.mpr ⟨hc', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
                rw [hemp] at this
                exact Finset.notMem_empty _ this
            have hy_le := hcov v
            rcases hy01 v with h0 | h1 <;> omega
          have hcard_eq : (((E.supporters c).filter (fun v ↦ y v = 0)).card : ℤ) =
              ∑ v ∈ E.supporters c, (1 - y v) := by
            calc (((E.supporters c).filter (fun v ↦ y v = 0)).card : ℤ)
                = ∑ v ∈ E.supporters c, (if y v = 0 then (1 : ℤ) else 0) := by
                    simp [Finset.sum_boole]
              _ = ∑ v ∈ E.supporters c, (1 - y v) :=
                    Finset.sum_congr rfl fun v _ ↦ by rcases hy01 v with h | h <;> simp [h]
          have hle_z : ((Finset.univ.filter (fun v ↦
              E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card : ℤ) ≤
              ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ - 1 := by
            calc ((Finset.univ.filter (fun v ↦
                  E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card : ℤ)
                ≤ (((E.supporters c).filter (fun v ↦ y v = 0)).card : ℤ) := by
                    exact_mod_cast Finset.card_le_card hsub
              _ = ∑ v ∈ E.supporters c, (1 - y v) := hcard_eq
              _ ≤ ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ - 1 := hunc c
          omega
        have hceil_pos : 1 ≤ ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ :=
          Int.one_le_ceil_iff.mpr (mul_pos hαpos E.hareQuota_pos)
        omega
      exact Int.lt_ceil.mp hlt_int
    have hmul := mul_lt_mul_of_pos_right hlt_q
      (div_pos E.size_pos_real E.numVoters_pos_real)
    have hcancel : α * ((Fintype.card V : ℝ) / (E.size : ℝ)) *
        ((E.size : ℝ) / (Fintype.card V : ℝ)) = α := by
      have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
      have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
      field_simp [hnr, hkr]
    push_cast
    linarith
  · rintro ⟨W, hWcard, hsat⟩
    have hαpos : 0 < α := by
      by_contra hle
      exact E.not_satisfiesAlphaJR_zero W (hsat.mono (not_lt.mp hle))
    let x : C → ℤ := fun c ↦ if c ∈ W then 1 else 0
    let y : V → ℤ := fun v ↦ if (E.approvals v ∩ W).Nonempty then 1 else 0
    refine ⟨x, y, fun c ↦ by dsimp [x]; split_ifs <;> simp,
      fun v ↦ by dsimp [y]; split_ifs <;> simp, ?_, ?_, ?_⟩
    · simp only [x, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact_mod_cast hWcard
    · intro v
      dsimp only [x, y]
      split_ifs with hne
      · obtain ⟨c, hc⟩ := hne
        rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
        have hsum_ge : (1 : ℤ) ≤ ∑ c' ∈ E.approvals v, if c' ∈ W then (1 : ℤ) else 0 := by
          have h1 : (if c ∈ W then (1 : ℤ) else 0) ≤
              ∑ c' ∈ E.approvals v, if c' ∈ W then (1 : ℤ) else 0 :=
            Finset.single_le_sum (f := fun c' ↦ if c' ∈ W then (1 : ℤ) else 0)
              (fun _ _ ↦ by split_ifs <;> omega) hcA
          simpa [hcW] using h1
        exact hsum_ge
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
    · intro c
      have hlt_q : (E.maxUncoveredJR W : ℝ) < α * ((Fintype.card V : ℝ) / (E.size : ℝ)) := by
        have hgt := (E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos).mp hsat
        rw [E.alphaValueJRRat_eq] at hgt
        push_cast at hgt
        have hmul := mul_lt_mul_of_pos_right hgt E.hareQuota_pos
        have hcancel : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) *
            ((Fintype.card V : ℝ) / (E.size : ℝ)) = (E.maxUncoveredJR W : ℝ) := by
          have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
          have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
          field_simp [hnr, hkr]
        linarith
      have hlt_int : (E.maxUncoveredJR W : ℤ) <
          ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ := Int.lt_ceil.mpr hlt_q
      by_cases hcW : c ∈ W
      · have hzero : ∑ v ∈ E.supporters c, (1 - y v) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hne : (E.approvals v ∩ W).Nonempty :=
            ⟨c, Finset.mem_inter.mpr ⟨E.mem_supporters_iff.mp hv, hcW⟩⟩
          simp [y, hne]
        rw [hzero]
        have hceil_pos : 1 ≤ ⌈α * ((Fintype.card V : ℝ) / (E.size : ℝ))⌉ :=
          Int.one_le_ceil_iff.mpr (mul_pos hαpos E.hareQuota_pos)
        omega
      · have hsum_eq : ∑ v ∈ E.supporters c, (1 - y v) =
            ((Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧
              c ∈ E.approvals v)).card : ℤ) := by
          rw [Finset.card_filter]
          calc ∑ v ∈ E.supporters c, (1 - y v)
              = ∑ v : V, if c ∈ E.approvals v then (1 - y v) else 0 := by
                  rw [← Finset.sum_filter]
                  congr 1; ext v; simp [E.mem_supporters_iff]
            _ = ∑ v : V, if E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v then (1 : ℤ) else 0 := by
                  refine Finset.sum_congr rfl fun v _ ↦ ?_
                  dsimp only [y]
                  by_cases hcA : c ∈ E.approvals v
                  · by_cases hne : E.approvals v ∩ W = ∅
                    · simp [hcA, hne]
                    · have hne' : (E.approvals v ∩ W).Nonempty :=
                        Finset.nonempty_iff_ne_empty.mpr hne
                      simp [hcA, hne, hne']
                  · simp [hcA]
            _ = _ := by
                  have hcast : ∀ (s : Finset V) (p : V → Prop) [DecidablePred p],
                      ((∑ v ∈ s, if p v then (1 : ℕ) else 0 : ℕ) : ℤ) =
                      ∑ v ∈ s, if p v then (1 : ℤ) else 0 := by
                    intro s p _
                    push_cast
                    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl
                  rw [← hcast]
        rw [hsum_eq]
        have hle := E.le_maxUncoveredJR_of_notMem hcW
        have hle_z : ((Finset.univ.filter (fun v ↦
            E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card : ℤ) ≤
            (E.maxUncoveredJR W : ℤ) := by exact_mod_cast hle
        omega

end Papers.arxiv_2510_19620
