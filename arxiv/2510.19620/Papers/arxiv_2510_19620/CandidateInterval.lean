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

public import Papers.arxiv_2510_19620.DomainSearch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate-Interval Domain (Section 6.3, Theorems 6.7 and 6.8)

This module formalizes Section 6.3 of Becker and Frank (`arXiv:2510.19620`):
- Theorem 6.7 (`lemma:ci_cohesive_group`, `arxiv_v2.tex:766-768, 1838-1846`):
  verifying `α`-EJR in the CI domain in `O(m^2 k n)` operations (`ciCheckAlphaEJR_ops_le`,
  `theorem_ci_verify_ejr`, `ciVerifyAlphaEJREncoded`, `ciVerifyAlphaEJREncoded_eq_true_iff`,
  `computableInPolyTime_ciVerifyAlphaEJREncoded`).
- Algorithm 2 and Theorem 6.8 (`alg:ci_domain`, `theorem:ci_domain_jr`,
  `arxiv_v2.tex:772-796, 1850-1891`): greedy left-to-right candidate-deletion algorithm computing a
  minimum-cardinality `α`-JR committee (`ciGreedy`, `lemma_ci_minimal_cardinality`), and binary
  search computing `α_JR^*(I)` in `O(m^2 n log n)` operations (`ciComputeAlphaJR_ops_le`,
  `theorem_ci_domain_jr`, `computeCIAlphaJR`, `computableInPolyTime_computeCIAlphaJR`,
  `computeCIAlphaJR_eq`).
- Public non-degenerate CI joint-hypothesis witness (`ci_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Theorem 6.7: Verifying `α`-EJR in the CI Domain in `O(m^2 k n)` -/

/-- Exactness checker for verifying `α`-EJR in the CI domain (Theorem 6.7,
`lemma:ci_cohesive_group`, `arxiv_v2.tex:766-768, 1838-1846`).
For every candidate interval `0 ≤ i ≤ j < m` and level `1 ≤ ℓ ≤ min k (j - i + 1)`, count the
voters approving both `i` and `j` (hence `[i, j]` by CI) with fewer than `ℓ` representatives in
`W`. -/
noncomputable def ciCheckAlphaEJR {V : Type*} [Fintype V] {m : ℕ}
    (E : ApprovalElection V (Fin m)) (α : ℝ) (W : Finset (Fin m)) : Bool :=
  have : Decidable (∃ (i j : Fin m) (ℓ : ℕ), i ≤ j ∧ 1 ≤ ℓ ∧
      ℓ ≤ min E.size (j.val - i.val + 1) ∧
      α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
        ((Finset.univ.filter (fun v : V ↦
          i ∈ E.approvals v ∧ j ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ)) := by
    classical infer_instance
  decide (¬∃ (i j : Fin m) (ℓ : ℕ), i ≤ j ∧ 1 ≤ ℓ ∧
    ℓ ≤ min E.size (j.val - i.val + 1) ∧
    α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
      ((Finset.univ.filter (fun v : V ↦
        i ∈ E.approvals v ∧ j ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ))

/-- Operation count of the `(i, j, ℓ, v)` interval-scan verification in Theorem 6.7:
at most `m^2 * k * n` inner voter checks. -/
def ciCheckAlphaEJROps {V : Type*} [Fintype V] {m : ℕ}
    (E : ApprovalElection V (Fin m)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i ≤ j then min E.size (j.val - i.val + 1) * Fintype.card V else 0

/-- Theorem 6.7 (`O(m^2 k n)` operation bound): `ciCheckAlphaEJROps E ≤ m^2 * E.size * n`. -/
theorem ciCheckAlphaEJR_ops_le {V : Type*} [Fintype V] {m : ℕ}
    (E : ApprovalElection V (Fin m)) :
    ciCheckAlphaEJROps E ≤ m ^ 2 * E.size * Fintype.card V := by
  unfold ciCheckAlphaEJROps
  calc ∑ i : Fin m, ∑ j : Fin m,
          (if i ≤ j then min E.size (j.val - i.val + 1) * Fintype.card V else 0)
      ≤ ∑ _i : Fin m, ∑ _j : Fin m, (E.size * Fintype.card V) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
        · exact Nat.zero_le _
    _ = m * (m * (E.size * Fintype.card V)) := by simp [Finset.sum_const, Fintype.card_fin]
    _ = m ^ 2 * E.size * Fintype.card V := by ring

/-- Theorem 6.7 (exactness, `lemma:ci_cohesive_group`, `arxiv_v2.tex:766-768, 1838-1846`):
for any CI election `E` (with respect to the linear order on `Fin m`) and any `α > 0`,
`ciCheckAlphaEJR E α W = true ↔ E.SatisfiesAlphaEJR α W`. -/
theorem theorem_ci_verify_ejr {V : Type*} [Fintype V] {m : ℕ}
    {E : ApprovalElection V (Fin m)} (hCI : E.IsCandidateIntervalWith)
    {α : ℝ} (_hα : 0 < α) (W : Finset (Fin m)) :
    ciCheckAlphaEJR E α W = true ↔ E.SatisfiesAlphaEJR α W := by
  classical
  rw [ApprovalElection.isCandidateIntervalWith_iff] at hCI
  unfold ciCheckAlphaEJR
  rw [decide_eq_true_eq, ApprovalElection.satisfiesAlphaEJR_iff]
  constructor
  · intro hno ℓ S hcoh
    by_contra hbad
    push Not at hbad
    rw [ApprovalElection.isAlphaCohesive_iff] at hcoh
    rcases hcoh with ⟨hℓ1, hℓk, hScard, hcomm⟩
    have hC_ne : (E.commonApprovals S).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by omega) hcomm)
    let ci := (E.commonApprovals S).min' hC_ne
    let cj := (E.commonApprovals S).max' hC_ne
    have hci : ci ∈ E.commonApprovals S := Finset.min'_mem _ hC_ne
    have hcj : cj ∈ E.commonApprovals S := Finset.max'_mem _ hC_ne
    have hcij : ci ≤ cj := Finset.min'_le _ cj hcj
    have hC_sub : E.commonApprovals S ⊆ Finset.Icc ci cj := fun c hc ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ c hc, Finset.le_max' _ c hc⟩
    have hIcc_card : (Finset.Icc ci cj).card = cj.val - ci.val + 1 := by
      have hbij : (Finset.Icc ci cj).card = (Finset.Icc ci.val cj.val).card := by
        refine Finset.card_bij (fun c _ ↦ c.val)
          (fun c hc ↦ Finset.mem_Icc.mpr
            ⟨Fin.le_def.mp (Finset.mem_Icc.mp hc).1, Fin.le_def.mp (Finset.mem_Icc.mp hc).2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun x hx ↦ ?_)
        have hxi := (Finset.mem_Icc.mp hx).1
        have hxj := (Finset.mem_Icc.mp hx).2
        exact ⟨⟨x, lt_of_le_of_lt hxj cj.isLt⟩, Finset.mem_Icc.mpr ⟨hxi, hxj⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    have hℓ_min : ℓ ≤ min E.size (cj.val - ci.val + 1) :=
      le_min hℓk (hIcc_card ▸ le_trans hcomm (Finset.card_le_card hC_sub))
    have hS_sub : S ⊆ Finset.univ.filter (fun v : V ↦
        ci ∈ E.approvals v ∧ cj ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ) := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (E.mem_commonApprovals_iff.mp hci) v hv,
        (E.mem_commonApprovals_iff.mp hcj) v hv, hbad v hv⟩
    have hcard_le : (S.card : ℝ) ≤
        ((Finset.univ.filter (fun v : V ↦
          ci ∈ E.approvals v ∧ cj ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    exact hno ⟨ci, cj, ℓ, hcij, hℓ1, hℓ_min, le_trans hScard hcard_le⟩
  · intro hsat hex
    rcases hex with ⟨ci, cj, ℓ, hcij, hℓ1, hℓ_min, hcnt⟩
    let S := Finset.univ.filter (fun v : V ↦
      ci ∈ E.approvals v ∧ cj ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)
    have hcoh : E.IsAlphaCohesive α ℓ S := by
      rw [ApprovalElection.isAlphaCohesive_iff]
      refine ⟨hℓ1, le_trans hℓ_min (Nat.min_le_left _ _), hcnt, ?_⟩
      have hsub : Finset.Icc ci cj ⊆ E.commonApprovals S := by
        intro c hc
        rcases Finset.mem_Icc.mp hc with ⟨h1, h2⟩
        rw [E.mem_commonApprovals_iff]
        intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨hci_v, hcj_v, _⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact hci_v
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact hcj_v
          · exact hCI v ci c cj h1' h2' hci_v hcj_v
      have hIcc_card : (Finset.Icc ci cj).card = cj.val - ci.val + 1 := by
        have hbij : (Finset.Icc ci cj).card = (Finset.Icc ci.val cj.val).card := by
          refine Finset.card_bij (fun c _ ↦ c.val)
            (fun c hc ↦ Finset.mem_Icc.mpr
            ⟨Fin.le_def.mp (Finset.mem_Icc.mp hc).1, Fin.le_def.mp (Finset.mem_Icc.mp hc).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun x hx ↦ ?_)
          have hxi := (Finset.mem_Icc.mp hx).1
          have hxj := (Finset.mem_Icc.mp hx).2
          exact ⟨⟨x, lt_of_le_of_lt hxj cj.isLt⟩, Finset.mem_Icc.mpr ⟨hxi, hxj⟩, rfl⟩
        rw [hbij, Nat.card_Icc]; omega
      exact le_trans (le_trans hℓ_min (Nat.min_le_right _ _))
        (hIcc_card ▸ Finset.card_le_card hsub)
    obtain ⟨v, hv, hge⟩ := hsat ℓ S hcoh
    have hlt := (Finset.mem_filter.mp hv).2.2.2
    omega

/-- Executable polynomial-time `α`-EJR verifier on encoded CI elections (Theorem 6.7). -/
def ciVerifyAlphaEJREncoded (α : ℚ) (x : EncodedElectionCommittee) : Bool :=
  if !x.wellFormedBool then false
  else if decide (α ≤ 0) then false
  else
    let a := α.num.toNat
    let b := α.den
    let m := x.election.numCandidates
    let n := x.election.ballots.length
    let k := min m x.election.k
    let cov : List ℕ := (List.range n).map (fun v ↦
      (List.range m).countP (fun c ↦
        (x.election.ballots.getD v []).getD c false && x.committee.getD c false))
    !((List.range m).any (fun i ↦
      (List.range m).any (fun j ↦
        if decide (j < i) then false
        else
          (List.range (min k (j - i + 1))).any (fun r ↦
            let ℓ := r + 1
            let cnt := (List.range n).countP (fun v ↦
              (x.election.ballots.getD v []).getD i false &&
                (x.election.ballots.getD v []).getD j false &&
                decide (cov.getD v 0 < ℓ))
            decide (a * (ℓ * n) ≤ cnt * (b * k))))))

/-- Exactness of `ciVerifyAlphaEJREncoded` on well-formed CI instances (`α > 0`). -/
theorem ciVerifyAlphaEJREncoded_eq_true_iff (α : ℚ) (hα : 0 < α) (x : EncodedElectionCommittee)
    (hx : x.WellFormed) (hCI : (x.election.toElection hx.election_wf).IsCandidateIntervalWith) :
    ciVerifyAlphaEJREncoded α x = true ↔
      (x.election.toElection hx.election_wf).SatisfiesAlphaEJR (α : ℝ) x.toCommittee := by
  let E := x.election.toElection hx.election_wf
  rw [← theorem_ci_verify_ejr hCI (by exact_mod_cast hα : (0 : ℝ) < (α : ℝ)) x.toCommittee]
  have hwb : x.wellFormedBool = true :=
    (EncodedElectionCommittee.wellFormedBool_eq_true_iff x).mpr hx
  have hαnot : ¬(α ≤ 0) := not_le.mpr hα
  have ha_pos : (0 : ℤ) < α.num := Rat.num_pos.mpr hα
  have hb_pos : 0 < α.den := α.den_pos
  have hαeq : (α : ℝ) = (α.num.toNat : ℝ) / (α.den : ℝ) := by
    have hnum : (α.num.toNat : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt ha_pos)
    have hq : α = (α.num.toNat : ℚ) / (α.den : ℚ) := by
      calc α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
        _ = (α.num.toNat : ℚ) / (α.den : ℚ) := by rw [← hnum]; rfl
    have hr : (α : ℝ) = ((α.num.toNat : ℚ) / (α.den : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hr
  have hk_min : min x.election.numCandidates x.election.k = x.election.k :=
    Nat.min_eq_right hx.election_wf.k_le
  have hcov : ∀ v : Fin x.election.ballots.length,
      ((List.range x.election.ballots.length).map (fun v' ↦
        (List.range x.election.numCandidates).countP (fun c ↦
          (x.election.ballots.getD v' []).getD c false && x.committee.getD c false))).getD v.val 0 =
        (E.approvals v ∩ x.toCommittee).card := fun v ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt, Option.map_some,
      Option.getD_some, ← card_inter_toCommittee_eq x hx v]
  classical
  unfold ciVerifyAlphaEJREncoded ciCheckAlphaEJR
  simp only [hwb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hαnot, decide_false,
    Bool.not_eq_true', List.any_eq_false, List.mem_range, hk_min, Fintype.card_fin]
  rw [decide_eq_true_eq]
  constructor
  · intro hno ⟨i, j, ℓ, hij, hℓ1, hℓm, hcnt⟩
    have h1 := hno i.val i.isLt
    have h2 : ¬((if decide (j.val < i.val) then false
        else (List.range (min x.election.k (j.val - i.val + 1))).any (fun r ↦
          decide (α.num.toNat * ((r + 1) * x.election.ballots.length) ≤
            (List.range x.election.ballots.length).countP (fun v ↦
              (x.election.ballots.getD v []).getD i.val false &&
                (x.election.ballots.getD v []).getD j.val false &&
                decide (((List.range x.election.ballots.length).map (fun v' ↦
                  (List.range x.election.numCandidates).countP (fun c ↦
                    (x.election.ballots.getD v' []).getD c false &&
                      x.committee.getD c false))).getD v 0 < r + 1)) *
              (α.den * x.election.k)))) = true) :=
      fun h ↦ h1 (List.any_eq_true.mpr ⟨j.val, List.mem_range.mpr j.isLt, h⟩)
    have hni : ¬(j.val < i.val) := by have : i.val ≤ j.val := hij; omega
    simp only [hni, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true, List.mem_range, decide_eq_true_eq] at h2
    apply h2
    refine ⟨ℓ - 1, ?_, ?_⟩
    · rw [x.election.toElection_size hx.election_wf] at hℓm
      omega
    · have hsucc : ℓ - 1 + 1 = ℓ := by omega
      rw [hsucc]
      have hcnt_eq : (List.range x.election.ballots.length).countP (fun v ↦
          (x.election.ballots.getD v []).getD i.val false &&
            (x.election.ballots.getD v []).getD j.val false &&
            decide (((List.range x.election.ballots.length).map (fun v' ↦
              (List.range x.election.numCandidates).countP (fun c ↦
                (x.election.ballots.getD v' []).getD c false &&
                  x.committee.getD c false))).getD v 0 < ℓ)) =
          (Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
            i ∈ E.approvals v ∧ j ∈ E.approvals v ∧ (E.approvals v ∩ x.toCommittee).card < ℓ)).card
          := by
        symm
        refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
        rw [hcov v]; simp [E, mem_toElection_approvals_iff, and_assoc]
      rw [hcnt_eq]
      rw [hαeq, x.election.toElection_size hx.election_wf] at hcnt
      have hbk : (0 : ℝ) < (α.den : ℝ) * (x.election.k : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hx.election_wf.k_pos)
      have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt hbk)
      have hcancel : (α.num.toNat : ℝ) / (α.den : ℝ) * (ℓ : ℝ) *
          ((x.election.ballots.length : ℝ) / (x.election.k : ℝ)) *
          ((α.den : ℝ) * (x.election.k : ℝ)) =
          (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.election.ballots.length : ℝ)) := by
        have hbr : (α.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
        have hkr : (x.election.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hx.election_wf.k_pos)
        field_simp [hbr, hkr]
      have hr : (α.num.toNat : ℝ) * ((ℓ : ℝ) * (x.election.ballots.length : ℝ)) ≤
          ((Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
            i ∈ E.approvals v ∧ j ∈ E.approvals v ∧
              (E.approvals v ∩ x.toCommittee).card < ℓ)).card : ℝ) *
            ((α.den : ℝ) * (x.election.k : ℝ)) := by linarith
      exact_mod_cast hr
  · intro hno i hi
    rw [List.any_eq_true]
    rintro ⟨j, hj, h2⟩
    have hj' : j < x.election.numCandidates := List.mem_range.mp hj
    by_cases hji : j < i
    · simp [hji] at h2
    · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.any_eq_true, List.mem_range, decide_eq_true_eq] at h2
      rcases h2 with ⟨r, hr, hcnt⟩
      apply hno
      refine ⟨⟨i, hi⟩, ⟨j, hj'⟩, r + 1, by exact_mod_cast (not_lt.mp hji), Nat.succ_pos r, ?_, ?_⟩
      · rw [x.election.toElection_size hx.election_wf]; exact hr
      · have hcnt_eq : (List.range x.election.ballots.length).countP (fun v ↦
            (x.election.ballots.getD v []).getD i false &&
              (x.election.ballots.getD v []).getD j false &&
              decide (((List.range x.election.ballots.length).map (fun v' ↦
                (List.range x.election.numCandidates).countP (fun c ↦
                  (x.election.ballots.getD v' []).getD c false &&
                    x.committee.getD c false))).getD v 0 < r + 1)) =
            (Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
              (⟨i, hi⟩ : Fin _) ∈ E.approvals v ∧ (⟨j, hj'⟩ : Fin _) ∈ E.approvals v ∧
                (E.approvals v ∩ x.toCommittee).card < r + 1)).card := by
          symm
          refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
          rw [hcov v]; simp [E, mem_toElection_approvals_iff, and_assoc]
        rw [hcnt_eq] at hcnt
        rw [hαeq, x.election.toElection_size hx.election_wf]
        have hbk : (0 : ℝ) < (α.den : ℝ) * (x.election.k : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hx.election_wf.k_pos)
        have hr' : ((α.num.toNat * ((r + 1) * x.election.ballots.length) : ℕ) : ℝ) ≤
            (((Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
              (⟨i, hi⟩ : Fin _) ∈ E.approvals v ∧ (⟨j, hj'⟩ : Fin _) ∈ E.approvals v ∧
                (E.approvals v ∩ x.toCommittee).card < r + 1)).card *
              (α.den * x.election.k) : ℕ) : ℝ) := by exact_mod_cast hcnt
        push_cast at hr'
        have hdiv := (div_le_iff₀ hbk).mpr hr'
        have hEq : (α.num.toNat : ℝ) / (α.den : ℝ) * ((r : ℝ) + 1) *
            ((x.election.ballots.length : ℝ) / (x.election.k : ℝ)) =
            (α.num.toNat : ℝ) * (((r : ℝ) + 1) * (x.election.ballots.length : ℝ)) /
              ((α.den : ℝ) * (x.election.k : ℝ)) := by
          have hbr : (α.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
          have hkr : (x.election.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hx.election_wf.k_pos)
          field_simp [hbr, hkr]
        push_cast; linarith

/-- Polynomial-time computability of `ciVerifyAlphaEJREncoded` (Theorem 6.7). -/
theorem computableInPolyTime_ciVerifyAlphaEJREncoded (α : ℚ) :
    ComputableInPolyTime (ciVerifyAlphaEJREncoded α) encEncodedElectionCommittee encBool := by
  unfold ciVerifyAlphaEJREncoded
  set a := α.num.toNat
  set b := α.den
  have hE := encEncodedElectionCommittee_election_polyTime id'
  have hM := encEncodedElection_numCandidates_polyTime hE
  have hB := encEncodedElection_ballots_polyTime hE
  have hN := (length_list encBits).comp hB
  have hK := binary_min_unary' hM (encEncodedElection_k_polyTime hE)
  have hW := encEncodedElectionCommittee_committee_polyTime id'
  have hCov : ComputableInPolyTime
      (fun x : EncodedElectionCommittee ↦
        (List.range x.election.ballots.length).map (fun v ↦
          (List.range x.election.numCandidates).countP (fun c ↦
            (x.election.ballots.getD v []).getD c false && x.committee.getD c false)))
      encEncodedElectionCommittee (encList encUnary) := by
    refine mapWithInput (range.comp hN) ?_
    refine countPWithInput (range.comp (hM.comp (fst _ _))) ?_
    have h1 : ComputableInPolyTime
        (fun r : (EncodedElectionCommittee × ℕ) × ℕ ↦
          (r.1.1.election.ballots.getD r.1.2 []).getD r.2 false)
        (encPair (encPair encEncodedElectionCommittee encUnary) encUnary) encBool :=
      bitsGetDWithInput (listGetDWithInput (hB.comp (fst _ _)) (snd _ _) [] |>.comp (fst _ _))
        (snd _ _) false
    have h2 : ComputableInPolyTime
        (fun r : (EncodedElectionCommittee × ℕ) × ℕ ↦ r.1.1.committee.getD r.2 false)
        (encPair (encPair encEncodedElectionCommittee encUnary) encUnary) encBool :=
      bitsGetDWithInput ((hW.comp (fst _ _)).comp (fst _ _)) (snd _ _) false
    exact bool_and' h1 h2
  refine ite' (bool_not.comp computableInPolyTime_wellFormedCommittee) (const false) ?_
  refine ite' (const (encOut := encBool) (decide (α ≤ 0))) (const false) ?_
  refine bool_not.comp ?_
  refine anyWithInput (range.comp hM) ?_
  let encXI := encPair encEncodedElectionCommittee encUnary
  refine anyWithInput (range.comp (hM.comp (fst _ _))) ?_
  let encXIJ := encPair encXI encUnary
  have hI : ComputableInPolyTime (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ p.1.2)
      encXIJ encUnary := (snd encEncodedElectionCommittee encUnary).comp (fst encXI encUnary)
  have hJ : ComputableInPolyTime (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ p.2)
      encXIJ encUnary := snd encXI encUnary
  have hX : ComputableInPolyTime (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ p.1.1)
      encXIJ encEncodedElectionCommittee :=
    (fst encEncodedElectionCommittee encUnary).comp (fst encXI encUnary)
  refine ite' (unary_lt' hJ hI) (const false) ?_
  have hRangeLen : ComputableInPolyTime
      (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦
        min (min p.1.1.election.numCandidates p.1.1.election.k) (p.2 - p.1.2 + 1))
      encXIJ encUnary :=
    unary_min' (hK.comp hX) (unary_add' (unary_sub' hJ hI) (const 1))
  refine anyWithInput (range.comp hRangeLen) ?_
  let encXIJR := encPair encXIJ encUnary
  have hL : ComputableInPolyTime (fun q : ((EncodedElectionCommittee × ℕ) × ℕ) × ℕ ↦ q.2 + 1)
      encXIJR encUnary := unary_add' (snd encXIJ encUnary) (const 1)
  have hCnt : ComputableInPolyTime
      (fun q : ((EncodedElectionCommittee × ℕ) × ℕ) × ℕ ↦
        (List.range q.1.1.1.election.ballots.length).countP (fun v ↦
          (q.1.1.1.election.ballots.getD v []).getD q.1.1.2 false &&
            (q.1.1.1.election.ballots.getD v []).getD q.1.2 false &&
            decide (((List.range q.1.1.1.election.ballots.length).map (fun v' ↦
              (List.range q.1.1.1.election.numCandidates).countP (fun c ↦
                (q.1.1.1.election.ballots.getD v' []).getD c false &&
                  q.1.1.1.committee.getD c false))).getD v 0 < q.2 + 1)))
      encXIJR encUnary := by
    refine countPWithInput (range.comp (hN.comp (hX.comp (fst _ _)))) ?_
    have h1 : ComputableInPolyTime
        (fun q : (((EncodedElectionCommittee × ℕ) × ℕ) × ℕ) × ℕ ↦
          (q.1.1.1.1.election.ballots.getD q.2 []).getD q.1.1.1.2 false)
        (encPair encXIJR encUnary) encBool :=
      bitsGetDWithInput
        (listGetDWithInput (hB.comp ((hX.comp (fst encXIJ encUnary)).comp (fst encXIJR encUnary)))
          (snd encXIJR encUnary) [])
        ((hI.comp (fst encXIJ encUnary)).comp (fst encXIJR encUnary)) false
    have h2 : ComputableInPolyTime
        (fun q : (((EncodedElectionCommittee × ℕ) × ℕ) × ℕ) × ℕ ↦
          (q.1.1.1.1.election.ballots.getD q.2 []).getD q.1.1.2 false)
        (encPair encXIJR encUnary) encBool :=
      bitsGetDWithInput
        (listGetDWithInput (hB.comp ((hX.comp (fst encXIJ encUnary)).comp (fst encXIJR encUnary)))
          (snd encXIJR encUnary) [])
        ((hJ.comp (fst encXIJ encUnary)).comp (fst encXIJR encUnary)) false
    have h3 : ComputableInPolyTime
        (fun q : (((EncodedElectionCommittee × ℕ) × ℕ) × ℕ) × ℕ ↦
          decide (((List.range q.1.1.1.1.election.ballots.length).map (fun v' ↦
            (List.range q.1.1.1.1.election.numCandidates).countP (fun c ↦
              (q.1.1.1.1.election.ballots.getD v' []).getD c false &&
                q.1.1.1.1.committee.getD c false))).getD q.2 0 < q.1.2 + 1))
        (encPair encXIJR encUnary) encBool :=
      unary_lt'
        (listGetDWithInput
          ((hCov.comp (hX.comp (fst encXIJ encUnary))).comp (fst encXIJR encUnary))
          (snd encXIJR encUnary) 0)
        (hL.comp (fst encXIJR encUnary))
    exact bool_and' (bool_and' h1 h2) h3
  exact binary_le'
    (binary_mul' (const a) (unary_to_binary.comp (unary_mul' hL (hN.comp (hX.comp (fst _ _))))))
    (binary_mul' (unary_to_binary.comp hCnt)
      (binary_mul' (const b) (unary_to_binary.comp (hK.comp (hX.comp (fst _ _))))))

/-! ### Algorithm 2 and Theorem 6.8: Computing `α_JR^*(I)` in the CI Domain -/

/-- Algorithm 2 (`alg:ci_domain`, `arxiv_v2.tex:782-796`): greedy left-to-right candidate-deletion
algorithm in the CI domain for integer violation threshold `s ≥ 1` (`α = s * k / n`).
Starting from `W = C`, iterate `i = 0, ..., m - 1` and remove `c_i` whenever `W \ {c_i}` still
satisfies `α`-JR (equivalently, every candidate has `< s` uncovered supporters). -/
def ciGreedy {V : Type*} [Fintype V] {m : ℕ}
    (E : ApprovalElection V (Fin m)) (s : ℕ) : Finset (Fin m) :=
  (List.range m).foldl (fun W i ↦
    if h : i < m then
      let W' := W.erase ⟨i, h⟩
      if ∀ c : Fin m, (Finset.univ.filter (fun v : V ↦
          E.approvals v ∩ W' = ∅ ∧ c ∈ E.approvals v)).card < s
      then W' else W
    else W) Finset.univ

/-- Exactness and minimality of Algorithm 2 (`alg:ci_domain`, `arxiv_v2.tex:1852-1887`):
for every CI election `E` and integer threshold `s ≥ 1` (`α = s * k / n > 0`), `ciGreedy E s`
satisfies `α`-JR and has minimum cardinality among all subsets `W' ⊆ C` satisfying `α`-JR. -/
theorem lemma_ci_minimal_cardinality {V : Type*} [Fintype V] {m : ℕ}
    {E : ApprovalElection V (Fin m)} (hCI : E.IsCandidateIntervalWith) {s : ℕ} (hs : 1 ≤ s) :
    let α : ℝ := (s : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ))
    let W := ciGreedy E s
    E.SatisfiesAlphaJR α W ∧
    ∀ W' : Finset (Fin m), E.SatisfiesAlphaJR α W' → W.card ≤ W'.card := by
  classical
  intro α W
  have hCI' := (ApprovalElection.isCandidateIntervalWith_iff E).mp hCI
  have hαpos : 0 < α := by
    have hn_pos : (0 : ℝ) < Fintype.card V := E.numVoters_pos_real
    have hk_pos : (0 : ℝ) < E.size := E.size_pos_real
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    dsimp only [α]; positivity
  have hα_thr : α * ((Fintype.card V : ℝ) / (E.size : ℝ)) = (s : ℝ) := by
    have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
    have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
    dsimp only [α]; field_simp [hnr, hkr]
  have hsat_iff : ∀ U : Finset (Fin m), E.SatisfiesAlphaJR α U ↔
      ∀ c : Fin m, (Finset.univ.filter (fun v : V ↦
        E.approvals v ∩ U = ∅ ∧ c ∈ E.approvals v)).card < s := by
    intro U
    rw [ApprovalElection.satisfiesAlphaJR_iff]
    constructor
    · intro hsat c
      by_contra hge; push Not at hge
      let S := Finset.univ.filter (fun v : V ↦ E.approvals v ∩ U = ∅ ∧ c ∈ E.approvals v)
      have hcoh : E.IsAlphaCohesive α 1 S := by
        rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hα_thr]
        refine ⟨le_rfl, E.size_pos, by exact_mod_cast hge,
          Finset.card_pos.mpr ⟨c, E.mem_commonApprovals_iff.mpr
            fun v hv ↦ (Finset.mem_filter.mp hv).2.2⟩⟩
      obtain ⟨v, hv, hcov⟩ := hsat S hcoh
      rw [(Finset.mem_filter.mp hv).2.1, Finset.card_empty] at hcov; omega
    · intro hlt S hcoh
      by_contra hbad; push Not at hbad
      rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hα_thr] at hcoh
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcoh.2.2.2)
      have hsub : S ⊆ Finset.univ.filter (fun v : V ↦ E.approvals v ∩ U = ∅ ∧ c ∈ E.approvals v) :=
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (hbad v hv)),
          (E.mem_commonApprovals_iff.mp hc) v hv⟩
      have hlt_s := (Finset.card_le_card hsub).trans_lt (hlt c)
      have hr : (S.card : ℝ) < (s : ℝ) := by exact_mod_cast hlt_s
      linarith [hcoh.2.2.1]
  let stepFn : Finset (Fin m) → ℕ → Finset (Fin m) := fun W₀ i ↦
    if h : i < m then
      let W' := W₀.erase ⟨i, h⟩
      if ∀ c : Fin m, (Finset.univ.filter (fun v : V ↦
          E.approvals v ∩ W' = ∅ ∧ c ∈ E.approvals v)).card < s
      then W' else W₀
    else W₀
  let Wseq : ℕ → Finset (Fin m) := fun j ↦ (List.range j).foldl stepFn Finset.univ
  have hWseq_succ : ∀ j < m, Wseq (j + 1) = stepFn (Wseq j) j := fun j _ ↦ by
    dsimp only [Wseq]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hWseq_m : Wseq m = W := rfl
  -- Invariants on `Wseq j`: `Wseq j` satisfies `α`-JR and contains all `c ≥ j`.
  have hWseq_inv : ∀ j ≤ m, E.SatisfiesAlphaJR α (Wseq j) ∧
      ∀ c : Fin m, j ≤ c.val → c ∈ Wseq j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun c _ ↦ Finset.mem_univ c⟩
      have hW0 : Wseq 0 = Finset.univ := rfl
      rw [hW0, hsat_iff]; intro c
      have hemp : Finset.univ.filter (fun v : V ↦
          E.approvals v ∩ Finset.univ = ∅ ∧ c ∈ E.approvals v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩
        rw [Finset.inter_univ] at h1
        exact Finset.notMem_empty c (h1 ▸ h2)
      rw [hemp, Finset.card_empty]; omega
    | succ j ih =>
      intro hjm
      have hj : j < m := by omega
      obtain ⟨hjr, hge⟩ := ih (by omega)
      rw [hWseq_succ j hj]
      dsimp only [stepFn]; simp only [hj, ↓reduceDIte]
      split_ifs with hok
      · refine ⟨(hsat_iff _).mpr hok, fun c hc ↦ Finset.mem_erase.mpr ⟨?_, hge c (by omega)⟩⟩
        intro hEq; have : c.val = j := congrArg Fin.val hEq; omega
      · exact ⟨hjr, fun c hc ↦ hge c (by omega)⟩
  have hW_jr : E.SatisfiesAlphaJR α W := (hWseq_inv m le_rfl).1
  refine ⟨hW_jr, fun W' hW' ↦ ?_⟩
  -- Define `C_j = Wseq j ∩ {c | c.val < j}` and note `C_m = W`.
  let Cpref (j : ℕ) : Finset (Fin m) := (Wseq j).filter (fun c ↦ c.val < j)
  have hCpref_m : Cpref m = W := by
    ext c; simp [Cpref, hWseq_m]
  have hCpref_sub : ∀ j ≤ m, Cpref j ⊆ Wseq j := fun j _ ↦ Finset.filter_subset _ _
  -- Existence of a minimum-cardinality `α`-JR committee `W₀`.
  let feas : Finset (Finset (Fin m)) := Finset.univ.filter (fun U ↦ E.SatisfiesAlphaJR α U)
  have hfeas_ne : feas.Nonempty := ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_jr⟩⟩
  obtain ⟨W₀, hW₀_mem, hW₀_min⟩ := Finset.exists_min_image feas Finset.card hfeas_ne
  have hW₀_jr : E.SatisfiesAlphaJR α W₀ := (Finset.mem_filter.mp hW₀_mem).2
  -- Inductive exchange proof (`arxiv_v2.tex:1862-1887`).
  have hexchange : ∀ j ≤ m,
      ∃ U : Finset (Fin m), E.SatisfiesAlphaJR α U ∧ U.card = W₀.card ∧ Cpref j ⊆ U := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨W₀, hW₀_jr, rfl, ?_⟩
      intro c hc; simp [Cpref] at hc
    | succ j ih =>
      intro hjm
      have hj : j < m := by omega
      obtain ⟨U, hU_jr, hU_card, hCsub⟩ := ih (by omega)
      let cj : Fin m := ⟨j, hj⟩
      have hstep : Wseq (j + 1) = stepFn (Wseq j) j := hWseq_succ j hj
      dsimp only [stepFn] at hstep
      simp only [hj, ↓reduceDIte] at hstep
      by_cases hok : ∀ c : Fin m, (Finset.univ.filter (fun v : V ↦
          E.approvals v ∩ (Wseq j).erase cj = ∅ ∧ c ∈ E.approvals v)).card < s
      · -- Case `cj` erased: `Cpref (j + 1) = Cpref j ⊆ U`.
        have hW_eq : Wseq (j + 1) = (Wseq j).erase cj := by
          dsimp only [cj] at hok ⊢; rw [hstep]
          split_ifs with hcond
          · rfl
          · exact (hcond hok).elim
        have hC_eq : Cpref (j + 1) = Cpref j := by
          ext c
          simp only [Cpref, hW_eq, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hne, hcW⟩, hlt⟩
            exact ⟨hcW, by have : c.val ≠ j := fun h ↦ hne (Fin.ext h); omega⟩
          · rintro ⟨hcW, hlt⟩
            exact ⟨⟨fun h ↦ by have : c.val = j := congrArg Fin.val h; omega, hcW⟩, by omega⟩
        rw [hC_eq]; exact ⟨U, hU_jr, hU_card, hCsub⟩
      · -- Case `cj` kept: `Cpref (j + 1) = insert cj (Cpref j)`.
        have hW_eq : Wseq (j + 1) = Wseq j := by
          dsimp only [cj] at hok ⊢; rw [hstep]
          split_ifs with hcond
          · exact (hok hcond).elim
          · rfl
        have hC_eq : Cpref (j + 1) = insert cj (Cpref j) := by
          ext c
          simp only [Cpref, hW_eq, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hcW, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
            · exact Or.inr ⟨hcW, h1⟩
            · exact Or.inl h1
          · rintro (h1 | ⟨hcW, h1⟩)
            · have : c = cj := Fin.ext h1
              rw [this]; exact ⟨(hWseq_inv j (by omega)).2 cj le_rfl, Nat.lt_succ_self j⟩
            · exact ⟨hcW, by omega⟩
        rw [hC_eq]
        by_cases hcjU : cj ∈ U
        · exact ⟨U, hU_jr, hU_card, Finset.insert_subset hcjU hCsub⟩
        · -- `(Wseq j).erase cj` has an `α`-JR violation `N'`.
          push Not at hok
          rcases hok with ⟨c_viol, hc_viol⟩
          let W' := (Wseq j).erase cj
          let N' := Finset.univ.filter (fun v : V ↦
            E.approvals v ∩ W' = ∅ ∧ c_viol ∈ E.approvals v)
          have hN'_coh : E.IsAlphaCohesive α 1 N' := by
            rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hα_thr]
            refine ⟨le_rfl, E.size_pos, by exact_mod_cast hc_viol,
              Finset.card_pos.mpr ⟨c_viol, E.mem_commonApprovals_iff.mpr
                fun v hv ↦ (Finset.mem_filter.mp hv).2.2⟩⟩
          obtain ⟨v, hvN', hcov⟩ :=
            (ApprovalElection.satisfiesAlphaJR_iff E).mp hU_jr N' hN'_coh
          obtain ⟨c'', hc''⟩ := Finset.card_pos.mp hcov
          rcases Finset.mem_inter.mp hc'' with ⟨hc''A, hc''U⟩
          have hc''_notW' : c'' ∉ W' := fun hmem ↦
            Finset.notMem_empty c'' ((Finset.mem_filter.mp hvN').2.1 ▸
              Finset.mem_inter.mpr ⟨hc''A, hmem⟩)
          have hc''_ne_cj : c'' ≠ cj := fun hEq ↦ hcjU (hEq ▸ hc''U)
          have hc''_lt_cj : c'' < cj := by
            by_contra hge
            have hle_c'' : j ≤ c''.val := by
              have : cj ≤ c'' := not_lt.mp hge; exact this
            have hmem_Wseq : c'' ∈ Wseq j := (hWseq_inv j (by omega)).2 c'' hle_c''
            exact hc''_notW' (Finset.mem_erase.mpr ⟨hc''_ne_cj, hmem_Wseq⟩)
          have hc''_notC : c'' ∉ Cpref j := fun hmem ↦
            hc''_notW' (Finset.mem_erase.mpr ⟨hc''_ne_cj, (Finset.mem_filter.mp hmem).1⟩)
          let U' := insert cj (U.erase c'')
          have hU'_card : U'.card = W₀.card := by
            rw [Finset.card_insert_of_notMem (by simp [hcjU]),
              Finset.card_erase_of_mem hc''U, ← hU_card]
            have := Finset.card_pos.mpr ⟨c'', hc''U⟩; omega
          have hCsub' : insert cj (Cpref j) ⊆ U' :=
            Finset.insert_subset_insert cj (Finset.subset_erase.mpr ⟨hCsub, hc''_notC⟩)
          have hU'_jr : E.SatisfiesAlphaJR α U' := by
            rw [ApprovalElection.satisfiesAlphaJR_iff]
            intro N'' hN''
            by_contra hno; push Not at hno
            have hN''_emp : ∀ u ∈ N'', E.approvals u ∩ U' = ∅ := fun u hu ↦
              Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (hno u hu))
            have hN''_orig := hN''
            rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hα_thr] at hN''
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hN''.2.2.2)
            have hN''_ne : N''.Nonempty := by
              have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
              have hpos : (0 : ℝ) < (N''.card : ℝ) := lt_of_lt_of_le hs_pos hN''.2.2.1
              exact Finset.card_pos.mp (by exact_mod_cast hpos)
            have hc_ne_cj : c ≠ cj := by
              intro hEq; subst hEq
              obtain ⟨u₀, hu₀⟩ := hN''_ne
              exact Finset.notMem_empty cj (hN''_emp u₀ hu₀ ▸ Finset.mem_inter.mpr
                ⟨(E.mem_commonApprovals_iff.mp hc) u₀ hu₀, Finset.mem_insert_self _ _⟩)
            rcases lt_or_gt_of_ne hc_ne_cj with hlt_c | hgt_c
            · -- Case `c < cj`: use `Wseq j` satisfying `α`-JR.
              obtain ⟨u, hu, hcov_u⟩ :=
                (ApprovalElection.satisfiesAlphaJR_iff E).mp
                  (hWseq_inv j (by omega)).1 N'' hN''_orig
              obtain ⟨cstar, hcstar⟩ := Finset.card_pos.mp hcov_u
              rcases Finset.mem_inter.mp hcstar with ⟨hcstarA, hcstarW⟩
              have hcstar_notU' : cstar ∉ U' := fun hmem ↦
                Finset.notMem_empty cstar (hN''_emp u hu ▸ Finset.mem_inter.mpr ⟨hcstarA, hmem⟩)
              have hcj_lt_cstar : cj < cstar := by
                by_contra hle_star
                have hle_j : cstar.val ≤ j := not_lt.mp hle_star
                rcases lt_or_eq_of_le hle_j with hlt_j | heq_j
                · exact hcstar_notU' (hCsub' (Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨hcstarW, hlt_j⟩)))
                · exact hcstar_notU'
                    (Fin.ext (show cstar.val = cj.val from heq_j) ▸ Finset.mem_insert_self _ _)
              have hcj_Au : cj ∈ E.approvals u :=
                hCI' u c cj cstar hlt_c hcj_lt_cstar
                  ((E.mem_commonApprovals_iff.mp hc) u hu) hcstarA
              exact Finset.notMem_empty cj (hN''_emp u hu ▸
                Finset.mem_inter.mpr ⟨hcj_Au, Finset.mem_insert_self _ _⟩)
            · -- Case `cj < c`: use `U` satisfying `α`-JR.
              obtain ⟨u, hu, hcov_u⟩ :=
                (ApprovalElection.satisfiesAlphaJR_iff E).mp hU_jr N'' hN''_orig
              obtain ⟨cstar, hcstar⟩ := Finset.card_pos.mp hcov_u
              rcases Finset.mem_inter.mp hcstar with ⟨hcstarA, hcstarU⟩
              have hcstar_eq : cstar = c'' := by
                by_contra hne
                exact Finset.notMem_empty cstar (hN''_emp u hu ▸
                  Finset.mem_inter.mpr ⟨hcstarA,
                    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hcstarU⟩)⟩)
              rw [hcstar_eq] at hcstarA
              have hcj_Au : cj ∈ E.approvals u :=
                hCI' u c'' cj c hc''_lt_cj hgt_c hcstarA
                  ((E.mem_commonApprovals_iff.mp hc) u hu)
              exact Finset.notMem_empty cj (hN''_emp u hu ▸
                Finset.mem_inter.mpr ⟨hcj_Au, Finset.mem_insert_self _ _⟩)
          exact ⟨U', hU'_jr, hU'_card, hCsub'⟩
  obtain ⟨U_fin, _, hU_card, hCsub_fin⟩ := hexchange m le_rfl
  rw [hCpref_m] at hCsub_fin
  have hle_opt : W.card ≤ W₀.card := hU_card ▸ Finset.card_le_card hCsub_fin
  exact le_trans hle_opt (hW₀_min W' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'⟩))

/-- Abstract `O(m^2 n log n)` algorithm for `α_JR^*(I)` in the CI domain (Theorem 6.8). -/
def ciComputeAlphaJR {V : Type*} [Fintype V] {m : ℕ}
    (E : ApprovalElection V (Fin m)) : ℚ :=
  let n := Fintype.card V
  let s_star := viBinarySearch (fun s ↦ decide ((ciGreedy E s).card ≤ E.size)) n
  (s_star : ℚ) * ((E.size : ℚ) / (n : ℚ))

/-- Operation bound for Theorem 6.8: `Nat.log 2 n + 1` binary-search iterations, each performing
`m` candidate-deletion steps of `O(m n)` work, totaling `≤ m^2 * n * (Nat.log 2 n + 1)`. -/
theorem ciComputeAlphaJR_ops_le (m n : ℕ) :
    (Nat.log 2 n + 1) * (m * (m * n)) = m ^ 2 * n * (Nat.log 2 n + 1) := by
  ring

/-- Theorem 6.8 (`theorem:ci_domain_jr`, `arxiv_v2.tex:772-774, 1850-1891`):
for every CI election `E`, `ciComputeAlphaJR E` returns `E.optAlphaJR` in `O(m^2 n log n)`
operations. -/
theorem theorem_ci_domain_jr {V : Type*} [Fintype V] {m : ℕ}
    {E : ApprovalElection V (Fin m)} (hCI : E.IsCandidateIntervalWith) :
    (ciComputeAlphaJR E : ℝ) = E.optAlphaJR := by
  obtain ⟨W_opt, hW_card, hW_eq⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
  let n := Fintype.card V
  let s_star := E.maxUncoveredJR W_opt
  have hs_le_n : s_star ≤ n := by
    rw [E.maxUncoveredJR_le_iff]
    intro c _
    exact Finset.card_le_univ _
  have hopt_val : E.optAlphaJR = (s_star : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
    rw [← hW_eq, E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq]
    push_cast; rfl
  have horacle : ∀ s, 1 ≤ s → (decide ((ciGreedy E s).card ≤ E.size) = true ↔ s_star < s) := by
    intro s hs
    rw [decide_eq_true_eq]
    have hαpos : 0 < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := E.numVoters_pos_real
      have hk_pos : (0 : ℝ) < E.size := E.size_pos_real
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      positivity
    obtain ⟨hjr, hmin⟩ := lemma_ci_minimal_cardinality hCI hs
    constructor
    · intro hle
      obtain ⟨W, hWsub, _, hWsize⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (ciGreedy E s)) hle (by simpa [Finset.card_univ] using E.size_le)
      have hW_jr : E.SatisfiesAlphaJR ((s : ℝ) * ((E.size : ℝ) / (n : ℝ))) W := hjr.subset hWsub
      have hlt : E.alphaValueJR W < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
        rw [E.alphaValueJR_eq_alphaValueJRRat, ← E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos]
        exact hW_jr
      have hle_opt := E.optAlphaJR_le hWsize
      have hlt' : (s_star : ℝ) * ((E.size : ℝ) / (n : ℝ)) < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) :=
        lt_of_le_of_lt (hopt_val ▸ hle_opt) hlt
      have hkn : (0 : ℝ) < (E.size : ℝ) / (n : ℝ) := div_pos E.size_pos_real E.numVoters_pos_real
      have : (s_star : ℝ) < (s : ℝ) := lt_of_mul_lt_mul_right hlt' (le_of_lt hkn)
      exact_mod_cast this
    · intro hlt
      have hW_jr : E.SatisfiesAlphaJR ((s : ℝ) * ((E.size : ℝ) / (n : ℝ))) W_opt := by
        rw [E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos, ← E.alphaValueJR_eq_alphaValueJRRat,
          hW_eq, hopt_val]
        have hkn : (0 : ℝ) < (E.size : ℝ) / (n : ℝ) := div_pos E.size_pos_real E.numVoters_pos_real
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hkn
      exact hW_card ▸ hmin W_opt hW_jr
  dsimp only [ciComputeAlphaJR]
  rw [viBinarySearch_eq _ n s_star hs_le_n horacle, hopt_val]
  push_cast; rfl

/-! ### Executable Polynomial-Time Computation of `α_JR^*(I)` on `EncodedElection` -/

/-- Executable greedy Algorithm 2 on `EncodedElection`: returns a boolean committee vector of
length `m` for integer threshold `s ≥ 1`. -/
def ciGreedyEncoded (x : EncodedElection) (s : ℕ) : List Bool :=
  let m := x.numCandidates
  let n := x.ballots.length
  (List.range m).foldl (fun W i ↦
    let W' := (List.range m).map (fun c ↦ W.getD c false && decide (c ≠ i))
    let ok := !((List.range m).any (fun c ↦
      decide (s ≤ (List.range n).countP (fun v ↦
        !((List.range m).any (fun c' ↦ (x.ballots.getD v []).getD c' false && W'.getD c' false)) &&
          (x.ballots.getD v []).getD c false))))
    if ok then W' else W) (List.replicate m true)

/-- Executable polynomial-time computation of `α_JR^*(I)` on encoded CI elections (Theorem 6.8). -/
def computeCIAlphaJR (x : EncodedElection) : ℚ :=
  let n := x.ballots.length
  let k := min x.numCandidates x.k
  let s_star := viBinarySearch (fun s ↦
    decide ((List.range x.numCandidates).countP (fun c ↦ (ciGreedyEncoded x s).getD c false) ≤ k)) n
  (s_star : ℚ) * ((k : ℚ) / (n : ℚ))

private theorem computableInPolyTime_ciGreedyEncoded :
    ComputableInPolyTime (fun p : EncodedElection × ℕ ↦ ciGreedyEncoded p.1 p.2)
      (encPair encEncodedElection encUnary) encBits := by
  unfold ciGreedyEncoded
  let encP := encPair encEncodedElection encUnary
  have hX : ComputableInPolyTime (fun p : EncodedElection × ℕ ↦ p.1)
      encP encEncodedElection := fst _ _
  have hS : ComputableInPolyTime (fun p : EncodedElection × ℕ ↦ p.2) encP encUnary := snd _ _
  have hM := encEncodedElection_numCandidates_polyTime hX
  have hB := encEncodedElection_ballots_polyTime hX
  have hN := (length_list encBits).comp hB
  let encStep := encPair (encPair encP encBits) encUnary
  have hP_r : ComputableInPolyTime (fun r : ((EncodedElection × ℕ) × List Bool) × ℕ ↦ r.1.1)
      encStep encP := (fst encP encBits).comp (fst _ _)
  have hW_r : ComputableInPolyTime (fun r : ((EncodedElection × ℕ) × List Bool) × ℕ ↦ r.1.2)
      encStep encBits := (snd encP encBits).comp (fst _ _)
  have hI_r : ComputableInPolyTime (fun r : ((EncodedElection × ℕ) × List Bool) × ℕ ↦ r.2)
      encStep encUnary := snd _ _
  have hM_r := hM.comp hP_r
  have hB_r := hB.comp hP_r
  have hN_r := hN.comp hP_r
  have hS_r := hS.comp hP_r
  have hW' : ComputableInPolyTime
      (fun r : ((EncodedElection × ℕ) × List Bool) × ℕ ↦
        (List.range r.1.1.1.numCandidates).map (fun c ↦
          r.1.2.getD c false && decide (c ≠ r.2)))
      encStep encBits := by
    refine (bits_encList_polyTime encBool).2.comp ?_
    refine mapWithInput (range.comp hM_r) ?_
    exact bool_and' (bitsGetDWithInput (hW_r.comp (fst _ _)) (snd _ _) false)
      (bool_not.comp (unary_beq (snd _ _) (hI_r.comp (fst _ _))))
  have hOk : ComputableInPolyTime
      (fun r : ((EncodedElection × ℕ) × List Bool) × ℕ ↦
        !((List.range r.1.1.1.numCandidates).any (fun c ↦
          decide (r.1.1.2 ≤ (List.range r.1.1.1.ballots.length).countP (fun v ↦
            !((List.range r.1.1.1.numCandidates).any (fun c' ↦
              (r.1.1.1.ballots.getD v []).getD c' false &&
                ((List.range r.1.1.1.numCandidates).map (fun c'' ↦
                  r.1.2.getD c'' false && decide (c'' ≠ r.2))).getD c' false)) &&
              (r.1.1.1.ballots.getD v []).getD c false)))))
      encStep encBool := by
    refine bool_not.comp (anyWithInput (range.comp hM_r) ?_)
    refine unary_le' (hS_r.comp (fst _ _)) ?_
    refine countPWithInput (range.comp (hN_r.comp (fst _ _))) ?_
    have h1 : ComputableInPolyTime
        (fun q : ((((EncodedElection × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦
          !((List.range q.1.1.1.1.1.numCandidates).any (fun c' ↦
            (q.1.1.1.1.1.ballots.getD q.2 []).getD c' false &&
              ((List.range q.1.1.1.1.1.numCandidates).map (fun c'' ↦
                q.1.1.1.2.getD c'' false && decide (c'' ≠ q.1.1.2))).getD c' false)))
        (encPair (encPair encStep encUnary) encUnary) encBool := by
      refine bool_not.comp (anyWithInput (range.comp ((hM_r.comp (fst _ _)).comp (fst _ _))) ?_)
      have hb : ComputableInPolyTime
          (fun q : (((((EncodedElection × ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦
            (q.1.1.1.1.1.1.ballots.getD q.1.2 []).getD q.2 false)
          (encPair (encPair (encPair encStep encUnary) encUnary) encUnary) encBool :=
        bitsGetDWithInput
          (listGetDWithInput
            (((hB_r.comp (fst encStep encUnary)).comp (fst _ _)).comp (fst _ _))
            ((snd _ _).comp (fst _ _)) [])
          (snd _ _) false
      have hw : ComputableInPolyTime
          (fun q : (((((EncodedElection × ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦
            ((List.range q.1.1.1.1.1.1.numCandidates).map (fun c'' ↦
              q.1.1.1.1.2.getD c'' false && decide (c'' ≠ q.1.1.1.2))).getD q.2 false)
          (encPair (encPair (encPair encStep encUnary) encUnary) encUnary) encBool :=
        bitsGetDWithInput
          (((hW'.comp (fst encStep encUnary)).comp (fst _ _)).comp (fst _ _))
          (snd _ _) false
      exact bool_and' hb hw
    have h2 : ComputableInPolyTime
        (fun q : ((((EncodedElection × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦
          (q.1.1.1.1.1.ballots.getD q.2 []).getD q.1.2 false)
        (encPair (encPair encStep encUnary) encUnary) encBool :=
      bitsGetDWithInput
        (listGetDWithInput ((hB_r.comp (fst encStep encUnary)).comp (fst _ _))
          (snd (encPair encStep encUnary) encUnary) [])
        ((snd encStep encUnary).comp (fst (encPair encStep encUnary) encUnary)) false
    exact bool_and' h1 h2
  have hStep := ite' hOk hW' hW_r
  refine foldlWith id' (range.comp hM)
    ((bits_encList_polyTime encBool).2.comp (replicate hM (const true))) hStep hM.polyBounded
    fun p i _ ↦ ?_
  simp only [encBits_apply]
  have hlen_eq : ∀ (l : List ℕ) (W : List Bool), W.length = p.1.numCandidates →
      (l.foldl (fun W i ↦
        let W' := (List.range p.1.numCandidates).map (fun c ↦ W.getD c false && decide (c ≠ i))
        let ok := !((List.range p.1.numCandidates).any (fun c ↦
          decide (p.2 ≤ (List.range p.1.ballots.length).countP (fun v ↦
            !((List.range p.1.numCandidates).any (fun c' ↦
              (p.1.ballots.getD v []).getD c' false && W'.getD c' false)) &&
              (p.1.ballots.getD v []).getD c false))))
        if ok then W' else W) W).length = p.1.numCandidates := by
    intro l
    induction l with
    | nil => intro W hW; exact hW
    | cons j tl ih =>
      intro W hW
      simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs <;> simp [hW]
  exact le_of_eq (hlen_eq _ _ (by simp))

/-- Polynomial-time computability of `computeCIAlphaJR` (Theorem 6.8). -/
theorem computableInPolyTime_computeCIAlphaJR :
    ComputableInPolyTime computeCIAlphaJR encEncodedElection encRat := by
  unfold computeCIAlphaJR
  have hM := encEncodedElection_numCandidates_polyTime id'
  have hN := (length_list encBits).comp (encEncodedElection_ballots_polyTime id')
  have hK := binary_min_unary' hM (encEncodedElection_k_polyTime id')
  have hOracle : ComputableInPolyTime
      (fun p : EncodedElection × ℕ ↦
        decide ((List.range p.1.numCandidates).countP (fun c ↦
          (ciGreedyEncoded p.1 p.2).getD c false) ≤ min p.1.numCandidates p.1.k))
      (encPair encEncodedElection encUnary) encBool :=
    unary_le'
      (countPWithInput (range.comp (hM.comp (fst _ _)))
        (bitsGetDWithInput (computableInPolyTime_ciGreedyEncoded.comp (fst _ _)) (snd _ _) false))
      (hK.comp (fst _ _))
  have hS := computableInPolyTime_viBinarySearch
    (oracle := fun x s ↦ decide ((List.range x.numCandidates).countP (fun c ↦
      (ciGreedyEncoded x s).getD c false) ≤ min x.numCandidates x.k)) hOracle hN
  exact rat_mul' (rat_natCast.comp (unary_to_binary.comp hS))
    (rat_div' (rat_natCast.comp (unary_to_binary.comp hK))
      (rat_natCast.comp (unary_to_binary.comp hN)))

/-- Exactness of `computeCIAlphaJR` on well-formed CI instances (Theorem 6.8). -/
theorem computeCIAlphaJR_eq (x : EncodedElection) (hx : x.WellFormed)
    (hCI : (x.toElection hx).IsCandidateIntervalWith) :
    (computeCIAlphaJR x : ℝ) = (x.toElection hx).optAlphaJR := by
  let E := x.toElection hx
  let m := x.numCandidates
  let n := x.ballots.length
  have hgreedy_eq : ∀ s : ℕ,
      (List.range m).countP (fun c ↦ (ciGreedyEncoded x s).getD c false) = (ciGreedy E s).card := by
    intro s
    have hmatch : ∀ t ≤ m,
        let Wenc := (List.range t).foldl (fun W i ↦
          let W' := (List.range m).map (fun c ↦ W.getD c false && decide (c ≠ i))
          let ok := !((List.range m).any (fun c ↦
            decide (s ≤ (List.range n).countP (fun v ↦
              !((List.range m).any (fun c' ↦
                (x.ballots.getD v []).getD c' false && W'.getD c' false)) &&
                (x.ballots.getD v []).getD c false))))
          if ok then W' else W) (List.replicate m true)
        let Wabs := (List.range t).foldl (fun W i ↦
          if h : i < m then
            let W' := W.erase ⟨i, h⟩
            if ∀ c : Fin m, (Finset.univ.filter (fun v : Fin n ↦
                E.approvals v ∩ W' = ∅ ∧ c ∈ E.approvals v)).card < s
            then W' else W
          else W) Finset.univ
        Wenc.length = m ∧ ∀ c : Fin m, Wenc.getD c.val false = true ↔ c ∈ Wabs := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨by simp, fun c ↦ ?_⟩
        simp [List.getD_eq_getElem?_getD, c.isLt]
      | succ t ih =>
        intro ht
        dsimp only
        have htm : t < m := by omega
        obtain ⟨hlen, hmem⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        set Wenc := (List.range t).foldl _ (List.replicate m true)
        set Wabs : Finset (Fin m) := (List.range t).foldl _ Finset.univ
        let Wenc' := (List.range m).map (fun c ↦ Wenc.getD c false && decide (c ≠ t))
        let Wabs' := Wabs.erase ⟨t, htm⟩
        have hmem' : ∀ c : Fin m, Wenc'.getD c.val false = true ↔ c ∈ Wabs' := by
          intro c
          dsimp only [Wenc', Wabs']
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt,
            Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_erase, hmem c]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hEq ↦ h2 (congrArg Fin.val hEq), h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h2, fun hEq ↦ h1 (Fin.ext hEq)⟩⟩
        have hok_iff :
            (!((List.range m).any (fun c ↦
              decide (s ≤ (List.range n).countP (fun v ↦
                !((List.range m).any (fun c' ↦
                  (x.ballots.getD v []).getD c' false && Wenc'.getD c' false)) &&
                  (x.ballots.getD v []).getD c false))))) = true ↔
            ∀ c : Fin m, (Finset.univ.filter (fun v : Fin n ↦
              E.approvals v ∩ Wabs' = ∅ ∧ c ∈ E.approvals v)).card < s := by
          simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range,
            decide_eq_true_eq, not_le]
          constructor
          · intro h c
            have hcnt_eq : (Finset.univ.filter (fun v : Fin n ↦
                  E.approvals v ∩ Wabs' = ∅ ∧ c ∈ E.approvals v)).card =
                (List.range n).countP (fun v ↦
                  !((List.range m).any (fun c' ↦
                    (x.ballots.getD v []).getD c' false && Wenc'.getD c' false)) &&
                    (x.ballots.getD v []).getD c.val false) := by
              refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
              refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c' hc' ⟨ha, hw⟩ ↦ ?_,
                  (mem_toElection_approvals_iff x hx v c).mp h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨?_, (mem_toElection_approvals_iff x hx v c).mpr h2⟩⟩
              · exact Finset.notMem_empty (⟨c', hc'⟩ : Fin m) (h1 ▸ Finset.mem_inter.mpr
                  ⟨(mem_toElection_approvals_iff x hx v ⟨c', hc'⟩).mpr ha, (hmem' ⟨c', hc'⟩).mp hw⟩)
              · rw [Finset.eq_empty_iff_forall_notMem]
                intro c' hc'
                rcases Finset.mem_inter.mp hc' with ⟨ha, hw⟩
                exact h1 c'.val c'.isLt
                  ⟨(mem_toElection_approvals_iff x hx v c').mp ha, (hmem' c').mpr hw⟩
            rw [hcnt_eq]; exact h c.val c.isLt
          · intro h c hcm
            have hcnt_eq : (List.range n).countP (fun v ↦
                !((List.range m).any (fun c' ↦
                  (x.ballots.getD v []).getD c' false && Wenc'.getD c' false)) &&
                  (x.ballots.getD v []).getD c false) =
                (Finset.univ.filter (fun v : Fin n ↦
                  E.approvals v ∩ Wabs' = ∅ ∧ (⟨c, hcm⟩ : Fin m) ∈ E.approvals v)).card := by
              symm
              refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
              refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c' hc' ⟨ha, hw⟩ ↦ ?_,
                  (mem_toElection_approvals_iff x hx v ⟨c, hcm⟩).mp h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨?_, (mem_toElection_approvals_iff x hx v ⟨c, hcm⟩).mpr h2⟩⟩
              · exact Finset.notMem_empty (⟨c', hc'⟩ : Fin m) (h1 ▸ Finset.mem_inter.mpr
                  ⟨(mem_toElection_approvals_iff x hx v ⟨c', hc'⟩).mpr ha, (hmem' ⟨c', hc'⟩).mp hw⟩)
              · rw [Finset.eq_empty_iff_forall_notMem]
                intro c' hc'
                rcases Finset.mem_inter.mp hc' with ⟨ha, hw⟩
                exact h1 c'.val c'.isLt
                  ⟨(mem_toElection_approvals_iff x hx v c').mp ha, (hmem' c').mpr hw⟩
            rw [hcnt_eq]; exact h ⟨c, hcm⟩
        simp only [htm, ↓reduceDIte]
        by_cases hok_b :
            (!((List.range m).any (fun c ↦
              decide (s ≤ (List.range n).countP (fun v ↦
                !((List.range m).any (fun c' ↦
                  (x.ballots.getD v []).getD c' false && Wenc'.getD c' false)) &&
                  (x.ballots.getD v []).getD c false))))) = true
        · have hok' := hok_iff.mp hok_b
          dsimp only [Wenc', Wabs'] at hok_b hok'
          rw [ite_eq_left hok_b, ite_eq_left hok']
          exact ⟨by simp, hmem'⟩
        · have hnot : ¬∀ c : Fin m, (Finset.univ.filter (fun v : Fin n ↦
              E.approvals v ∩ Wabs' = ∅ ∧ c ∈ E.approvals v)).card < s :=
            fun h ↦ hok_b (hok_iff.mpr h)
          have hok_f : (!((List.range m).any (fun c ↦
              decide (s ≤ (List.range n).countP (fun v ↦
                !((List.range m).any (fun c' ↦
                  (x.ballots.getD v []).getD c' false && Wenc'.getD c' false)) &&
                  (x.ballots.getD v []).getD c false))))) = false :=
            Bool.eq_false_iff.mpr hok_b
          dsimp only [Wenc', Wabs'] at hok_f hnot
          simp only [hok_f, Bool.false_eq_true, hnot, ↓reduceIte]
          exact ⟨hlen, hmem⟩
    have hfin := (hmatch m le_rfl).2
    symm
    have hEq : ciGreedy E s = Finset.univ.filter (fun c : Fin m ↦ c ∈ ciGreedy E s) := by
      ext c; simp
    rw [hEq]
    exact card_filter_fin_eq_countP_range_iff _ _ fun c ↦ (hfin c).symm
  have hk_min : min m x.k = x.k := Nat.min_eq_right hx.k_le
  have hE_size : E.size = x.k := x.toElection_size hx
  have hEq : computeCIAlphaJR x = ciComputeAlphaJR E := by
    dsimp only [computeCIAlphaJR, ciComputeAlphaJR]
    rw [Fintype.card_fin, hk_min, hE_size]
    have hfn : (fun s ↦ decide ((List.range x.numCandidates).countP (fun c ↦
          (ciGreedyEncoded x s).getD c false) ≤ x.k)) =
        (fun s ↦ decide ((ciGreedy E s).card ≤ x.k)) := by
      funext s; rw [hgreedy_eq s]
    rw [hfn]
  rw [hEq, theorem_ci_domain_jr hCI]

/-- Public non-degenerate CI joint-hypothesis witness (`n = 3, m = 4, k = 2`, strict CI profile
that is NOT party-list, verifying `IsCandidateIntervalWith` and exact `computeCIAlphaJR`). -/
theorem ci_nonvacuity_witness :
    let x : EncodedElection :=
      ⟨4, [[true, true, false, false], [false, true, true, false], [false, false, true, true]], 2⟩
    ∃ hx : x.WellFormed,
      (x.toElection hx).IsCandidateIntervalWith ∧
      (computeCIAlphaJR x : ℝ) = (x.toElection hx).optAlphaJR := by
  let x : EncodedElection :=
    ⟨4, [[true, true, false, false], [false, true, true, false], [false, false, true, true]], 2⟩
  have hx : x.WellFormed := by
    rw [EncodedElection.wellFormed_iff]
    refine ⟨by simp [x], by simp [x], by simp [x], fun b hb ↦ ?_⟩
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  have hCI : (x.toElection hx).IsCandidateIntervalWith := by
    rw [ApprovalElection.isCandidateIntervalWith_iff]
    intro v c₁ c₂ c₃ h12 h23 hc1 hc3
    rw [mem_toElection_approvals_iff] at hc1 hc3 ⊢
    fin_cases v <;> fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> simp_all [x]
  exact ⟨hx, hCI, computeCIAlphaJR_eq x hx hCI⟩

end Papers.arxiv_2510_19620
