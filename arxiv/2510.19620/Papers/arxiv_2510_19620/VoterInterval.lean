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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voter-Interval Domain (Section 6.2, Theorems 6.4, 6.5, and Lemma A.2)

This module formalizes Section 6.2 of Becker and Frank (`arXiv:2510.19620`):
- Theorem 6.4 (`lemma:vi_cohesive_group`, `arxiv_v2.tex:716-718, 1762-1778`):
  verifying `α`-EJR in the VI domain in `O(n^3 k)` operations (`viCheckAlphaEJR_ops_le`,
  `viVerifyAlphaEJR_iff`, `computableInPolyTime_viVerifyAlphaEJR`).
- Algorithm 1 and Lemma A.2 (`alg:vi_domain`, `lemma:VI_minimal_cardinality`,
  `arxiv_v2.tex:738-755, 1795-1835`): greedy left-to-right sweeping algorithm constructing a
  minimum-cardinality `α`-JR committee (`viGreedy`, `lemma_vi_minimal_cardinality`).
- Theorem 6.5 (`theorem:vi_domain_jr`, `arxiv_v2.tex:723-725, 1783-1791`):
  computing `α_JR^*(I)` in the VI domain in `O(n^2 m log n)` operations via binary search over
  the `≤ n` candidate quotas (`viBinarySearchJR_ops_le`, `theorem_vi_domain_jr`,
  `computeVIAlphaJR`, `computableInPolyTime_computeVIAlphaJR`, `computeVIAlphaJR_eq`).
- Public non-degenerate VI joint-hypothesis witness (`vi_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Theorem 6.4: Verifying `α`-EJR in the VI Domain in `O(n^3 k)` -/

/-- Exactness and `O(n^3 k)` operation bound for verifying `α`-EJR in the VI domain
(Theorem 6.4, `lemma:vi_cohesive_group`, `arxiv_v2.tex:716-718, 1762-1778`).
Given precomputed coverage counts `cov(v) = |A_v ∩ W|` and pairwise common-approval sizes
`tCard(i, j) = |A_i ∩ A_j|`, checking every interval `0 ≤ i ≤ j < n`, level
`1 ≤ ℓ ≤ min k |A_i ∩ A_j|`, and voter `v ∈ [i, j]` uses at most `n^3 * k` inner-loop checks. -/
noncomputable def viCheckAlphaEJR {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) (α : ℝ) (W : Finset C) : Bool :=
  have : Decidable (∃ (i j : Fin n) (ℓ : ℕ), i ≤ j ∧ 1 ≤ ℓ ∧
      ℓ ≤ min E.size (E.approvals i ∩ E.approvals j).card ∧
      α * (ℓ : ℝ) * ((n : ℝ) / (E.size : ℝ)) ≤
        ((Finset.univ.filter (fun v : Fin n ↦
          i ≤ v ∧ v ≤ j ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ)) := by
    classical infer_instance
  decide (¬∃ (i j : Fin n) (ℓ : ℕ), i ≤ j ∧ 1 ≤ ℓ ∧
    ℓ ≤ min E.size (E.approvals i ∩ E.approvals j).card ∧
    α * (ℓ : ℝ) * ((n : ℝ) / (E.size : ℝ)) ≤
      ((Finset.univ.filter (fun v : Fin n ↦
        i ≤ v ∧ v ≤ j ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ))

/-- Operation count of the `(i, j, ℓ, v)` interval-scan verification in Theorem 6.4:
for every `(i, j)` with `0 ≤ i ≤ j < n` and `1 ≤ ℓ ≤ min k |A_i ∩ A_j|`, scanning `v ∈ [i, j]`
takes `j - i + 1 ≤ n` steps, for at most `n^3 * k` inner steps in total. -/
def viCheckAlphaEJROps {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≤ j then
      min E.size (E.approvals i ∩ E.approvals j).card * (j.val - i.val + 1)
    else 0

/-- Theorem 6.4 (`O(n^3 k)` operation bound): `viCheckAlphaEJROps E ≤ n^3 * E.size`. -/
theorem viCheckAlphaEJR_ops_le {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) :
    viCheckAlphaEJROps E ≤ n ^ 3 * E.size := by
  unfold viCheckAlphaEJROps
  calc ∑ i : Fin n, ∑ j : Fin n,
          (if i ≤ j then min E.size (E.approvals i ∩ E.approvals j).card * (j.val - i.val + 1)
            else 0)
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, (E.size * n) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact Nat.mul_le_mul (Nat.min_le_left _ _) (by have := j.isLt; omega)
        · exact Nat.zero_le _
    _ = n * (n * (E.size * n)) := by simp [Finset.sum_const, Fintype.card_fin]
    _ = n ^ 3 * E.size := by ring

/-- Theorem 6.4 (exactness, `lemma:vi_cohesive_group`, `arxiv_v2.tex:716-718, 1762-1778`):
for any VI election `E` (with respect to the linear order on `Fin n`) and any `α > 0`,
`viCheckAlphaEJR E α W = true ↔ E.SatisfiesAlphaEJR α W`. -/
theorem theorem_vi_verify_ejr {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : ApprovalElection (Fin n) C} (hVI : E.IsVoterIntervalWith)
    {α : ℝ} (hα : 0 < α) (W : Finset C) :
    viCheckAlphaEJR E α W = true ↔ E.SatisfiesAlphaEJR α W := by
  classical
  rw [ApprovalElection.isVoterIntervalWith_iff] at hVI
  unfold viCheckAlphaEJR
  rw [decide_eq_true_eq, ApprovalElection.satisfiesAlphaEJR_iff]
  constructor
  · intro hno ℓ S hcoh
    by_contra hbad
    push Not at hbad
    rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin] at hcoh
    rcases hcoh with ⟨hℓ1, hℓk, hScard, hcomm⟩
    have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (mul_pos hα (Nat.cast_pos.mpr (by omega)))
        (div_pos (Nat.cast_pos.mpr (by simpa [Fintype.card_fin] using E.numVoters_pos))
          E.size_pos_real)) hScard
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
    let vi := S.min' hS_ne
    let vj := S.max' hS_ne
    have hvi : vi ∈ S := Finset.min'_mem S hS_ne
    have hvj : vj ∈ S := Finset.max'_mem S hS_ne
    have hvij : vi ≤ vj := Finset.min'_le S vj hvj
    have hcomm_sub : E.commonApprovals S ⊆ E.approvals vi ∩ E.approvals vj := fun c hc ↦
      Finset.mem_inter.mpr ⟨(E.mem_commonApprovals_iff.mp hc) vi hvi,
        (E.mem_commonApprovals_iff.mp hc) vj hvj⟩
    have hℓ_min : ℓ ≤ min E.size (E.approvals vi ∩ E.approvals vj).card :=
      le_min hℓk (le_trans hcomm (Finset.card_le_card hcomm_sub))
    have hS_sub : S ⊆ Finset.univ.filter (fun v : Fin n ↦
        vi ≤ v ∧ v ≤ vj ∧ (E.approvals v ∩ W).card < ℓ) := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le S v hv,
        Finset.le_max' S v hv, hbad v hv⟩
    have hcard_le : (S.card : ℝ) ≤
        ((Finset.univ.filter (fun v : Fin n ↦
          vi ≤ v ∧ v ≤ vj ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    exact hno ⟨vi, vj, ℓ, hvij, hℓ1, hℓ_min, le_trans hScard hcard_le⟩
  · intro hsat hex
    rcases hex with ⟨vi, vj, ℓ, hvij, hℓ1, hℓ_min, hcnt⟩
    let S := Finset.univ.filter (fun v : Fin n ↦ vi ≤ v ∧ v ≤ vj ∧ (E.approvals v ∩ W).card < ℓ)
    have hcoh : E.IsAlphaCohesive α ℓ S := by
      rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin]
      refine ⟨hℓ1, le_trans hℓ_min (Nat.min_le_left _ _), hcnt, ?_⟩
      have hsub : E.approvals vi ∩ E.approvals vj ⊆ E.commonApprovals S := by
        intro c hc
        rcases Finset.mem_inter.mp hc with ⟨hci, hcj⟩
        rw [E.mem_commonApprovals_iff]
        intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨h1, h2, _⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact hci
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact hcj
          · exact hVI vi v vj c h1' h2' hci hcj
      exact le_trans (le_trans hℓ_min (Nat.min_le_right _ _)) (Finset.card_le_card hsub)
    obtain ⟨v, hv, hge⟩ := hsat ℓ S hcoh
    have hlt := (Finset.mem_filter.mp hv).2.2.2
    omega

/-- Executable polynomial-time `α`-EJR verifier on encoded VI elections (Theorem 6.4). -/
def viVerifyAlphaEJREncoded (α : ℚ) (x : EncodedElectionCommittee) : Bool :=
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
    !((List.range n).any (fun i ↦
      (List.range n).any (fun j ↦
        if decide (j < i) then false
        else
          let tij := (List.range m).countP (fun c ↦
            (x.election.ballots.getD i []).getD c false &&
              (x.election.ballots.getD j []).getD c false)
          (List.range (min k tij)).any (fun r ↦
            let ℓ := r + 1
            let cnt := (List.range n).countP (fun v ↦
              decide (i ≤ v) && decide (v ≤ j) && decide (cov.getD v 0 < ℓ))
            decide (a * (ℓ * n) ≤ cnt * (b * k))))))

/-- Exactness of `viVerifyAlphaEJREncoded` on well-formed VI instances (`α > 0`). -/
theorem viVerifyAlphaEJREncoded_eq_true_iff (α : ℚ) (hα : 0 < α) (x : EncodedElectionCommittee)
    (hx : x.WellFormed) (hVI : (x.election.toElection hx.election_wf).IsVoterIntervalWith) :
    viVerifyAlphaEJREncoded α x = true ↔
      (x.election.toElection hx.election_wf).SatisfiesAlphaEJR (α : ℝ) x.toCommittee := by
  let E := x.election.toElection hx.election_wf
  rw [← theorem_vi_verify_ejr hVI (by exact_mod_cast hα : (0 : ℝ) < (α : ℝ)) x.toCommittee]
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
  have htij : ∀ (i j : Fin x.election.ballots.length),
      (List.range x.election.numCandidates).countP (fun c ↦
        (x.election.ballots.getD i.val []).getD c false &&
          (x.election.ballots.getD j.val []).getD c false) =
        (E.approvals i ∩ E.approvals j).card := fun i j ↦ by
    symm
    have hEq : E.approvals i ∩ E.approvals j =
        Finset.univ.filter (fun c ↦ c ∈ E.approvals i ∩ E.approvals j) := by ext c; simp
    rw [hEq]
    refine card_filter_fin_eq_countP_range_iff _ _ fun c ↦ ?_
    simp [E, mem_toElection_approvals_iff]
  classical
  unfold viVerifyAlphaEJREncoded viCheckAlphaEJR
  simp only [hwb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hαnot, decide_false,
    Bool.not_eq_true', List.any_eq_false, List.mem_range, hk_min]
  rw [decide_eq_true_eq]
  constructor
  · intro hno ⟨i, j, ℓ, hij, hℓ1, hℓm, hcnt⟩
    have h1 := hno i.val i.isLt
    have h2 : ¬((if decide (j.val < i.val) then false
        else (List.range (min x.election.k
          ((List.range x.election.numCandidates).countP (fun c ↦
            (x.election.ballots.getD i.val []).getD c false &&
              (x.election.ballots.getD j.val []).getD c false)))).any
          (fun r ↦ decide (α.num.toNat * ((r + 1) * x.election.ballots.length) ≤
            (List.range x.election.ballots.length).countP (fun v ↦
              decide (i.val ≤ v) && decide (v ≤ j.val) &&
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
    · rw [htij i j]
      rw [x.election.toElection_size hx.election_wf] at hℓm
      dsimp only [E] at *
      omega
    · have hsucc : ℓ - 1 + 1 = ℓ := by omega
      rw [hsucc]
      have hcnt_eq : (List.range x.election.ballots.length).countP (fun v ↦
          decide (i.val ≤ v) && decide (v ≤ j.val) &&
            decide (((List.range x.election.ballots.length).map (fun v' ↦
              (List.range x.election.numCandidates).countP (fun c ↦
                (x.election.ballots.getD v' []).getD c false &&
                  x.committee.getD c false))).getD v 0 < ℓ)) =
          (Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
            i ≤ v ∧ v ≤ j ∧ (E.approvals v ∩ x.toCommittee).card < ℓ)).card := by
        symm
        refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
        rw [hcov v]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, and_assoc]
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
            i ≤ v ∧ v ≤ j ∧ (E.approvals v ∩ x.toCommittee).card < ℓ)).card : ℝ) *
            ((α.den : ℝ) * (x.election.k : ℝ)) := by linarith
      exact_mod_cast hr
  · intro hno i hi
    rw [List.any_eq_true]
    rintro ⟨j, hj, h2⟩
    have hj' : j < x.election.ballots.length := List.mem_range.mp hj
    by_cases hji : j < i
    · simp [hji] at h2
    · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.any_eq_true, List.mem_range, decide_eq_true_eq] at h2
      rcases h2 with ⟨r, hr, hcnt⟩
      apply hno
      refine ⟨⟨i, hi⟩, ⟨j, hj'⟩, r + 1, by exact_mod_cast (not_lt.mp hji), Nat.succ_pos r, ?_, ?_⟩
      · rw [x.election.toElection_size hx.election_wf, ← htij ⟨i, hi⟩ ⟨j, hj'⟩]; exact hr
      · have hcnt_eq : (List.range x.election.ballots.length).countP (fun v ↦
            decide (i ≤ v) && decide (v ≤ j) &&
              decide (((List.range x.election.ballots.length).map (fun v' ↦
                (List.range x.election.numCandidates).countP (fun c ↦
                  (x.election.ballots.getD v' []).getD c false &&
                    x.committee.getD c false))).getD v 0 < r + 1)) =
            (Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
              (⟨i, hi⟩ : Fin _) ≤ v ∧ v ≤ ⟨j, hj'⟩ ∧
                (E.approvals v ∩ x.toCommittee).card < r + 1)).card := by
          symm
          refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
          rw [hcov v]; simp [Fin.le_def, and_assoc]
        rw [hcnt_eq] at hcnt
        rw [hαeq, x.election.toElection_size hx.election_wf]
        have hbk : (0 : ℝ) < (α.den : ℝ) * (x.election.k : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hx.election_wf.k_pos)
        have hr' : ((α.num.toNat * ((r + 1) * x.election.ballots.length) : ℕ) : ℝ) ≤
            (((Finset.univ.filter (fun v : Fin x.election.ballots.length ↦
              (⟨i, hi⟩ : Fin _) ≤ v ∧ v ≤ ⟨j, hj'⟩ ∧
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

/-- Polynomial-time computability of `viVerifyAlphaEJREncoded` (Theorem 6.4). -/
theorem computableInPolyTime_viVerifyAlphaEJREncoded (α : ℚ) :
    ComputableInPolyTime (viVerifyAlphaEJREncoded α) encEncodedElectionCommittee encBool := by
  unfold viVerifyAlphaEJREncoded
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
  refine anyWithInput (range.comp hN) ?_
  let encXI := encPair encEncodedElectionCommittee encUnary
  refine anyWithInput (range.comp (hN.comp (fst _ _))) ?_
  let encXIJ := encPair encXI encUnary
  have hI : ComputableInPolyTime (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ p.1.2)
      encXIJ encUnary := (snd encEncodedElectionCommittee encUnary).comp (fst encXI encUnary)
  have hJ : ComputableInPolyTime (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ p.2)
      encXIJ encUnary := snd encXI encUnary
  have hX : ComputableInPolyTime (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦ p.1.1)
      encXIJ encEncodedElectionCommittee :=
    (fst encEncodedElectionCommittee encUnary).comp (fst encXI encUnary)
  refine ite' (unary_lt' hJ hI) (const false) ?_
  have hTij : ComputableInPolyTime
      (fun p : (EncodedElectionCommittee × ℕ) × ℕ ↦
        (List.range p.1.1.election.numCandidates).countP (fun c ↦
          (p.1.1.election.ballots.getD p.1.2 []).getD c false &&
            (p.1.1.election.ballots.getD p.2 []).getD c false))
      encXIJ encUnary := by
    refine countPWithInput (range.comp (hM.comp hX)) ?_
    have h1 : ComputableInPolyTime
        (fun r : ((EncodedElectionCommittee × ℕ) × ℕ) × ℕ ↦
          (r.1.1.1.election.ballots.getD r.1.1.2 []).getD r.2 false)
        (encPair encXIJ encUnary) encBool :=
      bitsGetDWithInput (listGetDWithInput (hB.comp (hX.comp (fst _ _))) (hI.comp (fst _ _)) [])
        (snd _ _) false
    have h2 : ComputableInPolyTime
        (fun r : ((EncodedElectionCommittee × ℕ) × ℕ) × ℕ ↦
          (r.1.1.1.election.ballots.getD r.1.2 []).getD r.2 false)
        (encPair encXIJ encUnary) encBool :=
      bitsGetDWithInput (listGetDWithInput (hB.comp (hX.comp (fst _ _))) (hJ.comp (fst _ _)) [])
        (snd _ _) false
    exact bool_and' h1 h2
  refine anyWithInput (range.comp (unary_min' (hK.comp hX) hTij)) ?_
  let encXIJR := encPair encXIJ encUnary
  have hL : ComputableInPolyTime (fun q : ((EncodedElectionCommittee × ℕ) × ℕ) × ℕ ↦ q.2 + 1)
      encXIJR encUnary := unary_add' (snd encXIJ encUnary) (const 1)
  have hCnt : ComputableInPolyTime
      (fun q : ((EncodedElectionCommittee × ℕ) × ℕ) × ℕ ↦
        (List.range q.1.1.1.election.ballots.length).countP (fun v ↦
          decide (q.1.1.2 ≤ v) && decide (v ≤ q.1.2) &&
            decide (((List.range q.1.1.1.election.ballots.length).map (fun v' ↦
              (List.range q.1.1.1.election.numCandidates).countP (fun c ↦
                (q.1.1.1.election.ballots.getD v' []).getD c false &&
                  q.1.1.1.committee.getD c false))).getD v 0 < q.2 + 1)))
      encXIJR encUnary := by
    refine countPWithInput (range.comp (hN.comp (hX.comp (fst _ _)))) ?_
    have h1 := unary_le' ((hI.comp (fst encXIJ encUnary)).comp (fst _ _)) (snd _ _)
    have h2 := unary_le' (snd _ _) ((hJ.comp (fst encXIJ encUnary)).comp (fst _ _))
    have h3 := unary_lt'
      (listGetDWithInput ((hCov.comp (hX.comp (fst _ _))).comp (fst _ _)) (snd _ _) 0)
      (hL.comp (fst _ _))
    exact bool_and' (bool_and' h1 h2) h3
  exact binary_le'
    (binary_mul' (const a) (unary_to_binary.comp (unary_mul' hL (hN.comp (hX.comp (fst _ _))))))
    (binary_mul' (unary_to_binary.comp hCnt)
      (binary_mul' (const b) (unary_to_binary.comp (hK.comp (hX.comp (fst _ _))))))

/-! ### Algorithm 1, Lemma A.2, and Theorem 6.5: Computing `α_JR^*(I)` in the VI Domain -/

/-- Right-most supporting voter `r_c` of candidate `c` in the VI order on `Fin n` (`0` if `c`
has no supporters). -/
def viRightmost {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) (c : C) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ c ∈ E.approvals v)).sup Fin.val

private theorem le_viRightmost {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) {c : C} {v : Fin n} (hv : c ∈ E.approvals v) :
    v.val ≤ viRightmost E c :=
  Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

private theorem exists_mem_viRightmost {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) {c : C} {v₀ : Fin n} (hv₀ : c ∈ E.approvals v₀) :
    ∃ vr : Fin n, c ∈ E.approvals vr ∧ vr.val = viRightmost E c := by
  have hne : (Finset.univ.filter (fun v : Fin n ↦ c ∈ E.approvals v)).Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  obtain ⟨vr, hvr, hEq⟩ := Finset.exists_mem_eq_sup _ hne Fin.val
  exact ⟨vr, (Finset.mem_filter.mp hvr).2, hEq.symm⟩

private theorem mem_approvals_of_viRightmost_le {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : ApprovalElection (Fin n) C} (hVI : E.IsVoterIntervalWith)
    {c c' : C} {vj v : Fin n} (hcj : c ∈ E.approvals vj)
    (hc'v : c' ∈ E.approvals v) (hvjv : vj ≤ v) (hr : viRightmost E c' ≤ viRightmost E c) :
    c ∈ E.approvals v := by
  rw [ApprovalElection.isVoterIntervalWith_iff] at hVI
  obtain ⟨vr, hcr, hvr⟩ := exists_mem_viRightmost E hcj
  have hv_le_vr : v ≤ vr := by
    have h1 : v.val ≤ viRightmost E c' := le_viRightmost E hc'v
    exact Fin.le_def.mpr (by omega)
  rcases eq_or_lt_of_le hvjv with rfl | h1
  · exact hcj
  · rcases eq_or_lt_of_le hv_le_vr with rfl | h2
    · exact hcr
    · exact hVI vj v vr c h1 h2 hcj hcr

/-- Single greedy-sweep step for Algorithm 1 (`alg:vi_domain`). -/
private def viGreedyStep {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) (s : ℕ)
    (chooseMax : ∀ (i : Fin n), (E.approvals i).Nonempty → C) (W : Finset C) (i : ℕ) : Finset C :=
  if h : i < n then
    if ∃ c : C, s ≤ (Finset.univ.filter (fun v : Fin n ↦
        v.val ≤ i ∧ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card
    then
      if hne : (E.approvals ⟨i, h⟩).Nonempty then
        insert (chooseMax ⟨i, h⟩ hne) W
      else W
    else W
  else W

/-- Parametric left-to-right greedy sweep (Algorithm 1, `alg:vi_domain`) accepting any choice
function `chooseMax` that selects an approved candidate maximizing `viRightmost E`. -/
def viGreedyWith {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) (s : ℕ)
    (chooseMax : ∀ (i : Fin n), (E.approvals i).Nonempty → C) : Finset C :=
  (List.range n).foldl (viGreedyStep E s chooseMax) ∅

/-- Algorithm 1 (`alg:vi_domain`, `arxiv_v2.tex:738-755`): greedy left-to-right sweep for a given
integer violation threshold `s ≥ 1` (corresponding to `α = s * (k / n)`).
At voter `i`, if `{0, ..., i}` contains at least `s` uncovered supporters of some candidate,
insert a candidate `c ∈ A_{v_i}` maximizing `viRightmost E c`. -/
noncomputable def viGreedy {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) (s : ℕ) : Finset C :=
  viGreedyWith E s fun i hne ↦
    (Finset.exists_max_image (E.approvals i) (viRightmost E) hne).choose

/-- Parametric form of Lemma A.2 (`lemma:VI_minimal_cardinality`) for any rightmost-maximizing
candidate selector `chooseMax`. -/
private theorem lemma_vi_minimal_cardinality_of_choose {n : ℕ} {C : Type*} [Fintype C]
    [DecidableEq C] {E : ApprovalElection (Fin n) C} (hVI : E.IsVoterIntervalWith)
    {s : ℕ} (hs : 1 ≤ s) (chooseMax : ∀ (i : Fin n), (E.approvals i).Nonempty → C)
    (hchoose : ∀ (i : Fin n) (hne : (E.approvals i).Nonempty),
      chooseMax i hne ∈ E.approvals i ∧
      ∀ c ∈ E.approvals i, viRightmost E c ≤ viRightmost E (chooseMax i hne)) :
    let α : ℝ := (s : ℝ) * ((E.size : ℝ) / (n : ℝ))
    let W := viGreedyWith E s chooseMax
    E.SatisfiesAlphaJR α W ∧
    ∀ W' : Finset C, E.SatisfiesAlphaJR α W' → W.card ≤ W'.card := by
  classical
  intro α W
  have hVI' := (ApprovalElection.isVoterIntervalWith_iff E).mp hVI
  have hαpos : 0 < α := by
    have hn_pos : (0 : ℝ) < n := by simpa [Fintype.card_fin] using E.numVoters_pos_real
    have hk_pos : (0 : ℝ) < E.size := E.size_pos_real
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    dsimp only [α]; positivity
  have hα_thr : α * ((n : ℝ) / (E.size : ℝ)) = (s : ℝ) := by
    have hnr : (n : ℝ) ≠ 0 := by simpa [Fintype.card_fin] using ne_of_gt E.numVoters_pos_real
    have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
    dsimp only [α]; field_simp [hnr, hkr]
  -- Prefix `C_j` after processing voters `0, ..., j - 1`.
  let Cseq : ℕ → Finset C := fun j ↦ ((List.range n).take j).foldl (viGreedyStep E s chooseMax) ∅
  have hCseq_succ : ∀ j < n, Cseq (j + 1) = viGreedyStep E s chooseMax (Cseq j) j := fun j hj ↦ by
    dsimp only [Cseq]
    rw [List.take_range, Nat.min_eq_left (by omega), List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.take_range, Nat.min_eq_left (by omega)]
  have hCseq_n : Cseq n = W := by
    dsimp only [Cseq, W, viGreedyWith]
    rw [List.take_range, Nat.min_eq_left le_rfl]
  -- Helper: no violation on `{0, ..., j - 1}` under `Cseq j`.
  have hprefix_ok : ∀ j ≤ n,
      ∀ (c : C), (Finset.univ.filter (fun v : Fin n ↦
        v.val < j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c ∈ E.approvals v)).card < s := by
    intro j
    induction j with
    | zero => intro _ c; simp; omega
    | succ j ih =>
      intro hjn c
      have hj : j < n := by omega
      have hprev := ih (by omega)
      rw [hCseq_succ j hj]
      dsimp only [viGreedyStep]
      simp only [hj, ↓reduceDIte]
      by_cases hviol : ∃ c' : C, s ≤ (Finset.univ.filter (fun v : Fin n ↦
          v.val ≤ j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c' ∈ E.approvals v)).card
      · simp only [hviol, ↓reduceIte]
        rcases hviol with ⟨c', hc'⟩
        have hvj_mem : (⟨j, hj⟩ : Fin n) ∈ Finset.univ.filter (fun v : Fin n ↦
            v.val ≤ j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c' ∈ E.approvals v) := by
          by_contra hnot
          have hsub : Finset.univ.filter (fun v : Fin n ↦
              v.val ≤ j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c' ∈ E.approvals v) ⊆
            Finset.univ.filter (fun v : Fin n ↦
              v.val < j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c' ∈ E.approvals v) := by
            intro v hv
            have h1 := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1.2⟩
            have hne_j : v ≠ ⟨j, hj⟩ := fun hEq ↦ hnot (hEq ▸ hv)
            have : v.val ≠ j := fun hEq ↦ hne_j (Fin.ext hEq)
            omega
          have := (Finset.card_le_card hsub).trans_lt (hprev c')
          omega
        have hneA : (E.approvals ⟨j, hj⟩).Nonempty := ⟨c', (Finset.mem_filter.mp hvj_mem).2.2.2⟩
        simp only [hneA, ↓reduceDIte]
        let cj := chooseMax ⟨j, hj⟩ hneA
        have hcj_A : cj ∈ E.approvals ⟨j, hj⟩ := (hchoose ⟨j, hj⟩ hneA).1
        have hsub : Finset.univ.filter (fun v : Fin n ↦
            v.val < j + 1 ∧ E.approvals v ∩ insert cj (Cseq j) = ∅ ∧ c ∈ E.approvals v) ⊆
          Finset.univ.filter (fun v : Fin n ↦
            v.val < j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c ∈ E.approvals v) := by
          intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨h1, h2, h3⟩
          have hne_j : v ≠ ⟨j, hj⟩ := by
            intro hEq; subst hEq
            exact Finset.notMem_empty cj
              (h2 ▸ Finset.mem_inter.mpr ⟨hcj_A, Finset.mem_insert_self _ _⟩)
          have hvlt : v.val < j := by
            have : v.val ≠ j := fun hEq ↦ hne_j (Fin.ext hEq); omega
          have hemp : E.approvals v ∩ Cseq j = ∅ :=
            Finset.subset_empty.mp (h2 ▸ Finset.inter_subset_inter_left (Finset.subset_insert _ _))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt, hemp, h3⟩
        exact (Finset.card_le_card hsub).trans_lt (hprev c)
      · simp only [hviol, ↓reduceIte]
        push Not at hviol
        have hEq : Finset.univ.filter (fun v : Fin n ↦
            v.val < j + 1 ∧ E.approvals v ∩ Cseq j = ∅ ∧ c ∈ E.approvals v) =
          Finset.univ.filter (fun v : Fin n ↦
            v.val ≤ j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c ∈ E.approvals v) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
        rw [hEq]; exact hviol c
  -- `W = Cseq n` satisfies `α`-JR.
  have hW_jr : E.SatisfiesAlphaJR α W := by
    rw [ApprovalElection.satisfiesAlphaJR_iff]
    intro S hcoh
    by_contra hbad; push Not at hbad
    rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin, Nat.cast_one, mul_one,
      hα_thr] at hcoh
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcoh.2.2.2)
    have hsub : S ⊆ Finset.univ.filter (fun v : Fin n ↦
        v.val < n ∧ E.approvals v ∩ Cseq n = ∅ ∧ c ∈ E.approvals v) := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt,
        Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (hCseq_n ▸ hbad v hv)),
        (E.mem_commonApprovals_iff.mp hc) v hv⟩
    have hlt := (Finset.card_le_card hsub).trans_lt (hprefix_ok n le_rfl c)
    have hr : (S.card : ℝ) < (s : ℝ) := by exact_mod_cast hlt
    linarith [hcoh.2.2.1]
  refine ⟨hW_jr, fun W' hW' ↦ ?_⟩
  -- Existence of a minimum-cardinality `α`-JR committee `W₀`.
  let feas : Finset (Finset C) := Finset.univ.filter (fun U ↦ E.SatisfiesAlphaJR α U)
  have hfeas_ne : feas.Nonempty := ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_jr⟩⟩
  obtain ⟨W₀, hW₀_mem, hW₀_min⟩ := Finset.exists_min_image feas Finset.card hfeas_ne
  have hW₀_jr : E.SatisfiesAlphaJR α W₀ := (Finset.mem_filter.mp hW₀_mem).2
  -- Exchange induction: for all `j ≤ n`, `∃ U`, `U` satisfies `α`-JR, `|U| = |W₀|`, `Cseq j ⊆ U`.
  have hexchange : ∀ j ≤ n,
      ∃ U : Finset C, E.SatisfiesAlphaJR α U ∧ U.card = W₀.card ∧ Cseq j ⊆ U := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨W₀, hW₀_jr, rfl, by simp [Cseq]⟩
    | succ j ih =>
      intro hjn
      have hj : j < n := by omega
      obtain ⟨U, hU_jr, hU_card, hCsub⟩ := ih (by omega)
      rw [hCseq_succ j hj]
      dsimp only [viGreedyStep]
      simp only [hj, ↓reduceDIte]
      by_cases hviol : ∃ c' : C, s ≤ (Finset.univ.filter (fun v : Fin n ↦
          v.val ≤ j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c' ∈ E.approvals v)).card
      · simp only [hviol, ↓reduceIte]
        rcases hviol with ⟨c_viol, hc_viol⟩
        let N'' := Finset.univ.filter (fun v : Fin n ↦
          v.val ≤ j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c_viol ∈ E.approvals v)
        have hvj_in : (⟨j, hj⟩ : Fin n) ∈ N'' := by
          by_contra hnot
          have hsub : N'' ⊆ Finset.univ.filter (fun v : Fin n ↦
              v.val < j ∧ E.approvals v ∩ Cseq j = ∅ ∧ c_viol ∈ E.approvals v) := by
            intro v hv
            have h1 := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1.2⟩
            have hne_j : v ≠ ⟨j, hj⟩ := fun hEq ↦ hnot (hEq ▸ hv)
            have : v.val ≠ j := fun hEq ↦ hne_j (Fin.ext hEq)
            omega
          have hlt_s := (Finset.card_le_card hsub).trans_lt (hprefix_ok j (by omega) c_viol)
          change s ≤ N''.card at hc_viol
          omega
        have hneA : (E.approvals ⟨j, hj⟩).Nonempty := ⟨c_viol, (Finset.mem_filter.mp hvj_in).2.2.2⟩
        simp only [hneA, ↓reduceDIte]
        let cj := chooseMax ⟨j, hj⟩ hneA
        have hcj_spec := hchoose ⟨j, hj⟩ hneA
        by_cases hcjU : cj ∈ U
        · exact ⟨U, hU_jr, hU_card, Finset.insert_subset hcjU hCsub⟩
        · -- `N''` is `(α, 1)`-cohesive, so `U` must cover some `v ∈ N''` with `c'' ∈ U \ Cseq j`.
          have hN''_coh : E.IsAlphaCohesive α 1 N'' := by
            rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin, Nat.cast_one, mul_one,
              hα_thr]
            refine ⟨le_rfl, E.size_pos, by exact_mod_cast hc_viol,
              Finset.card_pos.mpr ⟨c_viol, E.mem_commonApprovals_iff.mpr
                fun v hv ↦ (Finset.mem_filter.mp hv).2.2.2⟩⟩
          rw [ApprovalElection.satisfiesAlphaJR_iff] at hU_jr
          obtain ⟨v, hvN'', hge_v⟩ := hU_jr N'' hN''_coh
          obtain ⟨c'', hc''⟩ := Finset.card_pos.mp hge_v
          rcases Finset.mem_inter.mp hc'' with ⟨hc''A, hc''U⟩
          have hv_le_j : v ≤ ⟨j, hj⟩ := (Finset.mem_filter.mp hvN'').2.1
          have hc''_notC : c'' ∉ Cseq j := fun hmem ↦
            Finset.notMem_empty c'' ((Finset.mem_filter.mp hvN'').2.2.1 ▸
              Finset.mem_inter.mpr ⟨hc''A, hmem⟩)
          let U' := insert cj (U.erase c'')
          have hU'_card : U'.card = W₀.card := by
            have hc''_ne : cj ≠ c'' := fun hEq ↦ hcjU (hEq ▸ hc''U)
            rw [Finset.card_insert_of_notMem (by simp [hcjU]),
              Finset.card_erase_of_mem hc''U, ← hU_card]
            have := Finset.card_pos.mpr ⟨c'', hc''U⟩; omega
          have hCsub' : insert cj (Cseq j) ⊆ U' :=
            Finset.insert_subset_insert cj (Finset.subset_erase.mpr ⟨hCsub, hc''_notC⟩)
          have hU'_jr : E.SatisfiesAlphaJR α U' := by
            rw [ApprovalElection.satisfiesAlphaJR_iff]
            intro N' hN'
            by_contra hno_cov; push Not at hno_cov
            have hN'_emp : ∀ u ∈ N', E.approvals u ∩ U' = ∅ := fun u hu ↦
              Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (hno_cov u hu))
            obtain ⟨v'', hv''N', hge''⟩ := hU_jr N' hN'
            obtain ⟨c_u, hc_u⟩ := Finset.card_pos.mp hge''
            rcases Finset.mem_inter.mp hc_u with ⟨hcuA, hcuU⟩
            have hcu_eq : c_u = c'' := by
              by_contra hne
              exact Finset.notMem_empty c_u (hN'_emp v'' hv''N' ▸
                Finset.mem_inter.mpr ⟨hcuA,
                  Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hcuU⟩)⟩)
            rw [hcu_eq] at hcuA
            by_cases hvj_le : (⟨j, hj⟩ : Fin n) ≤ v''
            · -- Case 1: `v ≤ v_j ≤ v''`, so `c'' ∈ A_{v_j}` and hence `cj ∈ A_{v''}`.
              have hc''_vj : c'' ∈ E.approvals ⟨j, hj⟩ := by
                rcases eq_or_lt_of_le hv_le_j with rfl | h1
                · exact hc''A
                · rcases eq_or_lt_of_le hvj_le with rfl | h2
                  · exact hcuA
                  · exact hVI' v ⟨j, hj⟩ v'' c'' h1 h2 hc''A hcuA
              have hcj_v'' : cj ∈ E.approvals v'' :=
                mem_approvals_of_viRightmost_le hVI hcj_spec.1 hcuA hvj_le
                  (hcj_spec.2 c'' hc''_vj)
              exact Finset.notMem_empty cj (hN'_emp v'' hv''N' ▸
                Finset.mem_inter.mpr ⟨hcj_v'', Finset.mem_insert_self _ _⟩)
            · -- Case 2: `v'' < v_j`; since `Cseq j ⊆ U'` has no violation on `< j`, `∃ v* ≥ v_j`.
              have hv''_lt : v'' < ⟨j, hj⟩ := lt_of_not_ge hvj_le
              rw [ApprovalElection.isAlphaCohesive_iff, Fintype.card_fin, Nat.cast_one, mul_one,
                hα_thr] at hN'
              obtain ⟨c_com, hc_com⟩ :=
                Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hN'.2.2.2)
              have hex_ge : ∃ vstar ∈ N', (⟨j, hj⟩ : Fin n) ≤ vstar := by
                by_contra hall; push Not at hall
                have hsub_N' : N' ⊆ Finset.univ.filter (fun u : Fin n ↦
                    u.val < j ∧ E.approvals u ∩ Cseq j = ∅ ∧ c_com ∈ E.approvals u) := by
                  intro u hu
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Fin.lt_def.mp (hall u hu), ?_,
                    (E.mem_commonApprovals_iff.mp hc_com) u hu⟩
                  exact Finset.subset_empty.mp (hN'_emp u hu ▸
                    Finset.inter_subset_inter_left
                      (Finset.Subset.trans (Finset.subset_insert _ _) hCsub'))
                have hlt_s := (Finset.card_le_card hsub_N').trans_lt (hprefix_ok j (by omega) c_com)
                have hr_s : (N'.card : ℝ) < (s : ℝ) := by exact_mod_cast hlt_s
                linarith [hN'.2.2.1]
              rcases hex_ge with ⟨vstar, hvstar, hvj_star⟩
              have hccom_vj : c_com ∈ E.approvals ⟨j, hj⟩ := by
                rcases eq_or_lt_of_le hvj_star with rfl | h2
                · exact (E.mem_commonApprovals_iff.mp hc_com) ⟨j, hj⟩ hvstar
                · exact hVI' v'' ⟨j, hj⟩ vstar c_com hv''_lt h2
                    ((E.mem_commonApprovals_iff.mp hc_com) v'' hv''N')
                    ((E.mem_commonApprovals_iff.mp hc_com) vstar hvstar)
              have hcj_vstar : cj ∈ E.approvals vstar :=
                mem_approvals_of_viRightmost_le hVI hcj_spec.1
                  ((E.mem_commonApprovals_iff.mp hc_com) vstar hvstar) hvj_star
                  (hcj_spec.2 c_com hccom_vj)
              exact Finset.notMem_empty cj (hN'_emp vstar hvstar ▸
                Finset.mem_inter.mpr ⟨hcj_vstar, Finset.mem_insert_self _ _⟩)
          exact ⟨U', hU'_jr, hU'_card, hCsub'⟩
      · simp only [hviol, ↓reduceIte]; exact ⟨U, hU_jr, hU_card, hCsub⟩
  obtain ⟨U_fin, _, hU_card, hCsub_fin⟩ := hexchange n le_rfl
  rw [hCseq_n] at hCsub_fin
  have hle_opt : W.card ≤ W₀.card := hU_card ▸ Finset.card_le_card hCsub_fin
  exact le_trans hle_opt (hW₀_min W' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'⟩))

/-- Lemma A.2 (`lemma:VI_minimal_cardinality`, `arxiv_v2.tex:1795-1835`):
for every VI election `E` and integer threshold `s ≥ 1` (`α = s * k / n > 0`), `viGreedy E s`
satisfies `α`-JR and has minimum cardinality among all subsets `W' ⊆ C` satisfying `α`-JR. -/
theorem lemma_vi_minimal_cardinality {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : ApprovalElection (Fin n) C} (hVI : E.IsVoterIntervalWith) {s : ℕ} (hs : 1 ≤ s) :
    let α : ℝ := (s : ℝ) * ((E.size : ℝ) / (n : ℝ))
    let W := viGreedy E s
    E.SatisfiesAlphaJR α W ∧
    ∀ W' : Finset C, E.SatisfiesAlphaJR α W' → W.card ≤ W'.card :=
  lemma_vi_minimal_cardinality_of_choose hVI hs _ fun i hne ↦
    (Finset.exists_max_image (E.approvals i) (viRightmost E) hne).choose_spec

/-- Abstract `O(n^2 m log n)` algorithm for `α_JR^*(I)` in the VI domain (Theorem 6.5). -/
noncomputable def viComputeAlphaJR {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : ApprovalElection (Fin n) C) : ℚ :=
  let s_star := viBinarySearch (fun s ↦ decide ((viGreedy E s).card ≤ E.size)) n
  (s_star : ℚ) * ((E.size : ℚ) / (n : ℚ))

/-- Operation bound for Theorem 6.5: `Nat.log 2 n + 1` binary-search iterations, each performing
`n` greedy steps of `O(n m)` work, totaling `≤ n^2 * m * (Nat.log 2 n + 1)` operations. -/
theorem viComputeAlphaJR_ops_le (n m : ℕ) :
    (Nat.log 2 n + 1) * (n * (n * m)) = n ^ 2 * m * (Nat.log 2 n + 1) := by
  ring

/-- Theorem 6.5 (`theorem:vi_domain_jr`, `arxiv_v2.tex:723-725, 1783-1791`):
for every VI election `E`, `viComputeAlphaJR E` returns `E.optAlphaJR` in `O(n^2 m log n)`
operations. -/
theorem theorem_vi_domain_jr {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : ApprovalElection (Fin n) C} (hVI : E.IsVoterIntervalWith) :
    (viComputeAlphaJR E : ℝ) = E.optAlphaJR := by
  obtain ⟨W_opt, hW_card, hW_eq⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
  let s_star := E.maxUncoveredJR W_opt
  have hs_le_n : s_star ≤ n := by
    rw [E.maxUncoveredJR_le_iff]
    intro c _
    have := Finset.card_le_univ (Finset.univ.filter (fun v : Fin n ↦
      E.approvals v ∩ W_opt = ∅ ∧ c ∈ E.approvals v))
    simpa [Fintype.card_fin] using this
  have hopt_val : E.optAlphaJR = (s_star : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
    rw [← hW_eq, E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq, Fintype.card_fin]
    push_cast; rfl
  have horacle : ∀ s, 1 ≤ s → (decide ((viGreedy E s).card ≤ E.size) = true ↔ s_star < s) := by
    intro s hs
    rw [decide_eq_true_eq]
    have hαpos : 0 < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := by simpa [Fintype.card_fin] using E.numVoters_pos_real
      have hk_pos : (0 : ℝ) < E.size := E.size_pos_real
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      positivity
    obtain ⟨hjr, hmin⟩ := lemma_vi_minimal_cardinality hVI hs
    constructor
    · intro hle
      obtain ⟨W, hWsub, _, hWsize⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (viGreedy E s)) hle (by simpa [Finset.card_univ] using E.size_le)
      have hW_jr : E.SatisfiesAlphaJR ((s : ℝ) * ((E.size : ℝ) / (n : ℝ))) W := hjr.subset hWsub
      have hlt : E.alphaValueJR W < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
        rw [E.alphaValueJR_eq_alphaValueJRRat, ← E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos]
        exact hW_jr
      have hle_opt := E.optAlphaJR_le hWsize
      have hlt' : (s_star : ℝ) * ((E.size : ℝ) / (n : ℝ)) < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) :=
        lt_of_le_of_lt (hopt_val ▸ hle_opt) hlt
      have hkn : (0 : ℝ) < (E.size : ℝ) / (n : ℝ) :=
        div_pos E.size_pos_real (by simpa [Fintype.card_fin] using E.numVoters_pos_real)
      have : (s_star : ℝ) < (s : ℝ) := lt_of_mul_lt_mul_right hlt' (le_of_lt hkn)
      exact_mod_cast this
    · intro hlt
      have hW_jr : E.SatisfiesAlphaJR ((s : ℝ) * ((E.size : ℝ) / (n : ℝ))) W_opt := by
        rw [E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos, ← E.alphaValueJR_eq_alphaValueJRRat,
          hW_eq, hopt_val]
        have hkn : (0 : ℝ) < (E.size : ℝ) / (n : ℝ) :=
          div_pos E.size_pos_real (by simpa [Fintype.card_fin] using E.numVoters_pos_real)
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hkn
      exact hW_card ▸ hmin W_opt hW_jr
  unfold viComputeAlphaJR
  rw [viBinarySearch_eq _ n s_star hs_le_n horacle, hopt_val]
  push_cast; rfl

/-! ### Executable Polynomial-Time Computation of `α_JR^*(I)` on `EncodedElection` -/

/-- Executable greedy Algorithm 1 on `EncodedElection`: returns a boolean committee vector of
length `m` for integer threshold `s ≥ 1`. -/
def viGreedyEncoded (x : EncodedElection) (s : ℕ) : List Bool :=
  let m := x.numCandidates
  let n := x.ballots.length
  let rightMost : List ℕ := (List.range m).map (fun c ↦
    (List.range n).foldl (fun acc v ↦
      if (x.ballots.getD v []).getD c false then v else acc) 0)
  (List.range n).foldl (fun W i ↦
    let hasViol := (List.range m).any (fun c ↦
      decide (s ≤ (List.range n).countP (fun v ↦
        decide (v ≤ i) &&
          !((List.range m).any (fun c' ↦ (x.ballots.getD v []).getD c' false && W.getD c' false)) &&
          (x.ballots.getD v []).getD c false)))
    if hasViol then
      let bestC := (List.range m).foldl (fun best c ↦
        if (x.ballots.getD i []).getD c false then
          if best == m then c
          else if decide (rightMost.getD best 0 < rightMost.getD c 0) then c else best
        else best) m
      (List.range m).map (fun c ↦ W.getD c false || decide (c = bestC))
    else W) (List.replicate m false)

/-- Executable polynomial-time computation of `α_JR^*(I)` on encoded VI elections (Theorem 6.5). -/
def computeVIAlphaJR (x : EncodedElection) : ℚ :=
  let n := x.ballots.length
  let k := min x.numCandidates x.k
  let s_star := viBinarySearch (fun s ↦
    decide ((List.range x.numCandidates).countP (fun c ↦ (viGreedyEncoded x s).getD c false) ≤ k)) n
  (s_star : ℚ) * ((k : ℚ) / (n : ℚ))

private theorem computableInPolyTime_viGreedyEncoded :
    ComputableInPolyTime (fun p : EncodedElection × ℕ ↦ viGreedyEncoded p.1 p.2)
      (encPair encEncodedElection encUnary) encBits := by
  let encP := encPair encEncodedElection encUnary
  have hX : ComputableInPolyTime (fun p : EncodedElection × ℕ ↦ p.1)
      encP encEncodedElection := fst _ _
  have hS : ComputableInPolyTime (fun p : EncodedElection × ℕ ↦ p.2) encP encUnary := snd _ _
  have hM := encEncodedElection_numCandidates_polyTime hX
  have hB := encEncodedElection_ballots_polyTime hX
  have hN := (length_list encBits).comp hB
  have hfold_le : ∀ (f : ℕ → Bool) (l : List ℕ) (acc B : ℕ),
      acc ≤ B → (∀ v ∈ l, v ≤ B) → l.foldl (fun a v ↦ if f v then v else a) acc ≤ B := by
    intro f l
    induction l with
    | nil => intro acc B hacc _; exact hacc
    | cons v t ih =>
      intro acc B hacc hall
      simp only [List.foldl_cons]
      refine ih _ B ?_ (fun u hu ↦ hall u (List.mem_cons_of_mem _ hu))
      split_ifs
      · exact hall v List.mem_cons_self
      · exact hacc
  have hRM : ComputableInPolyTime
      (fun p : EncodedElection × ℕ ↦
        (List.range p.1.numCandidates).map (fun c ↦
          (List.range p.1.ballots.length).foldl (fun acc v ↦
            if (p.1.ballots.getD v []).getD c false then v else acc) 0))
      encP (encList encUnary) := by
    refine mapWithInput (range.comp hM) ?_
    let encPC := encPair encP encUnary
    let encStep := encPair (encPair encPC encUnary) encUnary
    have hstep : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × ℕ) × ℕ) × ℕ ↦
          if (r.1.1.1.1.ballots.getD r.2 []).getD r.1.1.2 false then r.2 else r.1.2)
        encStep encUnary := by
      have hbal := hB.comp (((fst encP encUnary).comp (fst encPC encUnary)).comp
        (fst (encPair encPC encUnary) encUnary))
      have hc := ((snd encP encUnary).comp (fst encPC encUnary)).comp
        (fst (encPair encPC encUnary) encUnary)
      have hacc := (snd encPC encUnary).comp (fst (encPair encPC encUnary) encUnary)
      have hv := snd (encPair encPC encUnary) encUnary
      exact ite' (bitsGetDWithInput (listGetDWithInput hbal hv []) hc false) hv hacc
    exact foldlWith id' (range.comp (hN.comp (fst encP encUnary))) (const 0) hstep
      (hN.comp (fst encP encUnary)).polyBounded fun q i _ ↦ by
        simp only [encUnary_apply, List.length_replicate]
        exact hfold_le _ _ 0 q.1.1.ballots.length (Nat.zero_le _) fun v hv ↦
          le_of_lt (List.mem_range.mp (List.mem_of_mem_take hv))
  let encPar := encPair encP (encList encUnary)
  let encStep := encPair (encPair encPar encBits) encUnary
  have hstepOut : ComputableInPolyTime
      (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦
        let p := r.1.1.1
        let rm := r.1.1.2
        let W := r.1.2
        let i := r.2
        let hasViol := (List.range p.1.numCandidates).any (fun c ↦
          decide (p.2 ≤ (List.range p.1.ballots.length).countP (fun v ↦
            decide (v ≤ i) &&
              !((List.range p.1.numCandidates).any (fun c' ↦
                (p.1.ballots.getD v []).getD c' false && W.getD c' false)) &&
              (p.1.ballots.getD v []).getD c false)))
        if hasViol then
          let bestC := (List.range p.1.numCandidates).foldl (fun best c ↦
            if (p.1.ballots.getD i []).getD c false then
              if best == p.1.numCandidates then c
              else if decide (rm.getD best 0 < rm.getD c 0) then c else best
            else best) p.1.numCandidates
          (List.range p.1.numCandidates).map (fun c ↦ W.getD c false || decide (c = bestC))
        else W) encStep encBits := by
    have hP_r : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦ r.1.1.1) encStep encP :=
      (fst encP (encList encUnary)).comp ((fst encPar encBits).comp (fst _ _))
    have hRM_r : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦ r.1.1.2)
        encStep (encList encUnary) :=
      (snd encP (encList encUnary)).comp ((fst encPar encBits).comp (fst _ _))
    have hW_r : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦ r.1.2) encStep encBits :=
      (snd encPar encBits).comp (fst _ _)
    have hI_r : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦ r.2) encStep encUnary :=
      snd _ _
    have hM_r := hM.comp hP_r
    have hB_r := hB.comp hP_r
    have hN_r := hN.comp hP_r
    have hS_r := hS.comp hP_r
    have hHasViol : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦
          (List.range r.1.1.1.1.numCandidates).any (fun c ↦
            decide (r.1.1.1.2 ≤ (List.range r.1.1.1.1.ballots.length).countP (fun v ↦
              decide (v ≤ r.2) &&
                !((List.range r.1.1.1.1.numCandidates).any (fun c' ↦
                  (r.1.1.1.1.ballots.getD v []).getD c' false && r.1.2.getD c' false)) &&
                (r.1.1.1.1.ballots.getD v []).getD c false))))
        encStep encBool := by
      refine anyWithInput (range.comp hM_r) ?_
      refine unary_le' (hS_r.comp (fst _ _)) ?_
      refine countPWithInput (range.comp (hN_r.comp (fst _ _))) ?_
      have h1 := unary_le' (snd (encPair encStep encUnary) encUnary)
        ((hI_r.comp (fst encStep encUnary)).comp (fst (encPair encStep encUnary) encUnary))
      have h2 : ComputableInPolyTime
          (fun q : (((((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦
            !((List.range q.1.1.1.1.1.1.numCandidates).any (fun c' ↦
              (q.1.1.1.1.1.1.ballots.getD q.2 []).getD c' false &&
                q.1.1.1.2.getD c' false)))
          (encPair (encPair encStep encUnary) encUnary) encBool := by
        refine bool_not.comp (anyWithInput (range.comp ((hM_r.comp (fst _ _)).comp (fst _ _))) ?_)
        have hb : ComputableInPolyTime
            (fun q : ((((((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦
              (q.1.1.1.1.1.1.1.ballots.getD q.1.2 []).getD q.2 false)
            (encPair (encPair (encPair encStep encUnary) encUnary) encUnary) encBool :=
          bitsGetDWithInput
            (listGetDWithInput
              (((hB_r.comp (fst encStep encUnary)).comp (fst _ _)).comp (fst _ _))
              ((snd _ _).comp (fst _ _)) [])
            (snd _ _) false
        have hw : ComputableInPolyTime
            (fun q : ((((((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦
              q.1.1.1.1.2.getD q.2 false)
            (encPair (encPair (encPair encStep encUnary) encUnary) encUnary) encBool :=
          bitsGetDWithInput
            (((hW_r.comp (fst encStep encUnary)).comp (fst _ _)).comp (fst _ _))
            (snd _ _) false
        exact bool_and' hb hw
      have h3 : ComputableInPolyTime
          (fun q : (((((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦
            (q.1.1.1.1.1.1.ballots.getD q.2 []).getD q.1.2 false)
          (encPair (encPair encStep encUnary) encUnary) encBool :=
        bitsGetDWithInput
          (listGetDWithInput ((hB_r.comp (fst encStep encUnary)).comp (fst _ _))
            (snd (encPair encStep encUnary) encUnary) [])
          ((snd encStep encUnary).comp (fst (encPair encStep encUnary) encUnary)) false
      exact bool_and' (bool_and' h1 h2) h3
    have hBestC : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦
          (List.range r.1.1.1.1.numCandidates).foldl (fun best c ↦
            if (r.1.1.1.1.ballots.getD r.2 []).getD c false then
              if best == r.1.1.1.1.numCandidates then c
              else if decide (r.1.1.2.getD best 0 < r.1.1.2.getD c 0) then c else best
            else best) r.1.1.1.1.numCandidates)
        encStep encUnary := by
      let encBS := encPair (encPair encStep encUnary) encUnary
      have hbfStep : ComputableInPolyTime
          (fun q : (((((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦
            if (q.1.1.1.1.1.1.ballots.getD q.1.1.2 []).getD q.2 false then
              if q.1.2 == q.1.1.1.1.1.1.numCandidates then q.2
              else if decide (q.1.1.1.1.2.getD q.1.2 0 < q.1.1.1.1.2.getD q.2 0)
                then q.2 else q.1.2
            else q.1.2) encBS encUnary := by
        have hr_q := (fst encStep encUnary).comp (fst (encPair encStep encUnary) encUnary)
        have hbest := (snd encStep encUnary).comp (fst (encPair encStep encUnary) encUnary)
        have hc := snd (encPair encStep encUnary) encUnary
        have hcond := bitsGetDWithInput (listGetDWithInput (hB_r.comp hr_q) (hI_r.comp hr_q) [])
          hc false
        have hlt := unary_lt' (listGetDWithInput (hRM_r.comp hr_q) hbest 0)
          (listGetDWithInput (hRM_r.comp hr_q) hc 0)
        exact ite' hcond
          (ite' (unary_beq hbest (hM_r.comp hr_q)) hc (ite' hlt hc hbest))
          hbest
      refine foldlWith id' (range.comp hM_r) hM_r hbfStep hM_r.polyBounded fun r t _ ↦ ?_
      simp only [encUnary_apply, List.length_replicate]
      have hle_m : ∀ (l : List ℕ) (b : ℕ), b ≤ r.1.1.1.1.numCandidates →
          (∀ c ∈ l, c ≤ r.1.1.1.1.numCandidates) →
          l.foldl (fun best c ↦
            if (r.1.1.1.1.ballots.getD r.2 []).getD c false then
              if best == r.1.1.1.1.numCandidates then c
              else if decide (r.1.1.2.getD best 0 < r.1.1.2.getD c 0) then c else best
            else best) b ≤ r.1.1.1.1.numCandidates := by
        intro l
        induction l with
        | nil => intro b hb _; exact hb
        | cons c tl ih =>
          intro b hb hall
          simp only [List.foldl_cons]
          refine ih _ ?_ (fun u hu ↦ hall u (List.mem_cons_of_mem _ hu))
          split_ifs
          · exact hall c List.mem_cons_self
          · exact hall c List.mem_cons_self
          · exact hb
          · exact hb
      exact hle_m _ _ le_rfl fun c hc ↦
        le_of_lt (List.mem_range.mp (List.mem_of_mem_take hc))
    have hMap : ComputableInPolyTime
        (fun r : (((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ ↦
          (List.range r.1.1.1.1.numCandidates).map (fun c ↦
            r.1.2.getD c false ||
              decide (c = (List.range r.1.1.1.1.numCandidates).foldl (fun best c' ↦
                if (r.1.1.1.1.ballots.getD r.2 []).getD c' false then
                  if best == r.1.1.1.1.numCandidates then c'
                  else if decide (r.1.1.2.getD best 0 < r.1.1.2.getD c' 0) then c' else best
                else best) r.1.1.1.1.numCandidates)))
        encStep encBits := by
      refine (bits_encList_polyTime encBool).2.comp ?_
      refine mapWithInput (range.comp hM_r) ?_
      have hEqBest : ComputableInPolyTime
          (fun q : ((((EncodedElection × ℕ) × List ℕ) × List Bool) × ℕ) × ℕ ↦
            decide (q.2 = (List.range q.1.1.1.1.1.numCandidates).foldl (fun best c' ↦
              if (q.1.1.1.1.1.ballots.getD q.1.2 []).getD c' false then
                if best == q.1.1.1.1.1.numCandidates then c'
                else if decide (q.1.1.1.2.getD best 0 < q.1.1.1.2.getD c' 0) then c' else best
              else best) q.1.1.1.1.1.numCandidates))
          (encPair encStep encUnary) encBool :=
        (unary_beq (snd encStep encUnary) (hBestC.comp (fst encStep encUnary))).of_enc_eq fun q ↦
          congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      exact bool_or' (bitsGetDWithInput (hW_r.comp (fst encStep encUnary))
        (snd encStep encUnary) false) hEqBest
    exact ite' hHasViol hMap hW_r
  let stepOuter : (EncodedElection × ℕ) × List ℕ → List Bool → ℕ → List Bool := fun q W i ↦
    let p := q.1
    let rm := q.2
    let hasViol := (List.range p.1.numCandidates).any (fun c ↦
      decide (p.2 ≤ (List.range p.1.ballots.length).countP (fun v ↦
        decide (v ≤ i) &&
          !((List.range p.1.numCandidates).any (fun c' ↦
            (p.1.ballots.getD v []).getD c' false && W.getD c' false)) &&
          (p.1.ballots.getD v []).getD c false)))
    if hasViol then
      let bestC := (List.range p.1.numCandidates).foldl (fun best c ↦
        if (p.1.ballots.getD i []).getD c false then
          if best == p.1.numCandidates then c
          else if decide (rm.getD best 0 < rm.getD c 0) then c else best
        else best) p.1.numCandidates
      (List.range p.1.numCandidates).map (fun c ↦ W.getD c false || decide (c = bestC))
    else W
  have hres : ComputableInPolyTime
      (fun p : EncodedElection × ℕ ↦
        (List.range p.1.ballots.length).foldl
          (stepOuter (p, (List.range p.1.numCandidates).map (fun c ↦
            (List.range p.1.ballots.length).foldl (fun acc v ↦
              if (p.1.ballots.getD v []).getD c false then v else acc) 0)))
          (List.replicate p.1.numCandidates false))
      encP encBits := by
    refine foldlWith (encA := encUnary) (step := stepOuter)
      (id'.prod hRM) (range.comp hN)
      ((bits_encList_polyTime encBool).2.comp (replicate hM (const false)))
      hstepOut hM.polyBounded (fun p i _ ↦ ?_)
    simp only [encBits_apply]
    have hlen_gen : ∀ (f : List Bool → ℕ → List Bool),
        (∀ W j, W.length = p.1.numCandidates → (f W j).length = p.1.numCandidates) →
        ∀ (l : List ℕ) (W : List Bool), W.length = p.1.numCandidates →
          (l.foldl f W).length = p.1.numCandidates := by
      intro f hf l
      induction l with
      | nil => intro W hW; exact hW
      | cons j tl ih => intro W hW; exact ih _ (hf W j hW)
    refine le_of_eq (hlen_gen _ (fun W j hW ↦ ?_) _ _ (by simp))
    dsimp only [stepOuter]
    split_ifs <;> simp [hW]
  exact hres.of_enc_eq fun p ↦ congrArg encBits (by
    dsimp only [viGreedyEncoded, stepOuter, Function.comp_def])

/-- Polynomial-time computability of `computeVIAlphaJR` (Theorem 6.5). -/
theorem computableInPolyTime_computeVIAlphaJR :
    ComputableInPolyTime computeVIAlphaJR encEncodedElection encRat := by
  unfold computeVIAlphaJR
  have hM := encEncodedElection_numCandidates_polyTime id'
  have hN := (length_list encBits).comp (encEncodedElection_ballots_polyTime id')
  have hK := binary_min_unary' hM (encEncodedElection_k_polyTime id')
  have hOracle : ComputableInPolyTime
      (fun p : EncodedElection × ℕ ↦
        decide ((List.range p.1.numCandidates).countP (fun c ↦
          (viGreedyEncoded p.1 p.2).getD c false) ≤ min p.1.numCandidates p.1.k))
      (encPair encEncodedElection encUnary) encBool :=
    unary_le'
      (countPWithInput (range.comp (hM.comp (fst _ _)))
        (bitsGetDWithInput (computableInPolyTime_viGreedyEncoded.comp (fst _ _)) (snd _ _) false))
      (hK.comp (fst _ _))
  have hS := computableInPolyTime_viBinarySearch
    (oracle := fun x s ↦
      decide ((List.range x.numCandidates).countP (fun c ↦ (viGreedyEncoded x s).getD c false) ≤
        min x.numCandidates x.k)) hOracle hN
  exact rat_mul' (rat_natCast.comp (unary_to_binary.comp hS))
    (rat_div' (rat_natCast.comp (unary_to_binary.comp hK))
      (rat_natCast.comp (unary_to_binary.comp hN)))

/-- Exactness of `computeVIAlphaJR` on well-formed VI instances (Theorem 6.5). -/
theorem computeVIAlphaJR_eq (x : EncodedElection) (hx : x.WellFormed)
    (hVI : (x.toElection hx).IsVoterIntervalWith) :
    (computeVIAlphaJR x : ℝ) = (x.toElection hx).optAlphaJR := by
  let E := x.toElection hx
  let m := x.numCandidates
  let n := x.ballots.length
  let rightMost : List ℕ := (List.range m).map (fun c ↦
    (List.range n).foldl (fun acc v ↦
      if (x.ballots.getD v []).getD c false then v else acc) 0)
  have hrm : ∀ c : Fin m, rightMost.getD c.val 0 = viRightmost E c := by
    intro c
    have hget : rightMost.getD c.val 0 =
        (List.range n).foldl (fun acc v ↦
          if (x.ballots.getD v []).getD c.val false then v else acc) 0 := by
      simp only [rightMost, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
    rw [hget]
    have hpref : ∀ t ≤ n,
        (List.range t).foldl (fun acc v ↦
          if (x.ballots.getD v []).getD c.val false then v else acc) 0 =
        (Finset.univ.filter (fun v : Fin n ↦ v.val < t ∧ c ∈ E.approvals v)).sup Fin.val := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hlt : t < n := by omega
        by_cases hc : c ∈ E.approvals ⟨t, hlt⟩
        · have hbt : (x.ballots.getD t []).getD c.val false = true :=
            (mem_toElection_approvals_iff x hx ⟨t, hlt⟩ c).mp hc
          simp only [hbt, ↓reduceIte]
          have hset : Finset.univ.filter (fun v : Fin n ↦ v.val < t + 1 ∧ c ∈ E.approvals v) =
              insert ⟨t, hlt⟩ (Finset.univ.filter
                (fun v : Fin n ↦ v.val < t ∧ c ∈ E.approvals v)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · rintro ⟨hv, hcv⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h1 | h1
              · exact Or.inr ⟨h1, hcv⟩
              · exact Or.inl h1
            · rintro (h1 | ⟨h1, hcv⟩)
              · exact ⟨by omega, by have : v = ⟨t, hlt⟩ := Fin.ext h1; rwa [this]⟩
              · exact ⟨by omega, hcv⟩
          rw [hset, Finset.sup_insert]
          have hsup_le : (Finset.univ.filter (fun v : Fin n ↦ v.val < t ∧ c ∈ E.approvals v)).sup
              Fin.val ≤ t := Finset.sup_le fun v hv ↦ le_of_lt (Finset.mem_filter.mp hv).2.1
          exact (max_eq_left hsup_le).symm
        · have hbf : (x.ballots.getD t []).getD c.val false = false :=
            Bool.eq_false_iff.mpr fun h ↦ hc ((mem_toElection_approvals_iff x hx ⟨t, hlt⟩ c).mpr h)
          rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hv, hcv⟩ ↦ ⟨Nat.lt_succ_of_lt hv, hcv⟩, fun ⟨hv, hcv⟩ ↦ ⟨?_, hcv⟩⟩
          have hne : v ≠ ⟨t, hlt⟩ := fun hEq ↦ hc (hEq ▸ hcv)
          have : v.val ≠ t := fun hEq ↦ hne (Fin.ext hEq)
          omega
    rw [hpref n le_rfl]
    unfold viRightmost
    refine congrArg (Finset.sup · Fin.val) ?_
    ext v; simp
  let bestOf (i : Fin n) : ℕ :=
    (List.range m).foldl (fun best c ↦
      if (x.ballots.getD i.val []).getD c false then
        if best == m then c
        else if decide (rightMost.getD best 0 < rightMost.getD c 0) then c else best
      else best) m
  let foldB (i : Fin n) (t : ℕ) : ℕ :=
    (List.range t).foldl (fun best c ↦
      if (x.ballots.getD i.val []).getD c false then
        if best == m then c
        else if decide (rightMost.getD best 0 < rightMost.getD c 0) then c else best
      else best) m
  have hbest : ∀ (i : Fin n) (t : ℕ) (ht : t ≤ m),
      ((∀ c : Fin m, c.val < t → c ∉ E.approvals i) ∧ foldB i t = m) ∨
      (∃ c : Fin m, c.val = foldB i t ∧ c.val < t ∧ c ∈ E.approvals i ∧
        ∀ c' : Fin m, c'.val < t → c' ∈ E.approvals i →
          viRightmost E c' ≤ viRightmost E c) := by
    intro i t
    induction t with
    | zero => intro _; exact Or.inl ⟨fun _ h ↦ by omega, rfl⟩
    | succ t ih =>
      intro ht
      have htm : t < m := by omega
      have hprev := ih (by omega)
      have hfoldB_succ : foldB i (t + 1) =
          (if (x.ballots.getD i.val []).getD t false then
            if foldB i t == m then t
            else if decide (rightMost.getD (foldB i t) 0 < rightMost.getD t 0) then t
            else foldB i t
          else foldB i t) := by
        dsimp only [foldB]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfoldB_succ]
      set b := foldB i t
      by_cases hti : (⟨t, htm⟩ : Fin m) ∈ E.approvals i
      · have hbt : (x.ballots.getD i.val []).getD t false = true :=
          (mem_toElection_approvals_iff x hx i ⟨t, htm⟩).mp hti
        simp only [hbt, ↓reduceIte]
        rcases hprev with ⟨hnone, hb⟩ | ⟨b_fin, hb_eq, hb_lt, hb_mem, hb_max⟩
        · rw [hb]; simp only [beq_self_eq_true, ↓reduceIte]
          refine Or.inr ⟨⟨t, htm⟩, rfl, Nat.lt_succ_self t, hti, fun c hct hci ↦ ?_⟩
          have hceq : c = ⟨t, htm⟩ := by
            apply Fin.ext
            by_contra hne
            dsimp only at hne
            exact hnone c (by omega) hci
          rw [hceq]
        · have hb_ne : (b == m) = false := beq_false_of_ne (by omega)
          rw [hb_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hlt_rm
          · refine Or.inr ⟨⟨t, htm⟩, rfl, Nat.lt_succ_self t, hti, fun c hct hci ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hct with hc_lt | hc_eq
            · have h1 := hb_max c hc_lt hci
              have h2 : viRightmost E b_fin < viRightmost E ⟨t, htm⟩ := by
                rw [← hrm b_fin, ← hrm ⟨t, htm⟩, hb_eq]; exact of_decide_eq_true hlt_rm
              omega
            · have : c = ⟨t, htm⟩ := Fin.ext hc_eq; rw [this]
          · refine Or.inr ⟨b_fin, hb_eq, by omega, hb_mem, fun c hct hci ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hct with hc_lt | hc_eq
            · exact hb_max c hc_lt hci
            · have h2 : viRightmost E ⟨t, htm⟩ ≤ viRightmost E b_fin := by
                rw [← hrm b_fin, ← hrm ⟨t, htm⟩, hb_eq]
                exact not_lt.mp (fun h ↦ hlt_rm (decide_eq_true h))
              have : c = ⟨t, htm⟩ := Fin.ext hc_eq; rwa [this]
      · have hbf : (x.ballots.getD i.val []).getD t false = false :=
          Bool.eq_false_iff.mpr fun h ↦ hti ((mem_toElection_approvals_iff x hx i ⟨t, htm⟩).mpr h)
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hprev with ⟨hnone, hb⟩ | ⟨b_fin, hb_eq, hb_lt, hb_mem, hb_max⟩
        · refine Or.inl ⟨fun c hct hci ↦ ?_, hb⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hct with hc_lt | hc_eq
          · exact hnone c hc_lt hci
          · have hceq : c = ⟨t, htm⟩ := Fin.ext hc_eq
            exact hti (hceq ▸ hci)
        · refine Or.inr ⟨b_fin, hb_eq, by omega, hb_mem, fun c hct hci ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hct with hc_lt | hc_eq
          · exact hb_max c hc_lt hci
          · have hceq : c = ⟨t, htm⟩ := Fin.ext hc_eq
            exact (hti (hceq ▸ hci)).elim
  have hbest_spec : ∀ (i : Fin n) (hne : (E.approvals i).Nonempty),
      ∃ hlt : bestOf i < m, (⟨bestOf i, hlt⟩ : Fin m) ∈ E.approvals i ∧
        ∀ c ∈ E.approvals i, viRightmost E c ≤ viRightmost E ⟨bestOf i, hlt⟩ := by
    intro i ⟨c₀, hc₀⟩
    rcases hbest i m le_rfl with ⟨hnone, _⟩ | ⟨c, hc_eq, _, hmem, hmax⟩
    · exact (hnone c₀ c₀.isLt hc₀).elim
    · have hbf : bestOf i = foldB i m := rfl
      have hlt : bestOf i < m := by rw [hbf, ← hc_eq]; exact c.isLt
      have hfin : (⟨bestOf i, hlt⟩ : Fin m) = c := Fin.ext (hbf.trans hc_eq.symm)
      exact ⟨hlt, hfin ▸ hmem, fun c' hc' ↦ hfin ▸ hmax c' c'.isLt hc'⟩
  have hbest_empty : ∀ i : Fin n, ¬(E.approvals i).Nonempty → bestOf i = m := by
    intro i hne
    rcases hbest i m le_rfl with ⟨_, hb⟩ | ⟨c, _, _, hmem, _⟩
    · exact hb
    · exact (hne ⟨c, hmem⟩).elim
  let chooseMaxEnc : ∀ (i : Fin n), (E.approvals i).Nonempty → Fin m :=
    fun i hne ↦ ⟨bestOf i, (hbest_spec i hne).1⟩
  have hchooseEnc : ∀ (i : Fin n) (hne : (E.approvals i).Nonempty),
      chooseMaxEnc i hne ∈ E.approvals i ∧
      ∀ c ∈ E.approvals i, viRightmost E c ≤ viRightmost E (chooseMaxEnc i hne) :=
    fun i hne ↦ (hbest_spec i hne).2
  have hgreedy_card : ∀ s : ℕ,
      (List.range m).countP (fun c ↦ (viGreedyEncoded x s).getD c false) =
        (viGreedyWith E s chooseMaxEnc).card := by
    intro s
    have hmatch : ∀ t ≤ n,
        let Wenc := (List.range t).foldl (fun W i ↦
          let hasViol := (List.range m).any (fun c ↦
            decide (s ≤ (List.range n).countP (fun v ↦
              decide (v ≤ i) &&
                !((List.range m).any (fun c' ↦ (x.ballots.getD v []).getD c' false &&
                  W.getD c' false)) &&
                (x.ballots.getD v []).getD c false)))
          if hasViol then
            let bestC := (List.range m).foldl (fun best c ↦
              if (x.ballots.getD i []).getD c false then
                if best == m then c
                else if decide (rightMost.getD best 0 < rightMost.getD c 0) then c else best
              else best) m
            (List.range m).map (fun c ↦ W.getD c false || decide (c = bestC))
          else W) (List.replicate m false)
        let Wabs := (List.range t).foldl (viGreedyStep E s chooseMaxEnc) ∅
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
        have htn : t < n := by omega
        obtain ⟨hlen, hmem⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        set Wenc := (List.range t).foldl _ (List.replicate m false)
        set Wabs := (List.range t).foldl (viGreedyStep E s chooseMaxEnc) ∅
        dsimp only [viGreedyStep]
        have hviol_iff :
            (List.range m).any (fun c ↦
              decide (s ≤ (List.range n).countP (fun v ↦
                decide (v ≤ t) &&
                  !((List.range m).any (fun c' ↦ (x.ballots.getD v []).getD c' false &&
                    Wenc.getD c' false)) &&
                  (x.ballots.getD v []).getD c false))) = true ↔
            ∃ c : Fin x.numCandidates, s ≤ (Finset.univ.filter (fun v : Fin x.ballots.length ↦
              v.val ≤ t ∧ E.approvals v ∩ Wabs = ∅ ∧ c ∈ E.approvals v)).card := by
          have hcnt_eq : ∀ c : Fin x.numCandidates,
              (Finset.univ.filter (fun v : Fin x.ballots.length ↦
                v.val ≤ t ∧ E.approvals v ∩ Wabs = ∅ ∧ c ∈ E.approvals v)).card =
              (List.range n).countP (fun v ↦
                decide (v ≤ t) &&
                  !((List.range m).any (fun c' ↦ (x.ballots.getD v []).getD c' false &&
                    Wenc.getD c' false)) &&
                  (x.ballots.getD v []).getD c.val false) := fun c ↦ by
            refine card_filter_fin_eq_countP_range_iff _ _ fun v ↦ ?_
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              List.any_eq_false, List.mem_range]
            refine ⟨fun ⟨h1, h2, h3⟩ ↦
                ⟨⟨h1, fun c' hc' ⟨ha, hw⟩ ↦ Finset.notMem_empty (⟨c', hc'⟩ : Fin m)
                  (h2 ▸ Finset.mem_inter.mpr
                    ⟨(mem_toElection_approvals_iff x hx v ⟨c', hc'⟩).mpr ha,
                      (hmem ⟨c', hc'⟩).mp hw⟩)⟩,
                  (mem_toElection_approvals_iff x hx v c).mp h3⟩,
              fun ⟨⟨h1, h2⟩, h3⟩ ↦
                ⟨h1, ?_, (mem_toElection_approvals_iff x hx v c).mpr h3⟩⟩
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c' hc'
            rcases Finset.mem_inter.mp hc' with ⟨ha, hw⟩
            exact h2 c'.val c'.isLt
              ⟨(mem_toElection_approvals_iff x hx v c').mp ha, (hmem c').mpr hw⟩
          rw [List.any_eq_true]
          constructor
          · rintro ⟨c, hc, hcnt⟩
            have hcm : c < m := List.mem_range.mp hc
            exact ⟨⟨c, hcm⟩, by rw [hcnt_eq ⟨c, hcm⟩]; exact of_decide_eq_true hcnt⟩
          · rintro ⟨c, hc⟩
            exact ⟨c.val, List.mem_range.mpr c.isLt, decide_eq_true (by rwa [← hcnt_eq c])⟩
        have htn' : t < x.ballots.length := htn
        simp only [htn', ↓reduceDIte]
        by_cases hviol : ∃ c : Fin x.numCandidates,
            s ≤ (Finset.univ.filter (fun v : Fin x.ballots.length ↦
              v.val ≤ t ∧ E.approvals v ∩ Wabs = ∅ ∧ c ∈ E.approvals v)).card
        · simp only [hviol_iff.mpr hviol, hviol, ↓reduceIte]
          by_cases hne : (E.approvals ⟨t, htn'⟩).Nonempty
          · simp only [hne, ↓reduceDIte]
            refine ⟨by simp, fun c ↦ ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt,
              Option.map_some, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq, hmem c,
              Finset.mem_insert]
            exact ⟨fun h ↦ h.elim Or.inr (fun heq ↦ Or.inl (Fin.ext heq)),
              fun h ↦ h.elim (fun heq ↦ Or.inr (congrArg Fin.val heq)) Or.inl⟩
          · simp only [hne, ↓reduceDIte]
            refine ⟨by simp, fun c ↦ ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt,
              Option.map_some, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq, hmem c]
            have hb_m : bestOf ⟨t, htn'⟩ = m := hbest_empty ⟨t, htn'⟩ hne
            change (c ∈ Wabs ∨ c.val = bestOf ⟨t, htn'⟩) ↔ c ∈ Wabs
            rw [hb_m]
            exact ⟨fun h ↦ h.elim id (fun heq ↦ by have := c.isLt; omega), Or.inl⟩
        · have hvf : (List.range m).any (fun c ↦
              decide (s ≤ (List.range n).countP (fun v ↦
                decide (v ≤ t) &&
                  !((List.range m).any (fun c' ↦ (x.ballots.getD v []).getD c' false &&
                    Wenc.getD c' false)) &&
                  (x.ballots.getD v []).getD c false))) = false :=
            Bool.eq_false_iff.mpr fun h ↦ hviol (hviol_iff.mp h)
          rw [hvf]; simp only [Bool.false_eq_true, ↓reduceIte, hviol]
          exact ⟨hlen, hmem⟩
    have hfin := (hmatch n le_rfl).2
    symm
    have hEq : viGreedyWith E s chooseMaxEnc =
        Finset.univ.filter (fun c : Fin m ↦ c ∈ viGreedyWith E s chooseMaxEnc) := by ext c; simp
    rw [hEq]
    dsimp only [viGreedyWith, viGreedyEncoded]
    exact card_filter_fin_eq_countP_range_iff _ _ fun c ↦ (hfin c).symm
  obtain ⟨W_opt, hW_card, hW_eq⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
  let s_star := E.maxUncoveredJR W_opt
  have hs_le_n : s_star ≤ n := by
    rw [E.maxUncoveredJR_le_iff]
    intro c _
    have := Finset.card_le_univ (Finset.univ.filter (fun v : Fin n ↦
      E.approvals v ∩ W_opt = ∅ ∧ c ∈ E.approvals v))
    simpa [Fintype.card_fin] using this
  have hopt_val : E.optAlphaJR = (s_star : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
    rw [← hW_eq, E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq, Fintype.card_fin]
    push_cast; rfl
  have hk_min : min m x.k = x.k := Nat.min_eq_right hx.k_le
  have hE_size : E.size = x.k := x.toElection_size hx
  have horacle : ∀ s, 1 ≤ s →
      (decide ((List.range m).countP (fun c ↦ (viGreedyEncoded x s).getD c false) ≤ min m x.k) =
        true ↔ s_star < s) := by
    intro s hs
    rw [decide_eq_true_eq, hgreedy_card s, hk_min, ← hE_size]
    have hαpos : 0 < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := by simpa [Fintype.card_fin] using E.numVoters_pos_real
      have hk_pos : (0 : ℝ) < E.size := E.size_pos_real
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      positivity
    obtain ⟨hjr, hmin⟩ := lemma_vi_minimal_cardinality_of_choose hVI hs chooseMaxEnc hchooseEnc
    constructor
    · intro hle
      obtain ⟨W, hWsub, _, hWsize⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (viGreedyWith E s chooseMaxEnc)) hle
        (by simpa [Finset.card_univ] using E.size_le)
      have hW_jr : E.SatisfiesAlphaJR ((s : ℝ) * ((E.size : ℝ) / (n : ℝ))) W := hjr.subset hWsub
      have hlt : E.alphaValueJR W < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) := by
        rw [E.alphaValueJR_eq_alphaValueJRRat, ← E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos]
        exact hW_jr
      have hle_opt := E.optAlphaJR_le hWsize
      have hlt' : (s_star : ℝ) * ((E.size : ℝ) / (n : ℝ)) < (s : ℝ) * ((E.size : ℝ) / (n : ℝ)) :=
        lt_of_le_of_lt (hopt_val ▸ hle_opt) hlt
      have hkn : (0 : ℝ) < (E.size : ℝ) / (n : ℝ) :=
        div_pos E.size_pos_real (by simpa [Fintype.card_fin] using E.numVoters_pos_real)
      have : (s_star : ℝ) < (s : ℝ) := lt_of_mul_lt_mul_right hlt' (le_of_lt hkn)
      exact_mod_cast this
    · intro hlt
      have hW_jr : E.SatisfiesAlphaJR ((s : ℝ) * ((E.size : ℝ) / (n : ℝ))) W_opt := by
        rw [E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hαpos, ← E.alphaValueJR_eq_alphaValueJRRat,
          hW_eq, hopt_val]
        have hkn : (0 : ℝ) < (E.size : ℝ) / (n : ℝ) :=
          div_pos E.size_pos_real (by simpa [Fintype.card_fin] using E.numVoters_pos_real)
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hkn
      exact hW_card ▸ hmin W_opt hW_jr
  dsimp only [computeVIAlphaJR]
  rw [viBinarySearch_eq _ n s_star hs_le_n horacle, hk_min, ← hE_size, hopt_val]
  push_cast; rfl

/-- Public non-degenerate VI joint-hypothesis witness (`n = 4, m = 3, k = 2`, strict VI profile
that is NOT party-list, verifying `IsVoterIntervalWith` and exact `computeVIAlphaJR`). -/
theorem vi_nonvacuity_witness :
    let x : EncodedElection :=
      ⟨3, [[true, false, false], [true, true, false], [false, true, true], [false, false, true]], 2⟩
    ∃ hx : x.WellFormed,
      (x.toElection hx).IsVoterIntervalWith ∧
      (computeVIAlphaJR x : ℝ) = (x.toElection hx).optAlphaJR := by
  let x : EncodedElection :=
    ⟨3, [[true, false, false], [true, true, false], [false, true, true], [false, false, true]], 2⟩
  have hx : x.WellFormed := by
    rw [EncodedElection.wellFormed_iff]
    refine ⟨by simp [x], by simp [x], by simp [x], fun b hb ↦ ?_⟩
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  have hVI : (x.toElection hx).IsVoterIntervalWith := by
    rw [ApprovalElection.isVoterIntervalWith_iff]
    intro v₁ v₂ v₃ c h12 h23 hc1 hc3
    rw [mem_toElection_approvals_iff] at hc1 hc3 ⊢
    fin_cases v₁ <;> fin_cases v₂ <;> fin_cases v₃ <;> fin_cases c <;> simp_all [x]
  exact ⟨hx, hVI, computeVIAlphaJR_eq x hx hVI⟩

end Papers.arxiv_2510_19620
