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

public import Papers.arxiv_2510_19620.EJRVerifyCoNP
public import CslibFrontier.Computability.Complexity.Problems.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# coNP-Completeness of Verifying `α`-EJR (Theorem 5.4)

This module completes the formalization of Theorem 5.4 (`theorem:EJR_hardness_given_committee`,
`arxiv_v2.tex:654-656, 1658-1684`) of Becker and Frank (`arXiv:2510.19620`) under standard Lean
axioms:
- Direct polynomial-time reduction `cliqueToNotEJR1` from `Cslib.Complexity.Clique` to
  `(AlphaEJRVerify 1)ᶜ` (establishing coNP-hardness of verifying `1`-EJR, Aziz et al. 2017).
- Combining `alphaEJRVerify_mem_coNP`, `cliqueToNotEJR1`, and `rescaleElectionCommittee`
  yields `theorem_ejr_verify_coNP_complete`: `coNPComplete` for every constant `α ∈ (0, 1] ∩ ℚ`.
- `section5_verify_nonvacuity_witness`: unconditional non-degenerate witness for
  `Alpha{JR,EJR,EJRPlus}Verify`.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open scoped BigOperators

/-! ### List-gadget and unordered-pair helpers -/

private theorem length_flatMap_range (t : ℕ) :
    ((List.range t).flatMap List.range).length = t * (t - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_range]
    cases t with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      have h2 : 2 ∣ (t + 1) * t := by
        rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(t + 1) * r, by rw [hr]; ring⟩
        · exact ⟨(r + 1) * t, by rw [hr]; ring⟩
      have hdiv : (t + 1) * t / 2 + (t + 1) = ((t + 1) * t + 2 * (t + 1)) / 2 := by
        rw [show (t + 1) * t + 2 * (t + 1) = (t + 1) * t + (t + 1) * 2 by ring,
          Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      rw [hdiv]; congr 1; ring

private theorem length_flatMap_block {α : Type*} (s b : ℕ) (f : ℕ → List α)
    (hf : ∀ i < s, (f i).length = b) :
    ((List.range s).flatMap f).length = s * b := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun i hi ↦ hf i (by omega)), List.flatMap_singleton, hf s (Nat.lt_succ_self s),
      Nat.succ_mul]

private theorem getD_flatMap_block {α : Type*} (s b : ℕ) (f : ℕ → List α) (d : α)
    (hf : ∀ i < s, (f i).length = b) (i r : ℕ) (hi : i < s) (hr : r < b) :
    ((List.range s).flatMap f).getD (i * b + r) d = (f i).getD r d := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases his : i < s
    · have hlt : i * b + r < ((List.range s).flatMap f).length := by
        rw [length_flatMap_block s b f (fun j hj ↦ hf j (by omega))]
        calc i * b + r < i * b + b := by omega
          _ = (i + 1) * b := by ring
          _ ≤ s * b := Nat.mul_le_mul_right b his
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih (fun j hj ↦ hf j (by omega)) his
    · have hieq : i = s := by omega
      subst hieq
      have hlen : ((List.range i).flatMap f).length = i * b :=
        length_flatMap_block i b f (fun j hj ↦ hf j (by omega))
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private theorem getD_append_left_clique {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ)
    (hj : j < l₁.length) : (l₁ ++ l₂).getD j d = l₁.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem getD_append_right_clique {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ)
    (hj : l₁.length ≤ j) : (l₁ ++ l₂).getD j d = l₂.getD (j - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_replicate_clique {α : Type*} (n : ℕ) (a d : α) (j : ℕ) (hj : j < n) :
    (List.replicate n a).getD j d = a := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- Exact cardinality of the strict upper-triangular pairs `{(i, j) ∈ S × S | i < j}`. -/
private theorem card_ordered_pairs_finset (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun e : ℕ × ℕ ↦ e.1 < e.2)).card = S.card * (S.card - 1) / 2 := by
  let P := (S ×ˢ S).filter (fun e : ℕ × ℕ ↦ e.1 < e.2)
  let Q := (S ×ˢ S).filter (fun e : ℕ × ℕ ↦ e.2 < e.1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hPQ : Q.card = P.card := by
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
      (fun e he ↦ ?_)
    · rcases Finset.mem_filter.mp he with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · cases e₁; cases e₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · rcases Finset.mem_filter.mp he with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩,
        by cases e; rfl⟩
  have hunion : P ∪ Q = S.offDiag := by
    ext e
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩) <;> exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  have h2P : 2 * P.card = S.card * (S.card - 1) := by
    have h1 : (P ∪ Q).card = P.card + Q.card := Finset.card_union_of_disjoint hdisj
    rw [hPQ, hunion, Finset.offDiag_card] at h1
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
      cases h : S.card with
      | zero => simp
      | succ r => simp [Nat.mul_succ]
    omega
  dsimp only [P] at h2P
  omega

/-! ### Direct reduction from `Clique` to `(AlphaEJRVerify 1)ᶜ` -/

/-- Constant well-formed `(I, W)` pair failing `1`-EJR (`n = 2, m = 2, k = 1, W = {1}`). -/
def constYesNotEJR1 : EncodedElectionCommittee :=
  ⟨⟨2, [[true, false], [true, false]], 1⟩, [false, true]⟩

/-- Constant well-formed `(I, W)` pair satisfying `1`-EJR (`n = 1, m = 1, k = 1, W = {0}`). -/
def constNoNotEJR1 : EncodedElectionCommittee :=
  ⟨⟨1, [[true]], 1⟩, [true]⟩

private theorem constYesNotEJR1_not_mem : constYesNotEJR1 ∉ AlphaEJRVerify 1 := by
  rw [mem_alphaEJRVerify_iff]
  rintro ⟨hwf, hsat⟩
  rw [ApprovalElection.satisfiesAlphaEJR_iff] at hsat
  have hcoh : (constYesNotEJR1.election.toElection hwf.election_wf).IsAlphaCohesive ((1 : ℚ) : ℝ) 1
      Finset.univ := by
    rw [ApprovalElection.isAlphaCohesive_iff,
      constYesNotEJR1.election.toElection_size hwf.election_wf]
    refine ⟨le_rfl, by simp [constYesNotEJR1],
      by rw [Finset.card_univ, Fintype.card_fin]; simp [constYesNotEJR1], ?_⟩
    refine Finset.card_pos.mpr ⟨(⟨0, by decide⟩ : Fin constYesNotEJR1.election.numCandidates), ?_⟩
    exact (constYesNotEJR1.election.toElection hwf.election_wf).mem_commonApprovals_iff.mpr
      fun v _ ↦ by rw [mem_toElection_approvals_iff]; fin_cases v <;> rfl
  obtain ⟨v, _, hge⟩ := hsat 1 Finset.univ hcoh
  have h0 : (constYesNotEJR1.election.toElection hwf.election_wf).approvals v ∩
      constYesNotEJR1.toCommittee = ∅ := by
    ext c
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and,
      mem_toElection_approvals_iff, mem_toCommittee_iff]
    fin_cases v <;> fin_cases c <;> decide
  rw [h0, Finset.card_empty] at hge; omega

private theorem constNoNotEJR1_mem : constNoNotEJR1 ∈ AlphaEJRVerify 1 := by
  have hwf : constNoNotEJR1.WellFormed := by
    rw [EncodedElectionCommittee.wellFormed_iff, EncodedElection.wellFormed_iff]
    refine ⟨⟨by simp [constNoNotEJR1], by simp [constNoNotEJR1], by simp [constNoNotEJR1],
      fun b hb ↦ by simp only [constNoNotEJR1, List.mem_singleton] at hb; subst hb; rfl⟩,
      by simp [constNoNotEJR1], by simp [constNoNotEJR1]⟩
  rw [mem_alphaEJRVerify_iff]
  refine ⟨hwf, ?_⟩
  rw [ApprovalElection.satisfiesAlphaEJR_iff]
  intro ℓ S hcoh
  rw [ApprovalElection.isAlphaCohesive_iff] at hcoh
  have hℓ1 := hcoh.1
  have hℓk := hcoh.2.1
  have hℓeq : ℓ = 1 := by
    rw [constNoNotEJR1.election.toElection_size hwf.election_wf] at hℓk
    change ℓ ≤ 1 at hℓk; omega
  subst hℓeq
  have hpos : 0 < S.card := by
    have hr : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by
      rw [constNoNotEJR1.election.toElection_size hwf.election_wf]
      simp [constNoNotEJR1]) hcoh.2.2.1
    exact_mod_cast hr
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  refine ⟨v, hv, Finset.card_pos.mpr
    ⟨(⟨0, by decide⟩ : Fin constNoNotEJR1.election.numCandidates), ?_⟩⟩
  rw [Finset.mem_inter, mem_toElection_approvals_iff, mem_toCommittee_iff]
  fin_cases v; decide

/-- Unordered edges of `G` indexed by distinct vertex indices `(i, j)` with `i < j`. -/
def cliqueEdgeList (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let p := V.length
  (List.range p).flatMap (fun i ↦
    ((List.range p).filter (fun j ↦ decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0))).map
      (fun j ↦ (i, j)))

/-- Main gadget for reducing `Clique` (`2 ≤ t ≤ p - 1`, `q ≥ 1`) to `(AlphaEJRVerify 1)ᶜ`. -/
def cliqueMainGadget (G : Graph) (t : ℕ) : EncodedElectionCommittee :=
  let V := G.distinctVertices
  let p := V.length
  let E_u := cliqueEdgeList G
  let q := E_u.length
  let ℓ₀ := p - t
  let s₀ := ((List.range t).flatMap List.range).length
  let k := ℓ₀ * (q + 1)
  let n := s₀ * (q + 1)
  let m := p + k
  let edgeBallots : List (List Bool) :=
    (List.range q).map (fun idx ↦
      let e := E_u.getD idx (0, 0)
      (List.range p).map (fun v ↦ decide (v ≠ e.1) && decide (v ≠ e.2)) ++
        (List.range (q + 1)).flatMap (fun idx' ↦
          List.replicate (ℓ₀ - 1) (decide (idx' = idx)) ++ [false]))
  let dummyBallots : List (List Bool) :=
    List.replicate (n - q) (List.replicate m false)
  let W : List Bool := List.replicate p false ++ List.replicate k true
  ⟨⟨m, edgeBallots ++ dummyBallots, k⟩, W⟩

/-- Polynomial-time reduction from `Clique` to `(AlphaEJRVerify 1)ᶜ`. -/
def cliqueToNotEJR1 (x : CliqueInstance) : EncodedElectionCommittee :=
  let V := x.graph.distinctVertices
  let p := V.length
  let E_u := cliqueEdgeList x.graph
  if decide (x.m = 0) then constYesNotEJR1
  else if decide (x.m = 1) then
    if decide (0 < p) then constYesNotEJR1 else constNoNotEJR1
  else if decide (p < x.m) then constNoNotEJR1
  else if decide (x.m = p) then
    let allAdj := (List.range p).all (fun i ↦
      (List.range p).all (fun j ↦
        decide (i = j) || x.graph.adjBool (V.getD i 0) (V.getD j 0)))
    if allAdj then constYesNotEJR1 else constNoNotEJR1
  else if E_u.isEmpty then constNoNotEJR1
  else cliqueMainGadget x.graph (min p x.m)

private theorem mem_cliqueEdgeList_iff (G : Graph) (e : ℕ × ℕ) :
    e ∈ cliqueEdgeList G ↔
      e.1 < e.2 ∧ e.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  unfold cliqueEdgeList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  exact ⟨fun ⟨_, _, _, ⟨hj, hij, hadj⟩, hEq⟩ ↦ hEq ▸ ⟨hij, hj, hadj⟩,
    fun ⟨h12, h2p, hadj⟩ ↦ ⟨e.1, lt_trans h12 h2p, e.2, ⟨h2p, h12, hadj⟩, by cases e; rfl⟩⟩

private theorem nodup_cliqueEdgeList (G : Graph) : (cliqueEdgeList G).Nodup := by
  unfold cliqueEdgeList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ List.Nodup.map (fun _ _ h ↦ by simpa using h) (List.nodup_range.filter _),
    List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ ↦ ?_) List.nodup_range⟩
  rcases List.mem_map.mp he₁ with ⟨j₁, _, rfl⟩
  rcases List.mem_map.mp he₂ with ⟨j₂, _, hEq⟩
  exact hne ((by simpa using hEq : i₂ = i₁ ∧ j₂ = j₁).1.symm)

private theorem cliqueMainGadget_wellFormed (G : Graph) (t : ℕ)
    (ht2 : 2 ≤ t) (htp : t + 1 ≤ G.distinctVertices.length) (hq : 1 ≤ (cliqueEdgeList G).length) :
    (cliqueMainGadget G t).WellFormed := by
  rw [EncodedElectionCommittee.wellFormed_iff, EncodedElection.wellFormed_iff]
  dsimp only [cliqueMainGadget]
  set p := G.distinctVertices.length
  set E_u := cliqueEdgeList G
  set q := E_u.length
  set ℓ₀ := p - t
  set s₀ := ((List.range t).flatMap List.range).length
  set k := ℓ₀ * (q + 1)
  set n := s₀ * (q + 1)
  set m := p + k
  have hℓ₀ : 1 ≤ ℓ₀ := by omega
  have hs₀ : 1 ≤ s₀ := by
    dsimp only [s₀]; rw [length_flatMap_range]
    have ht1 : 1 ≤ t - 1 := by omega
    have h2 : 2 ≤ t * (t - 1) := by nlinarith
    omega
  have hnq : q + 1 ≤ n := by
    calc q + 1 = 1 * (q + 1) := by ring
      _ ≤ s₀ * (q + 1) := Nat.mul_le_mul_right _ hs₀
  have hlen_ballots : ((List.range q).map (fun idx ↦
      let e := E_u.getD idx (0, 0)
      (List.range p).map (fun v ↦ decide (v ≠ e.1) && decide (v ≠ e.2)) ++
        (List.range (q + 1)).flatMap (fun idx' ↦
          List.replicate (ℓ₀ - 1) (decide (idx' = idx)) ++ [false])) ++
      List.replicate (n - q) (List.replicate m false)).length = n := by
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]; omega
  refine ⟨⟨by rw [hlen_ballots]; omega, Nat.mul_pos hℓ₀ (Nat.succ_pos q), by omega,
    fun b hb ↦ ?_⟩, by simp [List.length_append, m], by simp [List.count_append,
      List.count_replicate]⟩
  simp only [List.mem_append] at hb
  rcases hb with hE | hD
  · rcases List.mem_map.mp hE with ⟨idx, _, rfl⟩
    rw [List.length_append, List.length_map, List.length_range,
      length_flatMap_block (q + 1) ℓ₀ _ (fun _ _ ↦ by simp; omega), Nat.mul_comm]
  · exact (List.eq_of_mem_replicate hD).symm ▸ List.length_replicate ..

private theorem cliqueMainGadget_iff (G : Graph) (t : ℕ)
    (ht2 : 2 ≤ t) (htp : t + 1 ≤ G.distinctVertices.length) (hq : 1 ≤ (cliqueEdgeList G).length) :
    (⟨G, t⟩ : CliqueInstance) ∈ Clique ↔ cliqueMainGadget G t ∉ AlphaEJRVerify 1 := by
  set V := G.distinctVertices
  set p := V.length
  set E_u := cliqueEdgeList G
  set q := E_u.length
  set ℓ₀ := p - t
  set s₀ := ((List.range t).flatMap List.range).length
  set k := ℓ₀ * (q + 1)
  set n := s₀ * (q + 1)
  set m := p + k
  set y := cliqueMainGadget G t
  have hwf : y.WellFormed := cliqueMainGadget_wellFormed G t ht2 htp hq
  have hℓ₀ : 1 ≤ ℓ₀ := by omega
  have hs₀_eq : s₀ = t * (t - 1) / 2 := length_flatMap_range t
  have hs₀ : 1 ≤ s₀ := by
    rw [hs₀_eq]
    have ht1 : 1 ≤ t - 1 := by omega
    have h2 : 2 ≤ t * (t - 1) := by nlinarith
    omega
  have hnq : q + 1 ≤ n := by
    calc q + 1 = 1 * (q + 1) := by ring
      _ ≤ s₀ * (q + 1) := Nat.mul_le_mul_right _ hs₀
  have hq_def : (cliqueEdgeList G).length = q := rfl
  have hp_def : G.distinctVertices.length = p := rfl
  have hm_eq : y.election.numCandidates = m := rfl
  have hn_len : y.election.ballots.length = n := by
    have hqn : q ≤ n := by omega
    dsimp only [y, cliqueMainGadget]
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
      hq_def]
    exact Nat.add_sub_of_le hqn
  set E := y.election.toElection hwf.election_wf
  set W := y.toCommittee
  have hquota : ∀ ℓ : ℕ,
      (1 : ℝ) * (ℓ : ℝ) * ((Fintype.card (Fin y.election.ballots.length) : ℝ) / (E.size : ℝ)) =
      (ℓ : ℝ) * (s₀ : ℝ) / (ℓ₀ : ℝ) := by
    intro ℓ
    rw [Fintype.card_fin, y.election.toElection_size hwf.election_wf, hn_len]
    have hk_eq : y.election.k = k := rfl
    rw [hk_eq]
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    have hℓr : (ℓ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [n, k]; push_cast; field_simp [hq1, hℓr]
  -- Exact characterizations of `E.approvals` and `|A_v ∩ W|`.
  have hmem_edge : ∀ (idx : ℕ) (hidx : idx < q) (c : Fin y.election.numCandidates),
      c ∈ E.approvals ⟨idx, by rw [hn_len]; omega⟩ ↔
        (c.val < p ∧ c.val ≠ (E_u.getD idx (0, 0)).1 ∧ c.val ≠ (E_u.getD idx (0, 0)).2) ∨
        (p + idx * ℓ₀ ≤ c.val ∧ c.val < p + idx * ℓ₀ + (ℓ₀ - 1)) := by
    intro idx hidx c
    have hc_lt : c.val < m := hm_eq ▸ c.isLt
    rw [mem_toElection_approvals_iff]
    dsimp only [y, cliqueMainGadget]
    rw [getD_append_left_clique _ _ _ _ (by simp [hq_def, hidx])]
    have hget_edge :
        ((List.range (cliqueEdgeList G).length).map (fun idx ↦
          let e := (cliqueEdgeList G).getD idx (0, 0)
          (List.range G.distinctVertices.length).map
            (fun v ↦ decide (v ≠ e.1) && decide (v ≠ e.2)) ++
            (List.range ((cliqueEdgeList G).length + 1)).flatMap (fun idx' ↦
              List.replicate (G.distinctVertices.length - t - 1) (decide (idx' = idx)) ++
                [false]))).getD idx [] =
        let e := (cliqueEdgeList G).getD idx (0, 0)
        (List.range G.distinctVertices.length).map
          (fun v ↦ decide (v ≠ e.1) && decide (v ≠ e.2)) ++
          (List.range ((cliqueEdgeList G).length + 1)).flatMap (fun idx' ↦
            List.replicate (G.distinctVertices.length - t - 1) (decide (idx' = idx)) ++
              [false]) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (hq_def.symm ▸ hidx), Option.map_some, Option.getD_some]
    rw [hget_edge]
    by_cases hcp : c.val < p
    · rw [getD_append_left_clique _ _ _ _ (by simp [hp_def, hcp]),
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hcp, Option.map_some, Option.getD_some]
      simp only [Bool.and_eq_true, decide_eq_true_eq, hcp, true_and]
      dsimp only [E_u]
      exact ⟨Or.inl, fun h ↦ h.elim id (fun ⟨hlo, _⟩ ↦ by omega)⟩
    · rw [getD_append_right_clique _ _ _ _ (by simp [hp_def]; omega)]
      simp only [List.length_map, List.length_range, hp_def]
      set d := c.val - p
      have hd_lt : d < (q + 1) * ℓ₀ := by
        have : c.val < p + ℓ₀ * (q + 1) := hc_lt
        rw [Nat.mul_comm] at this; omega
      have hdiv : d / ℓ₀ < q + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hmod : d % ℓ₀ < ℓ₀ := Nat.mod_lt d (by omega)
      have hdecomp : d = (d / ℓ₀) * ℓ₀ + d % ℓ₀ := by
        have := Nat.div_add_mod d ℓ₀; rw [Nat.mul_comm] at this; omega
      conv_lhs => rw [hdecomp]
      rw [getD_flatMap_block (q + 1) ℓ₀ _ false (fun _ _ ↦ by simp; omega) (d / ℓ₀) (d % ℓ₀)
        hdiv hmod]
      by_cases hrm : d % ℓ₀ < ℓ₀ - 1
      · rw [getD_append_left_clique _ _ _ _
            (by simp only [List.length_replicate]; dsimp only [ℓ₀] at hrm; exact hrm),
          getD_replicate_clique _ _ _ _ (by dsimp only [ℓ₀] at hrm; exact hrm)]
        simp only [decide_eq_true_eq]
        constructor
        · intro heq; subst heq; exact Or.inr ⟨by omega, by omega⟩
        · rintro (⟨h1, _⟩ | ⟨hlo, hhi⟩)
          · omega
          · have h1 : idx * ℓ₀ ≤ d := by omega
            have h2 : d < (idx + 1) * ℓ₀ := by
              have : (idx + 1) * ℓ₀ = idx * ℓ₀ + ℓ₀ := by ring
              omega
            have := (Nat.le_div_iff_mul_le (by omega)).mpr h1
            have := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
            omega
      · have hreq : d % ℓ₀ = ℓ₀ - 1 := by omega
        have hlen_rep : (List.replicate (p - t - 1) (decide (d / ℓ₀ = idx))).length = d % ℓ₀ := by
          rw [List.length_replicate]; dsimp only [ℓ₀] at hreq; omega
        rw [getD_append_right_clique _ _ _ _ (le_of_eq hlen_rep), hlen_rep, Nat.sub_self,
          List.getD_cons_zero]
        simp only [Bool.false_eq_true, false_iff, not_or, not_and]
        refine ⟨fun h ↦ (hcp h).elim, fun hlo hhi ↦ ?_⟩
        have h1 : idx * ℓ₀ ≤ d := by omega
        have h2 : d < (idx + 1) * ℓ₀ := by
          have : (idx + 1) * ℓ₀ = idx * ℓ₀ + ℓ₀ := by ring
          omega
        have hge := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
        have hdiv_eq : d / ℓ₀ = idx := by omega
        rw [hdiv_eq] at hdecomp
        omega
  have hmem_dummy : ∀ (v : Fin y.election.ballots.length), q ≤ v.val → E.approvals v = ∅ := by
    intro v hv
    have hv_lt : v.val < n := hn_len ▸ v.isLt
    have hc_lt_fn : ∀ c : Fin y.election.numCandidates, c.val < m := fun c ↦ hm_eq ▸ c.isLt
    ext c
    simp only [Finset.notMem_empty, iff_false]
    rw [mem_toElection_approvals_iff]
    dsimp only [y, cliqueMainGadget]
    rw [getD_append_right_clique _ _ _ _
      (by simp only [List.length_map, List.length_range, hq_def]; exact hv)]
    simp only [List.length_map, List.length_range, hq_def]
    have hv_sub : v.val - q < n - q := by omega
    rw [getD_replicate_clique _ _ _ _ (by dsimp only [n, s₀, q] at hv_sub; exact hv_sub),
      getD_replicate_clique _ _ _ _ (hc_lt_fn c)]
    simp
  have hmem_W : ∀ c : Fin y.election.numCandidates, c ∈ W ↔ p ≤ c.val := by
    intro c
    have hc_lt : c.val < m := hm_eq ▸ c.isLt
    rw [mem_toCommittee_iff]
    dsimp only [y, cliqueMainGadget]
    by_cases hcp : c.val < p
    · rw [getD_append_left_clique _ _ _ _ (by simp [hp_def, hcp]),
        getD_replicate_clique _ _ _ _ hcp]
      simp; omega
    · rw [getD_append_right_clique _ _ _ _ (by simp [hp_def]; omega)]
      simp only [List.length_replicate, hp_def]
      have hsub_k : c.val - p < k := by dsimp only [m] at hc_lt; omega
      rw [getD_replicate_clique _ _ _ _ (by dsimp only [k, ℓ₀, q] at hsub_k; exact hsub_k)]
      simp; omega
  have hcard_inter_edge : ∀ (idx : ℕ) (hidx : idx < q),
      (E.approvals ⟨idx, by rw [hn_len]; omega⟩ ∩ W).card = ℓ₀ - 1 := by
    intro idx hidx
    have hlt_emb : ∀ r : { x // x ∈ Finset.range (ℓ₀ - 1) },
        p + idx * ℓ₀ + r.1 < y.election.numCandidates := fun r ↦ by
      have hr := Finset.mem_range.mp r.2
      have h1 : (idx + 1) * ℓ₀ ≤ (q + 1) * ℓ₀ := Nat.mul_le_mul_right ℓ₀ (by omega)
      have h2 : idx * ℓ₀ + r.1 < (idx + 1) * ℓ₀ := by
        calc idx * ℓ₀ + r.1 < idx * ℓ₀ + ℓ₀ := by omega
          _ = (idx + 1) * ℓ₀ := by ring
      have h3 : (q + 1) * ℓ₀ = k := Nat.mul_comm _ _
      have hm' : p + idx * ℓ₀ + r.1 < m := by dsimp only [m]; omega
      exact hm_eq.symm ▸ hm'
    have hEq : E.approvals ⟨idx, by rw [hn_len]; omega⟩ ∩ W =
        (Finset.range (ℓ₀ - 1)).attach.map ⟨fun r ↦ ⟨p + idx * ℓ₀ + r.1, hlt_emb r⟩,
          fun x₁ x₂ h ↦ Subtype.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩ := by
      ext c
      simp only [Finset.mem_inter, hmem_edge idx hidx c, hmem_W c, Finset.mem_map,
        Finset.mem_attach, Fin.ext_iff]
      constructor
      · rintro ⟨⟨h1, _⟩ | ⟨hlo, hhi⟩, hge⟩
        · omega
        · refine ⟨⟨c.val - (p + idx * ℓ₀), Finset.mem_range.mpr (by omega)⟩, trivial, ?_⟩
          change p + idx * ℓ₀ + (c.val - (p + idx * ℓ₀)) = c.val
          omega
      · rintro ⟨⟨r, hr⟩, _, hEq⟩
        have hr' := Finset.mem_range.mp hr
        change p + idx * ℓ₀ + r = c.val at hEq
        exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
    rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]
  -- Helper: number of edges of `E_u` with both endpoints in `U : Finset (Fin p)`.
  have hpairs_le : ∀ (U : Finset (Fin p)),
      (Finset.univ.filter (fun idx : Fin q ↦
        (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
          (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val)).card ≤
        U.card * (U.card - 1) / 2 := by
    intro U
    let P := ((U.image Fin.val) ×ˢ (U.image Fin.val)).filter (fun e : ℕ × ℕ ↦ e.1 < e.2)
    have hsub : (Finset.univ.filter (fun idx : Fin q ↦
        (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
          (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val)).image
        (fun idx : Fin q ↦ E_u.getD idx.val (0, 0)) ⊆ P := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨idx, hidx, rfl⟩
      have hf := (Finset.mem_filter.mp hidx).2
      have hmem_e : E_u.getD idx.val (0, 0) ∈ E_u := by
        rw [list_getD_eq_getElem E_u (0, 0) idx.isLt]; exact List.getElem_mem idx.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf.1, hf.2⟩,
        ((mem_cliqueEdgeList_iff G _).mp hmem_e).1⟩
    have hinj : Set.InjOn (fun idx : Fin q ↦ E_u.getD idx.val (0, 0))
        (Finset.univ.filter (fun idx : Fin q ↦
          (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
            (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val) : Set (Fin q)) := by
      intro idx₁ _ idx₂ _ hEq
      dsimp only at hEq
      rw [list_getD_eq_getElem E_u _ idx₁.isLt, list_getD_eq_getElem E_u _ idx₂.isLt] at hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_cliqueEdgeList G)).mp hEq)
    calc (Finset.univ.filter (fun idx : Fin q ↦
            (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
              (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val)).card
        = ((Finset.univ.filter (fun idx : Fin q ↦
            (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
              (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val)).image
            (fun idx : Fin q ↦ E_u.getD idx.val (0, 0))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.card := Finset.card_le_card hsub
      _ = (U.image Fin.val).card * ((U.image Fin.val).card - 1) / 2 := card_ordered_pairs_finset _
      _ = U.card * (U.card - 1) / 2 := by rw [Finset.card_image_of_injective U Fin.val_injective]
  -- Main equivalence.
  constructor
  · -- Forward: a `t`-clique yields a `1`-EJR violation at level `ℓ₀`.
    intro hC
    rw [mem_Clique_iff_mk] at hC
    rcases hC with ⟨S_v, hSV, hClique⟩
    have hScard : S_v.card = t := hClique.2
    let U : Finset (Fin p) := Finset.univ.filter (fun u : Fin p ↦ V.getD u.val 0 ∈ S_v)
    have hU_img : U.image (fun u : Fin p ↦ V.getD u.val 0) = S_v := by
      ext v
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hu, hEq⟩ ↦ hEq ▸ hu, fun hv ↦ ?_⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp
        ((Graph.mem_distinctVertices (G := G)).mpr (hSV v hv))
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · rw [list_getD_eq_getElem V 0 hi, hget]; exact hv
      · rw [list_getD_eq_getElem V 0 hi, hget]
    have hU_inj : Set.InjOn (fun u : Fin p ↦ V.getD u.val 0) (U : Set (Fin p)) := by
      intro u₁ _ u₂ _ hEq
      dsimp only at hEq
      rw [list_getD_eq_getElem V 0 u₁.isLt, list_getD_eq_getElem V 0 u₂.isLt] at hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp hEq)
    have hU_card : U.card = t := by
      rw [← Finset.card_image_of_injOn hU_inj, hU_img, hScard]
    let S_idx : Finset (Fin q) := Finset.univ.filter (fun idx : Fin q ↦
      (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
        (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val)
    have hS_idx_card : S_idx.card = s₀ := by
      let P := ((U.image Fin.val) ×ˢ (U.image Fin.val)).filter (fun e : ℕ × ℕ ↦ e.1 < e.2)
      have hP_sub : ∀ e ∈ P, e ∈ E_u := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, hu1eq⟩
        rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, hu2eq⟩
        have hV1 : V.getD u₁.val 0 ∈ S_v := (Finset.mem_filter.mp hu₁).2
        have hV2 : V.getD u₂.val 0 ∈ S_v := (Finset.mem_filter.mp hu₂).2
        have hne_V : V.getD u₁.val 0 ≠ V.getD u₂.val 0 := by
          intro hEq
          rw [list_getD_eq_getElem V 0 u₁.isLt, list_getD_eq_getElem V 0 u₂.isLt] at hEq
          have := (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp hEq
          omega
        refine (mem_cliqueEdgeList_iff G e).mpr ⟨hlt, ?_, ?_⟩
        · rw [← hu2eq]; exact u₂.isLt
        · rw [← hu1eq, ← hu2eq]; exact hClique.1 hV1 hV2 hne_V
      have hbij : S_idx.card = P.card := by
        symm
        refine Finset.card_bij
          (fun e he ↦ ⟨E_u.idxOf e, List.idxOf_lt_length_iff.mpr (hP_sub e he)⟩)
          (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun idx hidx ↦ ?_)
        · have hlt := List.idxOf_lt_length_iff.mpr (hP_sub e he)
          have hget : E_u.getD (E_u.idxOf e) (0, 0) = e := by
            rw [list_getD_eq_getElem E_u _ hlt, List.getElem_idxOf hlt]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hget]; exact Finset.mem_product.mp (Finset.mem_filter.mp he).1⟩
        · have hidx : E_u.idxOf e₁ = E_u.idxOf e₂ := congrArg Fin.val h
          have hlt₁ := List.idxOf_lt_length_iff.mpr (hP_sub e₁ he₁)
          have hlt₂ := List.idxOf_lt_length_iff.mpr (hP_sub e₂ he₂)
          have h1 : E_u[E_u.idxOf e₁]'hlt₁ = e₁ := List.getElem_idxOf hlt₁
          have h2 : E_u[E_u.idxOf e₂]'hlt₂ = e₂ := List.getElem_idxOf hlt₂
          rw [← h1, ← h2]; simp [hidx]
        · refine ⟨E_u.getD idx.val (0, 0), ?_, ?_⟩
          · have hf := (Finset.mem_filter.mp hidx).2
            have hmem_e : E_u.getD idx.val (0, 0) ∈ E_u := by
              rw [list_getD_eq_getElem E_u _ idx.isLt]; exact List.getElem_mem idx.isLt
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf.1, hf.2⟩,
              ((mem_cliqueEdgeList_iff G _).mp hmem_e).1⟩
          · apply Fin.ext; dsimp
            rw [list_getD_eq_getElem E_u _ idx.isLt]
            exact List.Nodup.idxOf_getElem (nodup_cliqueEdgeList G) idx.val idx.isLt
      rw [hbij, card_ordered_pairs_finset, Finset.card_image_of_injective U Fin.val_injective,
        hU_card, hs₀_eq]
    let S : Finset (Fin y.election.ballots.length) :=
      S_idx.map ⟨fun idx ↦ ⟨idx.val, by rw [hn_len]; omega⟩,
        fun x₁ x₂ h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; change x₁.val = x₂.val at hv; exact hv)⟩
    intro hmem
    rw [mem_alphaEJRVerify_iff] at hmem
    rcases hmem with ⟨_, hsat⟩
    rw [ApprovalElection.satisfiesAlphaEJR_iff] at hsat
    have hcoh : E.IsAlphaCohesive ((1 : ℚ) : ℝ) ℓ₀ S := by
      rw [ApprovalElection.isAlphaCohesive_iff, Rat.cast_one, hquota ℓ₀]
      refine ⟨hℓ₀, ?_, ?_, ?_⟩
      · rw [y.election.toElection_size hwf.election_wf]
        change ℓ₀ ≤ ℓ₀ * (q + 1)
        exact Nat.le_mul_of_pos_right ℓ₀ (Nat.succ_pos q)
      · rw [Finset.card_map, hS_idx_card]
        have hℓr : (ℓ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel_left₀ _ hℓr]
      · let T : Finset (Fin y.election.numCandidates) :=
          (Finset.univ \ U).map ⟨fun u : Fin p ↦ ⟨u.val, by omega⟩,
            fun x₁ x₂ h ↦ Fin.ext (by
              have hv := congrArg Fin.val h; change x₁.val = x₂.val at hv; exact hv)⟩
        have hT_sub : T ⊆ E.commonApprovals S := by
          intro c hc
          rcases Finset.mem_map.mp hc with ⟨u, hu, rfl⟩
          have huU : u ∉ U := (Finset.mem_sdiff.mp hu).2
          rw [E.mem_commonApprovals_iff]
          intro v hv
          rcases Finset.mem_map.mp hv with ⟨idx, hidx, rfl⟩
          change (⟨u.val, by omega⟩ : Fin y.election.numCandidates) ∈
            E.approvals ⟨idx.val, by rw [hn_len]; omega⟩
          rw [hmem_edge idx.val idx.isLt]
          refine Or.inl ⟨u.isLt, ?_, ?_⟩
          · intro hEq
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hidx).2.1 with ⟨u', hu', hu'eq⟩
            have : u = u' := Fin.ext (hEq.trans hu'eq.symm)
            exact huU (this ▸ hu')
          · intro hEq
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hidx).2.2 with ⟨u', hu', hu'eq⟩
            have : u = u' := Fin.ext (hEq.trans hu'eq.symm)
            exact huU (this ▸ hu')
        have hT_card : T.card = ℓ₀ := by
          rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ U),
            Finset.card_univ, Fintype.card_fin, hU_card]
        exact hT_card ▸ Finset.card_le_card hT_sub
    obtain ⟨v, hv, hge⟩ := hsat ℓ₀ S hcoh
    rcases Finset.mem_map.mp hv with ⟨idx, _, rfl⟩
    change ℓ₀ ≤ (E.approvals ⟨idx.val, by rw [hn_len]; omega⟩ ∩ W).card at hge
    rw [hcard_inter_edge idx.val idx.isLt] at hge
    omega
  · -- Reverse: a `1`-EJR violation in `y` yields a `t`-clique in `G`.
    intro hnot
    have hnotSat : ¬E.SatisfiesAlphaEJR ((1 : ℚ) : ℝ) W := fun hs ↦
      hnot ((mem_alphaEJRVerify_iff 1 y).mpr ⟨hwf, hs⟩)
    rw [ApprovalElection.satisfiesAlphaEJR_iff] at hnotSat
    push Not at hnotSat
    rcases hnotSat with ⟨ℓ, S, hcoh, hbad⟩
    rw [ApprovalElection.isAlphaCohesive_iff, Rat.cast_one, hquota ℓ] at hcoh
    have hℓ1 := hcoh.1
    have hS_edges : ∀ v ∈ S, v.val < q := by
      intro v hv
      by_contra hge; push Not at hge
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (E.commonApprovals S).card)
      have hcA := (E.mem_commonApprovals_iff.mp hc) v hv
      rw [hmem_dummy v hge] at hcA
      exact Finset.notMem_empty c hcA
    have hS_ne : S.Nonempty := by
      have hpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hcoh.2.2.1
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hℓ_ge : ℓ₀ ≤ ℓ := by
      obtain ⟨v, hv⟩ := hS_ne
      have hlt := hbad v hv
      have hcard := hcard_inter_edge v.val (hS_edges v hv)
      have hveq : (⟨v.val, v.isLt⟩ : Fin y.election.ballots.length) = v := rfl
      rw [hveq] at hcard
      omega
    by_cases hS1 : S.card = 1
    · have ht_eq : t = 2 := by
        have h1 : (ℓ₀ : ℝ) * (s₀ : ℝ) / (ℓ₀ : ℝ) ≤ (ℓ : ℝ) * (s₀ : ℝ) / (ℓ₀ : ℝ) := by
          have hℓr : (ℓ₀ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
          simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hℓr
            (by positivity : (0 : ℝ) ≤ (s₀ : ℝ) / (ℓ₀ : ℝ))
        have hℓr : (ℓ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel_left₀ _ hℓr] at h1
        have hS1r : (S.card : ℝ) = 1 := by exact_mod_cast hS1
        have hs1 : (s₀ : ℝ) ≤ 1 := by linarith [hcoh.2.2.1, hS1r]
        have hs1_nat : s₀ ≤ 1 := by exact_mod_cast hs1
        have hmul_le : t * (t - 1) ≤ 3 := by rw [hs₀_eq] at hs1_nat; omega
        by_contra htne
        have ht3 : 3 ≤ t := by omega
        have : 6 ≤ t * (t - 1) := by
          have : 2 ≤ t - 1 := by omega
          nlinarith
        omega
      subst ht_eq
      have he_mem : E_u.getD 0 (0, 0) ∈ E_u := by
        rw [list_getD_eq_getElem E_u _ hq]; exact List.getElem_mem hq
      have hprop := (mem_cliqueEdgeList_iff G _).mp he_mem
      set u₁ := V.getD (E_u.getD 0 (0, 0)).1 0
      set u₂ := V.getD (E_u.getD 0 (0, 0)).2 0
      rw [mem_Clique_iff_mk]
      refine ⟨{u₁, u₂}, fun v hv ↦ ?_, ⟨fun a ha b hb hab ↦ ?_, Finset.card_pair hprop.2.2.ne⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · rw [show u₁ = V[(E_u.getD 0 (0, 0)).1]'(lt_trans hprop.1 hprop.2.1) from
            list_getD_eq_getElem V 0 (lt_trans hprop.1 hprop.2.1)]
          exact (Graph.mem_distinctVertices (G := G)).mp
            (List.getElem_mem (lt_trans hprop.1 hprop.2.1))
        · rw [show u₂ = V[(E_u.getD 0 (0, 0)).2]'hprop.2.1 from
            list_getD_eq_getElem V 0 hprop.2.1]
          exact (Graph.mem_distinctVertices (G := G)).mp (List.getElem_mem hprop.2.1)
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hprop.2.2
        · exact hprop.2.2.symm
        · exact (hab rfl).elim
    · have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS_ne; omega
      have hcomm_V : ∀ c ∈ E.commonApprovals S, c.val < p := by
        intro c hc
        by_contra hge; push Not at hge
        obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have h1 := (hmem_edge v₁.val (hS_edges v₁ hv₁) c).mp
          ((E.mem_commonApprovals_iff.mp hc) v₁ hv₁)
        have h2 := (hmem_edge v₂.val (hS_edges v₂ hv₂) c).mp
          ((E.mem_commonApprovals_iff.mp hc) v₂ hv₂)
        rcases h1 with ⟨h1p, _⟩ | ⟨hlo1, hhi1⟩
        · omega
        · rcases h2 with ⟨h2p, _⟩ | ⟨hlo2, hhi2⟩
          · omega
          · have hne_val : v₁.val ≠ v₂.val := fun hEq ↦ hvne (Fin.ext hEq)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have : (v₁.val + 1) * ℓ₀ ≤ v₂.val * ℓ₀ := Nat.mul_le_mul_right ℓ₀ hlt
              have : v₁.val * ℓ₀ + ℓ₀ = (v₁.val + 1) * ℓ₀ := by ring
              omega
            · have : (v₂.val + 1) * ℓ₀ ≤ v₁.val * ℓ₀ := Nat.mul_le_mul_right ℓ₀ hgt
              have : v₂.val * ℓ₀ + ℓ₀ = (v₂.val + 1) * ℓ₀ := by ring
              omega
      let T_V : Finset (Fin p) := Finset.univ.filter (fun u : Fin p ↦
        (⟨u.val, by omega⟩ : Fin y.election.numCandidates) ∈ E.commonApprovals S)
      have hT_card : ℓ ≤ T_V.card := by
        have hsub : E.commonApprovals S ⊆ T_V.map ⟨fun u : Fin p ↦ ⟨u.val, by omega⟩,
            fun x₁ x₂ h ↦ Fin.ext (by
              have hv := congrArg Fin.val h; change x₁.val = x₂.val at hv; exact hv)⟩ :=
          fun c hc ↦ Finset.mem_map.mpr
            ⟨⟨c.val, hcomm_V c hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
        exact le_trans hcoh.2.2.2 (by simpa using Finset.card_le_card hsub)
      let U : Finset (Fin p) := Finset.univ \ T_V
      have hU_le : U.card ≤ p - ℓ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T_V), Finset.card_univ,
          Fintype.card_fin]
        omega
      let S_idx : Finset (Fin q) := Finset.univ.filter (fun idx : Fin q ↦
        (⟨idx.val, by rw [hn_len]; omega⟩ : Fin y.election.ballots.length) ∈ S)
      have hS_eq : S.card = S_idx.card := by
        symm
        refine Finset.card_bij (fun idx _ ↦ ⟨idx.val, by rw [hn_len]; omega⟩)
          (fun _ hidx ↦ (Finset.mem_filter.mp hidx).2)
          (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv))
          (fun v hv ↦ ⟨⟨v.val, hS_edges v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      have hS_idx_sub : ∀ idx ∈ S_idx,
          (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
          (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val := by
        intro idx hidx
        have hvS : (⟨idx.val, by rw [hn_len]; omega⟩ : Fin y.election.ballots.length) ∈ S :=
          (Finset.mem_filter.mp hidx).2
        have hmem_e : E_u.getD idx.val (0, 0) ∈ E_u := by
          rw [list_getD_eq_getElem E_u _ idx.isLt]; exact List.getElem_mem idx.isLt
        have hprop := (mem_cliqueEdgeList_iff G _).mp hmem_e
        constructor
        · refine Finset.mem_image.mpr ⟨⟨(E_u.getD idx.val (0, 0)).1, lt_trans hprop.1 hprop.2.1⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, rfl⟩
          have hcA := (E.mem_commonApprovals_iff.mp (Finset.mem_filter.mp hm).2) _ hvS
          rcases (hmem_edge idx.val idx.isLt _).mp hcA with ⟨_, hne1, _⟩ | ⟨hlo, _⟩
          · exact hne1 rfl
          · dsimp at hlo; have := lt_trans hprop.1 hprop.2.1; omega
        · refine Finset.mem_image.mpr ⟨⟨(E_u.getD idx.val (0, 0)).2, hprop.2.1⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, rfl⟩
          have hcA := (E.mem_commonApprovals_iff.mp (Finset.mem_filter.mp hm).2) _ hvS
          rcases (hmem_edge idx.val idx.isLt _).mp hcA with ⟨_, _, hne2⟩ | ⟨hlo, _⟩
          · exact hne2 rfl
          · dsimp at hlo; have := hprop.2.1; omega
      have hS_le_U : S.card ≤ U.card * (U.card - 1) / 2 := by
        rw [hS_eq]
        have hsub : S_idx ⊆ Finset.univ.filter (fun idx : Fin q ↦
            (E_u.getD idx.val (0, 0)).1 ∈ U.image Fin.val ∧
              (E_u.getD idx.val (0, 0)).2 ∈ U.image Fin.val) := fun idx hidx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_idx_sub idx hidx⟩
        exact (Finset.card_le_card hsub).trans (hpairs_le U)
      have hS_ge_s0 : s₀ ≤ S.card := by
        have h1 : (s₀ : ℝ) ≤ (ℓ : ℝ) * (s₀ : ℝ) / (ℓ₀ : ℝ) := by
          have hℓr : (ℓ₀ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
          have hmul := mul_le_mul_of_nonneg_right hℓr
            (by positivity : (0 : ℝ) ≤ (s₀ : ℝ) / (ℓ₀ : ℝ))
          have hℓne : (ℓ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ hℓne] at hmul
          simpa [mul_div_assoc] using hmul
        exact_mod_cast (le_trans h1 hcoh.2.2.1)
      have hU_eq_t : U.card = t := by
        by_contra hne
        have hlt : U.card ≤ t - 1 := by omega
        have hmul_le : U.card * (U.card - 1) ≤ (t - 1) * (t - 2) := Nat.mul_le_mul hlt (by omega)
        have hstrict : (t - 1) * (t - 2) / 2 < t * (t - 1) / 2 := by
          have h2 : (t - 1) * (t - 2) + 2 ≤ t * (t - 1) := by
            have : t = (t - 2) + 2 := by omega
            have : t - 1 = (t - 2) + 1 := by omega
            nlinarith
          omega
        have : S.card < s₀ := calc
          S.card ≤ U.card * (U.card - 1) / 2 := hS_le_U
          _ ≤ (t - 1) * (t - 2) / 2 := Nat.div_le_div_right hmul_le
          _ < t * (t - 1) / 2 := hstrict
          _ = s₀ := hs₀_eq.symm
        omega
      let P := ((U.image Fin.val) ×ˢ (U.image Fin.val)).filter (fun e : ℕ × ℕ ↦ e.1 < e.2)
      have hP_card : P.card = s₀ := by
        rw [card_ordered_pairs_finset, Finset.card_image_of_injective U Fin.val_injective,
          hU_eq_t, hs₀_eq]
      let S_img : Finset (ℕ × ℕ) := S_idx.image (fun idx : Fin q ↦ E_u.getD idx.val (0, 0))
      have hS_img_sub : S_img ⊆ P := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨idx, hidx, rfl⟩
        have hmem_e : E_u.getD idx.val (0, 0) ∈ E_u := by
          rw [list_getD_eq_getElem E_u _ idx.isLt]; exact List.getElem_mem idx.isLt
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hS_idx_sub idx hidx),
          ((mem_cliqueEdgeList_iff G _).mp hmem_e).1⟩
      have hS_img_card : S_img.card = S_idx.card := by
        refine Finset.card_image_of_injOn fun idx₁ _ idx₂ _ hEq ↦ ?_
        rw [list_getD_eq_getElem E_u _ idx₁.isLt, list_getD_eq_getElem E_u _ idx₂.isLt] at hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_cliqueEdgeList G)).mp hEq)
      have hS_img_eq_P : S_img = P :=
        Finset.eq_of_subset_of_card_le hS_img_sub (by omega)
      let S_v : Finset ℕ := U.image (fun u : Fin p ↦ V.getD u.val 0)
      have hU_inj : Set.InjOn (fun u : Fin p ↦ V.getD u.val 0) (U : Set (Fin p)) := by
        intro u₁ _ u₂ _ hEq
        dsimp only at hEq
        rw [list_getD_eq_getElem V 0 u₁.isLt, list_getD_eq_getElem V 0 u₂.isLt] at hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp hEq)
      rw [mem_Clique_iff_mk]
      refine ⟨S_v, fun v hv ↦ ?_, ⟨fun a ha b hb hab ↦ ?_,
        by rw [Finset.card_image_of_injOn hU_inj, hU_eq_t]⟩⟩
      · rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
        rw [list_getD_eq_getElem V 0 u.isLt]
        exact (Graph.mem_distinctVertices (G := G)).mp (List.getElem_mem u.isLt)
      · rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
        have hne_u : u₁.val ≠ u₂.val := fun hEq ↦ hab (by rw [hEq])
        have hlookup : ∀ (x₁ x₂ : Fin p), x₁ ∈ U → x₂ ∈ U → x₁.val < x₂.val →
            G.toSimpleGraph.Adj (V.getD x₁.val 0) (V.getD x₂.val 0) := by
          intro x₁ x₂ hx₁ hx₂ hlt
          have hmemP : (x₁.val, x₂.val) ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx₁,
              Finset.mem_image_of_mem _ hx₂⟩, hlt⟩
          rw [← hS_img_eq_P] at hmemP
          rcases Finset.mem_image.mp hmemP with ⟨idx, _, hEq⟩
          have hmem_e : E_u.getD idx.val (0, 0) ∈ E_u := by
            rw [list_getD_eq_getElem E_u _ idx.isLt]; exact List.getElem_mem idx.isLt
          rw [hEq] at hmem_e
          exact ((mem_cliqueEdgeList_iff G _).mp hmem_e).2.2
        rcases lt_or_gt_of_ne hne_u with hlt | hgt
        · exact hlookup u₁ u₂ hu₁ hu₂ hlt
        · exact (hlookup u₂ u₁ hu₂ hu₁ hgt).symm

private theorem computableInPolyTime_cliqueEdgeList :
    ComputableInPolyTime cliqueEdgeList encGraph (encList (encPair encNat encNat)) := by
  unfold cliqueEdgeList
  have hV := Graph.computableInPolyTime_distinctVertices
  have hP : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  refine flatMapWithInput (range.comp hP) ?_
  have hFilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter (fun j ↦
          decide (p.2 < j) && p.1.adjBool (p.1.distinctVertices.getD p.2 0)
            (p.1.distinctVertices.getD j 0)))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine filterWithInput (range.comp (hP.comp (fst _ _))) ?_
    have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      unary_lt' ((snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary))
        (snd (encPair encGraph encUnary) encUnary)
    have hvi : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput ((hV.comp (fst _ _)).comp (fst _ _)) ((snd _ _).comp (fst _ _)) 0
    have hvj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput ((hV.comp (fst _ _)).comp (fst _ _)) (snd _ _) 0
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (((fst _ _).comp (fst _ _)) : ComputableInPolyTime _ _ encGraph) hvi hvj
    exact bool_and' hlt hadj
  refine mapWithInput hFilt ?_
  exact ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
    (unary_to_binary.comp ((snd _ _).comp (fst _ _))) (unary_to_binary.comp (snd _ _))

private theorem computableInPolyTime_cliqueToNotEJR1 :
    ComputableInPolyTime cliqueToNotEJR1 encCliqueInstance encEncodedElectionCommittee := by
  unfold cliqueToNotEJR1
  have hG : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph) encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime id'
  have hT : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m) encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime id'
  have hV : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hP : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (length_list encNat).comp hV
  have hE : ComputableInPolyTime (fun x : CliqueInstance ↦ cliqueEdgeList x.graph)
      encCliqueInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_cliqueEdgeList.comp hG
  have hAllAdj : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (List.range x.graph.distinctVertices.length).all (fun i ↦
          (List.range x.graph.distinctVertices.length).all (fun j ↦
            decide (i = j) ||
              x.graph.adjBool (x.graph.distinctVertices.getD i 0)
                (x.graph.distinctVertices.getD j 0))))
      encCliqueInstance encBool := by
    refine allWith (encP := encCliqueInstance) (encA := encUnary)
      (test := fun p : CliqueInstance × ℕ ↦
        (List.range p.1.graph.distinctVertices.length).all (fun j ↦
          decide (p.2 = j) ||
            p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
              (p.1.graph.distinctVertices.getD j 0))) ?_ id' (range.comp hP)
    refine allWith (encP := encPair encCliqueInstance encUnary) (encA := encUnary)
      (test := fun q : (CliqueInstance × ℕ) × ℕ ↦
        decide (q.1.2 = q.2) ||
          q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD q.1.2 0)
            (q.1.1.graph.distinctVertices.getD q.2 0)) ?_ id' (range.comp (hP.comp (fst _ _)))
    have heq : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × ℕ ↦ decide (q.1.2 = q.2))
        (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
      decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _)
    have hvi : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.1.2 0)
        (encPair (encPair encCliqueInstance encUnary) encUnary) encNat :=
      listGetDWithInput ((hV.comp (fst encCliqueInstance encUnary)).comp (fst _ _))
        ((snd encCliqueInstance encUnary).comp (fst _ _)) 0
    have hvj : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
        (encPair (encPair encCliqueInstance encUnary) encUnary) encNat :=
      listGetDWithInput ((hV.comp (fst encCliqueInstance encUnary)).comp (fst _ _))
        (snd _ _) 0
    have hadj := Graph.computableInPolyTime_adjBool_comp
      ((hG.comp (fst _ _)).comp (fst _ _)) hvi hvj
    exact bool_or' heq hadj
  have hMain : ComputableInPolyTime
      (fun x : CliqueInstance ↦ cliqueMainGadget x.graph (min x.graph.distinctVertices.length x.m))
      encCliqueInstance encEncodedElectionCommittee := by
    unfold cliqueMainGadget
    have hTu : ComputableInPolyTime
        (fun x : CliqueInstance ↦ min x.graph.distinctVertices.length x.m)
        encCliqueInstance encUnary := binary_min_unary' hP hT
    have hQ : ComputableInPolyTime (fun x : CliqueInstance ↦ (cliqueEdgeList x.graph).length)
        encCliqueInstance encUnary := (length_list (encPair encNat encNat)).comp hE
    have hL0 : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m)
        encCliqueInstance encUnary := unary_sub' hP hTu
    have hS0 : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          ((List.range (min x.graph.distinctVertices.length x.m)).flatMap List.range).length)
        encCliqueInstance encUnary :=
      (length_list encUnary).comp (flatMapWithInput (range.comp hTu) (range.comp (snd _ _)))
    have hK : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) *
            ((cliqueEdgeList x.graph).length + 1))
        encCliqueInstance encUnary := unary_mul' hL0 (unary_add' hQ (const 1))
    have hN : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          ((List.range (min x.graph.distinctVertices.length x.m)).flatMap List.range).length *
            ((cliqueEdgeList x.graph).length + 1))
        encCliqueInstance encUnary := unary_mul' hS0 (unary_add' hQ (const 1))
    have hM : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) *
              ((cliqueEdgeList x.graph).length + 1))
        encCliqueInstance encUnary := unary_add' hP hK
    have hEdgeBallots : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (List.range (cliqueEdgeList x.graph).length).map (fun idx ↦
            let e := (cliqueEdgeList x.graph).getD idx (0, 0)
            (List.range x.graph.distinctVertices.length).map
              (fun v ↦ decide (v ≠ e.1) && decide (v ≠ e.2)) ++
              (List.range ((cliqueEdgeList x.graph).length + 1)).flatMap (fun idx' ↦
                List.replicate
                  ((x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) - 1)
                  (decide (idx' = idx)) ++ [false])))
        encCliqueInstance (encList encBits) := by
      refine mapWithInput (range.comp hQ) ?_
      have hGetE : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ ↦ (cliqueEdgeList p.1.graph).getD p.2 (0, 0))
          (encPair encCliqueInstance encUnary) (encPair encNat encNat) :=
        listGetDWithInput (hE.comp (fst _ _)) (snd _ _) (0, 0)
      have hp1 : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ ↦
            (List.range p.1.graph.distinctVertices.length).map (fun v ↦
              decide (v ≠ ((cliqueEdgeList p.1.graph).getD p.2 (0, 0)).1) &&
                decide (v ≠ ((cliqueEdgeList p.1.graph).getD p.2 (0, 0)).2)))
          (encPair encCliqueInstance encUnary) encBits := by
        refine (bits_encList_polyTime encBool).2.comp ?_
        refine mapWithInput (range.comp (hP.comp (fst _ _))) ?_
        have hv_b : ComputableInPolyTime
            (fun q : (CliqueInstance × ℕ) × ℕ ↦ q.2)
            (encPair (encPair encCliqueInstance encUnary) encUnary) encNat :=
          unary_to_binary.comp (snd _ _)
        exact bool_and'
          (decide_not (decide_eq' hv_b ((fst encNat encNat).comp (hGetE.comp (fst _ _)))))
          (decide_not (decide_eq' hv_b ((snd encNat encNat).comp (hGetE.comp (fst _ _)))))
      have hp2 : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ ↦
            (List.range ((cliqueEdgeList p.1.graph).length + 1)).flatMap (fun idx' ↦
              List.replicate
                ((p.1.graph.distinctVertices.length -
                  min p.1.graph.distinctVertices.length p.1.m) - 1)
                (decide (idx' = p.2)) ++ [false]))
          (encPair encCliqueInstance encUnary) encBits := by
        refine (bits_encList_polyTime encBool).2.comp ?_
        refine flatMapWithInput (range.comp (unary_add' (hQ.comp (fst _ _)) (const 1))) ?_
        have hrep := replicate (unary_sub' ((hL0.comp (fst _ _)).comp (fst _ _)) (const 1))
          (decide_eq' (snd (encPair encCliqueInstance encUnary) encUnary)
            ((snd _ _).comp (fst _ _)))
        exact (listAppend encBool).comp
          (ComputableInPolyTime.pair (enc₁ := encList encBool) (enc₂ := encList encBool)
            hrep (const [false]))
      exact bitsAppend hp1 hp2
    have hDummy : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          List.replicate
            (((List.range (min x.graph.distinctVertices.length x.m)).flatMap List.range).length *
              ((cliqueEdgeList x.graph).length + 1) - (cliqueEdgeList x.graph).length)
            (List.replicate (x.graph.distinctVertices.length +
              (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) *
                ((cliqueEdgeList x.graph).length + 1)) false))
        encCliqueInstance (encList encBits) :=
      replicate (unary_sub' hN hQ)
        ((bits_encList_polyTime encBool).2.comp (replicate hM (const false)))
    have hBallots : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (List.range (cliqueEdgeList x.graph).length).map (fun idx ↦
            let e := (cliqueEdgeList x.graph).getD idx (0, 0)
            (List.range x.graph.distinctVertices.length).map
              (fun v ↦ decide (v ≠ e.1) && decide (v ≠ e.2)) ++
              (List.range ((cliqueEdgeList x.graph).length + 1)).flatMap (fun idx' ↦
                List.replicate
                  ((x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) - 1)
                  (decide (idx' = idx)) ++ [false])) ++
            List.replicate
              (((List.range (min x.graph.distinctVertices.length x.m)).flatMap List.range).length *
                ((cliqueEdgeList x.graph).length + 1) - (cliqueEdgeList x.graph).length)
              (List.replicate (x.graph.distinctVertices.length +
                (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) *
                  ((cliqueEdgeList x.graph).length + 1)) false))
        encCliqueInstance (encList encBits) :=
      (listAppend encBits).comp
        (ComputableInPolyTime.pair (enc₁ := encList encBits) (enc₂ := encList encBits)
          hEdgeBallots hDummy)
    have hW : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          List.replicate x.graph.distinctVertices.length false ++
            List.replicate
              ((x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.m) *
                ((cliqueEdgeList x.graph).length + 1)) true)
        encCliqueInstance encBits :=
      bitsAppend ((bits_encList_polyTime encBool).2.comp (replicate hP (const false)))
        ((bits_encList_polyTime encBool).2.comp (replicate hK (const true)))
    exact encEncodedElectionCommittee_mk_polyTime
      (encEncodedElection_mk_polyTime hM hBallots (unary_to_binary.comp hK)) hW
  refine ite' (decide_eq' hT (const 0)) (const constYesNotEJR1)
    (ite' (decide_eq' hT (const 1))
      (ite' (unary_lt' (const 0) hP) (const constYesNotEJR1) (const constNoNotEJR1))
      (ite' (binary_lt' (unary_to_binary.comp hP) hT) (const constNoNotEJR1)
        (ite' (decide_eq' hT (unary_to_binary.comp hP))
          (ite' hAllAdj (const constYesNotEJR1) (const constNoNotEJR1))
          (ite' ((listIsEmpty' (encPair encNat encNat)).comp hE) (const constNoNotEJR1) hMain))))

private theorem polyTimeReducible_clique_notEJR1 :
    PolyTimeReducible encCliqueInstance encEncodedElectionCommittee Clique (AlphaEJRVerify 1)ᶜ := by
  refine polyTimeReducible_iff_manyOneReducibleBy.mpr
    ⟨cliqueToNotEJR1, computableInPolyTime_cliqueToNotEJR1, fun x ↦ ?_⟩
  have hcard_clique : x ∈ Clique → x.m ≤ x.graph.distinctVertices.length := by
    intro hC
    rcases mem_Clique_iff.mp hC with ⟨S, hSV, hCl⟩
    rw [Graph.length_distinctVertices, ← hCl.2]
    exact Finset.card_le_card (fun v hv ↦ List.mem_toFinset.mpr (hSV v hv))
  unfold cliqueToNotEJR1; dsimp only
  by_cases hm0 : x.m = 0
  · simp only [hm0, decide_true, ↓reduceIte, Set.mem_compl_iff]
    refine ⟨fun _ ↦ constYesNotEJR1_not_mem, fun _ ↦ ?_⟩
    rw [mem_Clique_iff]
    exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [SimpleGraph.isNClique_iff, hm0]⟩
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : x.m = 1
    · simp only [hm1, decide_true, ↓reduceIte]
      by_cases hp0 : 0 < x.graph.distinctVertices.length
      · simp only [hp0, decide_true, ↓reduceIte, Set.mem_compl_iff]
        refine ⟨fun _ ↦ constYesNotEJR1_not_mem, fun _ ↦ ?_⟩
        rw [mem_Clique_iff]
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil x.graph.distinctVertices
          (fun h ↦ by rw [h] at hp0; simp at hp0)
        exact ⟨{v}, fun u hu ↦ (Finset.mem_singleton.mp hu) ▸ (Graph.mem_distinctVertices.mp hv),
          by simp [SimpleGraph.isNClique_iff, hm1]⟩
      · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
        have hnot : x ∉ Clique := fun hC ↦ by have := hcard_clique hC; omega
        exact ⟨fun h ↦ (hnot h).elim, fun h ↦ (h constNoNotEJR1_mem).elim⟩
    · simp only [hm1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hpm : x.graph.distinctVertices.length < x.m
      · simp only [hpm, decide_true, ↓reduceIte, Set.mem_compl_iff]
        have hnot : x ∉ Clique := fun hC ↦ by have := hcard_clique hC; omega
        exact ⟨fun h ↦ (hnot h).elim, fun h ↦ (h constNoNotEJR1_mem).elim⟩
      · simp only [hpm, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hmp : x.m = x.graph.distinctVertices.length
        · simp only [hmp, decide_true, ↓reduceIte]
          set allAdj := (List.range x.graph.distinctVertices.length).all (fun i ↦
            (List.range x.graph.distinctVertices.length).all (fun j ↦
              decide (i = j) ||
                x.graph.adjBool (x.graph.distinctVertices.getD i 0)
                  (x.graph.distinctVertices.getD j 0)))
          have hall_iff : allAdj = true ↔ x ∈ Clique := by
            simp only [allAdj, List.all_eq_true, List.mem_range, Bool.or_eq_true,
              decide_eq_true_eq, Graph.adjBool_eq_true_iff]
            rw [mem_Clique_iff]
            constructor
            · intro h
              refine ⟨x.graph.vertices.toFinset, fun v hv ↦ List.mem_toFinset.mp hv,
                ⟨fun u hu v hv huv ↦ ?_, by rw [← Graph.length_distinctVertices, hmp]⟩⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
                (Graph.mem_distinctVertices.mpr (List.mem_toFinset.mp hu))
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
                (Graph.mem_distinctVertices.mpr (List.mem_toFinset.mp hv))
              have hne : i ≠ j := fun hEq ↦ huv (by subst hEq; rfl)
              rcases h i hi j hj with hEq | hadj
              · exact (hne hEq).elim
              · simpa [List.getD_eq_getElem?_getD, hi, hj] using hadj
            · rintro ⟨S, hSV, hCl⟩ i hi j hj
              by_cases hij : i = j
              · exact Or.inl hij
              · refine Or.inr ?_
                have hSeq : S = x.graph.vertices.toFinset :=
                  Finset.eq_of_subset_of_card_le (fun v hv ↦ List.mem_toFinset.mpr (hSV v hv))
                    (by rw [← Graph.length_distinctVertices, hCl.2, hmp])
                have hiS : x.graph.distinctVertices.getD i 0 ∈ S := by
                  rw [hSeq, List.mem_toFinset]
                  have : x.graph.distinctVertices.getD i 0 = x.graph.distinctVertices[i] := by
                    simp [List.getD_eq_getElem?_getD, hi]
                  rw [this]; exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
                have hjS : x.graph.distinctVertices.getD j 0 ∈ S := by
                  rw [hSeq, List.mem_toFinset]
                  have : x.graph.distinctVertices.getD j 0 = x.graph.distinctVertices[j] := by
                    simp [List.getD_eq_getElem?_getD, hj]
                  rw [this]; exact Graph.mem_distinctVertices.mp (List.getElem_mem hj)
                have hneV : x.graph.distinctVertices.getD i 0 ≠
                    x.graph.distinctVertices.getD j 0 := by
                  intro hEq
                  have h1 : x.graph.distinctVertices[i] = x.graph.distinctVertices[j] := by
                    simpa [List.getD_eq_getElem?_getD, hi, hj] using hEq
                  exact hij ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices _)).mp h1)
                exact hCl.1 hiS hjS hneV
          by_cases ha : allAdj = true
          · simp only [ha, ↓reduceIte, Set.mem_compl_iff]
            exact ⟨fun _ ↦ constYesNotEJR1_not_mem, fun _ ↦ hall_iff.mp ha⟩
          · simp only [ha, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
            exact ⟨fun h ↦ (ha (hall_iff.mpr h)).elim, fun h ↦ (h constNoNotEJR1_mem).elim⟩
        · simp only [hmp, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases he : (cliqueEdgeList x.graph).isEmpty = true
          · simp only [he, ↓reduceIte, Set.mem_compl_iff]
            have hnot : x ∉ Clique := by
              rw [mem_Clique_iff]
              rintro ⟨S, hSV, hCl⟩
              obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hCl.2]; omega)
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
                (Graph.mem_distinctVertices.mpr (hSV u hu))
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
                (Graph.mem_distinctVertices.mpr (hSV v hv))
              have hij : i ≠ j := fun hEq ↦ huv (by subst hEq; rfl)
              have hnil := List.isEmpty_iff.mp he
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · have hm : (i, j) ∈ cliqueEdgeList x.graph := (mem_cliqueEdgeList_iff _ _).mpr
                  ⟨hlt, hj, by simpa [List.getD_eq_getElem?_getD, hi, hj] using hCl.1 hu hv huv⟩
                rw [hnil] at hm; cases hm
              · have hm : (j, i) ∈ cliqueEdgeList x.graph := (mem_cliqueEdgeList_iff _ _).mpr
                  ⟨hgt, hi, by simpa [List.getD_eq_getElem?_getD, hi,
                    hj] using hCl.1 hv hu huv.symm⟩
                rw [hnil] at hm; cases hm
            exact ⟨fun h ↦ (hnot h).elim, fun h ↦ (h constNoNotEJR1_mem).elim⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
            have hq : 1 ≤ (cliqueEdgeList x.graph).length := by
              cases h : cliqueEdgeList x.graph with
              | nil => exact (he (List.isEmpty_iff.mpr h)).elim
              | cons _ _ => simp
            rw [Nat.min_eq_right (by omega)]
            have hC_eq : x ∈ Clique ↔ (⟨x.graph, x.m⟩ : CliqueInstance) ∈ Clique := by
              cases x; rfl
            rw [hC_eq]
            exact cliqueMainGadget_iff x.graph x.m (by omega) (by omega) hq

/-- Theorem 5.4 (`theorem:EJR_hardness_given_committee`, `arxiv_v2.tex:654-656, 1658-1684`):
for every constant rational `α ∈ (0, 1]`, `AlphaEJRVerify α` is coNP-complete. -/
theorem theorem_ejr_verify_coNP_complete (α : ℚ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    coNPComplete encEncodedElectionCommittee (AlphaEJRVerify α) := by
  have hcoNPHard_1 : coNPHard encEncodedElectionCommittee (AlphaEJRVerify 1) := by
    have hNPHard_compl : NPHard encEncodedElectionCommittee (AlphaEJRVerify 1)ᶜ :=
      Clique_npHard.trans polyTimeReducible_clique_notEJR1
    simpa only [compl_compl] using hNPHard_compl.compl
  have hcoNPHard_α : coNPHard encEncodedElectionCommittee (AlphaEJRVerify α) := by
    rcases lt_or_eq_of_le hα1 with hlt | rfl
    · have ha : 1 ≤ α.num.toNat := by have := Rat.num_pos.mpr hα0; omega
      have hab : α.num.toNat < α.den := by
        have hq : (α.num : ℚ) / (α.den : ℚ) < 1 := by rwa [Rat.num_div_den]
        have hden : (0 : ℚ) < (α.den : ℚ) := Nat.cast_pos.mpr α.den_pos
        have hnum_lt : α.num < (α.den : ℤ) := by exact_mod_cast (div_lt_one hden).mp hq
        have hnum : (α.num.toNat : ℤ) = α.num :=
          Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hα0))
        omega
      have hαeq : (α : ℝ) = (α.num.toNat : ℝ) / (α.den : ℝ) := by
        have hnum : (α.num.toNat : ℤ) = α.num :=
          Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hα0))
        have hq : α = (α.num.toNat : ℚ) / (α.den : ℚ) := by
          calc α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
            _ = (α.num.toNat : ℚ) / (α.den : ℚ) := by rw [← hnum]; rfl
        have hr : (α : ℝ) = ((α.num.toNat : ℚ) / (α.den : ℚ) : ℝ) := by exact_mod_cast hq
        simpa using hr
      exact hcoNPHard_1.trans (polyTimeReducible_iff_manyOneReducibleBy.mpr
        ⟨rescaleElectionCommittee α.num.toNat α.den,
          computableInPolyTime_rescaleElectionCommittee _ _,
          rescale_mem_iff α α.num.toNat α.den ha hab hαeq⟩)
    · exact hcoNPHard_1
  exact ⟨alphaEJRVerify_mem_coNP α, hcoNPHard_α⟩

/-! ### Non-degenerate joint-hypothesis witness for Section 5 verification problems -/

/-- Unconditional non-degenerate witness (`m = 3, n = 3, k = 2, W = {0, 1}`) inhabiting
`AlphaJRVerify`, `AlphaEJRVerify`, and `AlphaEJRPlusVerify` simultaneously at `α = 3 / 4`. -/
theorem section5_verify_nonvacuity_witness :
    let y : EncodedElectionCommittee :=
      ⟨⟨3, [[true, true, false], [false, true, true], [true, false, true]], 2⟩,
        [true, true, false]⟩
    y ∈ AlphaJRVerify (3 / 4) ∧
    y ∈ AlphaEJRVerify (3 / 4) ∧
    y ∈ AlphaEJRPlusVerify (3 / 4) := by
  let y : EncodedElectionCommittee :=
    ⟨⟨3, [[true, true, false], [false, true, true], [true, false, true]], 2⟩,
      [true, true, false]⟩
  have hy : y.WellFormed := by
    rw [EncodedElectionCommittee.wellFormed_iff, EncodedElection.wellFormed_iff]
    refine ⟨⟨by simp [y], by simp [y], by simp [y], fun b hb ↦ ?_⟩, by simp [y], by decide⟩
    simp only [y, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  have hW : y.toCommittee = {0, 1} := by
    ext c; rw [mem_toCommittee_iff]; fin_cases c <;> simp [y]
  have hsatEP : (y.election.toElection hy.election_wf).SatisfiesAlphaEJRPlus (3 / 4 : ℝ)
      y.toCommittee := by
    rw [hW, ApprovalElection.satisfiesAlphaEJRPlus_iff]
    rintro ⟨c, S, ℓ, hcW, hℓ1, hℓ2, hScard, hcS, hSlt⟩
    have hc2 : c = 2 := by fin_cases c <;> first | rfl | simp at hcW
    subst hc2
    have hcov0 : ((y.election.toElection hy.election_wf).approvals 0 ∩
        ({0, 1} : Finset (Fin 3))).card = 2 := by
      have : (y.election.toElection hy.election_wf).approvals 0 ∩ ({0, 1} : Finset (Fin 3)) =
          {0, 1} := by
        ext j; rw [Finset.mem_inter, mem_toElection_approvals_iff]; fin_cases j <;> simp [y]
      rw [this]; decide
    have hcov1 : ((y.election.toElection hy.election_wf).approvals 1 ∩
        ({0, 1} : Finset (Fin 3))).card = 1 := by
      have : (y.election.toElection hy.election_wf).approvals 1 ∩ ({0, 1} : Finset (Fin 3)) =
          {1} := by
        ext j; rw [Finset.mem_inter, mem_toElection_approvals_iff]; fin_cases j <;> simp [y]
      rw [this]; decide
    have hcov2 : ((y.election.toElection hy.election_wf).approvals 2 ∩
        ({0, 1} : Finset (Fin 3))).card = 1 := by
      have : (y.election.toElection hy.election_wf).approvals 2 ∩ ({0, 1} : Finset (Fin 3)) =
          {0} := by
        ext j; rw [Finset.mem_inter, mem_toElection_approvals_iff]; fin_cases j <;> simp [y]
      rw [this]; decide
    have hEsize : (y.election.toElection hy.election_wf).size = 2 :=
      y.election.toElection_size hy.election_wf
    have hblen : (y.election.ballots.length : ℝ) = 3 := by norm_num [y]
    rw [hEsize] at hℓ2
    rw [hEsize, Fintype.card_fin, hblen] at hScard
    have hsub : S ⊆ (y.election.toElection hy.election_wf).activeSupporters {0, 1} ℓ 2 :=
      fun v hv ↦ (y.election.toElection hy.election_wf).mem_activeSupporters_iff.mpr
        ⟨((y.election.toElection hy.election_wf).mem_commonApprovals_iff.mp hcS) v hv, hSlt v hv⟩
    have hle_S : (S.card : ℝ) ≤
        (((y.election.toElection hy.election_wf).activeSupporters {0, 1} ℓ 2).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    interval_cases ℓ
    · have hemp : (y.election.toElection hy.election_wf).activeSupporters {0, 1} 1 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hlt := ((y.election.toElection hy.election_wf).mem_activeSupporters_iff.mp hv).2
        fin_cases v
        · change ((y.election.toElection hy.election_wf).approvals 0 ∩
            ({0, 1} : Finset (Fin 3))).card < 1 at hlt
          omega
        · change ((y.election.toElection hy.election_wf).approvals 1 ∩
            ({0, 1} : Finset (Fin 3))).card < 1 at hlt
          omega
        · change ((y.election.toElection hy.election_wf).approvals 2 ∩
            ({0, 1} : Finset (Fin 3))).card < 1 at hlt
          omega
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hle_S
      norm_num at hScard; linarith
    · have hle_2 : ((y.election.toElection hy.election_wf).activeSupporters {0, 1} 2 2).card ≤
          2 := by
        have hsub2 : (y.election.toElection hy.election_wf).activeSupporters {0, 1} 2 2 ⊆
            {1, 2} := by
          intro v hv
          have hlt := ((y.election.toElection hy.election_wf).mem_activeSupporters_iff.mp hv).2
          fin_cases v
          · change ((y.election.toElection hy.election_wf).approvals 0 ∩
              ({0, 1} : Finset (Fin 3))).card < 2 at hlt
            omega
          · decide
          · decide
        exact (Finset.card_le_card hsub2).trans (by decide)
      have hle_2r : (((y.election.toElection hy.election_wf).activeSupporters {0,
        1} 2 2).card : ℝ) ≤
          2 := by exact_mod_cast hle_2
      norm_num at hScard; linarith
  have hsatEJR : (y.election.toElection hy.election_wf).SatisfiesAlphaEJR (3 / 4 : ℝ)
      y.toCommittee :=
    (y.election.toElection hy.election_wf).satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus
      (Or.inl (by norm_num)) hsatEP
  have hsatJR : (y.election.toElection hy.election_wf).SatisfiesAlphaJR (3 / 4 : ℝ)
      y.toCommittee :=
    (y.election.toElection hy.election_wf).satisfiesAlphaJR_of_satisfiesAlphaEJR hsatEJR
  exact ⟨(mem_alphaJRVerify_iff _ _).mpr ⟨hy, by simpa using hsatJR⟩,
    (mem_alphaEJRVerify_iff _ _).mpr ⟨hy, by simpa using hsatEJR⟩,
    (mem_alphaEJRPlusVerify_iff _ _).mpr ⟨hy, by simpa using hsatEP⟩⟩

end Papers.arxiv_2510_19620
