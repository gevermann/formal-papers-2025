module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyash Gupta, Dakai Kang, Dahlia Malkhi,
   Mohammad Sadoghi, "Carry the Tail in Consensus Protocols", arXiv:2508.12173,
   https://arxiv.org/abs/2508.12173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12173.Safety
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Carry-the-Tail: `ρ`-Tail-Resilience, Lemma 3, Linearity, and Non-Vacuity

This module formalizes the positive tail-resilience, handover, combinatorial, linearity, and
non-vacuity results of Gupta, Kang, Malkhi, and Sadoghi, *"Carry the Tail in Consensus
Protocols"* (`arXiv:2508.12173`, `main.tex`), all proved
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2508_12173.no_emptyCert_of_honest_votes`: once `f + 1` honest replicas vote
  for a block `T`, no valid empty-certificate can exist for `T.view`.
* `Papers.arxiv_2508_12173.rho_tail_resilience_straggler`, `rho_tail_resilience_quorum`,
  `rho_tail_resilience_easy_case`: **Theorem 1** (`main.tex:767-790`) and straggler resilience
  (`main.tex:826`) — any Carry-valid proposal in `(T.view, y]` (with `x < T.view < y ≤ x + ρ`
  and `x ≤ b.qcBlock.view`) must extend `T` whenever `T` was proposed by an honest leader with
  `x ≤ T.qcBlock.view` and received `f + 1` honest votes (in particular, a quorum of
  `quorumSize P f` votes); in the easy case `y = T.view + 1`, `L_y` unconditionally builds a
  Carry-valid proposal extending `T` accepted by all honest replicas.
* `Papers.arxiv_2508_12173.honest_leader_learn_all`: **Lemma 3** (`lemma:learnall`,
  `main.tex:1190-1198`) — after GST, an honest leader of synchronized view `v` learns a valid QC
  at least as high as every honest replica's lock, can aggregate a fresh QC for any
  honest-voted block in the past `ρ` views, and for every view `w ∈ recentViews v ρ` either
  forms a valid empty-certificate or learns an honest replica's vote.
* `Papers.arxiv_2508_12173.honest_leader_proposes_and_all_vote_of_no_conflicting_votes`:
  sharp conditional companion to Lemma 4 (`lemma:voteall`), showing all honest replicas vote
  whenever intervening honest votes do not conflict with `highQC`.
* `Papers.arxiv_2508_12173.exists_three_consecutive_honest_leaders`: round-robin honest-trio
  pigeonhole lemma (`main.tex:1224`) on upstream `Cslib.Distributed.rotatingCoordinator`.
* `Papers.arxiv_2508_12173.newViewWordCost_honest_le`, `proposalWordCost_chain_le`,
  `viewHandoverWordCost_le`, `commitWindowWordCost_le`: **Definition 3** (Linearity,
  `main.tex:200, 210, 263, 270-271`) word-communication bounds `O(ρ · n)`, `O(ρ · (f_a + 1) · n)`,
  and `O(ρ · n^2)`.
* `Papers.arxiv_2508_12173.benign_liveness_unbounded_commits`,
  `standing_hypotheses_nonvacuous_fin4`, `standing_hypotheses_nonvacuous_fin7`: unconditional
  non-vacuity and benign-execution liveness witnesses.
-/

public section

namespace Papers.arxiv_2508_12173

open Finset
open Cslib.Distributed

/-! ### Theorem 1: `ρ`-Tail-Resilience and Straggler Resilience -/

section TailResilience

variable {P V : Type*} [Fintype P] [DecidableEq P]
  {leader : ℕ → P} {f ρ : ℕ} {F : Finset P}

/-- If at least `f + 1` honest replicas voted for `T`, no valid empty-certificate for `T.view`
can exist in any reachable state (`main.tex:784, 816`). -/
theorem no_emptyCert_of_honest_votes {st : CarryState P V}
    (hr : CarryReachable leader f ρ F st)
    {T : Block P V} {H : Finset P}
    (hHF : ∀ p ∈ H, p ∉ F) (hH : f + 1 ≤ H.card)
    (hvotes : ∀ p ∈ H, CarryMsg.vote T p ∈ st.network)
    {ec : EmptyCert P} (hec : ec.ValidIn f st.network) (hview : ec.view = T.view) :
    False := by
  have hinv := hr.inv
  obtain ⟨p, hp, hhon⟩ := honest_subset_inter_quorum hHF hH hec.1
  have hpv := hvotes p (Finset.mem_of_mem_inter_left hp)
  have hpe := hec.2 p (Finset.mem_of_mem_inter_right hp)
  rw [hview] at hpe
  exact hinv.honest_vote_not_empty hhon hpv hpe

/-- **Theorem 1** (`main.tex:767-790`) and **Straggler Resilience** (`main.tex:826`):
let `T` be a block proposed by an honest leader `leader T.view ∉ F` with `x ≤ T.qcBlock.view`
and `x < T.view < y ≤ x + ρ`, supported by at least `f + 1` honest votes `H`. Then **every**
Carry-valid proposal `b` in any view `z ∈ (T.view, y]` with `x ≤ b.qcBlock.view` extends `T`
(`b.Extends T`). -/
theorem rho_tail_resilience_straggler {st : CarryState P V}
    (hr : CarryReachable leader f ρ F st)
    {x y : ℕ} {T : Block P V} {H : Finset P}
    (hspan : y ≤ x + ρ)
    (hTx : x ≤ T.qcBlock.view) (hxT : x < T.view)
    (hleadT : leader T.view ∉ F)
    (hpropT : CarryMsg.proposal T ∈ st.network)
    (hHF : ∀ p ∈ H, p ∉ F) (hH : f + 1 ≤ H.card)
    (hvotes : ∀ p ∈ H, CarryMsg.vote T p ∈ st.network) :
    ∀ z, T.view < z → z ≤ y →
      ∀ b : Block P V, b.view = z → x ≤ b.qcBlock.view →
        b.CarryValidIn f ρ st.network → b.Extends T := by
  have hinv := hr.inv
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro hTz hzy b hbz hbx hbval
    have hposb : 0 < b.view := by omega
    obtain ⟨hqclt, hqcvalid, _⟩ := Block.qc_valid_of_carryValid hbval hposb
    have hb_ext_qc : b.Extends b.qcBlock := Block.extends_qcBlock_of_carryValid hbval
    rcases lt_trichotomy b.qcBlock.view T.view with hqlt | hqeq | hqgt
    · -- Case 3 (`x ≤ b.qcBlock.view < T.view`): Carry Rule applies to view `T.view`.
      have hwin : b.view ≤ b.qcBlock.view + ρ := by omega
      rcases Block.carry_justification hbval hwin hqlt (by omega) with
          ⟨c, hbc, hcv⟩ | ⟨ec, _, hev, heval⟩
      · have hne : c ≠ b := fun h => by rw [h, hbz] at hcv; omega
        have hcpos : 0 < c.view := by omega
        have hpropc := (Block.ancestor_carryValid_and_proposal hbval hbc).2.2 hne hcpos
        have hcT : c = T := hinv.proposal_unique c T hpropc hpropT hcv (hcv ▸ hleadT)
        rwa [← hcT]
      · exact (no_emptyCert_of_honest_votes hr hHF hH hvotes heval hev).elim
    · -- Case 2 (`b.qcBlock.view = T.view`): quorum intersection with `H` forces `b.qcBlock = T`.
      rcases hqcvalid with hgen | ⟨_, _, hcard, hvot⟩
      · rw [hgen] at hqeq; simp at hqeq; omega
      · obtain ⟨p, hp, hhon⟩ := honest_subset_inter_quorum hHF hH hcard
        have hpT := hvotes p (Finset.mem_of_mem_inter_left hp)
        have hpq := hvot p (Finset.mem_of_mem_inter_right hp)
        have hqT : b.qcBlock = T := hinv.honest_vote_unique hhon hpq hpT hqeq
        rwa [← hqT]
    · -- Case 1 (`T.view < b.qcBlock.view < z`): `b.qcBlock` has a QC, so intersects `H`,
      -- forcing `x ≤ b.qcBlock.qcBlock.view`; apply strong induction to `b.qcBlock`.
      rcases hqcvalid with hgen | ⟨_, _, hcard, hvot⟩
      · rw [hgen] at hqgt; simp at hqgt
      · obtain ⟨p, hp, hhon⟩ := honest_subset_inter_quorum hHF hH hcard
        have hpT := hvotes p (Finset.mem_of_mem_inter_left hp)
        have hpq := hvot p (Finset.mem_of_mem_inter_right hp)
        have hq_qc_ge : x ≤ b.qcBlock.qcBlock.view :=
          le_trans hTx (hinv.vote_qc_mono p hhon T b.qcBlock hpT hpq hqgt)
        have hqval := (hinv.vote_valid p hhon b.qcBlock hpq).2.2.1
        have hq_ext_T : b.qcBlock.Extends T :=
          ih b.qcBlock.view (by omega) hqgt (by omega) b.qcBlock rfl hq_qc_ge hqval
        exact Block.extends_trans hb_ext_qc hq_ext_T

/-- **Theorem 1** (`main.tex:767-769`), quorum formulation for non-`ρ`-isolated tail blocks:
if `T` is proposed by an honest leader `leader T.view ∉ F`, is not `ρ`-isolated (bracketed by
honest views `x < T.view < y ≤ x + ρ`), extends a QC of view `≥ x`, and receives a quorum `S`
of `quorumSize P f` votes (`2f + 1` when `n = 3f + 1`), then every Carry-valid proposal `b` in
`(T.view, y]` with `x ≤ b.qcBlock.view` (in particular any valid proposal by honest leader
`L_y` extending its highest QC `≥ x`) extends `T`. -/
theorem rho_tail_resilience_quorum (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {x y : ℕ} {T : Block P V} {S : Finset P}
    (hspan : y ≤ x + ρ)
    (hTx : x ≤ T.qcBlock.view) (hxT : x < T.view)
    (hleadT : leader T.view ∉ F)
    (hpropT : CarryMsg.proposal T ∈ st.network)
    (hS : quorumSize P f ≤ S.card)
    (hvotes : ∀ p ∈ S, CarryMsg.vote T p ∈ st.network) :
    ∀ z, T.view < z → z ≤ y →
      ∀ b : Block P V, b.view = z → x ≤ b.qcBlock.view →
        b.CarryValidIn f ρ st.network → b.Extends T := by
  have hHF : ∀ p ∈ S \ F, p ∉ F := fun p hp => (Finset.mem_sdiff.mp hp).2
  have hcard : f + 1 ≤ (S \ F).card := card_honest_of_quorum hn hF hS
  have hvotesH : ∀ p ∈ S \ F, CarryMsg.vote T p ∈ st.network := fun p hp =>
    hvotes p (Finset.mem_sdiff.mp hp).1
  exact rho_tail_resilience_straggler hr hspan hTx hxT hleadT hpropT hHF hcard hvotesH

/-- **Theorem 1, Easy Case** (`main.tex:776`): when `y = T.view + 1` is honest and all honest
replicas (`univ \ F`) voted for `T` and are synchronized at view `y`, honest leader `L_y`
unconditionally constructs a Carry-valid proposal `B_y` with `B_y.qcBlock = T` (hence
`B_y.Extends T`) that satisfies `VotingRule` at **every** honest replica. -/
theorem rho_tail_resilience_easy_case (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {T : Block P V} (tx : V)
    (hsync : ∀ i ∉ F, (st.replicas i).currentView = T.view + 1)
    (hvotes : ∀ i ∉ F, CarryMsg.vote T i ∈ st.network) :
    let By := Block.direct (T.view + 1) tx T (Finset.univ \ F) []
    By.view = T.view + 1 ∧
      By.qcBlock = T ∧
      By.Extends T ∧
      By.CarryValidIn f ρ st.network ∧
      ∀ i ∉ F, VotingRule f ρ st.network (st.replicas i) By := by
  have hinv := hr.inv
  have hcard_hon : quorumSize P f ≤ (Finset.univ \ F).card := quorumSize_le_card_honest hF
  obtain ⟨p₀, hp₀_mem, hp₀_hon⟩ := quorum_has_honest hn hF hcard_hon
  have hp₀_vote := hvotes p₀ hp₀_hon
  obtain ⟨hTpos, hTprop, hTval, _⟩ := hinv.vote_valid p₀ hp₀_hon T hp₀_vote
  have hqcT : HasValidQC f st.network T (Finset.univ \ F) :=
    Or.inr ⟨hTpos, hTprop, hcard_hon, fun q hq => hvotes q (Finset.mem_sdiff.mp hq).2⟩
  have hBy_val : (Block.direct (T.view + 1) tx T (Finset.univ \ F) []).CarryValidIn f ρ
      st.network := by
    refine ⟨Nat.lt_succ_self _, hqcT, hTval, fun _ u hlu huv => ?_⟩
    omega
  refine ⟨rfl, rfl, Block.extends_of_parent rfl, hBy_val, fun i hi => ?_⟩
  refine ⟨?_, hBy_val⟩
  have hlt := hinv.lock_view_lt i hi
  rw [hsync i hi] at hlt
  simp only [Block.qcBlock_direct]
  omega

end TailResilience

/-! ### Lemma 3 (`lemma:learnall`) and Sharp Conditional Lemma 4 -/

section Handover

variable {P V : Type*} [Fintype P] [DecidableEq P]
  {leader : ℕ → P} {f ρ : ℕ} {F : Finset P}

/-- **Lemma 3** (`lemma:learnall`, `main.tex:1190-1198`):
in a reachable state `st` synchronized at view `v ≥ 1` (after GST, every honest replica has
advanced to `currentView = v` and delivered its `NEW-VIEW` message to the leader of view `v`):
1. The honest replicas' locked QCs contain a valid QC `(highQC, highVoters)` in `st.network`
   whose view is `≥ (st.replicas i).lock.view` for every honest replica `i ∉ F` (and `< v`).
2. Any block `b` from `w ∈ recentViews v ρ` voted by all honest replicas yields a fresh valid
   QC `(b, univ \ F)` in `st.network`.
3. For every view `w ∈ recentViews v ρ`, **either** `EmptyCert.mk w (univ \ F)` is a valid
   empty-certificate in `st.network` (all honest replicas abstained in `w`), **or** some honest
   replica `i ∉ F` voted for a Carry-valid block `b` of view `w` (`CarryMsg.vote b i ∈ net`). -/
theorem honest_leader_learn_all (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {v : ℕ} (hsync : ∀ i ∉ F, (st.replicas i).currentView = v) :
    (∃ highQC highVoters,
        HasValidQC f st.network highQC highVoters ∧
        highQC.CarryValidIn f ρ st.network ∧
        highQC.view < v ∧
        ∀ i ∉ F, (st.replicas i).lock.view ≤ highQC.view) ∧
    (∀ w ∈ recentViews v ρ, ∀ b : Block P V,
        (∀ i ∉ F, (st.replicas i).votedIn w = some b) →
        HasValidQC f st.network b (Finset.univ \ F)) ∧
    (∀ w ∈ recentViews v ρ,
        (EmptyCert.mk w (Finset.univ \ F)).ValidIn f st.network ∨
        ∃ i ∉ F, ∃ b : Block P V,
          b.view = w ∧ CarryMsg.vote b i ∈ st.network ∧ b.CarryValidIn f ρ st.network) := by
  have hinv := hr.inv
  have hcard_hon : quorumSize P f ≤ (Finset.univ \ F).card := quorumSize_le_card_honest hF
  have hne : (Finset.univ \ F).Nonempty := by
    obtain ⟨p, hp, hhon⟩ := quorum_has_honest hn hF hcard_hon
    exact ⟨p, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Maximum lock across all honest replicas `univ \ F`.
    obtain ⟨iMax, hiMax_mem, hiMax_ge⟩ :=
      Finset.exists_max_image (Finset.univ \ F) (fun i => (st.replicas i).lock.view) hne
    have hiMax_hon : iMax ∉ F := (Finset.mem_sdiff.mp hiMax_mem).2
    obtain ⟨hqc, hqcv⟩ := hinv.lock_valid iMax hiMax_hon
    have hlt := hinv.lock_view_lt iMax hiMax_hon
    rw [hsync iMax hiMax_hon] at hlt
    exact ⟨(st.replicas iMax).lock, (st.replicas iMax).lockVoters, hqc, hqcv, hlt,
      fun i hi => hiMax_ge i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  · -- Part 2: Fresh QC aggregation from honest votes in `w ∈ recentViews v ρ`.
    intro w _ b hall
    obtain ⟨p₀, hp₀_mem⟩ := hne
    have hp₀_hon : p₀ ∉ F := (Finset.mem_sdiff.mp hp₀_mem).2
    have hbv : b.view = w := (hinv.votedIn_bounds p₀ hp₀_hon w b (hall p₀ hp₀_hon)).2.2
    have hp₀_vote : CarryMsg.vote b p₀ ∈ st.network :=
      (hinv.vote_iff_votedIn p₀ hp₀_hon b).mpr (hbv ▸ hall p₀ hp₀_hon)
    obtain ⟨hbpos, hbprop, _, _⟩ := hinv.vote_valid p₀ hp₀_hon b hp₀_vote
    refine Or.inr ⟨hbpos, hbprop, hcard_hon, fun q hq => ?_⟩
    have hq_hon : q ∉ F := (Finset.mem_sdiff.mp hq).2
    exact (hinv.vote_iff_votedIn q hq_hon b).mpr (hbv ▸ hall q hq_hon)
  · -- Part 3: Past-`ρ` learn-vote-or-empty-cert dichotomy.
    intro w hw
    obtain ⟨hwpos, hwlt, _⟩ := mem_recentViews_iff.mp hw
    by_cases hsome : ∃ i ∉ F, (st.replicas i).votedIn w ≠ none
    · obtain ⟨i, hi, hne_v⟩ := hsome
      cases hvot : (st.replicas i).votedIn w with
      | none => exact (hne_v hvot).elim
      | some b =>
        have hbv : b.view = w := (hinv.votedIn_bounds i hi w b hvot).2.2
        have hmem : CarryMsg.vote b i ∈ st.network :=
          (hinv.vote_iff_votedIn i hi b).mpr (hbv ▸ hvot)
        have hval := (hinv.vote_valid i hi b hmem).2.2.1
        exact Or.inr ⟨i, hi, b, hbv, hmem, hval⟩
    · push Not at hsome
      refine Or.inl ⟨hcard_hon, fun q hq => ?_⟩
      have hq_hon : q ∉ F := (Finset.mem_sdiff.mp hq).2
      have hlt_q : w < (st.replicas q).currentView := by rw [hsync q hq_hon]; exact hwlt
      have habs := hinv.past_vote_or_empty q hq_hon w hwpos hlt_q (hsome q hq_hon)
      exact (hinv.empty_iff_abstained q hq_hon w).mpr habs

/-- Sharp conditional companion to Lemma 4 (`lemma:voteall`, `main.tex:1201-1214`):
in a reachable state `st` synchronized at view `v ≥ 1`, if `(highQC, highVoters)` is a valid
Carry-valid QC with `highQC.view < v` dominating all honest locks, AND (when
`v ≤ highQC.view + ρ`) all honest replicas abstained in every strictly intervening view
`u ∈ (highQC.view, v)` (or equivalently, no conflicting non-extending honest vote was cast
there), then the honest leader constructs a Carry-valid direct proposal `B_v` accepted by
**every** honest replica under `VotingRule`. -/
theorem honest_leader_proposes_and_all_vote_of_abstained_gap
    (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {v : ℕ} (hsync : ∀ i ∉ F, (st.replicas i).currentView = v)
    {highQC : Block P V} {highVoters : Finset P} (tx : V)
    (hqc : HasValidQC f st.network highQC highVoters)
    (hqcv : highQC.CarryValidIn f ρ st.network)
    (hlt : highQC.view < v)
    (hdom : ∀ i ∉ F, (st.replicas i).lock.view ≤ highQC.view)
    (hgap : v ≤ highQC.view + ρ →
      ∀ u, highQC.view < u → u < v → ∀ i ∉ F, (st.replicas i).votedIn u = none) :
    let ecs := (List.range v).filterMap fun u =>
      if highQC.view < u then some (EmptyCert.mk u (Finset.univ \ F)) else none
    let Bv := Block.direct v tx highQC highVoters ecs
    Bv.view = v ∧
      Bv.qcBlock = highQC ∧
      Bv.CarryValidIn f ρ st.network ∧
      ∀ i ∉ F, VotingRule f ρ st.network (st.replicas i) Bv := by
  have hinv := hr.inv
  have hcard_hon : quorumSize P f ≤ (Finset.univ \ F).card := quorumSize_le_card_honest hF
  set ecs := (List.range v).filterMap fun u =>
    if highQC.view < u then some (EmptyCert.mk u (Finset.univ \ F)) else none
  have hBv_val : (Block.direct v tx highQC highVoters ecs).CarryValidIn f ρ st.network := by
    refine ⟨hlt, hqc, hqcv, fun hwin u hlu huv => Or.inr ?_⟩
    refine ⟨EmptyCert.mk u (Finset.univ \ F), ?_, rfl, hcard_hon, fun q hq => ?_⟩
    · simp only [Block.allEmptyCerts_direct, ecs, List.mem_filterMap, List.mem_range]
      exact ⟨u, huv, by simp [hlu]⟩
    · have hq_hon : q ∉ F := (Finset.mem_sdiff.mp hq).2
      have hlt_q : u < (st.replicas q).currentView := by rw [hsync q hq_hon]; exact huv
      have habs := hinv.past_vote_or_empty q hq_hon u (by omega) hlt_q
        (hgap hwin u hlu huv q hq_hon)
      exact (hinv.empty_iff_abstained q hq_hon u).mpr habs
  exact ⟨rfl, rfl, hBv_val, fun i hi => ⟨hdom i hi, hBv_val⟩⟩

end Handover

/-! ### Round-Robin Honest-Trio Lemma (`main.tex:1224`) -/

section RoundRobinTrio

/-- **Round-Robin Honest-Trio Combinatorial Lemma** (`main.tex:1224`):
over any replica set `P` with `3 * f + 1 ≤ |P|`, Byzantine subset `F` with `|F| ≤ f`, and
round-robin schedule `rotatingCoordinator procs fallback` (`Cslib.Distributed.RoundRobin`),
every window of `|P|` consecutive views starting at `v₀` contains a view `v` such that the
three consecutive leaders `v`, `v + 1`, and `v + 2` are all honest (`∉ F`). -/
theorem exists_three_consecutive_honest_leaders {P : Type*} [Fintype P] [DecidableEq P]
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {F : Finset P} {f : ℕ} (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (v₀ : ℕ) :
    ∃ v, v₀ ≤ v ∧ v < v₀ + Fintype.card P ∧
      rotatingCoordinator procs fallback v ∉ F ∧
      rotatingCoordinator procs fallback (v + 1) ∉ F ∧
      rotatingCoordinator procs fallback (v + 2) ∉ F := by
  let L := procs.dedup
  have hLlen : L.length = Fintype.card P := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup procs)]
    have htop : L.toFinset = Finset.univ := by
      ext p
      simp [L, hprocs p]
    rw [htop, Finset.card_univ]
  have hnpos : 0 < Fintype.card P := by omega
  have hLpos : 0 < L.length := by omega
  -- Helper: `rotatingCoordinator procs fallback r` depends only on `r % L.length`.
  have hrot_eq : ∀ r, rotatingCoordinator procs fallback r =
      L[r % L.length]'(Nat.mod_lt r hLpos) := by
    intro r
    unfold rotatingCoordinator
    have hlt : r % procs.dedup.length < procs.dedup.length := Nat.mod_lt r hLpos
    simp [L, hlt]
  -- Each bad shift `s ∈ {0, 1, 2}` hits `F` at most `|F|` times across `r ∈ Finset.range n`.
  have hshift_card : ∀ s : ℕ,
      ((Finset.range (Fintype.card P)).filter fun r =>
        rotatingCoordinator procs fallback (v₀ + r + s) ∈ F).card ≤ F.card := by
    intro s
    let g : ℕ → P := fun r => rotatingCoordinator procs fallback (v₀ + r + s)
    have hinj : Set.InjOn g (Finset.range (Fintype.card P) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      simp only [g, hrot_eq] at heq
      have hidx :
          (⟨(v₀ + r₁ + s) % L.length, Nat.mod_lt _ hLpos⟩ : Fin L.length) =
          ⟨(v₀ + r₂ + s) % L.length, Nat.mod_lt _ hLpos⟩ :=
        List.nodup_iff_injective_getElem.mp (List.nodup_dedup procs) heq
      have hmod : (v₀ + r₁ + s) % Fintype.card P = (v₀ + r₂ + s) % Fintype.card P := by
        have := congrArg Fin.val hidx
        simpa [hLlen] using this
      set n := Fintype.card P
      have hd₁ := Nat.div_add_mod (v₀ + r₁ + s) n
      have hd₂ := Nat.div_add_mod (v₀ + r₂ + s) n
      set q₁ := (v₀ + r₁ + s) / n
      set q₂ := (v₀ + r₂ + s) / n
      by_cases hlt12 : q₁ < q₂
      · have hmul : n * (q₁ + 1) ≤ n * q₂ := Nat.mul_le_mul_left n hlt12
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · by_cases hlt21 : q₂ < q₁
        · have hmul : n * (q₂ + 1) ≤ n * q₁ := Nat.mul_le_mul_left n hlt21
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · have hqeq : q₁ = q₂ := by omega
          rw [hqeq] at hd₁
          omega
    have hcard_img : (((Finset.range (Fintype.card P)).filter fun r => g r ∈ F).image g).card =
        ((Finset.range (Fintype.card P)).filter fun r => g r ∈ F).card :=
      Finset.card_image_of_injOn (hinj.mono (by
        intro r hr
        rw [Finset.mem_coe, Finset.mem_filter] at hr
        exact Finset.mem_coe.mpr hr.1))
    rw [← hcard_img]
    refine Finset.card_le_card ?_
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hr).2
  let bad₀ := (Finset.range (Fintype.card P)).filter fun r =>
    rotatingCoordinator procs fallback (v₀ + r + 0) ∈ F
  let bad₁ := (Finset.range (Fintype.card P)).filter fun r =>
    rotatingCoordinator procs fallback (v₀ + r + 1) ∈ F
  let bad₂ := (Finset.range (Fintype.card P)).filter fun r =>
    rotatingCoordinator procs fallback (v₀ + r + 2) ∈ F
  have hbad_lt : (bad₀ ∪ bad₁ ∪ bad₂).card < (Finset.range (Fintype.card P)).card := by
    have h1 : (bad₀ ∪ bad₁ ∪ bad₂).card ≤ bad₀.card + bad₁.card + bad₂.card := by
      have hu1 := Finset.card_union_le (bad₀ ∪ bad₁) bad₂
      have hu2 := Finset.card_union_le bad₀ bad₁
      omega
    have hc0 : bad₀.card ≤ F.card := hshift_card 0
    have hc1 : bad₁.card ≤ F.card := hshift_card 1
    have hc2 : bad₂.card ≤ F.card := hshift_card 2
    rw [Finset.card_range]
    omega
  obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hr_lt : r < Fintype.card P := Finset.mem_range.mp hr_mem
  refine ⟨v₀ + r, by omega, by omega, ?_, ?_, ?_⟩
  · intro h
    apply hr_not
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hr_mem, by simpa using h⟩))
  · intro h
    apply hr_not
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hr_mem, h⟩))
  · intro h
    apply hr_not
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hr_mem, h⟩)

end RoundRobinTrio

/-! ### Definition 3: Linearity / Word-Communication Complexity Bounds -/

section Linearity

variable {P V : Type*}

/-- Word-communication cost of a single `NEW-VIEW` message: view number (`1`), lock QC (`1`),
and each carried vote or empty-view share (`main.tex:200, 735-740`). -/
@[expose] def newViewWordCost {P V : Type*} : CarryMsg P V → ℕ
  | .newView _ _ _ _ rvs res => 2 + rvs.length + res.length
  | _ => 1

/-- Word-communication cost of broadcasting a block proposal `b`: header + QC (`2`), optional
reinstated chain blocks (counting each reinstated block in the chain), and attached
empty-certificates (`main.tex:210, 704-707`). -/
@[expose] def proposalWordCost {P V : Type*} : Block P V → ℕ
  | .genesis => 1
  | .direct _ _ _ _ ecs => 2 + ecs.length
  | .reinstatedBlock _ _ _ _ r ecs => 2 + ecs.length + proposalWordCost r

/-- Total word-communication cost of one view handover across `n` replicas: all `n` replicas
send `NEW-VIEW` messages to the leader, and the leader broadcasts its proposal to `n` replicas
(`main.tex:200, 210, 263`). -/
@[expose] def viewHandoverWordCost {P V : Type*} [Fintype P]
    (nvMsgs : P → CarryMsg P V) (prop : Block P V) : ℕ :=
  Finset.univ.sum (fun i => newViewWordCost (nvMsgs i)) +
    Fintype.card P * proposalWordCost prop

/-- Every honest `NEW-VIEW` message produced by `exitViewState` carries at most `ρ` vote/empty
shares and therefore incurs at most `ρ + 2` words (`main.tex:200, 735-740`). -/
theorem newViewWordCost_honest_le (ρ : ℕ) (r : ReplicaState P V) (i : P) :
    let v := r.currentView
    let rvs := (recentViews (v + 1) ρ).filterMap r.votedIn
    let res := (recentViews (v + 1) ρ).filter fun w => (r.votedIn w).isNone
    newViewWordCost (CarryMsg.newView (v + 1) i r.lock r.lockVoters rvs res) ≤ ρ + 2 := by
  dsimp only [newViewWordCost]
  have hpart : ∀ (l : List ℕ) (f : ℕ → Option (Block P V)),
      (l.filterMap f).length + (l.filter fun w => (f w).isNone).length = l.length := by
    intro l f
    induction l with
    | nil => rfl
    | cons a as ih =>
      cases hfa : f a with
      | none =>
        simp only [List.filterMap_cons, hfa, List.filter_cons, Option.isNone_none,
          ↓reduceIte, List.length_cons]
        omega
      | some b =>
        simp only [List.filterMap_cons, hfa, List.filter_cons, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
  have hsum := hpart (recentViews (r.currentView + 1) ρ) r.votedIn
  have hlen := length_recentViews_le (r.currentView + 1) ρ
  omega

/-- A `direct` proposal with at most `ρ` attached empty-certificates has word cost at most
`ρ + 2`. -/
theorem proposalWordCost_direct_le {v : ℕ} {tx : V} {q : Block P V} {vs : Finset P}
    {ecs : List (EmptyCert P)} {ρ : ℕ} (hecs : ecs.length ≤ ρ) :
    proposalWordCost (Block.direct v tx q vs ecs) ≤ ρ + 2 := by
  simp only [proposalWordCost]
  omega

/-- A single view handover across `n = Fintype.card P` replicas where every `NEW-VIEW` message
has cost `≤ ρ + 2` and the leader proposal has cost `≤ 2 * ρ + 2` incurs at most
`(3 * ρ + 4) * n` words (`O(ρ · n)`, `main.tex:200, 210, 263`). -/
theorem viewHandoverWordCost_le [Fintype P] {ρ : ℕ} (nvMsgs : P → CarryMsg P V) (prop : Block P V)
    (hnv : ∀ i : P, newViewWordCost (nvMsgs i) ≤ ρ + 2)
    (hprop : proposalWordCost prop ≤ 2 * ρ + 2) :
    viewHandoverWordCost nvMsgs prop ≤ (3 * ρ + 4) * Fintype.card P := by
  unfold viewHandoverWordCost
  have hsum : Finset.univ.sum (fun i => newViewWordCost (nvMsgs i)) ≤
      Fintype.card P * (ρ + 2) := by
    calc
      Finset.univ.sum (fun i => newViewWordCost (nvMsgs i))
        ≤ Finset.univ.sum (fun _ : P => ρ + 2) := Finset.sum_le_sum fun i _ => hnv i
      _ = Fintype.card P * (ρ + 2) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
  have hpmul : Fintype.card P * proposalWordCost prop ≤ Fintype.card P * (2 * ρ + 2) :=
    Nat.mul_le_mul_left _ hprop
  have hlin : Fintype.card P * (ρ + 2) + Fintype.card P * (2 * ρ + 2) =
      (3 * ρ + 4) * Fintype.card P := by
    calc
      Fintype.card P * (ρ + 2) + Fintype.card P * (2 * ρ + 2)
        = Fintype.card P * ((ρ + 2) + (2 * ρ + 2)) := (Nat.mul_add _ _ _).symm
      _ = Fintype.card P * (3 * ρ + 4) := by congr 1; omega
      _ = (3 * ρ + 4) * Fintype.card P := Nat.mul_comm _ _
  omega

/-- **Definition 3 (Linearity, `main.tex:269-271`)**:
across any window of `m` views (in particular `m = f_a + 3` for a commit facing `f_a` faulty
views, or `m = c * n` for `O(n)` commits), total word-communication cost is at most
`m * (3 * ρ + 4) * n` (`O((f_a + 1) · n)` for fixed `ρ`, and `O(n^2)` across `O(n)` views). -/
theorem multiViewWordCost_le [Fintype P] {ρ m : ℕ}
    (nvMsgs : ℕ → P → CarryMsg P V) (props : ℕ → Block P V)
    (hnv : ∀ v < m, ∀ i : P, newViewWordCost (nvMsgs v i) ≤ ρ + 2)
    (hprop : ∀ v < m, proposalWordCost (props v) ≤ 2 * ρ + 2) :
    (Finset.range m).sum (fun v => viewHandoverWordCost (nvMsgs v) (props v)) ≤
      m * ((3 * ρ + 4) * Fintype.card P) := by
  have hle : (Finset.range m).sum (fun v => viewHandoverWordCost (nvMsgs v) (props v)) ≤
      (Finset.range m).sum (fun _ => (3 * ρ + 4) * Fintype.card P) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hvlt := Finset.mem_range.mp hv
    exact viewHandoverWordCost_le (nvMsgs v) (props v) (hnv v hvlt) (hprop v hvlt)
  calc
    (Finset.range m).sum (fun v => viewHandoverWordCost (nvMsgs v) (props v))
      ≤ (Finset.range m).sum (fun _ => (3 * ρ + 4) * Fintype.card P) := hle
    _ = m * ((3 * ρ + 4) * Fintype.card P) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]

end Linearity

/-! ### Positive Non-Vacuity & Benign-Execution Liveness Witnesses -/

section NonVacuity

/-- Concrete non-degenerate standing-hypothesis witness on `Fin 4` (`f = 1`, `n = 4 = 3f + 1`,
`F = {3}`, `ρ = 3`) with round-robin leaders `rotatingCoordinator`, showing all standing
hypotheses and non-`ρ`-isolation are jointly inhabited. -/
theorem standing_hypotheses_nonvacuous_fin4 :
    let P := Fin 4
    let F : Finset P := {3}
    let procs : List P := [0, 1, 2, 3]
    let leader : ℕ → P := rotatingCoordinator procs 0
    3 * 1 + 1 ≤ Fintype.card P ∧
      F.card ≤ 1 ∧
      quorumSize P 1 = 3 ∧
      (∀ p : P, p ∈ procs) ∧
      ¬ IsRhoIsolated leader F 3 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hiso
  apply hiso
  refine ⟨0, 2, ?_, ?_, by omega, by omega, by omega⟩ <;> decide

/-- Concrete non-degenerate standing-hypothesis witness on `Fin 7` (`f = 2`, `n = 7 = 3f + 1`,
`F = {5, 6}`, `ρ = 6` matching `main.tex:245`) with round-robin leaders. -/
theorem standing_hypotheses_nonvacuous_fin7 :
    let P := Fin 7
    let F : Finset P := {5, 6}
    let procs : List P := [0, 1, 2, 3, 4, 5, 6]
    let leader : ℕ → P := rotatingCoordinator procs 0
    3 * 2 + 1 ≤ Fintype.card P ∧
      F.card ≤ 2 ∧
      quorumSize P 2 = 5 ∧
      (∀ p : P, p ∈ procs) ∧
      ¬ IsRhoIsolated leader F 6 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hiso
  apply hiso
  refine ⟨0, 2, ?_, ?_, by omega, by omega, by omega⟩ <;> decide

private def benignBlock {P V : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (tx : V) : ℕ → Block P V
  | 0 => .genesis
  | v + 1 => Block.direct (v + 1) tx (benignBlock F tx v) (Finset.univ \ F) []

private theorem benignBlock_view {P V : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (tx : V) (v : ℕ) : (benignBlock F tx v).view = v := by
  cases v <;> rfl

private theorem benignBlock_qcBlock {P V : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (tx : V) (v : ℕ) :
    (benignBlock F tx (v + 1)).qcBlock = benignBlock F tx v := rfl

private theorem benignBlock_inj {P V : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (tx : V) {u v : ℕ}
    (h : benignBlock F tx u = benignBlock F tx v) : u = v := by
  have := congrArg Block.view h
  simpa [benignBlock_view] using this

private def voteStepState {P V : Type*} [DecidableEq P]
    (b : Block P V) (st : CarryState P V) (i : P) : CarryState P V :=
  { network := insert (CarryMsg.vote b i) st.network
    replicas := Function.update st.replicas i
      { st.replicas i with
        lock := b.qcBlock
        lockVoters := b.qcVoters
        highestVote := b
        votedIn := Function.update (st.replicas i).votedIn b.view (some b) } }

private def commitStepState {P V : Type*} [DecidableEq P]
    (b : Block P V) (st : CarryState P V) (i : P) : CarryState P V :=
  { st with
    replicas := Function.update st.replicas i
      { st.replicas i with
        committed := insert b (st.replicas i).committed } }

/-- Unconditional positive non-vacuity and benign-liveness theorem:
for **every** replica set `P` with `3 * f + 1 ≤ |P|`, Byzantine set `F` with `|F| ≤ f`,
tail window `ρ : ℕ`, payload `tx : V`, and round-robin schedule `rotatingCoordinator`, there
exists a concrete reachable `ViewTrace` satisfying `SatisfiesLiveness` (committing an
unbounded number of distinct honest-leader blocks). This certifies that the operational model,
`CarryValidIn`, `VotingRule`, `CommitRule`, and `SatisfiesLiveness` are genuinely non-vacuous. -/
theorem benign_liveness_unbounded_commits {P V : Type*} [Fintype P] [DecidableEq P]
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {F : Finset P} {f ρ : ℕ} (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (tx : V) :
    ∃ tr : ViewTrace V (rotatingCoordinator procs fallback) f ρ F,
      SatisfiesLiveness tr := by
  classical
  let leader := rotatingCoordinator procs fallback
  let honList : List P := (Finset.univ \ F).toList
  have hmem_hon : ∀ p, p ∈ honList ↔ p ∉ F := by
    intro p; simp [honList]
  have hnodup_hon : honList.Nodup := Finset.nodup_toList _
  have hcard_hon : quorumSize P f ≤ (Finset.univ \ F).card := quorumSize_le_card_honest hF
  -- Construct the benign view-by-view state sequence recursively:
  -- at view `v ≥ 1`, leader proposes `benignBlock F tx v`, all honest replicas vote,
  -- if `v ≥ 2` all honest replicas commit `benignBlock F tx (v - 1)`, then all honest exit.
  let proposeStage : ℕ → CarryState P V → CarryState P V := fun v st =>
    let b := benignBlock F tx v
    if leader v ∈ F then
      { st with network := insert (CarryMsg.proposal b) st.network }
    else
      { network := insert (CarryMsg.proposal b) st.network
        replicas := Function.update st.replicas (leader v)
          { st.replicas (leader v) with
            proposedIn := insert v (st.replicas (leader v)).proposedIn } }
  let voteStage : ℕ → CarryState P V → CarryState P V := fun v st =>
    honList.foldl (voteStepState (benignBlock F tx v)) st
  let commitStage : ℕ → CarryState P V → CarryState P V := fun v st =>
    match v with
    | 0 | 1 => st
    | k + 2 => honList.foldl (commitStepState (benignBlock F tx (k + 1))) st
  let exitStage : CarryState P V → CarryState P V := fun st =>
    honList.foldl (exitViewState ρ) st
  let viewAdvance : ℕ → CarryState P V → CarryState P V := fun v st =>
    exitStage (commitStage v (voteStage v (proposeStage v st)))
  let stateSeq : ℕ → CarryState P V := fun v =>
    Nat.rec (initCarryState P V)
      (fun k prev => match k with
        | 0 => initCarryState P V
        | m + 1 => viewAdvance (m + 1) prev) v
  -- Fold helpers for `voteStage`, `commitStage`, and `exitStage`.
  have hfold_vote : ∀ (l : List P) (hl : l.Nodup) (b : Block P V) (s : CarryState P V),
      (∀ p ∈ l, p ∉ F) →
      (∀ p ∈ l, (s.replicas p).currentView = b.view) →
      (∀ p ∈ l, (s.replicas p).votedIn b.view = none) →
      CarryMsg.proposal b ∈ s.network →
      (∀ p ∈ l, VotingRule f ρ s.network (s.replicas p) b) →
      CarryReachable leader f ρ F s →
      CarryReachable leader f ρ F (l.foldl (voteStepState b) s) ∧
        s.network ⊆ (l.foldl (voteStepState b) s).network ∧
        (∀ p ∈ l, CarryMsg.vote b p ∈ (l.foldl (voteStepState b) s).network) ∧
        (∀ p, ((l.foldl (voteStepState b) s).replicas p).currentView =
          (s.replicas p).currentView) ∧
        (∀ p, ((l.foldl (voteStepState b) s).replicas p).proposedIn =
          (s.replicas p).proposedIn) ∧
        (∀ p, ((l.foldl (voteStepState b) s).replicas p).committed =
          (s.replicas p).committed) ∧
        (∀ p ∈ l, ((l.foldl (voteStepState b) s).replicas p).lock = b.qcBlock) ∧
        (∀ p w, w ≠ b.view →
          ((l.foldl (voteStepState b) s).replicas p).votedIn w = (s.replicas p).votedIn w) ∧
        (∀ p ∉ l, (l.foldl (voteStepState b) s).replicas p = s.replicas p) := by
    intro l
    induction l with
    | nil =>
      intro _ _ s _ _ _ _ _ hrs
      exact ⟨hrs, Set.Subset.rfl, fun _ h => by simp at h, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ h => by simp at h, fun _ _ _ => rfl, fun _ _ => rfl⟩
    | cons a as ih =>
      intro hl b s hhon hcv hnv hprop hrule hrs
      rw [List.nodup_cons] at hl
      have ha_hon := hhon a List.mem_cons_self
      have ha_cv := hcv a List.mem_cons_self
      have ha_nv := hnv a List.mem_cons_self
      have ha_rule := hrule a List.mem_cons_self
      have hstep_a : CarryStep leader f ρ F s (voteStepState b s a) :=
        CarryStep.honestVote ha_hon ha_cv.symm ha_nv hprop ha_rule
      have hrs' := CarryReachable.step hrs hstep_a
      have hsub_a : s.network ⊆ (voteStepState b s a).network := Set.subset_insert _ _
      have hrec := ih hl.2 b (voteStepState b s a)
        (fun p hp => hhon p (List.mem_cons_of_mem a hp))
        (fun p hp => by
          have hne : p ≠ a := fun h => hl.1 (h ▸ hp)
          simp only [voteStepState, Function.update_of_ne hne]
          exact hcv p (List.mem_cons_of_mem a hp))
        (fun p hp => by
          have hne : p ≠ a := fun h => hl.1 (h ▸ hp)
          simp only [voteStepState, Function.update_of_ne hne]
          exact hnv p (List.mem_cons_of_mem a hp))
        (hsub_a hprop)
        (fun p hp => by
          have hne : p ≠ a := fun h => hl.1 (h ▸ hp)
          simp only [voteStepState, Function.update_of_ne hne]
          have hrp := hrule p (List.mem_cons_of_mem a hp)
          exact ⟨hrp.1, hrp.2.mono hsub_a⟩)
        hrs'
      obtain ⟨hr_fin, hsub_as, hv_as, hcv_as, hpr_as, hcm_as, hlk_as, hvot_as, hoth_as⟩ := hrec
      simp only [List.foldl_cons]
      refine ⟨hr_fin, hsub_a.trans hsub_as, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hsub_as (Set.mem_insert _ _)
        · exact hv_as p hp'
      · intro p
        rw [hcv_as p]
        by_cases hpa : p = a
        · subst hpa; simp [voteStepState]
        · simp [voteStepState, hpa]
      · intro p
        rw [hpr_as p]
        by_cases hpa : p = a
        · subst hpa; simp [voteStepState]
        · simp [voteStepState, hpa]
      · intro p
        rw [hcm_as p]
        by_cases hpa : p = a
        · subst hpa; simp [voteStepState]
        · simp [voteStepState, hpa]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hoth_as p hl.1]; simp [voteStepState]
        · exact hlk_as p hp'
      · intro p w hne
        rw [hvot_as p w hne]
        by_cases hpa : p = a
        · subst hpa; simp [voteStepState, Function.update_of_ne hne]
        · simp [voteStepState, hpa]
      · intro p hp
        have hpa : p ≠ a := fun h => hp (h ▸ List.mem_cons_self)
        have hpas : p ∉ as := fun h => hp (List.mem_cons_of_mem a h)
        rw [hoth_as p hpas]
        simp [voteStepState, hpa]
  have hfold_commit : ∀ (l : List P) (b₀ b₁ : Block P V) (vs₀ vs₁ : Finset P)
      (s : CarryState P V),
      (∀ p ∈ l, p ∉ F) →
      HasValidQC f s.network b₀ vs₀ →
      HasValidQC f s.network b₁ vs₁ →
      b₁.view = b₀.view + 1 →
      b₁.qcBlock = b₀ →
      CarryReachable leader f ρ F s →
      CarryReachable leader f ρ F (l.foldl (commitStepState b₀) s) ∧
        (l.foldl (commitStepState b₀) s).network = s.network ∧
        (∀ p, ((l.foldl (commitStepState b₀) s).replicas p).currentView =
          (s.replicas p).currentView) ∧
        (∀ p, ((l.foldl (commitStepState b₀) s).replicas p).proposedIn =
          (s.replicas p).proposedIn) ∧
        (∀ p, ((l.foldl (commitStepState b₀) s).replicas p).lock =
          (s.replicas p).lock) ∧
        (∀ p, ((l.foldl (commitStepState b₀) s).replicas p).votedIn =
          (s.replicas p).votedIn) ∧
        (∀ p, (s.replicas p).committed ⊆
          ((l.foldl (commitStepState b₀) s).replicas p).committed) ∧
        (∀ p ∈ l, Committed (l.foldl (commitStepState b₀) s) p b₀) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ _ s _ _ _ _ _ hrs
      exact ⟨hrs, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => Set.Subset.rfl, fun _ h => by simp at h⟩
    | cons a as ih =>
      intro b₀ b₁ vs₀ vs₁ s hhon hqc₀ hqc₁ hcon hlink hrs
      have hstep_a : CarryStep leader f ρ F s (commitStepState b₀ s a) :=
        CarryStep.honestCommit (hhon a List.mem_cons_self) hqc₀ hqc₁ hcon hlink
          (Block.extends_refl b₀)
      have hrs' := CarryReachable.step hrs hstep_a
      have hrec := ih b₀ b₁ vs₀ vs₁ (commitStepState b₀ s a)
        (fun p hp => hhon p (List.mem_cons_of_mem a hp)) hqc₀ hqc₁ hcon hlink hrs'
      obtain ⟨hr_fin, hnet_as, hcv_as, hpr_as, hlk_as, hvot_as, hsub_cm, hcm_as⟩ := hrec
      simp only [List.foldl_cons]
      refine ⟨hr_fin, hnet_as, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p
        rw [hcv_as p]
        by_cases hpa : p = a
        · subst hpa; simp [commitStepState]
        · simp [commitStepState, hpa]
      · intro p
        rw [hpr_as p]
        by_cases hpa : p = a
        · subst hpa; simp [commitStepState]
        · simp [commitStepState, hpa]
      · intro p
        rw [hlk_as p]
        by_cases hpa : p = a
        · subst hpa; simp [commitStepState]
        · simp [commitStepState, hpa]
      · intro p
        rw [hvot_as p]
        by_cases hpa : p = a
        · subst hpa; simp [commitStepState]
        · simp [commitStepState, hpa]
      · intro p
        refine Set.Subset.trans ?_ (hsub_cm p)
        by_cases hpa : p = a
        · subst hpa; simp only [commitStepState, Function.update_self]; exact Set.subset_insert _ _
        · simp [commitStepState, hpa]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hsub_cm p (by simp [commitStepState])
        · exact hcm_as p hp'
  have hfold_exit : ∀ (l : List P) (hl : l.Nodup) (s : CarryState P V),
      (∀ p ∈ l, p ∉ F) →
      CarryReachable leader f ρ F s →
      CarryReachable leader f ρ F (l.foldl (exitViewState ρ) s) ∧
        s.network ⊆ (l.foldl (exitViewState ρ) s).network ∧
        (∀ p ∈ l, ((l.foldl (exitViewState ρ) s).replicas p).currentView =
          (s.replicas p).currentView + 1) ∧
        (∀ p, ((l.foldl (exitViewState ρ) s).replicas p).proposedIn =
          (s.replicas p).proposedIn) ∧
        (∀ p, ((l.foldl (exitViewState ρ) s).replicas p).lock =
          (s.replicas p).lock) ∧
        (∀ p, ((l.foldl (exitViewState ρ) s).replicas p).votedIn =
          (s.replicas p).votedIn) ∧
        (∀ p, ((l.foldl (exitViewState ρ) s).replicas p).committed =
          (s.replicas p).committed) ∧
        (∀ p ∉ l, (l.foldl (exitViewState ρ) s).replicas p = s.replicas p) := by
    intro l
    induction l with
    | nil =>
      intro _ s _ hrs
      exact ⟨hrs, Set.Subset.rfl, fun _ h => by simp at h, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    | cons a as ih =>
      intro hl s hhon hrs
      rw [List.nodup_cons] at hl
      have hstep_a : CarryStep leader f ρ F s (exitViewState ρ s a) :=
        CarryStep.honestExitView (hhon a List.mem_cons_self)
      have hrs' := CarryReachable.step hrs hstep_a
      have hsub_a : s.network ⊆ (exitViewState ρ s a).network :=
        exitViewState_network_subset ρ s a
      have hrec := ih hl.2 (exitViewState ρ s a)
        (fun p hp => hhon p (List.mem_cons_of_mem a hp)) hrs'
      obtain ⟨hr_fin, hsub_as, hcv_as, hpr_as, hlk_as, hvot_as, hcm_as, hoth_as⟩ := hrec
      simp only [List.foldl_cons]
      refine ⟨hr_fin, hsub_a.trans hsub_as, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hoth_as p hl.1, exitViewState_currentView_self]
        · have hne : p ≠ a := fun h => hl.1 (h ▸ hp')
          rw [hcv_as p hp', exitViewState_replicas_ne ρ s hne]
      · intro p; rw [hpr_as p, exitViewState_proposedIn]
      · intro p; rw [hlk_as p, exitViewState_lock]
      · intro p; rw [hvot_as p, exitViewState_votedIn]
      · intro p; rw [hcm_as p, exitViewState_committed]
      · intro p hp
        have hpa : p ≠ a := fun h => hp (h ▸ List.mem_cons_self)
        have hpas : p ∉ as := fun h => hp (List.mem_cons_of_mem a h)
        rw [hoth_as p hpas, exitViewState_replicas_ne ρ s hpa]
  -- Inductive invariant for `stateSeq (v + 1)` (start of view `v + 1`), plus monotonicity.
  have hmain : ∀ v : ℕ,
      let st := stateSeq (v + 1)
      CarryReachable leader f ρ F st ∧
        (∀ i ∉ F, (st.replicas i).currentView = v + 1) ∧
        (∀ i ∉ F, ∀ w, v + 1 ≤ w → w ∉ (st.replicas i).proposedIn) ∧
        (∀ i ∉ F, ∀ w, v + 1 ≤ w → (st.replicas i).votedIn w = none) ∧
        (∀ i ∉ F, (st.replicas i).lock.view ≤ v) ∧
        HasValidQC f st.network (benignBlock F tx v) (Finset.univ \ F) ∧
        (benignBlock F tx v).CarryValidIn f ρ st.network ∧
        (∀ k, 1 ≤ k → k < v → ∀ i ∉ F, Committed st i (benignBlock F tx k)) ∧
        ((stateSeq v).network ⊆ st.network ∧
          ∀ i, ((stateSeq v).replicas i).committed ⊆ (st.replicas i).committed) := by
    intro v
    induction v with
    | zero =>
      refine ⟨CarryReachable.init, fun _ _ => rfl, fun _ _ _ _ h => False.elim h,
        fun _ _ _ _ => rfl, fun _ _ => Nat.le_refl 0, Or.inl rfl, trivial,
        fun k h1 h2 => by omega, Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
    | succ v ih =>
      obtain ⟨hr, hcv, hpr, hnv_ge, hlk, hqc_v, hval_v, hcm_prev, _⟩ := ih
      set st := stateSeq (v + 1)
      set b := benignBlock F tx (v + 1)
      have hb_val : b.CarryValidIn f ρ st.network := by
        refine ⟨by simp [benignBlock_view], hqc_v, hval_v, fun _ u hlu huv => ?_⟩
        simp only [benignBlock_view] at hlu
        omega
      -- Step 1: `proposeStage (v + 1) st`
      have hprop_st : CarryReachable leader f ρ F (proposeStage (v + 1) st) ∧
          st.network ⊆ (proposeStage (v + 1) st).network ∧
          CarryMsg.proposal b ∈ (proposeStage (v + 1) st).network ∧
          (∀ p, ((proposeStage (v + 1) st).replicas p).currentView =
            (st.replicas p).currentView) ∧
          (∀ p, ((proposeStage (v + 1) st).replicas p).lock = (st.replicas p).lock) ∧
          (∀ p, ((proposeStage (v + 1) st).replicas p).votedIn = (st.replicas p).votedIn) ∧
          (∀ p, ((proposeStage (v + 1) st).replicas p).committed = (st.replicas p).committed) ∧
          (∀ p ∉ F, ∀ w, v + 2 ≤ w → w ∉ ((proposeStage (v + 1) st).replicas p).proposedIn) := by
        dsimp only [proposeStage]
        by_cases hlf : leader (v + 1) ∈ F
        · simp only [hlf, ↓reduceIte]
          have hstep : CarryStep leader f ρ F st
              { st with network := insert (CarryMsg.proposal b) st.network } :=
            CarryStep.byzSend (by simpa [CarryMsg.signer_proposal, b, benignBlock_view] using hlf)
          exact ⟨CarryReachable.step hr hstep, Set.subset_insert _ _, Set.mem_insert _ _,
            fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial,
            fun p hp w hw => hpr p hp w (by omega)⟩
        · simp only [hlf, ↓reduceIte]
          have hstep : CarryStep leader f ρ F st
              { network := insert (CarryMsg.proposal b) st.network
                replicas := Function.update st.replicas (leader (v + 1))
                  { st.replicas (leader (v + 1)) with
                    proposedIn := insert (v + 1) (st.replicas (leader (v + 1))).proposedIn } } := by
            have hstep' := CarryStep.honestPropose (leader := leader) (f := f) (ρ := ρ) (F := F)
              (b := b) (by simpa [b, benignBlock_view] using hlf)
              (by simp [b, benignBlock_view])
              (by simpa [b, benignBlock_view] using hpr (leader (v + 1)) hlf (v + 1) le_rfl)
              hb_val
            simpa [b, benignBlock_view] using hstep'
          refine ⟨CarryReachable.step hr hstep, Set.subset_insert _ _, Set.mem_insert _ _,
            fun p => by by_cases hp : p = leader (v + 1) <;> simp [hp],
            fun p => by by_cases hp : p = leader (v + 1) <;> simp [hp],
            fun p => by by_cases hp : p = leader (v + 1) <;> simp [hp],
            fun p => by by_cases hp : p = leader (v + 1) <;> simp [hp],
            fun p hp w hw => ?_⟩
          by_cases hpl : p = leader (v + 1)
          · subst hpl
            simp only [Function.update_self, Set.mem_insert_iff]
            rintro (rfl | hold)
            · omega
            · exact hpr (leader (v + 1)) hp w (by omega) hold
          · simp only [Function.update_of_ne hpl]
            exact hpr p hp w (by omega)
      obtain ⟨hr₁, hsub₁, hprop_in₁, hcv₁, hlk₁, hvot₁, hcm₁, hpr₁⟩ := hprop_st
      set st₁ := proposeStage (v + 1) st
      -- Step 2: `voteStage (v + 1) st₁`
      have hv_res := hfold_vote honList hnodup_hon b st₁
        (fun p hp => (hmem_hon p).mp hp)
        (fun p hp => by
          rw [hcv₁ p, hcv p ((hmem_hon p).mp hp), benignBlock_view])
        (fun p hp => by
          rw [hvot₁ p, benignBlock_view]
          exact hnv_ge p ((hmem_hon p).mp hp) (v + 1) le_rfl)
        hprop_in₁
        (fun p hp => by
          have hp_hon := (hmem_hon p).mp hp
          refine ⟨?_, hb_val.mono hsub₁⟩
          rw [hlk₁ p, benignBlock_qcBlock, benignBlock_view]
          exact hlk p hp_hon)
        hr₁
      obtain ⟨hr₂, hsub₂, hvotes₂, hcv₂, hpr₂, hcm₂, hlk₂, hvot₂, _⟩ := hv_res
      set st₂ := voteStage (v + 1) st₁
      have hqc_b₂ : HasValidQC f st₂.network b (Finset.univ \ F) :=
        Or.inr ⟨by simp [b, benignBlock_view], hsub₂ hprop_in₁, hcard_hon,
          fun q hq => hvotes₂ q ((hmem_hon q).mpr (Finset.mem_sdiff.mp hq).2)⟩
      -- Step 3: `commitStage (v + 1) st₂`
      have hcomm_st : CarryReachable leader f ρ F (commitStage (v + 1) st₂) ∧
          (commitStage (v + 1) st₂).network = st₂.network ∧
          (∀ p, ((commitStage (v + 1) st₂).replicas p).currentView =
            (st₂.replicas p).currentView) ∧
          (∀ p, ((commitStage (v + 1) st₂).replicas p).proposedIn =
            (st₂.replicas p).proposedIn) ∧
          (∀ p, ((commitStage (v + 1) st₂).replicas p).lock = (st₂.replicas p).lock) ∧
          (∀ p, ((commitStage (v + 1) st₂).replicas p).votedIn = (st₂.replicas p).votedIn) ∧
          (∀ p, (st₂.replicas p).committed ⊆
            ((commitStage (v + 1) st₂).replicas p).committed) ∧
          (1 ≤ v → ∀ i ∉ F, Committed (commitStage (v + 1) st₂) i (benignBlock F tx v)) := by
        cases v with
        | zero =>
          exact ⟨hr₂, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun _ => Set.Subset.rfl, fun h => by omega⟩
        | succ k =>
          have hqc_prev₂ : HasValidQC f st₂.network (benignBlock F tx (k + 1)) (Finset.univ \ F) :=
            hqc_v.mono (hsub₁.trans hsub₂)
          have hcm_res := hfold_commit honList (benignBlock F tx (k + 1)) b
            (Finset.univ \ F) (Finset.univ \ F) st₂
            (fun p hp => (hmem_hon p).mp hp)
            hqc_prev₂ hqc_b₂ (by simp [b, benignBlock_view]) rfl hr₂
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcm_res
          exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ i hi => h8 i ((hmem_hon i).mpr hi)⟩
      obtain ⟨hr₃, hnet₃, hcv₃, hpr₃, hlk₃, hvot₃, hcm_sub₃, hcm_new₃⟩ := hcomm_st
      set st₃ := commitStage (v + 1) st₂
      -- Step 4: `exitStage st₃`
      have he_res := hfold_exit honList hnodup_hon st₃ (fun p hp => (hmem_hon p).mp hp) hr₃
      obtain ⟨hr₄, hsub₄, hcv₄, hpr₄, hlk₄, hvot₄, hcm₄, _⟩ := he_res
      have hnet_tot : st.network ⊆ (exitStage st₃).network :=
        (hsub₁.trans hsub₂).trans (hnet₃ ▸ hsub₄)
      refine ⟨hr₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnet_tot, ?_⟩
      · intro i hi
        rw [hcv₄ i ((hmem_hon i).mpr hi), hcv₃ i, hcv₂ i, hcv₁ i, hcv i hi]
      · intro i hi w hw
        rw [hpr₄ i, hpr₃ i, hpr₂ i]
        exact hpr₁ i hi w hw
      · intro i hi w hw
        rw [hvot₄ i, hvot₃ i, hvot₂ i w (by simp [b, benignBlock_view]; omega), hvot₁ i]
        exact hnv_ge i hi w (by omega)
      · intro i hi
        rw [hlk₄ i, hlk₃ i, hlk₂ i ((hmem_hon i).mpr hi), benignBlock_qcBlock, benignBlock_view]
        omega
      · exact hqc_b₂.mono (hnet₃ ▸ hsub₄)
      · exact hb_val.mono hnet_tot
      · intro k hk1 hklt i hi
        rw [committed_iff, hcm₄ i]
        by_cases hkv : k = v
        · subst hkv
          exact hcm_new₃ hk1 i hi
        · exact hcm_sub₃ i (by rw [hcm₂ i, hcm₁ i]; exact hcm_prev k hk1 (by omega) i hi)
      · intro i
        rw [hcm₄ i]
        have hsub12 : (st.replicas i).committed ⊆ (st₂.replicas i).committed := by
          rw [hcm₂ i, hcm₁ i]
        exact hsub12.trans (hcm_sub₃ i)
  -- Package `stateSeq` into a `ViewTrace` and prove `SatisfiesLiveness`.
  let tr : ViewTrace V leader f ρ F :=
    { state := stateSeq
      reachable := fun v => by
        cases v with
        | zero => exact CarryReachable.init
        | succ k => exact (hmain k).1
      net_mono := fun v => (hmain v).2.2.2.2.2.2.2.2.1
      committed_mono := fun v i => (hmain v).2.2.2.2.2.2.2.2.2 i
      view_sync := fun v hv i hi => by
        cases v with
        | zero => omega
        | succ k => exact (hmain k).2.1 i hi }
  refine ⟨tr, fun k => ?_⟩
  -- Pick any honest replica `i₀ ∉ F`.
  obtain ⟨i₀, _, hi₀_hon⟩ := quorum_has_honest hn hF hcard_hon
  -- Using `exists_three_consecutive_honest_leaders`, every window of `n` views contains an
  -- honest view `≥ 1`; construct `k` distinct honest views `u j` with `u j ≥ 1`.
  have hex_hon : ∀ m : ℕ, ∃ u, m + 1 ≤ u ∧ leader u ∉ F := by
    intro m
    obtain ⟨u, hge, _, hhon, _, _⟩ :=
      exists_three_consecutive_honest_leaders hprocs fallback hn hF (m + 1)
    exact ⟨u, hge, hhon⟩
  let honView : ℕ → ℕ := fun j =>
    Nat.rec (Classical.choose (hex_hon 0))
      (fun _ prev => Classical.choose (hex_hon prev)) j
  have hhonView_spec : ∀ j, 1 ≤ honView j ∧ leader (honView j) ∉ F := by
    intro j
    induction j with
    | zero =>
      dsimp only [honView]
      have h := Classical.choose_spec (hex_hon 0)
      exact ⟨h.1, h.2⟩
    | succ j ih =>
      dsimp only [honView]
      have h := Classical.choose_spec (hex_hon (honView j))
      exact ⟨Nat.le_trans (Nat.le_add_left 1 (honView j)) h.1, h.2⟩
  have hhonView_strict : StrictMono honView := strictMono_nat_of_lt_succ fun j => by
    dsimp only [honView]
    have h := Classical.choose_spec (hex_hon (honView j))
    exact Nat.lt_of_succ_le h.1
  let vMax := (Finset.range k).sup honView + 2
  let S : Finset (Block P V) := (Finset.range k).image fun j => benignBlock F tx (honView j)
  refine ⟨vMax + 1, i₀, S, hi₀_hon, ?_, ?_⟩
  · have hinj : Set.InjOn (fun j => benignBlock F tx (honView j)) (Finset.range k : Set ℕ) := by
      intro a _ b _ heq
      exact hhonView_strict.injective (benignBlock_inj F tx heq)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hge1, hlead⟩ := hhonView_spec j
    have hle_sup : honView j ≤ (Finset.range k).sup honView := Finset.le_sup hj
    have hcomm := (hmain vMax).2.2.2.2.2.2.2.1 (honView j) hge1 (by omega) i₀ hi₀_hon
    exact ⟨hcomm, by rw [benignBlock_view]; omega, by rw [benignBlock_view]; exact hlead⟩

end NonVacuity

end Papers.arxiv_2508_12173
