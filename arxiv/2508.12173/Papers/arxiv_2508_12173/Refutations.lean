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

public import Papers.arxiv_2508_12173.TailResilience
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Formal Refutations of Lemma 4 (`lemma:voteall`), Theorem 3 (Liveness), and Theorem 1 Existence

This module proves `0-sorry`, standard-Lean-axioms disproofs of the irreparably false literal
liveness claims in Gupta, Kang, Malkhi, and Sadoghi, *"Carry the Tail in Consensus Protocols"*
(`arXiv:2508.12173`, `main.tex`), retaining all standing and
local hypotheses (`n = 3f + 1`, `|F| ≤ f`, round-robin `rotatingCoordinator`, and post-GST
synchronization).

## Root mathematical mechanism

Under the Carry Rule (`main.tex:702-707`), a proposal `B_v` with `v ≤ B_v.qc.view + ρ` must
either extend every intervening view `u ∈ (B_v.qc.view, v)` or attach a valid empty-certificate
for `u` (`quorumSize P f` shares on `empty(u)`). However, an honest replica `r` only signs
`empty(u)` if it abstained in view `u`. If `r` voted in view `u` for a valid block `B_u'` that
does **not** extend `B_v.qc` (either because `u > B_u'.qc.view + ρ` made the Carry Rule vacuous
while `r.lock` remained low, or because a Byzantine leader equivocated in an earlier view), and
the `f` Byzantine replicas withhold `empty(u)` shares, then at most `2f < 2f + 1` empty shares
exist for view `u` while no proposal of view `u` extends `B_v.qc`. Consequently, **no**
Carry-Rule-valid proposal of view `v` can extend `B_v.qc`.

## Main results

* `Papers.arxiv_2508_12173.refute_lemma_voteall_fin4`:
  **Refutation of Lemma 4** (`lemma:voteall`, `main.tex:1201-1203`) on `Fin 4` (`f = 1`,
  `n = 4 = 3f + 1`, `F = {3}`, `ρ = 3`, round-robin `rotatingCoordinator [0, 1, 2, 3] 0`,
  **zero equivocation**): in a reachable state synchronized at honest view `8`, **no** block
  `b : Block (Fin 4) Bool` of view `8` whatsoever (regardless of QC choice) satisfies
  `VotingRule` at all honest replicas.
* `Papers.arxiv_2508_12173.refute_liveness_attachMetadata_fin4`:
  **Refutation of Theorem 3 (Liveness)** (`main.tex:1217-1219`) on `Fin 4` (`f = 1`, `ρ = 3`,
  `GST = 6`, round-robin, **zero equivocation**): constructs an infinite `ViewTrace` obeying
  `AttachMetadata` (`B_v.qc = highQC`) at every honest post-GST view in which **no two
  consecutive QCs ever exist** and **zero blocks are ever committed** (`¬ SatisfiesLiveness`).

A stronger `GST = 0` disproof on `Fin 10` (`refute_liveness_arbitrary_qc_fin10`), ruling out
arbitrary QC choices at every honest view `v ≥ 1`, is proved in
`Papers.arxiv_2508_12173.SyncLivenessRefutation`.
-/

public section

namespace Papers.arxiv_2508_12173

open Finset
open Cslib.Distributed

/-! ### Shared single-step & batch helpers for concrete reachable constructions -/

section Helpers

variable {P V : Type*}

/-- Single-step state after a Byzantine replica injects message `m`. -/
@[expose] def pByz (m : CarryMsg P V) (st : CarryState P V) : CarryState P V :=
  { st with network := insert m st.network }

/-- Network accessor for `pByz`. -/
theorem pByz_network (m : CarryMsg P V) (st : CarryState P V) :
    (pByz m st).network = insert m st.network := rfl

/-- `pByz` leaves all replica states unchanged. -/
theorem pByz_replicas (m : CarryMsg P V) (st : CarryState P V) :
    (pByz m st).replicas = st.replicas := rfl

variable [DecidableEq P]

/-- Single-step state after an honest proposal of `b`. -/
@[expose] def pPropose (b : Block P V) (leader : ℕ → P) (st : CarryState P V) : CarryState P V :=
  { network := insert (CarryMsg.proposal b) st.network
    replicas := Function.update st.replicas (leader b.view)
      { st.replicas (leader b.view) with
        proposedIn := insert b.view (st.replicas (leader b.view)).proposedIn } }

/-- Single-step state after honest replica `i` votes for `b`. -/
@[expose] def pVote (b : Block P V) (i : P) (st : CarryState P V) : CarryState P V :=
  { network := insert (CarryMsg.vote b i) st.network
    replicas := Function.update st.replicas i
      { st.replicas i with
        lock := b.qcBlock
        lockVoters := b.qcVoters
        highestVote := b
        votedIn := Function.update (st.replicas i).votedIn b.view (some b) } }

/-- State after all replicas in `l` execute `exitViewState ρ` sequentially. -/
@[expose] def pExitAll (ρ : ℕ) (l : List P) (st : CarryState P V) : CarryState P V :=
  l.foldl (exitViewState ρ) st

/-- Network accessor for `pPropose`. -/
theorem pPropose_network (b : Block P V) (leader : ℕ → P) (st : CarryState P V) :
    (pPropose b leader st).network = insert (CarryMsg.proposal b) st.network := rfl

/-- `pPropose` leaves every replica's `currentView` unchanged. -/
theorem pPropose_currentView (b : Block P V) (leader : ℕ → P) (st : CarryState P V) (p : P) :
    ((pPropose b leader st).replicas p).currentView = (st.replicas p).currentView := by
  by_cases h : p = leader b.view
  · subst h; simp [pPropose]
  · simp [pPropose, h]

/-- `pPropose` leaves every replica's `lock` unchanged. -/
theorem pPropose_lock (b : Block P V) (leader : ℕ → P) (st : CarryState P V) (p : P) :
    ((pPropose b leader st).replicas p).lock = (st.replicas p).lock := by
  by_cases h : p = leader b.view
  · subst h; simp [pPropose]
  · simp [pPropose, h]

/-- `pPropose` leaves every replica's `votedIn` unchanged. -/
theorem pPropose_votedIn (b : Block P V) (leader : ℕ → P) (st : CarryState P V) (p : P) :
    ((pPropose b leader st).replicas p).votedIn = (st.replicas p).votedIn := by
  by_cases h : p = leader b.view
  · subst h; simp [pPropose]
  · simp [pPropose, h]

/-- `pPropose` leaves every replica's `committed` set unchanged. -/
theorem pPropose_committed (b : Block P V) (leader : ℕ → P) (st : CarryState P V) (p : P) :
    ((pPropose b leader st).replicas p).committed = (st.replicas p).committed := by
  by_cases h : p = leader b.view
  · subst h; simp [pPropose]
  · simp [pPropose, h]

/-- `pPropose` adds `b.view` to the leader's `proposedIn` set. -/
theorem pPropose_proposedIn_self (b : Block P V) (leader : ℕ → P) (st : CarryState P V) :
    ((pPropose b leader st).replicas (leader b.view)).proposedIn =
      insert b.view (st.replicas (leader b.view)).proposedIn := by
  simp [pPropose]

/-- `pPropose` leaves non-leaders' `proposedIn` sets unchanged. -/
theorem pPropose_proposedIn_ne (b : Block P V) (leader : ℕ → P) (st : CarryState P V)
    {p : P} (h : p ≠ leader b.view) :
    ((pPropose b leader st).replicas p).proposedIn = (st.replicas p).proposedIn := by
  simp [pPropose, h]

/-- Network accessor for `pVote`. -/
theorem pVote_network (b : Block P V) (i : P) (st : CarryState P V) :
    (pVote b i st).network = insert (CarryMsg.vote b i) st.network := rfl

/-- `pVote` leaves every replica's `currentView` unchanged. -/
theorem pVote_currentView (b : Block P V) (i : P) (st : CarryState P V) (p : P) :
    ((pVote b i st).replicas p).currentView = (st.replicas p).currentView := by
  by_cases h : p = i
  · subst h; simp [pVote]
  · simp [pVote, h]

/-- `pVote` leaves every replica's `proposedIn` unchanged. -/
theorem pVote_proposedIn (b : Block P V) (i : P) (st : CarryState P V) (p : P) :
    ((pVote b i st).replicas p).proposedIn = (st.replicas p).proposedIn := by
  by_cases h : p = i
  · subst h; simp [pVote]
  · simp [pVote, h]

/-- `pVote` leaves every replica's `committed` set unchanged. -/
theorem pVote_committed (b : Block P V) (i : P) (st : CarryState P V) (p : P) :
    ((pVote b i st).replicas p).committed = (st.replicas p).committed := by
  by_cases h : p = i
  · subst h; simp [pVote]
  · simp [pVote, h]

/-- `pVote` updates the voter's lock to `b.qcBlock`. -/
theorem pVote_lock_self (b : Block P V) (i : P) (st : CarryState P V) :
    ((pVote b i st).replicas i).lock = b.qcBlock := by
  simp [pVote]

/-- `pVote` leaves other replicas' locks unchanged. -/
theorem pVote_lock_ne (b : Block P V) (i : P) (st : CarryState P V) {p : P} (h : p ≠ i) :
    ((pVote b i st).replicas p).lock = (st.replicas p).lock := by
  simp [pVote, h]

/-- `pVote` records the voter's vote at `b.view`. -/
theorem pVote_votedIn_self (b : Block P V) (i : P) (st : CarryState P V) :
    ((pVote b i st).replicas i).votedIn =
      Function.update (st.replicas i).votedIn b.view (some b) := by
  simp [pVote]

/-- `pVote` leaves other replicas' `votedIn` maps unchanged. -/
theorem pVote_votedIn_ne (b : Block P V) (i : P) (st : CarryState P V) {p : P} (h : p ≠ i) :
    ((pVote b i st).replicas p).votedIn = (st.replicas p).votedIn := by
  simp [pVote, h]

private theorem pExitAll_cons (ρ : ℕ) (a : P) (as : List P) (st : CarryState P V) :
    pExitAll ρ (a :: as) st = pExitAll ρ as (exitViewState ρ st a) := rfl

/-- Reachability and exact network/replica invariants for `pExitAll`. -/
theorem pExitAll_spec [Fintype P] {leader : ℕ → P} {f ρ : ℕ} {F : Finset P}
    (l : List P) (hl : l.Nodup) (st : CarryState P V)
    (hhon : ∀ p ∈ l, p ∉ F) (hr : CarryReachable leader f ρ F st) :
    CarryReachable leader f ρ F (pExitAll ρ l st) ∧
      st.network ⊆ (pExitAll ρ l st).network ∧
      (∀ p ∈ l, ((pExitAll ρ l st).replicas p).currentView = (st.replicas p).currentView + 1) ∧
      (∀ p, ((pExitAll ρ l st).replicas p).lock = (st.replicas p).lock) ∧
      (∀ p, ((pExitAll ρ l st).replicas p).votedIn = (st.replicas p).votedIn) ∧
      (∀ p, ((pExitAll ρ l st).replicas p).proposedIn = (st.replicas p).proposedIn) ∧
      (∀ p, ((pExitAll ρ l st).replicas p).committed = (st.replicas p).committed) ∧
      (∀ p ∉ l, (pExitAll ρ l st).replicas p = st.replicas p) ∧
      (∀ b, CarryMsg.proposal b ∈ (pExitAll ρ l st).network ↔
        CarryMsg.proposal b ∈ st.network) ∧
      (∀ b q, CarryMsg.vote b q ∈ (pExitAll ρ l st).network ↔
        CarryMsg.vote b q ∈ st.network) ∧
      (∀ w q, CarryMsg.emptyShare w q ∈ (pExitAll ρ l st).network ↔
        CarryMsg.emptyShare w q ∈ st.network ∨
          (q ∈ l ∧ w = (st.replicas q).currentView ∧ (st.replicas q).votedIn w = none)) := by
  induction l generalizing st with
  | nil =>
    exact ⟨hr, Set.Subset.rfl, fun _ h => by simp at h, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => by simp [pExitAll]⟩
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    have ha_hon := hhon a List.mem_cons_self
    have hstep : CarryStep leader f ρ F st (exitViewState ρ st a) :=
      CarryStep.honestExitView ha_hon
    have hr' := CarryReachable.step hr hstep
    have hsub_a := exitViewState_network_subset ρ st a
    have hrec := ih hl.2 (exitViewState ρ st a)
      (fun p hp => hhon p (List.mem_cons_of_mem a hp)) hr'
    obtain ⟨hr_fin, hsub_as, hcv_as, hlk_as, hvot_as, hpr_as, hcm_as, hoth_as,
      hprop_as, hvt_as, hemp_as⟩ := hrec
    rw [pExitAll_cons]
    refine ⟨hr_fin, hsub_a.trans hsub_as, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [hoth_as p hl.1, exitViewState_currentView_self]
      · have hne : p ≠ a := fun h => hl.1 (h ▸ hp')
        rw [hcv_as p hp', exitViewState_replicas_ne ρ st hne]
    · intro p; rw [hlk_as p, exitViewState_lock]
    · intro p; rw [hvot_as p, exitViewState_votedIn]
    · intro p; rw [hpr_as p, exitViewState_proposedIn]
    · intro p; rw [hcm_as p, exitViewState_committed]
    · intro p hp
      have hpa : p ≠ a := fun h => hp (h ▸ List.mem_cons_self)
      have hpas : p ∉ as := fun h => hp (List.mem_cons_of_mem a h)
      rw [hoth_as p hpas, exitViewState_replicas_ne ρ st hpa]
    · intro b; rw [hprop_as b, exitViewState_mem_proposal_iff]
    · intro b q; rw [hvt_as b q, exitViewState_mem_vote_iff]
    · intro w q
      rw [hemp_as w q, exitViewState_mem_emptyShare_iff]
      constructor
      · rintro ((hold | ⟨rfl, rfl, hvn⟩) | ⟨hqas, hw, hvn⟩)
        · exact Or.inl hold
        · exact Or.inr ⟨List.mem_cons_self, rfl, hvn⟩
        · have hne : q ≠ a := fun h => hl.1 (h ▸ hqas)
          rw [exitViewState_replicas_ne ρ st hne] at hw hvn
          exact Or.inr ⟨List.mem_cons_of_mem a hqas, hw, hvn⟩
      · rintro (hold | ⟨hq, hw, hvn⟩)
        · exact Or.inl (Or.inl hold)
        · rcases List.mem_cons.mp hq with rfl | hqas
          · exact Or.inl (Or.inr ⟨rfl, hw, hvn⟩)
          · have hne : q ≠ a := fun h => hl.1 (h ▸ hqas)
            exact Or.inr ⟨hqas, by rw [exitViewState_replicas_ne ρ st hne]; exact hw,
              by rw [exitViewState_replicas_ne ρ st hne]; exact hvn⟩

end Helpers

/-! ### Refutation 1: Lemma 4 (`lemma:voteall`, `main.tex:1201-1203`) on `Fin 4` -/

section RefuteLemma4

/-- 4-replica process type (`n = 3f + 1 = 4`, `f = 1`) for the zero-equivocation refutations. -/
abbrev P4 := Fin 4

/-- Byzantine fault set `{3}` of size `f = 1` in the 4-replica system. -/
@[expose] def F4 : Finset P4 := {3}

/-- Exhaustive process list `[0, 1, 2, 3]` for round-robin leader rotation on `Fin 4`. -/
@[expose] def procs4 : List P4 := [0, 1, 2, 3]

/-- Round-robin leader schedule `rotatingCoordinator [0, 1, 2, 3] 0` on `Fin 4`. -/
@[expose] def leader4 : ℕ → P4 := rotatingCoordinator procs4 0

private def hon4 : List P4 := [0, 1, 2]

private theorem leader4_of_mod {v r : ℕ} (hr : r < 4) (h : v % 4 = r) :
    leader4 v = ⟨r, hr⟩ := by
  unfold leader4 rotatingCoordinator procs4
  have hmod : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hmod with rfl | rfl | rfl | rfl <;> simp [h]

private theorem hon4_nodup : hon4.Nodup := by decide

private theorem hon4_not_F4 : ∀ p ∈ hon4, p ∉ F4 := by decide

private def B5_f4 : Block P4 Bool := Block.direct 5 true .genesis ∅ []
private def B6_f4 : Block P4 Bool := Block.direct 6 true B5_f4 {0, 1, 3} []
private def B7_f4 : Block P4 Bool := Block.direct 7 false .genesis ∅ []

/-- **Refutation of Lemma 4** (`lemma:voteall`, `main.tex:1201-1203`):
in a standard `n = 3f + 1 = 4`, `f = 1`, `F = {3}`, `ρ = 3` system with round-robin leaders
`leader4 = rotatingCoordinator [0, 1, 2, 3] 0`, there is a reachable state `st` synchronized
at honest view `8` (`leader4 8 = 0 ∉ F4`), with **zero equivocation** (every view has at most
one proposal in `st.network`), such that **for every block `b : Block (Fin 4) Bool` of view `8`
whatsoever**, not all honest replicas satisfy `VotingRule 1 3 st.network (st.replicas i) b`. -/
theorem refute_lemma_voteall_fin4 :
    3 * 1 + 1 = Fintype.card P4 ∧
      F4.card ≤ 1 ∧
      quorumSize P4 1 = 3 ∧
      (∀ p : P4, p ∈ procs4) ∧
      leader4 8 ∉ F4 ∧
      ∃ st : CarryState P4 Bool,
        CarryReachable leader4 1 3 F4 st ∧
        (∀ i ∉ F4, (st.replicas i).currentView = 8) ∧
        (∀ b₁ b₂, CarryMsg.proposal b₁ ∈ st.network → CarryMsg.proposal b₂ ∈ st.network →
          b₁.view = b₂.view → b₁ = b₂) ∧
        ∀ b : Block P4 Bool, b.view = 8 →
          ¬ (∀ i ∉ F4, VotingRule 1 3 st.network (st.replicas i) b) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  -- Build the concrete execution from view 1 to synchronized view 8.
  let s1 := initCarryState P4 Bool
  let s2 := pExitAll 3 hon4 s1
  let s3 := pExitAll 3 hon4 s2
  let s4 := pExitAll 3 hon4 s3
  let s5 := pExitAll 3 hon4 s4
  -- View 5 (`leader4 5 = 1 ∉ F4`): propose `B5_f4`, votes from `0, 1` and Byz `3`, then exit.
  let s5p := pPropose B5_f4 leader4 s5
  let s5v0 := pVote B5_f4 0 s5p
  let s5v1 := pVote B5_f4 1 s5v0
  let s5v3 := pByz (CarryMsg.vote B5_f4 3) s5v1
  let s6 := pExitAll 3 hon4 s5v3
  -- View 6 (`leader4 6 = 2 ∉ F4`): propose `B6_f4` (with `qc = B5_f4`), vote from `0` only!
  let s6p := pPropose B6_f4 leader4 s6
  let s6v0 := pVote B6_f4 0 s6p
  let s7 := pExitAll 3 hon4 s6v0
  -- View 7 (`leader4 7 = 3 ∈ F4`): Byz `3` proposes `B7_f4` (with `qc = genesis`), `2` votes!
  let s7p := pByz (CarryMsg.proposal B7_f4) s7
  let s7v2 := pVote B7_f4 2 s7p
  let s8 := pExitAll 3 hon4 s7v2
  -- Verify reachability and tracked state invariants step by step.
  have h1 : CarryReachable leader4 1 3 F4 s1 := CarryReachable.init
  have h2 := pExitAll_spec hon4 hon4_nodup s1 hon4_not_F4 h1
  have h3 := pExitAll_spec hon4 hon4_nodup s2 hon4_not_F4 h2.1
  have h4 := pExitAll_spec hon4 hon4_nodup s3 hon4_not_F4 h3.1
  have h5 := pExitAll_spec hon4 hon4_nodup s4 hon4_not_F4 h4.1
  -- Extract views, locks, votedIn, proposedIn, proposals, votes at `s5`.
  have hcv5 : ∀ p ∈ hon4, (s5.replicas p).currentView = 5 := fun p hp => by
    rw [h5.2.2.1 p hp, h4.2.2.1 p hp, h3.2.2.1 p hp, h2.2.2.1 p hp]; rfl
  have hlk5 : ∀ p, (s5.replicas p).lock = .genesis := fun p => by
    rw [h5.2.2.2.1 p, h4.2.2.2.1 p, h3.2.2.2.1 p, h2.2.2.2.1 p]; rfl
  have hvot5 : ∀ p, (s5.replicas p).votedIn = fun _ => none := fun p => by
    rw [h5.2.2.2.2.1 p, h4.2.2.2.2.1 p, h3.2.2.2.2.1 p, h2.2.2.2.2.1 p]; rfl
  have hpr5 : ∀ p, (s5.replicas p).proposedIn = ∅ := fun p => by
    rw [h5.2.2.2.2.2.1 p, h4.2.2.2.2.2.1 p, h3.2.2.2.2.2.1 p, h2.2.2.2.2.2.1 p]; rfl
  have hprop5 : ∀ b, CarryMsg.proposal b ∈ s5.network ↔ False := fun b => by
    rw [h5.2.2.2.2.2.2.2.2.1 b, h4.2.2.2.2.2.2.2.2.1 b,
      h3.2.2.2.2.2.2.2.2.1 b, h2.2.2.2.2.2.2.2.2.1 b]
    simp [s1]
  have hvt5 : ∀ b q, CarryMsg.vote b q ∈ s5.network ↔ False := fun b q => by
    rw [h5.2.2.2.2.2.2.2.2.2.1 b q, h4.2.2.2.2.2.2.2.2.2.1 b q,
      h3.2.2.2.2.2.2.2.2.2.1 b q, h2.2.2.2.2.2.2.2.2.2.1 b q]
    simp [s1]
  have hemp5 : ∀ w q, CarryMsg.emptyShare w q ∈ s5.network → w ≤ 4 := by
    intro w q hm
    rw [h5.2.2.2.2.2.2.2.2.2.2 w q] at hm
    rcases hm with hm | ⟨hq, hw, _⟩
    · rw [h4.2.2.2.2.2.2.2.2.2.2 w q] at hm
      rcases hm with hm | ⟨hq, hw, _⟩
      · rw [h3.2.2.2.2.2.2.2.2.2.2 w q] at hm
        rcases hm with hm | ⟨hq, hw, _⟩
        · rw [h2.2.2.2.2.2.2.2.2.2.2 w q] at hm
          rcases hm with hm | ⟨hq, hw, _⟩
          · simp [s1] at hm
          · rw [hw]; simp [s1]
        · rw [hw, h2.2.2.1 q hq]; simp [s1]
      · rw [hw, h3.2.2.1 q hq, h2.2.2.1 q hq]; simp [s1]
    · rw [hw, h4.2.2.1 q hq, h3.2.2.1 q hq, h2.2.2.1 q hq]; simp [s1]
  -- View 5 steps
  have hB5_val : B5_f4.CarryValidIn 1 3 s5.network :=
    ⟨by decide, Or.inl rfl, trivial, fun hwin => by simp at hwin⟩
  have h5p : CarryReachable leader4 1 3 F4 s5p := CarryReachable.step h5.1
    (CarryStep.honestPropose (by decide) (by decide) (by rw [hpr5]; exact Set.notMem_empty _)
      hB5_val)
  have hsub5p : s5.network ⊆ s5p.network := Set.subset_insert _ _
  have h5v0 : CarryReachable leader4 1 3 F4 s5v0 := CarryReachable.step h5p
    (CarryStep.honestVote (by decide)
      (by simp only [s5p, pPropose_currentView, hcv5 0 (by decide), B5_f4, Block.view_direct])
      (by simp only [s5p, pPropose_votedIn, hvot5 0])
      (Set.mem_insert _ _)
      ⟨by simp only [s5p, pPropose_lock, hlk5 0, B5_f4, Block.qcBlock_direct, le_rfl],
        hB5_val.mono hsub5p⟩)
  have hsub5v0 : s5p.network ⊆ s5v0.network := Set.subset_insert _ _
  have h5v1 : CarryReachable leader4 1 3 F4 s5v1 := CarryReachable.step h5v0
    (CarryStep.honestVote (by decide)
      (by
        simp only [s5v0, s5p, pVote_currentView, pPropose_currentView,
          hcv5 1 (by decide), B5_f4, Block.view_direct])
      (by
        simp only [s5v0, s5p, pVote_votedIn_ne _ _ _ (by decide : (1 : P4) ≠ 0),
          pPropose_votedIn, hvot5 1])
      (hsub5v0 (Set.mem_insert _ _))
      ⟨by
        simp only [s5v0, s5p, pVote_lock_ne _ _ _ (by decide : (1 : P4) ≠ 0),
          pPropose_lock, hlk5 1, B5_f4, Block.qcBlock_direct, le_rfl],
        hB5_val.mono (hsub5p.trans hsub5v0)⟩)
  have h5v3 : CarryReachable leader4 1 3 F4 s5v3 := CarryReachable.step h5v1
    (CarryStep.byzSend (by decide))
  have h6 := pExitAll_spec hon4 hon4_nodup s5v3 hon4_not_F4 h5v3
  -- Valid QC for `B5_f4` in `s6.network`
  have hqc5_s6 : HasValidQC 1 s6.network B5_f4 {0, 1, 3} := by
    refine Or.inr ⟨by decide, h6.2.1 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))), by decide, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h6.2.1 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact h6.2.1 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact h6.2.1 (Set.mem_insert _ _)
  have hB5_val6 : B5_f4.CarryValidIn 1 3 s6.network :=
    hB5_val.mono (hsub5p.trans (hsub5v0.trans ((Set.subset_insert _ _).trans
      ((Set.subset_insert _ _).trans h6.2.1))))
  have hB6_val : B6_f4.CarryValidIn 1 3 s6.network :=
    ⟨by decide, hqc5_s6, hB5_val6, fun _ u hlu huv => by simp [B5_f4] at hlu huv; omega⟩
  -- View 6 steps
  have hcv6 : ∀ p ∈ hon4, (s6.replicas p).currentView = 6 := fun p hp => by
    rw [h6.2.2.1 p hp]
    simp only [s5v3, s5v1, s5v0, s5p, pByz_replicas, pVote_currentView, pPropose_currentView,
      hcv5 p hp]
  have h6p : CarryReachable leader4 1 3 F4 s6p := CarryReachable.step h6.1
    (CarryStep.honestPropose (by decide) (by decide)
      (by
        have hlead6 : leader4 B6_f4.view = 2 := by decide
        have hlead5 : leader4 B5_f4.view = 1 := by decide
        rw [hlead6, h6.2.2.2.2.2.1]
        simp only [s5v3, s5v1, s5v0, s5p, pByz_replicas, pVote_proposedIn]
        rw [pPropose_proposedIn_ne B5_f4 leader4 s5 (by rw [hlead5]; decide), hpr5]
        exact Set.notMem_empty _)
      hB6_val)
  have hsub6p : s6.network ⊆ s6p.network := Set.subset_insert _ _
  have h6v0 : CarryReachable leader4 1 3 F4 s6v0 := CarryReachable.step h6p
    (CarryStep.honestVote (by decide)
      (by simp only [s6p, pPropose_currentView, hcv6 0 (by decide), B6_f4, Block.view_direct])
      (by
        rw [pPropose_votedIn, h6.2.2.2.2.1 0]
        simp only [s5v3, s5v1, s5v0, s5p, pByz_replicas,
          pVote_votedIn_ne _ _ _ (by decide : (0 : P4) ≠ 1), pVote_votedIn_self,
          Function.update_of_ne (by decide : B6_f4.view ≠ B5_f4.view), pPropose_votedIn, hvot5 0])
      (Set.mem_insert _ _)
      ⟨by
        rw [pPropose_lock, h6.2.2.2.1 0]
        simp only [s5v3, s5v1, s5v0, pByz_replicas,
          pVote_lock_ne _ _ _ (by decide : (0 : P4) ≠ 1), pVote_lock_self,
          B5_f4, B6_f4, Block.qcBlock_direct, Block.view_genesis, Block.view_direct]
        omega,
        hB6_val.mono hsub6p⟩)
  have h7 := pExitAll_spec hon4 hon4_nodup s6v0 hon4_not_F4 h6v0
  -- View 7 steps
  have hcv7 : ∀ p ∈ hon4, (s7.replicas p).currentView = 7 := fun p hp => by
    rw [h7.2.2.1 p hp]
    simp only [s6v0, s6p, pVote_currentView, pPropose_currentView, hcv6 p hp]
  have h7p : CarryReachable leader4 1 3 F4 s7p := CarryReachable.step h7.1
    (CarryStep.byzSend (by decide))
  have hB7_val : B7_f4.CarryValidIn 1 3 s7p.network :=
    ⟨by decide, Or.inl rfl, trivial, fun hwin => by simp at hwin⟩
  have h7v2 : CarryReachable leader4 1 3 F4 s7v2 := CarryReachable.step h7p
    (CarryStep.honestVote (by decide)
      (by simp only [s7p, pByz_replicas, hcv7 2 (by decide), B7_f4, Block.view_direct])
      (by
        rw [pByz_replicas, h7.2.2.2.2.1 2]
        simp only [s6v0, s6p, pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 0), pPropose_votedIn]
        rw [h6.2.2.2.2.1 2]
        simp only [s5v3, s5v1, s5v0, s5p, pByz_replicas,
          pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 1),
          pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 0), pPropose_votedIn, hvot5 2])
      (Set.mem_insert _ _)
      ⟨by
        rw [pByz_replicas, h7.2.2.2.1 2]
        simp only [s6v0, s6p, pVote_lock_ne _ _ _ (by decide : (2 : P4) ≠ 0), pPropose_lock]
        rw [h6.2.2.2.1 2]
        simp only [s5v3, s5v1, s5v0, s5p, pByz_replicas,
          pVote_lock_ne _ _ _ (by decide : (2 : P4) ≠ 1),
          pVote_lock_ne _ _ _ (by decide : (2 : P4) ≠ 0),
          pPropose_lock, hlk5 2, B7_f4, Block.qcBlock_direct, le_rfl],
        hB7_val⟩)
  have h8 := pExitAll_spec hon4 hon4_nodup s7v2 hon4_not_F4 h7v2
  -- Characterize `s8`: synchronized at view 8, exact messages, replica 0 locked at view 5.
  have hcv8 : ∀ i ∉ F4, (s8.replicas i).currentView = 8 := by
    intro i hi
    have hi_hon : i ∈ hon4 := by
      fin_cases i
      · decide
      · decide
      · decide
      · exact (hi (by decide)).elim
    rw [h8.2.2.1 i hi_hon]
    simp only [s7v2, s7p, pVote_currentView, pByz_replicas, hcv7 i hi_hon]
  have hlock0_s8 : (s8.replicas 0).lock = B5_f4 := by
    rw [h8.2.2.2.1 0]
    simp only [s7v2, s7p, pVote_lock_ne _ _ _ (by decide : (0 : P4) ≠ 2), pByz_replicas]
    rw [h7.2.2.2.1 0]
    simp only [s6v0, pVote_lock_self, B6_f4, Block.qcBlock_direct]
  have hprops_s8 : ∀ b, CarryMsg.proposal b ∈ s8.network ↔
      b = B7_f4 ∨ b = B6_f4 ∨ b = B5_f4 := by
    intro b
    rw [h8.2.2.2.2.2.2.2.2.1 b]
    simp only [s7v2, s7p, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq, false_or,
      CarryMsg.proposal.injEq]
    rw [h7.2.2.2.2.2.2.2.2.1 b]
    simp only [s6v0, s6p, pVote_network, pPropose_network, Set.mem_insert_iff, reduceCtorEq,
      false_or, CarryMsg.proposal.injEq]
    rw [h6.2.2.2.2.2.2.2.2.1 b]
    simp only [s5v3, s5v1, s5v0, s5p, pByz_network, pVote_network, pPropose_network,
      Set.mem_insert_iff, reduceCtorEq, false_or, CarryMsg.proposal.injEq, hprop5 b, or_false]
  have hvotes_s8 : ∀ b q, CarryMsg.vote b q ∈ s8.network ↔
      (b = B7_f4 ∧ q = 2) ∨ (b = B6_f4 ∧ q = 0) ∨
        (b = B5_f4 ∧ (q = 3 ∨ q = 1 ∨ q = 0)) := by
    intro b q
    rw [h8.2.2.2.2.2.2.2.2.2.1 b q]
    simp only [s7v2, s7p, pVote_network, pByz_network, Set.mem_insert_iff, CarryMsg.vote.injEq,
      reduceCtorEq, false_or]
    rw [h7.2.2.2.2.2.2.2.2.2.1 b q]
    simp only [s6v0, s6p, pVote_network, pPropose_network, Set.mem_insert_iff, CarryMsg.vote.injEq,
      reduceCtorEq, false_or]
    rw [h6.2.2.2.2.2.2.2.2.2.1 b q]
    simp only [s5v3, s5v1, s5v0, s5p, pByz_network, pVote_network, pPropose_network,
      Set.mem_insert_iff, CarryMsg.vote.injEq, reduceCtorEq, hvt5 b q, or_false]
    constructor
    · rintro (h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · rintro (h | h | ⟨rfl, rfl | rfl | rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hemp7_s8 : ∀ q, CarryMsg.emptyShare 7 q ∈ s8.network → q = 0 ∨ q = 1 := by
    intro q hm
    rw [h8.2.2.2.2.2.2.2.2.2.2 7 q] at hm
    rcases hm with hm | ⟨hq_hon, _, hnv⟩
    · simp only [s7v2, s7p, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
        false_or] at hm
      rw [h7.2.2.2.2.2.2.2.2.2.2 7 q] at hm
      rcases hm with hm | ⟨hq_hon, hw7, _⟩
      · simp only [s6v0, s6p, pVote_network, pPropose_network, Set.mem_insert_iff, reduceCtorEq,
          false_or] at hm
        rw [h6.2.2.2.2.2.2.2.2.2.2 7 q] at hm
        rcases hm with hm | ⟨hq_hon, hw7, _⟩
        · simp only [s5v3, s5v1, s5v0, s5p, pByz_network, pVote_network, pPropose_network,
            Set.mem_insert_iff, reduceCtorEq, false_or] at hm
          have := hemp5 7 q hm; omega
        · have : (s5v3.replicas q).currentView = 5 := by
            have := hcv6 q hq_hon
            rw [h6.2.2.1 q hq_hon] at this; omega
          omega
      · have : (s6v0.replicas q).currentView = 6 := by
          have := hcv7 q hq_hon
          rw [h7.2.2.1 q hq_hon] at this; omega
        omega
    · simp only [hon4, List.mem_cons, List.not_mem_nil, or_false] at hq_hon
      rcases hq_hon with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        simp only [s7v2, pVote_votedIn_self, B7_f4, Block.view_direct, Function.update_self,
          reduceCtorEq] at hnv
  have hqc5_s8 : HasValidQC 1 s8.network B5_f4 {0, 1, 3} :=
    hqc5_s6.mono (hsub6p.trans ((Set.subset_insert _ _).trans
      (h7.2.1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans h8.2.1)))))
  refine ⟨s8, h8.1, hcv8, ?_, ?_⟩
  · -- Zero equivocation across all proposals in `s8.network`.
    intro b₁ b₂ h₁ h₂ hveq
    rw [hprops_s8] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp [B5_f4, B6_f4, B7_f4] at hveq ⊢
  · -- Main disproof: NO block `b` of view `8` satisfies `VotingRule` at all honest replicas!
    intro b hbv hall
    have hr0 := hall 0 (by decide)
    have hlock_le : 5 ≤ b.qcBlock.view := by
      have h := hr0.1
      rw [hlock0_s8] at h
      exact h
    obtain ⟨hqc_lt, hqc_val, _⟩ := Block.qc_valid_of_carryValid hr0.2 (by omega)
    have hqcv_cases : b.qcBlock.view = 5 ∨ b.qcBlock.view = 6 ∨ b.qcBlock.view = 7 := by omega
    rcases hqcv_cases with hv5 | hv6 | hv7
    · -- `b.qcBlock.view = 5`: by Lemma 1, `b.qcBlock = B5_f4`; Carry Rule at `u = 7` fails!
      have hbeq : b.qcBlock = B5_f4 := qc_unique_per_view (by decide) (by decide) h8.1
        hqc_val hqc5_s8 hv5
      have hwin : b.view ≤ b.qcBlock.view + 3 := by omega
      rcases Block.carry_justification (u := 7) hr0.2 hwin (by omega) (by omega) with
          ⟨c, hbc, hcv⟩ | ⟨ec, _, hev, heval⟩
      · have hne : c ≠ b := fun h => by rw [h, hbv] at hcv; omega
        have hpropc := (Block.ancestor_carryValid_and_proposal hr0.2 hbc).2.2 hne (by omega)
        rw [hprops_s8] at hpropc
        have hc7 : c = B7_f4 := by
          rcases hpropc with rfl | rfl | rfl
          · rfl
          · simp [B6_f4] at hcv
          · simp [B5_f4] at hcv
        subst hc7
        have hb5 : b.Extends B5_f4 := hbeq ▸ Block.extends_qcBlock_of_carryValid hr0.2
        rcases Block.extends_linear_of_common hbc hb5 with h75 | h57
        · cases h75 using Relation.ReflTransGen.head_induction_on with
          | @head x y hxy hy5 =>
            have hygen : y = .genesis := by
              simp [B7_f4] at hxy; exact hxy.symm
            subst hygen
            have hle := Block.height_le_of_extends hy5
            simp [B5_f4] at hle
        · cases h57 using Relation.ReflTransGen.head_induction_on with
          | @head x y hxy hy7 =>
            have hygen : y = .genesis := by
              simp [B5_f4] at hxy; exact hxy.symm
            subst hygen
            have hle := Block.height_le_of_extends hy7
            simp [B7_f4] at hle
      · have hsub : ec.signers ⊆ ({0, 1} : Finset P4) := by
          intro q hq
          have hm := heval.2 q hq
          rw [hev] at hm
          rcases hemp7_s8 q hm with rfl | rfl <;> decide
        have hcard_le : ec.signers.card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (by decide)
        have hcard_ge : 3 ≤ ec.signers.card := heval.1
        omega
    · -- `b.qcBlock.view = 6`: impossible, only replica `0` voted in view 6!
      rcases hqc_val with hgen | ⟨_, _, hcard, hvot⟩
      · rw [hgen] at hv6; simp at hv6
      · have hsub : b.qcVoters ⊆ ({0} : Finset P4) := by
          intro q hq
          have hm := (hvotes_s8 b.qcBlock q).mp (hvot q hq)
          rcases hm with ⟨heq, _⟩ | ⟨_, rfl⟩ | ⟨heq, _⟩
          · rw [heq] at hv6; simp [B7_f4] at hv6
          · decide
          · rw [heq] at hv6; simp [B5_f4] at hv6
        have hle : b.qcVoters.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by decide)
        have hge : 3 ≤ b.qcVoters.card := hcard
        omega
    · -- `b.qcBlock.view = 7`: impossible, only replica `2` voted in view 7!
      rcases hqc_val with hgen | ⟨_, _, hcard, hvot⟩
      · rw [hgen] at hv7; simp at hv7
      · have hsub : b.qcVoters ⊆ ({2} : Finset P4) := by
          intro q hq
          have hm := (hvotes_s8 b.qcBlock q).mp (hvot q hq)
          rcases hm with ⟨_, rfl⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
          · decide
          · rw [heq] at hv7; simp [B6_f4] at hv7
          · rw [heq] at hv7; simp [B5_f4] at hv7
        have hle : b.qcVoters.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by decide)
        have hge : 3 ≤ b.qcVoters.card := hcard
        omega

end RefuteLemma4

/-! ### Refutation 2: Theorem 3 (Liveness, `main.tex:1217-1219`) on `Fin 4` (Zero Equivocation) -/

section RefuteLivenessFin4

/-- Honest proposal at view `4k + 6` in the zero-equivocation `Fin 4` liveness refutation. -/
@[expose] def honBlock4 (k : ℕ) : Block P4 Bool :=
  Block.direct (4 * k + 6) true .genesis ∅ []

private def byzBlock4 (k : ℕ) : Block P4 Bool :=
  Block.direct (4 * k + 7) false .genesis ∅ []

private def epoch4Step (v : ℕ) (st : CarryState P4 Bool) : CarryState P4 Bool :=
  if v < 6 then
    pExitAll 3 hon4 st
  else if v % 4 = 2 then
    -- Honest view `4k + 6` (`leader4 = 2 ∉ F4`): propose `honBlock4 k`, all honest vote & exit!
    let b := honBlock4 ((v - 6) / 4)
    pExitAll 3 hon4 (pVote b 2 (pVote b 1 (pVote b 0 (pPropose b leader4 st))))
  else if v % 4 = 3 then
    -- Byzantine view `4k + 7` (`leader4 = 3 ∈ F4`): Byz proposes `byzBlock4 k`, only `2` votes!
    let b := byzBlock4 ((v - 6) / 4)
    pExitAll 3 hon4 (pVote b 2 (pByz (CarryMsg.proposal b) st))
  else
    -- Honest views `4k + 8` and `4k + 9` (`leader4 = 0, 1 ∉ F4`): stuck! No Carry-valid block
    -- extends `QC(honBlock4 k)`, so all honest replicas abstain and exit.
    pExitAll 3 hon4 st

private def trace4State : ℕ → CarryState P4 Bool
  | 0 => initCarryState P4 Bool
  | 1 => initCarryState P4 Bool
  | v + 2 => epoch4Step (v + 1) (trace4State (v + 1))

/-- **Refutation of Theorem 3 (Liveness)** (`main.tex:1217-1219`), zero-equivocation `Fin 4`
infinite execution:
with `n = 4 = 3f + 1`, `f = 1`, `F = {3}`, `ρ = 3`, round-robin `leader4`, and `GST = 6`,
there exists an infinite synchronized `ViewTrace` with **zero equivocation** in which:
1. At every honest view `4k + 6` (`k ≥ 0`), honest leader `2` proposes `honBlock4 k` and all
   honest replicas vote for it (forming a fresh QC `QC(honBlock4 k)` available at views
   `4k + 8` and `4k + 9`).
2. At every honest view `4k + 8` and `4k + 9`, **no** Carry-Rule-valid proposal of that view
   exists in the network with `qcBlock = honBlock4 k` (so `AttachMetadata` is permanently
   stalled during both honest views `4k + 8` and `4k + 9`).
3. At **every** view `v : ℕ`, **no two consecutive valid QCs ever exist**, **no replica ever
   commits any block**, and therefore `¬ SatisfiesLiveness tr`. -/
theorem refute_liveness_attachMetadata_fin4 :
    3 * 1 + 1 = Fintype.card P4 ∧
      F4.card ≤ 1 ∧
      quorumSize P4 1 = 3 ∧
      ∃ tr : ViewTrace Bool leader4 1 3 F4,
        (∀ v k,
          HasValidQC 1 (tr.state (4 * k + 8)).network (honBlock4 k) {0, 1, 2} ∧
          (∀ b : Block P4 Bool, b.view = 4 * k + 8 → b.qcBlock = honBlock4 k →
            ¬ b.CarryValidIn 1 3 (tr.state (4 * k + 8)).network) ∧
          HasValidQC 1 (tr.state (4 * k + 9)).network (honBlock4 k) {0, 1, 2} ∧
          (∀ b : Block P4 Bool, b.view = 4 * k + 9 → b.qcBlock = honBlock4 k →
            ¬ b.CarryValidIn 1 3 (tr.state (4 * k + 9)).network) ∧
          (∀ b₀ vs₀ b₁ vs₁,
            HasValidQC 1 (tr.state v).network b₀ vs₀ →
            HasValidQC 1 (tr.state v).network b₁ vs₁ →
            b₁.view ≠ b₀.view + 1)) ∧
        (∀ v i b, ¬ Committed (tr.state v) i b) ∧
        ¬ SatisfiesLiveness tr := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  -- Master inductive invariant of `trace4State (v + 1)` (start of view `v + 1`).
  have hinv4 : ∀ v : ℕ,
      let st := trace4State (v + 1)
      CarryReachable leader4 1 3 F4 st ∧
        (∀ i ∉ F4, (st.replicas i).currentView = v + 1) ∧
        (∀ i ∉ F4, (st.replicas i).lock = .genesis) ∧
        (∀ i ∉ F4, ∀ w, v + 1 ≤ w → (st.replicas i).votedIn w = none) ∧
        (∀ i ∉ F4, ∀ w, v + 1 ≤ w → w ∉ (st.replicas i).proposedIn) ∧
        (∀ i b, ¬ Committed st i b) ∧
        (∀ b, CarryMsg.proposal b ∈ st.network →
          (∃ k, 4 * k + 6 ≤ v ∧ b = honBlock4 k) ∨
          (∃ k, 4 * k + 7 ≤ v ∧ b = byzBlock4 k)) ∧
        (∀ b q, CarryMsg.vote b q ∈ st.network →
          (∃ k, 4 * k + 6 ≤ v ∧ b = honBlock4 k) ∨
          (∃ k, 4 * k + 7 ≤ v ∧ b = byzBlock4 k ∧ q = 2)) ∧
        (∀ k, 4 * k + 6 ≤ v → ∀ q ∈ ({0, 1, 2} : Finset P4),
          CarryMsg.vote (honBlock4 k) q ∈ st.network) ∧
        (∀ k, 4 * k + 6 ≤ v → CarryMsg.proposal (honBlock4 k) ∈ st.network) ∧
        (∀ k q, CarryMsg.emptyShare (4 * k + 7) q ∈ st.network → q = 0 ∨ q = 1) ∧
        ((trace4State v).network ⊆ st.network ∧
          ∀ i, ((trace4State v).replicas i).committed ⊆ (st.replicas i).committed) := by
    intro v
    induction v with
    | zero =>
      refine ⟨CarryReachable.init, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ h => False.elim h, fun _ _ h => False.elim h,
        fun _ h => False.elim h, fun _ _ h => False.elim h,
        fun k hk => by omega, fun k hk => by omega, fun _ _ h => False.elim h,
        Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
    | succ v ih =>
      obtain ⟨hr, hcv, hlk, hnv, hpr, hncm, hprops, hvts, hhon_v, hhon_p, hemp7, _⟩ := ih
      set st := trace4State (v + 1)
      have hst_succ : trace4State (v + 2) = epoch4Step (v + 1) st := rfl
      rw [hst_succ]
      unfold epoch4Step
      by_cases hlt6 : v + 1 < 6
      · -- Pre-GST views `1..5`: all honest replicas exit without voting.
        simp only [hlt6, ↓reduceIte]
        have hex := pExitAll_spec hon4 hon4_nodup st hon4_not_F4 hr
        refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hex.2.1, ?_⟩
        · intro i hi
          have hi4 : i ∈ hon4 := by fin_cases i <;> first | decide | exact (hi (by decide)).elim
          rw [hex.2.2.1 i hi4, hcv i hi]
        · intro i hi; rw [hex.2.2.2.1 i, hlk i hi]
        · intro i hi w hw; rw [hex.2.2.2.2.1 i]; exact hnv i hi w (by omega)
        · intro i hi w hw; rw [hex.2.2.2.2.2.1 i]; exact hpr i hi w (by omega)
        · intro i b; rw [committed_iff, hex.2.2.2.2.2.2.1 i]; exact hncm i b
        · intro b hb
          rw [hex.2.2.2.2.2.2.2.2.1 b] at hb
          rcases hprops b hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
          · exact Or.inl ⟨k, by omega, rfl⟩
          · exact Or.inr ⟨k, by omega, rfl⟩
        · intro b q hb
          rw [hex.2.2.2.2.2.2.2.2.2.1 b q] at hb
          rcases hvts b q hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl, rfl⟩
          · exact Or.inl ⟨k, by omega, rfl⟩
          · exact Or.inr ⟨k, by omega, rfl, rfl⟩
        · intro k hk; omega
        · intro k hk; omega
        · intro k q hm
          rw [hex.2.2.2.2.2.2.2.2.2.2 (4 * k + 7) q] at hm
          rcases hm with hm | ⟨hq, hw, _⟩
          · exact hemp7 k q hm
          · rw [hcv q (hon4_not_F4 q hq)] at hw; omega
        · intro i; rw [hex.2.2.2.2.2.2.1 i]
      · simp only [hlt6, ↓reduceIte]
        by_cases hm2 : (v + 1) % 4 = 2
        · -- Honest view `v + 1 = 4k + 6` (`leader4 = 2 ∉ F4`)
          simp only [hm2, ↓reduceIte]
          set k0 := (v + 1 - 6) / 4
          have hv_eq : v + 1 = 4 * k0 + 6 := by omega
          set b := honBlock4 k0
          have hb_view : b.view = v + 1 := by simp [b, honBlock4, hv_eq]
          have hlead2 : leader4 b.view = 2 := by
            rw [hb_view]; exact leader4_of_mod (by decide) hm2
          have hb_val : b.CarryValidIn 1 3 st.network :=
            ⟨by simp, Or.inl rfl, trivial, fun hwin => by simp at hwin⟩
          set sp := pPropose b leader4 st
          have hrp : CarryReachable leader4 1 3 F4 sp := CarryReachable.step hr
            (CarryStep.honestPropose (by rw [hlead2]; decide) (by omega)
              (by rw [hlead2, hb_view]; exact hpr 2 (by decide) (v + 1) le_rfl) hb_val)
          have hsubp : st.network ⊆ sp.network := Set.subset_insert _ _
          set sv0 := pVote b 0 sp
          have hrv0 : CarryReachable leader4 1 3 F4 sv0 := CarryReachable.step hrp
            (CarryStep.honestVote (by decide)
              (by simp only [sp, pPropose_currentView, hcv 0 (by decide), hb_view])
              (by simp only [sp, pPropose_votedIn, hb_view, hnv 0 (by decide) (v + 1) le_rfl])
              (Set.mem_insert _ _)
              ⟨by simp only [sp, pPropose_lock, hlk 0 (by decide), b, honBlock4,
                    Block.qcBlock_direct, le_rfl],
                hb_val.mono hsubp⟩)
          have hsub0 : sp.network ⊆ sv0.network := Set.subset_insert _ _
          set sv1 := pVote b 1 sv0
          have hrv1 : CarryReachable leader4 1 3 F4 sv1 := CarryReachable.step hrv0
            (CarryStep.honestVote (by decide)
              (by
                simp only [sv0, sp, pVote_currentView, pPropose_currentView,
                  hcv 1 (by decide), hb_view])
              (by
                simp only [sv0, sp, pVote_votedIn_ne _ _ _ (by decide : (1 : P4) ≠ 0),
                  pPropose_votedIn, hb_view, hnv 1 (by decide) (v + 1) le_rfl])
              (hsub0 (Set.mem_insert _ _))
              ⟨by
                simp only [sv0, sp, pVote_lock_ne _ _ _ (by decide : (1 : P4) ≠ 0),
                  pPropose_lock, hlk 1 (by decide), b, honBlock4, Block.qcBlock_direct, le_rfl],
                hb_val.mono (hsubp.trans hsub0)⟩)
          have hsub1 : sv0.network ⊆ sv1.network := Set.subset_insert _ _
          set sv2 := pVote b 2 sv1
          have hrv2 : CarryReachable leader4 1 3 F4 sv2 := CarryReachable.step hrv1
            (CarryStep.honestVote (by decide)
              (by
                simp only [sv1, sv0, sp, pVote_currentView, pPropose_currentView,
                  hcv 2 (by decide), hb_view])
              (by
                simp only [sv1, sv0, sp,
                  pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 1),
                  pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 0),
                  pPropose_votedIn, hb_view, hnv 2 (by decide) (v + 1) le_rfl])
              (hsub1 (hsub0 (Set.mem_insert _ _)))
              ⟨by
                simp only [sv1, sv0, sp,
                  pVote_lock_ne _ _ _ (by decide : (2 : P4) ≠ 1),
                  pVote_lock_ne _ _ _ (by decide : (2 : P4) ≠ 0),
                  pPropose_lock, hlk 2 (by decide), b, honBlock4, Block.qcBlock_direct, le_rfl],
                hb_val.mono (hsubp.trans (hsub0.trans hsub1))⟩)
          have hsub2 : sv1.network ⊆ sv2.network := Set.subset_insert _ _
          have hex := pExitAll_spec hon4 hon4_nodup sv2 hon4_not_F4 hrv2
          have hsub_all : st.network ⊆ (pExitAll 3 hon4 sv2).network :=
            hsubp.trans (hsub0.trans (hsub1.trans (hsub2.trans hex.2.1)))
          refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub_all, ?_⟩
          · intro i hi
            have hi4 : i ∈ hon4 := by
              fin_cases i <;> first | decide | exact (hi (by decide)).elim
            rw [hex.2.2.1 i hi4]
            simp only [sv2, sv1, sv0, sp, pVote_currentView, pPropose_currentView, hcv i hi]
          · intro i hi
            rw [hex.2.2.2.1 i]
            have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
              fin_cases i <;> first | decide | exact (hi (by decide)).elim
            rcases hi_cases with rfl | rfl | rfl
            · simp only [sv2, sv1, sv0, pVote_lock_ne _ _ _ (by decide : (0 : P4) ≠ 2),
                pVote_lock_ne _ _ _ (by decide : (0 : P4) ≠ 1), pVote_lock_self,
                b, honBlock4, Block.qcBlock_direct]
            · simp only [sv2, sv1, pVote_lock_ne _ _ _ (by decide : (1 : P4) ≠ 2),
                pVote_lock_self, b, honBlock4, Block.qcBlock_direct]
            · simp only [sv2, pVote_lock_self, b, honBlock4, Block.qcBlock_direct]
          · intro i hi w hw
            rw [hex.2.2.2.2.1 i]
            have hne : w ≠ b.view := by omega
            have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
              fin_cases i <;> first | decide | exact (hi (by decide)).elim
            rcases hi_cases with rfl | rfl | rfl
            · simp only [sv2, sv1, sv0, sp,
                pVote_votedIn_ne _ _ _ (by decide : (0 : P4) ≠ 2),
                pVote_votedIn_ne _ _ _ (by decide : (0 : P4) ≠ 1),
                pVote_votedIn_self, Function.update_of_ne hne, pPropose_votedIn,
                hnv 0 (by decide) w (by omega)]
            · simp only [sv2, sv1, sv0, sp,
                pVote_votedIn_ne _ _ _ (by decide : (1 : P4) ≠ 2),
                pVote_votedIn_self, Function.update_of_ne hne,
                pVote_votedIn_ne _ _ _ (by decide : (1 : P4) ≠ 0),
                pPropose_votedIn, hnv 1 (by decide) w (by omega)]
            · simp only [sv2, sv1, sv0, sp, pVote_votedIn_self, Function.update_of_ne hne,
                pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 1),
                pVote_votedIn_ne _ _ _ (by decide : (2 : P4) ≠ 0),
                pPropose_votedIn, hnv 2 (by decide) w (by omega)]
          · intro i hi w hw
            rw [hex.2.2.2.2.2.1 i]
            simp only [sv2, sv1, sv0, sp, pVote_proposedIn]
            have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
              fin_cases i <;> first | decide | exact (hi (by decide)).elim
            rcases hi_cases with rfl | rfl | rfl
            · rw [pPropose_proposedIn_ne _ _ _ (by rw [hlead2]; decide)]
              exact hpr 0 (by decide) w (by omega)
            · rw [pPropose_proposedIn_ne _ _ _ (by rw [hlead2]; decide)]
              exact hpr 1 (by decide) w (by omega)
            · rw [← hlead2, pPropose_proposedIn_self]
              simp only [Set.mem_insert_iff]
              rintro (rfl | hold)
              · omega
              · rw [hlead2] at hold; exact hpr 2 (by decide) w (by omega) hold
          · intro i x
            rw [committed_iff, hex.2.2.2.2.2.2.1 i]
            simp only [sv2, sv1, sv0, sp, pVote_committed, pPropose_committed]
            exact hncm i x
          · intro x hx
            rw [hex.2.2.2.2.2.2.2.2.1 x] at hx
            simp only [sv2, sv1, sv0, sp, pVote_network, pPropose_network, Set.mem_insert_iff,
              reduceCtorEq, false_or, CarryMsg.proposal.injEq] at hx
            rcases hx with rfl | hx
            · exact Or.inl ⟨k0, by omega, rfl⟩
            · rcases hprops x hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
              · exact Or.inl ⟨k, by omega, rfl⟩
              · exact Or.inr ⟨k, by omega, rfl⟩
          · intro x q hx
            rw [hex.2.2.2.2.2.2.2.2.2.1 x q] at hx
            simp only [sv2, sv1, sv0, sp, pVote_network, pPropose_network, Set.mem_insert_iff,
              CarryMsg.vote.injEq, reduceCtorEq, false_or] at hx
            rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hx
            · exact Or.inl ⟨k0, by omega, rfl⟩
            · exact Or.inl ⟨k0, by omega, rfl⟩
            · exact Or.inl ⟨k0, by omega, rfl⟩
            · rcases hvts x q hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl, rfl⟩
              · exact Or.inl ⟨k, by omega, rfl⟩
              · exact Or.inr ⟨k, by omega, rfl, rfl⟩
          · intro k hk q hq
            by_cases hkk : k = k0
            · subst hkk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl
              · exact hex.2.1 (hsub2 (hsub1 (Set.mem_insert _ _)))
              · exact hex.2.1 (hsub2 (Set.mem_insert _ _))
              · exact hex.2.1 (Set.mem_insert _ _)
            · exact hsub_all (hhon_v k (by omega) q hq)
          · intro k hk
            by_cases hkk : k = k0
            · subst hkk
              exact hex.2.1 (hsub2 (hsub1 (hsub0 (Set.mem_insert _ _))))
            · exact hsub_all (hhon_p k (by omega))
          · intro k q hm
            rw [hex.2.2.2.2.2.2.2.2.2.2 (4 * k + 7) q] at hm
            rcases hm with hm | ⟨hq4, hw, _⟩
            · simp only [sv2, sv1, sv0, sp, pVote_network, pPropose_network, Set.mem_insert_iff,
                reduceCtorEq, false_or] at hm
              exact hemp7 k q hm
            · have hqcv : (sv2.replicas q).currentView = v + 1 := by
                simp only [sv2, sv1, sv0, sp, pVote_currentView, pPropose_currentView,
                  hcv q (hon4_not_F4 q hq4)]
              omega
          · intro i
            rw [hex.2.2.2.2.2.2.1 i]
            simp only [sv2, sv1, sv0, sp, pVote_committed, pPropose_committed, Set.Subset.rfl]
        · simp only [hm2, ↓reduceIte]
          by_cases hm3 : (v + 1) % 4 = 3
          · -- Byzantine view `v + 1 = 4k + 7` (`leader4 = 3 ∈ F4`): Byz proposes `byzBlock4 k`,
            -- and only honest replica `2` votes.
            simp only [hm3, ↓reduceIte]
            set k0 := (v + 1 - 6) / 4
            have hv_eq : v + 1 = 4 * k0 + 7 := by omega
            set b := byzBlock4 k0
            have hb_view : b.view = v + 1 := by simp [b, byzBlock4, hv_eq]
            have hlead3 : leader4 b.view = 3 := by
              rw [hb_view]; exact leader4_of_mod (by decide) hm3
            set sp := pByz (CarryMsg.proposal b) st
            have hrp : CarryReachable leader4 1 3 F4 sp := CarryReachable.step hr
              (CarryStep.byzSend (by simp [hlead3, F4]))
            have hsubp : st.network ⊆ sp.network := Set.subset_insert _ _
            have hb_val : b.CarryValidIn 1 3 sp.network :=
              ⟨by simp, Or.inl rfl, trivial, fun hwin => by simp at hwin⟩
            set sv2 := pVote b 2 sp
            have hrv2 : CarryReachable leader4 1 3 F4 sv2 := CarryReachable.step hrp
              (CarryStep.honestVote (by decide)
                (by simp only [sp, pByz_replicas, hcv 2 (by decide), hb_view])
                (by simp only [sp, pByz_replicas, hb_view, hnv 2 (by decide) (v + 1) le_rfl])
                (Set.mem_insert _ _)
                ⟨by simp only [sp, pByz_replicas, hlk 2 (by decide), b, byzBlock4,
                      Block.qcBlock_direct, le_rfl],
                  hb_val⟩)
            have hsub2 : sp.network ⊆ sv2.network := Set.subset_insert _ _
            have hex := pExitAll_spec hon4 hon4_nodup sv2 hon4_not_F4 hrv2
            have hsub_all : st.network ⊆ (pExitAll 3 hon4 sv2).network :=
              hsubp.trans (hsub2.trans hex.2.1)
            refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub_all, ?_⟩
            · intro i hi
              have hi4 : i ∈ hon4 := by
                fin_cases i <;> first | decide | exact (hi (by decide)).elim
              rw [hex.2.2.1 i hi4]
              simp only [sv2, sp, pVote_currentView, pByz_replicas, hcv i hi]
            · intro i hi
              rw [hex.2.2.2.1 i]
              have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
                fin_cases i <;> first | decide | exact (hi (by decide)).elim
              rcases hi_cases with rfl | rfl | rfl
              · simp only [sv2, sp, pVote_lock_ne _ _ _ (by decide : (0 : P4) ≠ 2),
                  pByz_replicas, hlk 0 (by decide)]
              · simp only [sv2, sp, pVote_lock_ne _ _ _ (by decide : (1 : P4) ≠ 2),
                  pByz_replicas, hlk 1 (by decide)]
              · simp only [sv2, pVote_lock_self, b, byzBlock4, Block.qcBlock_direct]
            · intro i hi w hw
              rw [hex.2.2.2.2.1 i]
              have hne : w ≠ b.view := by omega
              have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
                fin_cases i <;> first | decide | exact (hi (by decide)).elim
              rcases hi_cases with rfl | rfl | rfl
              · simp only [sv2, sp, pVote_votedIn_ne _ _ _ (by decide : (0 : P4) ≠ 2),
                  pByz_replicas, hnv 0 (by decide) w (by omega)]
              · simp only [sv2, sp, pVote_votedIn_ne _ _ _ (by decide : (1 : P4) ≠ 2),
                  pByz_replicas, hnv 1 (by decide) w (by omega)]
              · simp only [sv2, sp, pVote_votedIn_self, Function.update_of_ne hne,
                  pByz_replicas, hnv 2 (by decide) w (by omega)]
            · intro i hi w hw
              rw [hex.2.2.2.2.2.1 i]
              simp only [sv2, sp, pVote_proposedIn, pByz_replicas]
              exact hpr i hi w (by omega)
            · intro i x
              rw [committed_iff, hex.2.2.2.2.2.2.1 i]
              simp only [sv2, sp, pVote_committed, pByz_replicas]
              exact hncm i x
            · intro x hx
              rw [hex.2.2.2.2.2.2.2.2.1 x] at hx
              simp only [sv2, sp, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
                false_or, CarryMsg.proposal.injEq] at hx
              rcases hx with rfl | hx
              · exact Or.inr ⟨k0, by omega, rfl⟩
              · rcases hprops x hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
                · exact Or.inl ⟨k, by omega, rfl⟩
                · exact Or.inr ⟨k, by omega, rfl⟩
            · intro x q hx
              rw [hex.2.2.2.2.2.2.2.2.2.1 x q] at hx
              simp only [sv2, sp, pVote_network, pByz_network, Set.mem_insert_iff,
                CarryMsg.vote.injEq, reduceCtorEq, false_or] at hx
              rcases hx with ⟨rfl, rfl⟩ | hx
              · exact Or.inr ⟨k0, by omega, rfl, rfl⟩
              · rcases hvts x q hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl, rfl⟩
                · exact Or.inl ⟨k, by omega, rfl⟩
                · exact Or.inr ⟨k, by omega, rfl, rfl⟩
            · intro k hk q hq
              exact hsub_all (hhon_v k (by omega) q hq)
            · intro k hk
              exact hsub_all (hhon_p k (by omega))
            · intro k q hm
              rw [hex.2.2.2.2.2.2.2.2.2.2 (4 * k + 7) q] at hm
              rcases hm with hm | ⟨hq4, hw, hvn⟩
              · simp only [sv2, sp, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
                  false_or] at hm
                exact hemp7 k q hm
              · simp only [hon4, List.mem_cons, List.not_mem_nil, or_false] at hq4
                rcases hq4 with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exfalso
                  have h2cv : (sv2.replicas 2).currentView = 4 * k0 + 7 := by
                    simp only [sv2, sp, pVote_currentView, pByz_replicas, hcv 2 (by decide), hv_eq]
                  have hk_eq : k = k0 := by omega
                  subst hk_eq
                  simp only [sv2, pVote_votedIn_self, b, byzBlock4, Block.view_direct,
                    Function.update_self, reduceCtorEq] at hvn
            · intro i
              rw [hex.2.2.2.2.2.2.1 i]
              simp only [sv2, sp, pVote_committed, pByz_replicas, Set.Subset.rfl]
          · -- Honest views `4k + 8` and `4k + 9` (`leader4 = 0, 1 ∉ F4`): all honest exit.
            simp only [hm3, ↓reduceIte]
            have hex := pExitAll_spec hon4 hon4_nodup st hon4_not_F4 hr
            refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hex.2.1, ?_⟩
            · intro i hi
              have hi4 : i ∈ hon4 := by
                fin_cases i <;> first | decide | exact (hi (by decide)).elim
              rw [hex.2.2.1 i hi4, hcv i hi]
            · intro i hi; rw [hex.2.2.2.1 i, hlk i hi]
            · intro i hi w hw; rw [hex.2.2.2.2.1 i]; exact hnv i hi w (by omega)
            · intro i hi w hw; rw [hex.2.2.2.2.2.1 i]; exact hpr i hi w (by omega)
            · intro i b; rw [committed_iff, hex.2.2.2.2.2.2.1 i]; exact hncm i b
            · intro b hb
              rw [hex.2.2.2.2.2.2.2.2.1 b] at hb
              rcases hprops b hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
              · exact Or.inl ⟨k, by omega, rfl⟩
              · exact Or.inr ⟨k, by omega, rfl⟩
            · intro b q hb
              rw [hex.2.2.2.2.2.2.2.2.2.1 b q] at hb
              rcases hvts b q hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl, rfl⟩
              · exact Or.inl ⟨k, by omega, rfl⟩
              · exact Or.inr ⟨k, by omega, rfl, rfl⟩
            · intro k hk q hq; exact hex.2.1 (hhon_v k (by omega) q hq)
            · intro k hk; exact hex.2.1 (hhon_p k (by omega))
            · intro k q hm
              rw [hex.2.2.2.2.2.2.2.2.2.2 (4 * k + 7) q] at hm
              rcases hm with hm | ⟨hq4, hw, _⟩
              · exact hemp7 k q hm
              · rw [hcv q (hon4_not_F4 q hq4)] at hw; omega
            · intro i; rw [hex.2.2.2.2.2.2.1 i]
  -- Helper: in any `trace4State (v + 1)`, NO Carry-valid block `b` of view `4k + 8` or `4k + 9`
  -- can have `b.qcBlock = honBlock4 k`.
  have hstuck : ∀ k v, (v = 4 * k + 8 ∨ v = 4 * k + 9) →
      ∀ b : Block P4 Bool, b.view = v → b.qcBlock = honBlock4 k →
        ¬ b.CarryValidIn 1 3 (trace4State v).network := by
    intro k v hv b hbv hbq hbval
    have hvpos : 1 ≤ v := by omega
    obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
    obtain ⟨_, _, _, _, _, _, hprops, _, _, _, hemp7, _⟩ := hinv4 m
    have hwin : b.view ≤ b.qcBlock.view + 3 := by
      rw [hbv, hbq]; simp [honBlock4]; omega
    rcases Block.carry_justification (u := 4 * k + 7) hbval hwin
        (by rw [hbq]; simp [honBlock4]) (by omega) with
        ⟨c, hbc, hcv⟩ | ⟨ec, _, hev, heval⟩
    · have hne : c ≠ b := fun h => by rw [h, hbv] at hcv; omega
      have hpropc := (Block.ancestor_carryValid_and_proposal hbval hbc).2.2 hne (by omega)
      rcases hprops c hpropc with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · simp [honBlock4] at hcv; omega
      · have hjk : j = k := by simp [byzBlock4] at hcv; omega
        subst j
        have hb_hon : b.Extends (honBlock4 k) := hbq ▸ Block.extends_qcBlock_of_carryValid hbval
        rcases Block.extends_linear_of_common hbc hb_hon with hbh | hhb
        · rcases Relation.ReflTransGen.cases_head hbh with heq | ⟨y, hxy, hyh⟩
          · have := congrArg Block.view heq; simp [byzBlock4, honBlock4] at this
          · have hygen : y = .genesis := by
              simp [byzBlock4] at hxy; exact hxy.symm
            subst hygen
            have hle := Block.height_le_of_extends hyh
            simp [honBlock4] at hle
        · rcases Relation.ReflTransGen.cases_head hhb with heq | ⟨y, hxy, hyb⟩
          · have := congrArg Block.view heq; simp [honBlock4, byzBlock4] at this
          · have hygen : y = .genesis := by
              simp [honBlock4] at hxy; exact hxy.symm
            subst hygen
            have hle := Block.height_le_of_extends hyb
            simp [byzBlock4] at hle
    · have hsub : ec.signers ⊆ ({0, 1} : Finset P4) := by
        intro q hq
        have hm := heval.2 q hq
        rw [hev] at hm
        rcases hemp7 k q hm with rfl | rfl <;> decide
      have hle : ec.signers.card ≤ 2 := le_trans (Finset.card_le_card hsub) (by decide)
      have hge : 3 ≤ ec.signers.card := heval.1
      omega
  -- Helper: NO two valid QCs in `trace4State v` ever have consecutive views!
  have hno_consec : ∀ v b₀ vs₀ b₁ vs₁,
      HasValidQC 1 (trace4State v).network b₀ vs₀ →
      HasValidQC 1 (trace4State v).network b₁ vs₁ →
      b₁.view ≠ b₀.view + 1 := by
    intro v b₀ vs₀ b₁ vs₁ hqc₀ hqc₁
    have hview_form : ∀ b vs, HasValidQC 1 (trace4State v).network b vs →
        b.view = 0 ∨ ∃ k, b.view = 4 * k + 6 := by
      intro b vs hqc
      rcases hqc with rfl | ⟨_, _, hcard, hvot⟩
      · exact Or.inl rfl
      · have hcard' : 3 ≤ vs.card := hcard
        cases v with
        | zero =>
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < vs.card)
          have := hvot q hq
          simp [trace4State] at this
        | succ m =>
          have hvts := (hinv4 m).2.2.2.2.2.2.2.1
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < vs.card)
          rcases hvts b q (hvot q hq) with ⟨k, _, rfl⟩ | ⟨k, _, rfl, _⟩
          · exact Or.inr ⟨k, rfl⟩
          · exfalso
            have hsub : vs ⊆ ({2} : Finset P4) := by
              intro p hp
              rcases hvts (byzBlock4 k) p (hvot p hp) with ⟨j, _, heq⟩ | ⟨_, _, _, rfl⟩
              · have := congrArg Block.view heq; simp [byzBlock4, honBlock4] at this; omega
              · decide
            have hle : vs.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by decide)
            have hge : 3 ≤ vs.card := hcard
            omega
    rcases hview_form b₀ vs₀ hqc₀ with h0 | ⟨k₀, h0⟩ <;>
      rcases hview_form b₁ vs₁ hqc₁ with h1 | ⟨k₁, h1⟩ <;> omega
  -- Package `trace4State` into `ViewTrace`.
  let tr : ViewTrace Bool leader4 1 3 F4 :=
    { state := trace4State
      reachable := fun v => by
        cases v with
        | zero => exact CarryReachable.init
        | succ m => exact (hinv4 m).1
      net_mono := fun v => (hinv4 v).2.2.2.2.2.2.2.2.2.2.2.1
      committed_mono := fun v i => (hinv4 v).2.2.2.2.2.2.2.2.2.2.2.2 i
      view_sync := fun v hv i hi => by
        cases v with
        | zero => omega
        | succ m => exact (hinv4 m).2.1 i hi }
  have hzero_comm : ∀ v i b, ¬ Committed (tr.state v) i b := by
    intro v i b
    cases v with
    | zero => exact False.elim
    | succ m => exact (hinv4 m).2.2.2.2.2.1 i b
  refine ⟨tr, fun v k => ?_, hzero_comm, ?_⟩
  · have hqc8 : HasValidQC 1 (tr.state (4 * k + 8)).network (honBlock4 k) {0, 1, 2} := by
      have hm := hinv4 (4 * k + 7)
      exact Or.inr ⟨by simp [honBlock4], hm.2.2.2.2.2.2.2.2.2.1 k (by omega), by decide,
        fun q hq => hm.2.2.2.2.2.2.2.2.1 k (by omega) q hq⟩
    have hqc9 : HasValidQC 1 (tr.state (4 * k + 9)).network (honBlock4 k) {0, 1, 2} := by
      have hm := hinv4 (4 * k + 8)
      exact Or.inr ⟨by simp [honBlock4], hm.2.2.2.2.2.2.2.2.2.1 k (by omega), by decide,
        fun q hq => hm.2.2.2.2.2.2.2.2.1 k (by omega) q hq⟩
    exact ⟨hqc8, hstuck k (4 * k + 8) (Or.inl rfl), hqc9, hstuck k (4 * k + 9) (Or.inr rfl),
      hno_consec v⟩
  · intro hlive
    obtain ⟨v, i, S, _, hcard, hmem⟩ := hlive 1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact hzero_comm v i b (hmem b hb).1

end RefuteLivenessFin4

end Papers.arxiv_2508_12173
