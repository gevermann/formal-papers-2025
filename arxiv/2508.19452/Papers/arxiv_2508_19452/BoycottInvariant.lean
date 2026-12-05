module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Esposito, Francesco P. Rossi, Marco
   Bernardo, Francesco Fabris, Hubert Garavel, "Formal Modeling and Verification of the Algorand
   Consensus Protocol in CADP", arXiv:2508.19452, https://arxiv.org/abs/2508.19452. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19452.HonestProperties

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Adversarial Boycott Invariants (`sec:model_malicious`, `sec:cadp`)

Proves the two core adversarial invariants of `MAlgorand` after malicious nodes synchronize on
`boycott` (`main.tex:1280-1287, 1554-1591, 2178-2191`):

1. **Boycott mode persistence (`BoycottModeInv`)**: for any `1 ≤ nHon`, `1 ≤ nMal`, once malicious
   nodes synchronize on `boycott`, no execution path avoiding `commitProposedBlock` and
   `commitEmptyBlock` can ever emit `propagate j 0` for any malicious node `j` (holds for both
   LNT flat synchronization `malgorandProc` and Section 3.4 nested synchronization
   `malgorandSec34Proc`).
2. **Proposed-block suppression (`BoycottBlockCommitInv`)**: whenever `1 ≤ nHon ≤ voteThreshold`
   and `1 ≤ nMal` (including the paper's `n = 2, m = 2, V = 2`), no execution path from the
   boycotting state avoiding `commitEmptyBlock` can ever execute `commitProposedBlock`.

## Main results

- `malgorand_hide_sTr_to_boycott`: `MAlgorand / {boycott}` reaches `malgorandBoycottState` via a
  single saturated `receiveBlockProposal` transition.
- `malgorand_boycott_no_mal_propZero`: boycotting malicious nodes never emit bit `0` prior to a
  block commit.
- `malgorand_boycott_blocks_proposed_block`: for `1 ≤ nHon ≤ voteThreshold`, `1 ≤ nMal`,
  `commitProposedBlock` is unreachable after `boycott` prior to `commitEmptyBlock`.
- `paper_two_malicious_boycott_blocks_proposed_block`: specialization to `n = 2, m = 2, V = 2`.
-/

public section

namespace Papers.arxiv_2508_19452

section BoycottStates

/-- Post-`receiveBlockProposal` state of `malgorandProc cfg` (for `1 ≤ nHon, 1 ≤ nMal`), where all
honest nodes are at `N'_i` and all malicious nodes are at `boycott . MN'_i + τ . HN'_i`. -/
@[expose]
def malgorandAfterReceive (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  .par (fullSyncSet cfg.totalNodes)
    (Proc.bigPar (fullSyncSet cfg.totalNodes)
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
    (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
      ((List.range cfg.nMal).map fun i ↦
        NodeState.toProc cfg (i + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩))

/-- Boycotting state of `malgorandProc cfg` reached immediately after synchronized `boycott`:
all honest nodes are at `N'_i` and all malicious nodes are at `MN'_i`. -/
@[expose]
def malgorandBoycottState (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  .par (fullSyncSet cfg.totalNodes)
    (Proc.bigPar (fullSyncSet cfg.totalNodes)
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
    (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
      ((List.range cfg.nMal).map fun i ↦
        NodeState.toProc cfg (i + cfg.nHon + 1) ⟨.prime .boycott, .idle 0 0⟩))

/-- `malgorandProc cfg` transitions via `receiveBlockProposal` to `malgorandAfterReceive cfg`. -/
theorem malgorand_tr_receiveBlockProposal (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    (algLTS cfg).Tr (malgorandProc cfg) (.obs .receiveBlockProposal)
      (malgorandAfterReceive cfg) := by
  have hm0 : cfg.nMal ≠ 0 := by omega
  have hn0 : cfg.nHon ≠ 0 := by omega
  rw [algLTS_tr_iff, malgorandProc_eq_par cfg hn0 hm0]
  unfold malgorandAfterReceive
  refine .parSync (receiveBlockProposal_mem_fullSyncSet _) ?_ ?_
  · rw [honestNodes_eq_map]
    exact (Proc.lts_tr_iff _ _ _ _).mp <|
      bigPar_tr_sync_map hn (receiveBlockProposal_mem_fullSyncSet _) fun i _ ↦ by
        rw [Proc.lts_tr_iff]
        exact .parL (Label.not_inSyncSet_obs (receiveBlockProposal_not_mem_localSyncSet _))
          (Proc.const_tr_iff.mpr (.prefix _ _))
  · rw [maliciousNodes_eq_map]
    exact (Proc.lts_tr_iff _ _ _ _).mp <|
      bigPar_tr_sync_map hm (Or.inl (receiveBlockProposal_mem_fullSyncSet _)) fun i _ ↦ by
        rw [Proc.lts_tr_iff]
        exact .parL (Label.not_inSyncSet_obs (receiveBlockProposal_not_mem_localSyncSet _))
          (Proc.const_tr_iff.mpr (.prefix _ _))

/-- `malgorandAfterReceive cfg` transitions via synchronized `boycott` to
`malgorandBoycottState cfg`. -/
theorem malgorand_tr_boycott (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal) :
    (algLTS cfg).Tr (malgorandAfterReceive cfg) (.obs .boycott)
      (malgorandBoycottState cfg) := by
  rw [algLTS_tr_iff]
  unfold malgorandAfterReceive malgorandBoycottState
  have hnot : ¬ (Label.obs .boycott).InSyncSet (fullSyncSet cfg.totalNodes) :=
    Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr (boycott_not_mem_globalSyncSet _ _))
  refine .parR hnot ?_
  exact (Proc.lts_tr_iff _ _ _ _).mp <|
    bigPar_tr_sync_map hm (Or.inr (mem_boycottSet_iff.mpr rfl)) fun i _ ↦ by
      rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
      exact .parL (Label.not_inSyncSet_obs (boycott_not_mem_localSyncSet _))
        (.choiceL (.prefix _ _))

/-- In `hideLTS (algLTS cfg) boycottSet`, `malgorandProc cfg` reaches `malgorandBoycottState cfg`
via a single saturated `receiveBlockProposal` transition. -/
theorem malgorand_hide_sTr_to_boycott (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    (hideLTS (algLTS cfg) boycottSet).STr (malgorandProc cfg)
      (.obs .receiveBlockProposal) (malgorandBoycottState cfg) := by
  have h1 : (hideLTS (algLTS cfg) boycottSet).Tr (malgorandProc cfg)
      (.obs .receiveBlockProposal) (malgorandAfterReceive cfg) := by
    rw [hideLTS_tr_ne_tau_iff (hμ := by simp)]
    exact ⟨Label.not_inSyncSet_obs (by simp), malgorand_tr_receiveBlockProposal cfg hn hm⟩
  have h2 : (hideLTS (algLTS cfg) boycottSet).Tr (malgorandAfterReceive cfg)
      .tau (malgorandBoycottState cfg) := by
    rw [hideLTS_tr_tau_iff]
    exact Or.inr ⟨.boycott, mem_boycottSet_iff.mpr rfl, malgorand_tr_boycott cfg hm⟩
  exact .tr .refl h1 (Relation.ReflTransGen.single h2)

end BoycottStates

section BoycottModeInvariant

/-- Helper: every malicious node in `qs` is in `inBoycottMode = true`. -/
def MalBoycottListInv (cfg : AlgorandParams) (qs : List (Proc AlgAct AlgConst)) : Prop :=
  qs.length = cfg.nMal ∧
  ∀ (j : ℕ) (hj : j < qs.length),
    ∃ st : NodeState, qs[j] = st.toProc cfg (j + cfg.nHon + 1) ∧ st.beh.inBoycottMode = true

/-- Single-step preservation of `MalBoycottListInv` on any sync set `L_M` containing all malicious
`propagate` actions and `boycott`, for any non-commit transition. -/
theorem malBoycottListInv_step (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal)
    {L_M : Set AlgAct}
    (hprop : ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → AlgAct.propagate j .b0 ∈ L_M)
    {qs : List (Proc AlgAct AlgConst)} {μ : Label AlgAct} {Q : Proc AlgAct AlgConst}
    (hinv : MalBoycottListInv cfg qs)
    (hncp : μ ≠ .obs .commitProposedBlock) (hnce : μ ≠ .obs .commitEmptyBlock)
    (htr : Proc.Tr (algDefs cfg) (Proc.bigPar L_M qs) μ Q) :
    ∃ qs', Q = Proc.bigPar L_M qs' ∧ MalBoycottListInv cfg qs' ∧
      ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → μ ≠ .obs (.propagate j .b0) := by
  have hne : qs ≠ [] := by
    intro hnil; have hlen := hinv.1; rw [hnil] at hlen; simp only [List.length_nil] at hlen; omega
  by_cases hsync : μ.InSyncSet L_M
  · cases μ with
    | tau => exact False.elim (Label.not_inSyncSet_tau _ hsync)
    | prob _ => exact False.elim (Label.not_inSyncSet_prob _ _ hsync)
    | obs a =>
      have ha : a ∈ L_M := (Label.inSyncSet_obs _ _).mp hsync
      obtain ⟨qs', hfa, rfl⟩ := (Proc.bigPar_tr_sync_iff hne ha).mp htr
      have hlen : qs'.length = cfg.nMal := by rw [← hfa.length_eq, hinv.1]
      refine ⟨qs', rfl, ⟨hlen, ?_⟩, ?_⟩
      · intro i hi
        have hi_qs : i < qs.length := by rw [hfa.length_eq]; exact hi
        obtain ⟨sti, hsti, hboyi⟩ := hinv.2 i hi_qs
        have htri : Proc.Tr (algDefs cfg) (sti.toProc cfg (i + cfg.nHon + 1)) (.obs a) qs'[i] := by
          rw [← hsti]
          exact (List.forall₂_iff_get.mp hfa).2 i hi_qs hi
        obtain ⟨sti', hqsi, _, hboyi', _, _, _, _, _, _⟩ :=
          nodeState_tr_closed cfg (i + cfg.nHon + 1) htri
        exact ⟨sti', hqsi, hboyi' hboyi hncp hnce⟩
      · intro j hj1 hj2 hEq
        have hj_lt : j - cfg.nHon - 1 < qs.length := by
          rw [hinv.1]; rw [AlgorandParams.totalNodes_eq_add] at hj2; omega
        have hj_lt' : j - cfg.nHon - 1 < qs'.length := by rw [← hfa.length_eq]; exact hj_lt
        obtain ⟨stj, hstj, hboyj⟩ := hinv.2 (j - cfg.nHon - 1) hj_lt
        have hid : j - cfg.nHon - 1 + cfg.nHon + 1 = j := by omega
        rw [hid] at hstj
        have htrj : Proc.Tr (algDefs cfg) (stj.toProc cfg j) (.obs a) qs'[j - cfg.nHon - 1] := by
          rw [← hstj]
          exact (List.forall₂_iff_get.mp hfa).2 _ hj_lt hj_lt'
        obtain ⟨_, _, _, _, hnob0, _, _, _, _, _⟩ := nodeState_tr_closed cfg j htrj
        exact hnob0 hboyj hEq
  · obtain ⟨i, hi, p', htr_i, rfl⟩ := (Proc.bigPar_tr_unsync_iff hsync).mp htr
    obtain ⟨sti, hsti, hboyi⟩ := hinv.2 i hi
    rw [hsti] at htr_i
    obtain ⟨sti', rfl, _, hboyi', _, _, _, _, _, _⟩ :=
      nodeState_tr_closed cfg (i + cfg.nHon + 1) htr_i
    refine ⟨qs.set i (sti'.toProc cfg (i + cfg.nHon + 1)), rfl, ?_, ?_⟩
    · refine ⟨by rw [List.length_set, hinv.1], ?_⟩
      intro j hj
      rw [List.length_set] at hj
      by_cases hij : j = i
      · subst hij
        exact ⟨sti', by simp, hboyi' hboyi hncp hnce⟩
      · obtain ⟨stj, hstj, hboyj⟩ := hinv.2 j hj
        exact ⟨stj, by simp [List.getElem_set_ne (Ne.symm hij), hstj], hboyj⟩
    · intro j hj1 hj2 hEq
      exact hsync (hEq ▸ (Label.inSyncSet_obs _ _).mpr (hprop j hj1 hj2))

/-- Invariant asserting that a parallel composition `P_H ‖_{S_{1..N}} bigPar L_M qs` has all
malicious nodes in boycotting mode. -/
def ParBoycottModeInv (cfg : AlgorandParams) (L_M : Set AlgAct) (P : Proc AlgAct AlgConst) : Prop :=
  ∃ P_H qs, P = .par (fullSyncSet cfg.totalNodes) P_H (Proc.bigPar L_M qs) ∧
    MalBoycottListInv cfg qs

/-- Single-step preservation of `ParBoycottModeInv` under `hideLTS (algLTS cfg) boycottSet` for any
non-commit transition, ruling out `propagate j .b0` for every malicious node `j`. -/
theorem parBoycottModeInv_hide_step (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal)
    {L_M : Set AlgAct}
    (hprop : ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → AlgAct.propagate j .b0 ∈ L_M)
    {P Q : Proc AlgAct AlgConst} {μ : Label AlgAct}
    (hinv : ParBoycottModeInv cfg L_M P)
    (hncp : μ ≠ .obs .commitProposedBlock) (hnce : μ ≠ .obs .commitEmptyBlock)
    (htr : (hideLTS (algLTS cfg) boycottSet).Tr P μ Q) :
    ParBoycottModeInv cfg L_M Q ∧
      ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → μ ≠ .obs (.propagate j .b0) := by
  have hbase : ∀ {ν : Label AlgAct},
      ν ≠ .obs .commitProposedBlock → ν ≠ .obs .commitEmptyBlock →
      Proc.Tr (algDefs cfg) P ν Q →
      ParBoycottModeInv cfg L_M Q ∧
        ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → ν ≠ .obs (.propagate j .b0) := by
    intro ν hν1 hν2 hP
    obtain ⟨P_H, qs, rfl, hqs⟩ := hinv
    cases hP with
    | parL hnot hL =>
      refine ⟨⟨_, qs, rfl, hqs⟩, ?_⟩
      intro j hj1 hj2 hEq
      have hmem : AlgAct.propagate j .b0 ∈ fullSyncSet cfg.totalNodes := by
        rw [mem_fullSyncSet_iff, propagate_mem_globalSyncSet_iff]; omega
      exact hnot (hEq ▸ (Label.inSyncSet_obs _ _).mpr hmem)
    | parR hnot hR =>
      obtain ⟨qs', rfl, hqs', hnob0⟩ := malBoycottListInv_step cfg hm hprop hqs hν1 hν2 hR
      exact ⟨⟨P_H, qs', rfl, hqs'⟩, hnob0⟩
    | parSync ha hL hR =>
      obtain ⟨qs', rfl, hqs', hnob0⟩ := malBoycottListInv_step cfg hm hprop hqs hν1 hν2 hR
      exact ⟨⟨_, qs', rfl, hqs'⟩, hnob0⟩
  by_cases hμ : μ = .tau
  · subst hμ
    rw [hideLTS_tr_tau_iff] at htr
    rcases htr with htr' | ⟨a, ha, htr'⟩
    · exact hbase hncp hnce ((algLTS_tr_iff cfg _ _ _).mp htr')
    · have ha' : a = .boycott := mem_boycottSet_iff.mp ha
      subst ha'
      have hres := hbase (by simp) (by simp) ((algLTS_tr_iff cfg _ _ _).mp htr')
      exact ⟨hres.1, fun _ _ _ h ↦ by cases h⟩
  · rw [hideLTS_tr_ne_tau_iff (hμ := hμ)] at htr
    exact hbase hncp hnce ((algLTS_tr_iff cfg _ _ _).mp htr.2)

/-- **Malicious Boycott Suppresses `propagate j 0`** (for both `malgorandProc` and
`malgorandSec34Proc`): starting from any state satisfying `ParBoycottModeInv`, no transition
sequence in `hideLTS (algLTS cfg) boycottSet` avoiding `commitProposedBlock` and
`commitEmptyBlock` can ever emit `propagate j .b0` for any malicious node `j`. -/
theorem parBoycottModeInv_no_mal_propZero (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal)
    {L_M : Set AlgAct}
    (hprop : ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → AlgAct.propagate j .b0 ∈ L_M)
    {P Q : Proc AlgAct AlgConst} {μs : List (Label AlgAct)}
    (hinv : ParBoycottModeInv cfg L_M P)
    (hmtr : (hideLTS (algLTS cfg) boycottSet).MTr P μs Q)
    (hav : ∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock) :
    ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → Label.obs (.propagate j .b0) ∉ μs := by
  induction hmtr with
  | refl => intro _ _ _ h; cases h
  | @stepL s1 μ s2 μs' s3 htr hrest ih =>
    have hμ := hav μ (List.mem_cons_self ..)
    obtain ⟨hinv', hnob0⟩ := parBoycottModeInv_hide_step cfg hm hprop hinv hμ.1 hμ.2 htr
    have hrest_no := ih hinv' (fun ν hν ↦ hav ν (List.mem_cons_of_mem μ hν))
    intro j hj1 hj2 hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hnob0 j hj1 hj2 rfl
    · exact hrest_no j hj1 hj2 htail

/-- Any parallel composition `P_H ‖_{S_{1..N}} bigPar L_M` whose right component consists of
malicious nodes initialized at `prime .boycott` satisfies `ParBoycottModeInv`. -/
theorem parBoycottModeInv_boycottMap (cfg : AlgorandParams) (L_M : Set AlgAct)
    (P_H : Proc AlgAct AlgConst) :
    ParBoycottModeInv cfg L_M
      (.par (fullSyncSet cfg.totalNodes) P_H
        (Proc.bigPar L_M ((List.range cfg.nMal).map fun j ↦
          NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .boycott, .idle 0 0⟩))) := by
  refine ⟨P_H, _, rfl, by simp, ?_⟩
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  exact ⟨⟨.prime .boycott, .idle 0 0⟩, by simp, rfl⟩

/-- `malgorandBoycottState cfg` satisfies `ParBoycottModeInv`. -/
theorem malgorandBoycottState_parBoycottModeInv (cfg : AlgorandParams) :
    ParBoycottModeInv cfg (fullSyncSet cfg.totalNodes ∪ boycottSet)
      (malgorandBoycottState cfg) :=
  parBoycottModeInv_boycottMap cfg _ _

/-- Corollary for `malgorandProc`: from `malgorandBoycottState cfg`, no execution in
`hideLTS (algLTS cfg) boycottSet` avoiding commits can emit `propagate j .b0` for any malicious
node `j`. -/
theorem malgorand_boycott_no_mal_propZero (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal)
    {Q : Proc AlgAct AlgConst} {μs : List (Label AlgAct)}
    (hmtr : (hideLTS (algLTS cfg) boycottSet).MTr (malgorandBoycottState cfg) μs Q)
    (hav : ∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock) :
    ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → Label.obs (.propagate j .b0) ∉ μs :=
  parBoycottModeInv_no_mal_propZero cfg hm
    (fun j hj1 hj2 ↦ Or.inl ((mem_fullSyncSet_iff).mpr
      (propagate_mem_globalSyncSet_iff.mpr ⟨by omega, hj2⟩)))
    (malgorandBoycottState_parBoycottModeInv cfg) hmtr hav

end BoycottModeInvariant

section BoycottCommitBlocking

/-- Global boycott commit-blocking invariant for `1 ≤ nHon ≤ voteThreshold` and `1 ≤ nMal`. -/
def BoycottBlockCommitInv (cfg : AlgorandParams) (P : Proc AlgAct AlgConst) : Prop :=
  ∃ (phase : RoundPhase) (stH : Fin cfg.nHon → NodeState) (qs : List (Proc AlgAct AlgConst)),
    phase ≠ .beforeReceive ∧
    P = .par (fullSyncSet cfg.totalNodes)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.finRange cfg.nHon).map fun i ↦ (stH i).toProc cfg (i.1 + 1)))
      (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) qs) ∧
    MalBoycottListInv cfg qs ∧
    (∀ i : Fin cfg.nHon, (stH i).beh.phase = phase ∧ (stH i).beh.isHonestRole = true) ∧
    -- Epoch `inInit`: every self-verified honest node has `k₀` bounded by peers in `secondSync`
    (phase = .inInit → ∀ i : Fin cfg.nHon, (stH i).beh.didSelfVerify = true →
      ∃ k₀ k₁, (stH i).ctr = .idle k₀ k₁ ∧
        k₀ ≤ ((Finset.univ.erase i).filter fun j ↦ (stH j).beh.inSecondSync = true).card) ∧
    -- Epoch `inZero`: either some honest node left commit-check, or all have `k₀ < nHon`
    (phase = .inZero →
      (∃ j : Fin cfg.nHon, (stH j).beh.inZeroCommitCheck = false) ∨
      (∀ i : Fin cfg.nHon,
        (stH i).beh.inZeroCommitCheck = true ∧
        (stH i).beh ≠ .commitProposed .honest ∧
        (stH i).ctr.k0 ≤ cfg.nHon - 1 ∧
        ((stH i).beh = .third .honest .sZero → ∃ k₀ k₁, (stH i).ctr = .idle k₀ k₁) ∧
        ((stH i).beh = .thirdReply .honest .sZero → ∃ k₀ k₁, (stH i).ctr = .replying k₀ k₀ k₁)))

/-- Helper converting `(List.range n).map f` to `(List.finRange n).map (fun i ↦ f i.1)`. -/
private theorem map_range_eq_map_finRange {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = (List.finRange n).map fun i ↦ f i.1 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- `malgorandBoycottState cfg` satisfies `BoycottBlockCommitInv cfg`. -/
theorem malgorandBoycottState_blockCommitInv (cfg : AlgorandParams) :
    BoycottBlockCommitInv cfg (malgorandBoycottState cfg) := by
  let qs := (List.range cfg.nMal).map fun j ↦
    (NodeState.mk (.prime .boycott) (.idle 0 0)).toProc cfg (j + cfg.nHon + 1)
  refine ⟨.inInit, fun _ ↦ ⟨.prime .honest, .idle 0 0⟩, qs, by simp, ?_, ?_, ?_, ?_, by simp⟩
  · unfold malgorandBoycottState
    rw [map_range_eq_map_finRange]
  · refine ⟨by simp [qs], ?_⟩
    intro j hj
    simp only [qs, List.length_map, List.length_range] at hj
    exact ⟨⟨.prime .boycott, .idle 0 0⟩, by simp [qs], rfl⟩
  · intro _; exact ⟨rfl, rfl⟩
  · intro _ _ hdv; cases hdv

/-- Helper: updating a `List.finRange n` map at index `i`. -/
private theorem map_finRange_set {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (x : α) :
    ((List.finRange n).map f).set i.1 x =
      (List.finRange n).map (Function.update f i x) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_set, List.length_map, List.length_finRange] at hj1
    by_cases hij : j = i.1
    · subst hij
      simp
    · rw [List.getElem_set_ne (Ne.symm hij)]
      have hne : (⟨j, hj1⟩ : Fin n) ≠ i := fun h ↦ hij (congrArg Fin.val h)
      simp [Function.update_of_ne hne]

/-- Single-step preservation of `BoycottBlockCommitInv` under `hideLTS (algLTS cfg) boycottSet`
for every transition `μ ≠ .obs .commitEmptyBlock`, proving `μ ≠ .obs .commitProposedBlock`! -/
theorem boycottBlockCommitInv_hide_step (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) (hV : cfg.nHon ≤ cfg.voteThreshold)
    {P Q : Proc AlgAct AlgConst} {μ : Label AlgAct}
    (hinv : BoycottBlockCommitInv cfg P) (hnce : μ ≠ .obs .commitEmptyBlock)
    (htr : (hideLTS (algLTS cfg) boycottSet).Tr P μ Q) :
    BoycottBlockCommitInv cfg Q ∧ μ ≠ .obs .commitProposedBlock := by
  -- First reduce `hideLTS` to a single underlying `Proc.Tr` transition `ν ≠ .obs .commitEmptyBlock`
  have hcore : ∀ {ν : Label AlgAct}, ν ≠ .obs .commitEmptyBlock →
      Proc.Tr (algDefs cfg) P ν Q →
      BoycottBlockCommitInv cfg Q ∧ ν ≠ .obs .commitProposedBlock := by
    intro ν hνce hP
    obtain ⟨phase, stH, qs, hph_ne, rfl, hqs, hH_all, hInit, hZero⟩ := hinv
    have hps_ne : ((List.finRange cfg.nHon).map fun i ↦ (stH i).toProc cfg (i.1 + 1)) ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp at hlen; omega
    have hpropM : ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes →
        AlgAct.propagate j .b0 ∈ fullSyncSet cfg.totalNodes ∪ boycottSet :=
      fun j hj1 hj2 ↦ Or.inl ((mem_fullSyncSet_iff).mpr
        (propagate_mem_globalSyncSet_iff.mpr ⟨by omega, hj2⟩))
    cases hP with
    | parL hnot hL =>
      -- Unsynchronized honest node transition
      have hne_rec : ν ≠ .obs .receiveBlockProposal := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (receiveBlockProposal_mem_fullSyncSet _))
      have hne_sync : ν ≠ .obs .sync := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (sync_mem_fullSyncSet _))
      have hne_cp : ν ≠ .obs .commitProposedBlock := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (commitProposedBlock_mem_fullSyncSet _))
      have hne_prop : ∀ j, 1 ≤ j → j ≤ cfg.totalNodes → ν ≠ .obs (.propagate j .b0) := by
        intro j hj1 hj2 hEq
        exact hnot (hEq ▸ (Label.inSyncSet_obs _ _).mpr
          ((mem_fullSyncSet_iff).mpr (propagate_mem_globalSyncSet_iff.mpr ⟨hj1, hj2⟩)))
      obtain ⟨idx, hidx, p', htr_i, rfl⟩ := (Proc.bigPar_tr_unsync_iff hnot).mp hL
      simp only [List.length_map, List.length_finRange] at hidx
      let i0 : Fin cfg.nHon := ⟨idx, hidx⟩
      have hget : ((List.finRange cfg.nHon).map fun i ↦ (stH i).toProc cfg (i.1 + 1))[idx] =
          (stH i0).toProc cfg (i0.1 + 1) := by simp [i0]
      rw [hget] at htr_i
      obtain ⟨st', rfl, hhon', _, _, _, _, hsame, hInitDet, hZeroDet⟩ :=
        honest_nodeState_detail_step cfg (hH_all i0).2 htr_i
      rw [map_finRange_set (fun i ↦ (stH i).toProc cfg (i.1 + 1)) i0 (st'.toProc cfg (i0.1 + 1))]
      have hupd_eq : Function.update (fun i ↦ (stH i).toProc cfg (i.1 + 1)) i0
          (st'.toProc cfg (i0.1 + 1)) =
          fun i ↦ (Function.update stH i0 st' i).toProc cfg (i.1 + 1) := by
        funext j; by_cases hji : j = i0 <;> simp [hji]
      rw [hupd_eq]
      refine ⟨⟨phase, Function.update stH i0 st', qs, hph_ne, rfl, hqs, ?_, ?_, ?_⟩, hne_cp⟩
      · intro j
        by_cases hji : j = i0
        · subst hji; simp [hsame hne_rec hne_sync hne_cp hνce, (hH_all i0).1, hhon']
        · simp [Function.update_of_ne hji, hH_all j]
      · intro hphI j hdv'
        have hI0 := hInitDet ((hH_all i0).1.trans hphI) hne_sync
        have hsub : ((Finset.univ.erase j).filter fun r ↦ (stH r).beh.inSecondSync = true) ⊆
            ((Finset.univ.erase j).filter fun r ↦
              (Function.update stH i0 st' r).beh.inSecondSync = true) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_erase] at hr ⊢
          refine ⟨hr.1, ?_⟩
          by_cases hri : r = i0
          · subst hri; simp [hI0.1 hr.2]
          · simp [Function.update_of_ne hri, hr.2]
        by_cases hji : j = i0
        · subst hji
          simp only [Function.update_self] at hdv' ⊢
          rcases hI0.2.2 hdv' with hidle0 | ⟨hdv, hctr_upd⟩
          · exact ⟨0, 0, hidle0, Nat.zero_le _⟩
          · obtain ⟨k₀, k₁, hc, hle⟩ := hInit hphI i0 hdv
            rcases hctr_upd k₀ k₁ hc with h1 | ⟨k₁', h2⟩ | ⟨j', _, hEq, _⟩
            · exact ⟨k₀, k₁, h1, hle.trans (Finset.card_le_card hsub)⟩
            · exact ⟨k₀, k₁', h2, hle.trans (Finset.card_le_card hsub)⟩
            · exfalso
              rw [NodeState.toProc_eq_par] at htr_i
              generalize hQ : st'.toProc cfg (i0.1 + 1) = Q' at htr_i
              cases htr_i with
              | parL _ hB =>
                obtain ⟨_, _, _, _, _, hpr, _, _, _, _, _⟩ :=
                  behState_tr_closed cfg (i0.1 + 1) hB
                have := (hpr j' .b0 hEq).1
                exact ‹j' ≠ i0.1 + 1› this
              | parR _ hC =>
                rw [hc, CtrState.toProc_idle, counter_tr_iff] at hC
                rcases hC with ⟨j'', hj1, hj2, _, hEq', _⟩ | ⟨_, _, _, _, h, _⟩ |
                    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact hne_prop j'' hj1 hj2 hEq'
                · rw [hEq] at h; cases h
                · rw [hEq] at h; cases h
                · rw [hEq] at h; cases h
                · rw [hEq] at h; cases h
              | parSync ha _ hC =>
                obtain rfl := Label.obs.inj hEq
                exact propagate_not_mem_localSyncSet _ _ _ ha
        · simp only [Function.update_of_ne hji] at hdv' ⊢
          obtain ⟨k₀, k₁, hc, hle⟩ := hInit hphI j hdv'
          exact ⟨k₀, k₁, hc, hle.trans (Finset.card_le_card hsub)⟩
      · intro hphZ
        rcases hZero hphZ with ⟨j, hj⟩ | hall
        · left
          refine ⟨j, ?_⟩
          by_cases hji : j = i0
          · subst hji
            simp only [Function.update_self]
            exact (hZeroDet ((hH_all i0).1.trans hphZ) hne_sync hne_cp).1 hj
          · simp [Function.update_of_ne hji, hj]
        · have h0 := hall i0
          have hklt : (stH i0).ctr.k0 < cfg.voteThreshold := by omega
          have hkN : (stH i0).ctr.k0 ≤ cfg.totalNodes := by
            rw [AlgorandParams.totalNodes_eq_add]; omega
          have hdet := (hZeroDet ((hH_all i0).1.trans hphZ) hne_sync hne_cp).2
            h0.1 h0.2.1 hklt hkN h0.2.2.2.1 h0.2.2.2.2
          have hnop : ∀ j, ν ≠ .obs (.propagate j .b0) := by
            intro j hEq
            rw [NodeState.toProc_eq_par] at htr_i
            generalize hQ : st'.toProc cfg (i0.1 + 1) = Q' at htr_i
            cases htr_i with
            | parL _ hB =>
              obtain ⟨_, _, _, _, _, hpr, _, _, _, _, _⟩ :=
                behState_tr_closed cfg (i0.1 + 1) hB
              have hj := (hpr j .b0 hEq).1
              rcases hdet.1 j with hne' | hne'
              · exact hne' hEq
              · exact hne' hj
            | parR _ hC =>
              cases hc : (stH i0).ctr with
              | idle k₀ k₁ =>
                rw [hc, CtrState.toProc_idle, counter_tr_iff] at hC
                rcases hC with ⟨j'', hj1, hj2, _, hEq', _⟩ | ⟨_, _, _, _, h, _⟩ |
                    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact hne_prop j'' hj1 hj2 hEq'
                · rw [hEq] at h; cases h
                · rw [hEq] at h; cases h
                · rw [hEq] at h; cases h
                · rw [hEq] at h; cases h
              | replying _ _ _ =>
                rw [hc, CtrState.toProc_replying] at hC
                obtain ⟨h, _⟩ := Proc.actPrefix_tr_iff.mp hC
                rw [hEq] at h; cases h
            | parSync ha _ _ =>
              obtain rfl := Label.obs.inj hEq
              exact propagate_not_mem_localSyncSet _ _ _ ha
          rcases hdet.2 hnop with hleft | hright
          · exact Or.inl ⟨i0, by simp [hleft]⟩
          · right
            intro j
            by_cases hji : j = i0
            · subst hji
              simp only [Function.update_self]
              exact ⟨hright.1, hright.2.1, hright.2.2.1 ▸ h0.2.2.1,
                hright.2.2.2.1, hright.2.2.2.2⟩
            · simpa [Function.update_of_ne hji] using hall j
    | parR hnot hR =>
      -- Unsynchronized malicious transition (e.g., local malicious action or `boycott`)
      have hne_cp : ν ≠ .obs .commitProposedBlock := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (commitProposedBlock_mem_fullSyncSet _))
      obtain ⟨qs', rfl, hqs', _⟩ := malBoycottListInv_step cfg hm hpropM hqs hne_cp hνce hR
      exact ⟨⟨phase, stH, qs', hph_ne, rfl, hqs', hH_all, hInit, hZero⟩, hne_cp⟩
    | @parSync _ _ _ _ _ a ha hL hR =>
      -- Synchronized global action `a ∈ fullSyncSet cfg.totalNodes`:
      -- Cannot be `commitEmptyBlock` (by `hνce`).
      -- Check `a = commitProposedBlock`: IMPOSSIBLE!
      have hne_cp : Label.obs a ≠ .obs .commitProposedBlock := by
        intro hEq
        obtain rfl : a = .commitProposedBlock := Label.obs.inj hEq
        obtain ⟨ps', hfa, _⟩ := (Proc.bigPar_tr_sync_iff hps_ne ha).mp hL
        have h0_lt : 0 < cfg.nHon := by omega
        let i0 : Fin cfg.nHon := ⟨0, h0_lt⟩
        have h1 : 0 < ((List.finRange cfg.nHon).map fun i ↦
            (stH i).toProc cfg (i.1 + 1)).length := by simp [h0_lt]
        have h2 : 0 < ps'.length := by rw [← hfa.length_eq]; exact h1
        have htr0 : Proc.Tr (algDefs cfg) ((stH i0).toProc cfg 1)
            (.obs .commitProposedBlock) ps'[0] := by
          have hstep := (List.forall₂_iff_get.mp hfa).2 0 h1 h2
          simpa [i0] using hstep
        obtain ⟨_, _, _, _, _, hcp0, _, _, _, _⟩ :=
          honest_nodeState_detail_step cfg (hH_all i0).2 htr0
        have hb0 : (stH i0).beh = .commitProposed .honest := hcp0 rfl
        have hphZ : phase = .inZero := by
          rw [← (hH_all i0).1, hb0]; rfl
        rcases hZero hphZ with ⟨j, hj⟩ | hall
        · have hj_lt : j.1 < ((List.finRange cfg.nHon).map fun i ↦
              (stH i).toProc cfg (i.1 + 1)).length := by
            simp
          have hj_lt' : j.1 < ps'.length := by rw [← hfa.length_eq]; exact hj_lt
          have htrj : Proc.Tr (algDefs cfg) ((stH j).toProc cfg (j.1 + 1))
              (.obs .commitProposedBlock) ps'[j.1] := by
            have hstep := (List.forall₂_iff_get.mp hfa).2 j.1 hj_lt hj_lt'
            simpa using hstep
          obtain ⟨_, _, _, _, _, hcpj, _, _, _, _⟩ :=
            honest_nodeState_detail_step cfg (hH_all j).2 htrj
          rw [hcpj rfl] at hj
          cases hj
        · exact (hall i0).2.1 hb0
      -- Advance malicious nodes
      obtain ⟨qs', rfl, hqs', hnob0M⟩ := malBoycottListInv_step cfg hm hpropM hqs hne_cp hνce hR
      -- Advance honest nodes via `bigPar_tr_sync_iff`
      obtain ⟨ps', hfa, rfl⟩ := (Proc.bigPar_tr_sync_iff hps_ne ha).mp hL
      have hlen' : ps'.length = cfg.nHon := by
        have := hfa.length_eq; simp at this; exact this.symm
      -- Extract `stH' : Fin cfg.nHon → NodeState` by choice on each index `i`
      have hstepH : ∀ i : Fin cfg.nHon,
          ∃ st' : NodeState, ps'[i.1]'(by rw [hlen']; exact i.2) = st'.toProc cfg (i.1 + 1) ∧
            st'.beh.isHonestRole = true ∧
            (Label.obs a = .obs .receiveBlockProposal →
              (stH i).beh.phase = .beforeReceive ∧ st'.beh.phase = .inInit) ∧
            (Label.obs a = .obs .sync →
              (stH i).beh.phase ≠ .beforeReceive ∧
              st'.beh.phase = (stH i).beh.phase.afterSync ∧
              (stH i).beh.didSelfVerify = true ∧ st'.beh.didSelfVerify = false ∧
              st'.beh.inSecondSync = false ∧ st'.ctr = (stH i).ctr ∧
              ((stH i).beh.phase = .inInit → st'.beh = .third .honest .sZero)) ∧
            (Label.obs a ≠ .obs .receiveBlockProposal → Label.obs a ≠ .obs .sync →
              Label.obs a ≠ .obs .commitProposedBlock → Label.obs a ≠ .obs .commitEmptyBlock →
              st'.beh.phase = (stH i).beh.phase) ∧
            ((stH i).beh.phase = .inInit → Label.obs a ≠ .obs .sync →
              ((stH i).beh.inSecondSync = true → st'.beh.inSecondSync = true) ∧
              (∀ j, Label.obs a = .obs (.propagate j .b0) →
                (j = i.1 + 1 ∧ (stH i).beh.inSecondSync = false ∧ st'.beh.inSecondSync = true ∧
                  st'.ctr = (stH i).ctr) ∨
                (j ≠ i.1 + 1 ∧ st'.beh = (stH i).beh ∧ st'.ctr.k0 = (stH i).ctr.k0 + 1 ∧
                  (∀ k₀ k₁, (stH i).ctr = .idle k₀ k₁ → st'.ctr = .idle (k₀ + 1) k₁))) ∧
              (st'.beh.didSelfVerify = true →
                (st'.ctr = .idle 0 0) ∨
                ((stH i).beh.didSelfVerify = true ∧
                  (∀ k₀ k₁, (stH i).ctr = .idle k₀ k₁ →
                    (st'.ctr = .idle k₀ k₁) ∨
                    (∃ k₁', st'.ctr = .idle k₀ k₁') ∨
                    (∃ j, j ≠ i.1 + 1 ∧ Label.obs a = .obs (.propagate j .b0) ∧
                      st'.ctr = .idle (k₀ + 1) k₁))))) ∧
            ((stH i).beh.phase = .inZero → Label.obs a ≠ .obs .sync →
              Label.obs a ≠ .obs .commitProposedBlock →
              ((stH i).beh.inZeroCommitCheck = false → st'.beh.inZeroCommitCheck = false) ∧
              ((stH i).beh.inZeroCommitCheck = true → (stH i).beh ≠ .commitProposed .honest →
                (stH i).ctr.k0 < cfg.voteThreshold → (stH i).ctr.k0 ≤ cfg.totalNodes →
                ((stH i).beh = .third .honest .sZero → ∃ k₀ k₁, (stH i).ctr = .idle k₀ k₁) →
                ((stH i).beh = .thirdReply .honest .sZero →
                  ∃ k₀ k₁, (stH i).ctr = .replying k₀ k₀ k₁) →
                (∀ j, Label.obs a ≠ .obs (.propagate j .b0) ∨ j ≠ i.1 + 1) ∧
                ((∀ j, Label.obs a ≠ .obs (.propagate j .b0)) →
                  st'.beh.inZeroCommitCheck = false ∨
                  (st'.beh.inZeroCommitCheck = true ∧ st'.beh ≠ .commitProposed .honest ∧
                    st'.ctr.k0 = (stH i).ctr.k0 ∧
                    (st'.beh = .third .honest .sZero → ∃ k₀ k₁, st'.ctr = .idle k₀ k₁) ∧
                    (st'.beh = .thirdReply .honest .sZero →
                      ∃ k₀ k₁, st'.ctr = .replying k₀ k₀ k₁))))) := by
        intro i
        have hi1 : i.1 < ((List.finRange cfg.nHon).map fun i ↦
            (stH i).toProc cfg (i.1 + 1)).length := by
          simp
        have hi2 : i.1 < ps'.length := by rw [hlen']; exact i.2
        have htri : Proc.Tr (algDefs cfg) ((stH i).toProc cfg (i.1 + 1)) (.obs a) ps'[i.1] := by
          have hstep := (List.forall₂_iff_get.mp hfa).2 i.1 hi1 hi2
          simpa using hstep
        obtain ⟨st', hEq, hhon', hrec, hsync, _, _, hsame, hI, hZ⟩ :=
          honest_nodeState_detail_step cfg (hH_all i).2 htri
        exact ⟨st', hEq, hhon', hrec, hsync, hsame, hI, hZ⟩
      choose stH' hstH'_eq hhon' hrec' hsync' hsame' hI' hZ' using hstepH
      have hps'_eq : ps' = (List.finRange cfg.nHon).map fun i ↦ (stH' i).toProc cfg (i.1 + 1) := by
        apply List.ext_getElem
        · simp [hlen']
        · intro j hj1 hj2
          simp only [List.length_map, List.length_finRange] at hj2
          simpa using hstH'_eq ⟨j, hj2⟩
      rw [hps'_eq]
      -- Case split on `a ∈ fullSyncSet cfg.totalNodes`
      have hmem : a ∈ globalSyncSet 1 cfg.totalNodes := (mem_fullSyncSet_iff).mp ha
      cases a with
      | receiveBlockProposal =>
        let i0 : Fin cfg.nHon := ⟨0, by omega⟩
        have := (hrec' i0 rfl).1
        rw [(hH_all i0).1] at this
        exact False.elim (hph_ne this)
      | computeBit => exact False.elim (computeBit_not_mem_globalSyncSet _ _ hmem)
      | adjustBit => exact False.elim (adjustBit_not_mem_globalSyncSet _ _ hmem)
      | selfVerify => exact False.elim (selfVerify_not_mem_globalSyncSet _ _ hmem)
      | ask b => exact False.elim (ask_not_mem_globalSyncSet _ _ b hmem)
      | reply k => exact False.elim (reply_not_mem_globalSyncSet _ _ k hmem)
      | boycott => exact False.elim (boycott_not_mem_globalSyncSet _ _ hmem)
      | sync =>
        have hph'_ne : phase.afterSync ≠ .beforeReceive := by
          cases phase <;> simp at hph_ne ⊢
        refine ⟨⟨phase.afterSync, stH', qs', hph'_ne, rfl, hqs', ?_, ?_, ?_⟩, hne_cp⟩
        · intro i
          have hs := hsync' i rfl
          rw [(hH_all i).1] at hs
          exact ⟨hs.2.1, hhon' i⟩
        · intro hphI i hdv'
          have hs := hsync' i rfl
          rw [hs.2.2.2.1] at hdv'
          cases hdv'
        · intro hphZ
          have hph_was_init : phase = .inInit := by
            cases phase <;> simp at hphZ hph_ne ⊢
          right
          intro i
          have hs := hsync' i rfl
          have h3 : (stH' i).beh = .third .honest .sZero :=
            hs.2.2.2.2.2.2 ((hH_all i).1.trans hph_was_init)
          have hdv : (stH i).beh.didSelfVerify = true := hs.2.2.1
          obtain ⟨k₀, k₁, hc, hle⟩ := hInit hph_was_init i hdv
          have hcard : ((Finset.univ.erase i).filter fun j ↦
              (stH j).beh.inSecondSync = true).card ≤ cfg.nHon - 1 := by
            calc ((Finset.univ.erase i).filter _).card
                ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
              _ = cfg.nHon - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_univ, Fintype.card_fin]
          have hctr' : (stH' i).ctr = .idle k₀ k₁ := by rw [hs.2.2.2.2.2.1, hc]
          refine ⟨by rw [h3]; rfl, by rw [h3]; simp, by rw [hctr']; exact hle.trans hcard,
            fun _ ↦ ⟨k₀, k₁, hctr'⟩, fun hEq ↦ by rw [h3] at hEq; cases hEq⟩
      | commitProposedBlock => exact False.elim (hne_cp rfl)
      | commitEmptyBlock => exact False.elim (hνce rfl)
      | propagate id bit =>
        have ⟨hid1, hid2⟩ := propagate_mem_globalSyncSet_iff.mp hmem
        have hne_rec :
            Label.obs (AlgAct.propagate id bit) ≠ Label.obs AlgAct.receiveBlockProposal := by simp
        have hne_sync :
            Label.obs (AlgAct.propagate id bit) ≠ Label.obs AlgAct.sync := by simp
        refine ⟨⟨phase, stH', qs', hph_ne, rfl, hqs', ?_, ?_, ?_⟩, hne_cp⟩
        · intro i
          exact ⟨by rw [hsame' i hne_rec hne_sync hne_cp hνce, (hH_all i).1], hhon' i⟩
        · intro hphI i hdv'
          have hI_i := hI' i ((hH_all i).1.trans hphI) hne_sync
          have hmono : ∀ j : Fin cfg.nHon, (stH j).beh.inSecondSync = true →
              (stH' j).beh.inSecondSync = true :=
            fun j hj ↦ (hI' j ((hH_all j).1.trans hphI) hne_sync).1 hj
          have hsub : ((Finset.univ.erase i).filter fun j ↦ (stH j).beh.inSecondSync = true) ⊆
              ((Finset.univ.erase i).filter fun j ↦ (stH' j).beh.inSecondSync = true) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_erase] at hj ⊢
            exact ⟨hj.1, hmono j hj.2⟩
          rcases hI_i.2.2 hdv' with hidle0 | ⟨hdv, hctr_upd⟩
          · exact ⟨0, 0, hidle0, Nat.zero_le _⟩
          · obtain ⟨k₀, k₁, hc, hle⟩ := hInit hphI i hdv
            rcases hctr_upd k₀ k₁ hc with h1 | ⟨k₁', h2⟩ | ⟨j_id, hj_ne, hEq, h3⟩
            · exact ⟨k₀, k₁, h1, hle.trans (Finset.card_le_card hsub)⟩
            · exact ⟨k₀, k₁', h2, hle.trans (Finset.card_le_card hsub)⟩
            · -- `a = propagate j_id .b0` with `j_id ≠ i.1 + 1`!
              obtain ⟨rfl, rfl⟩ := AlgAct.propagate.inj (Label.obs.inj hEq)
              have hj_le_hon : id ≤ cfg.nHon := by
                by_contra hgt
                exact hnob0M id (by omega) hid2 rfl
              let j0 : Fin cfg.nHon := ⟨id - 1, by omega⟩
              have hj0_id : j0.1 + 1 = id := by simp [j0]; omega
              have hj0_ne : j0 ≠ i := fun h ↦ hj_ne (by rw [← hj0_id, h])
              have hI_j0 := (hI' j0 ((hH_all j0).1.trans hphI) hne_sync).2.1 id rfl
              rcases hI_j0 with ⟨_, hfalse, htrue, _⟩ | ⟨hne_self, _⟩
              · -- `j0 ∉ S` and `j0 ∈ S'`, so `S.card + 1 ≤ S'.card`!
                let S := (Finset.univ.erase i).filter fun r ↦ (stH r).beh.inSecondSync = true
                let S' := (Finset.univ.erase i).filter fun r ↦ (stH' r).beh.inSecondSync = true
                have hj0_not : j0 ∉ S := by
                  simp [S, hfalse]
                have hj0_in : j0 ∈ S' := by
                  simp [S', hj0_ne, htrue]
                have hinc : insert j0 S ⊆ S' := Finset.insert_subset hj0_in hsub
                have hcard_lt : S.card + 1 ≤ S'.card := by
                  rw [← Finset.card_insert_of_notMem hj0_not]
                  exact Finset.card_le_card hinc
                exact ⟨k₀ + 1, k₁, h3, Nat.le_trans (Nat.add_le_add_right hle 1) hcard_lt⟩
              · exact False.elim (hne_self hj0_id.symm)
        · intro hphZ
          rcases hZero hphZ with ⟨j, hj⟩ | hall
          · exact Or.inl ⟨j, (hZ' j ((hH_all j).1.trans hphZ) hne_sync hne_cp).1 hj⟩
          · -- In the right disjunct, `propagate id .b0` is IMPOSSIBLE!
            have hbit1 : bit = .b1 := by
              cases bit with
              | b1 => rfl
              | b0 =>
                exfalso
                by_cases hle : id ≤ cfg.nHon
                · let j0 : Fin cfg.nHon := ⟨id - 1, by omega⟩
                  have hj0_id : j0.1 + 1 = id := by simp [j0]; omega
                  have h0 := hall j0
                  have hklt : (stH j0).ctr.k0 < cfg.voteThreshold := by omega
                  have hkN : (stH j0).ctr.k0 ≤ cfg.totalNodes := by
                    rw [AlgorandParams.totalNodes_eq_add]; omega
                  have hdet := (hZ' j0 ((hH_all j0).1.trans hphZ) hne_sync hne_cp).2
                    h0.1 h0.2.1 hklt hkN h0.2.2.2.1 h0.2.2.2.2
                  rcases hdet.1 id with h1 | h2
                  · exact h1 rfl
                  · exact h2 hj0_id.symm
                · exact hnob0M id (by omega) hid2 rfl
            subst hbit1
            by_cases hex : ∃ i : Fin cfg.nHon, (stH' i).beh.inZeroCommitCheck = false
            · exact Or.inl hex
            · right
              intro i
              have h0 := hall i
              have hklt : (stH i).ctr.k0 < cfg.voteThreshold := by omega
              have hkN : (stH i).ctr.k0 ≤ cfg.totalNodes := by
                rw [AlgorandParams.totalNodes_eq_add]; omega
              have hdet := (hZ' i ((hH_all i).1.trans hphZ) hne_sync hne_cp).2
                h0.1 h0.2.1 hklt hkN h0.2.2.2.1 h0.2.2.2.2
              rcases hdet.2 (by simp) with hleft | hright
              · exact False.elim (hex ⟨i, hleft⟩)
              · exact ⟨hright.1, hright.2.1, hright.2.2.1 ▸ h0.2.2.1,
                  hright.2.2.2.1, hright.2.2.2.2⟩
  by_cases hμ : μ = .tau
  · subst hμ
    rw [hideLTS_tr_tau_iff] at htr
    rcases htr with htr' | ⟨a, ha, htr'⟩
    · exact hcore hnce ((algLTS_tr_iff cfg _ _ _).mp htr')
    · have ha' : a = .boycott := mem_boycottSet_iff.mp ha
      subst ha'
      have hres := hcore (by simp) ((algLTS_tr_iff cfg _ _ _).mp htr')
      exact ⟨hres.1, by simp⟩
  · rw [hideLTS_tr_ne_tau_iff (hμ := hμ)] at htr
    exact hcore hnce ((algLTS_tr_iff cfg _ _ _).mp htr.2)

/-- **Adversarial Boycott Blocks Proposed-Block Commitment** (`main.tex:1280-1287, 2178-2180`):
for any configuration with `1 ≤ cfg.nHon ≤ cfg.voteThreshold` and `1 ≤ cfg.nMal`, no transition
sequence in `hideLTS (algLTS cfg) boycottSet` starting from `malgorandBoycottState cfg` that avoids
`commitEmptyBlock` can ever execute `commitProposedBlock`. -/
theorem malgorand_boycott_blocks_proposed_block (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) (hV : cfg.nHon ≤ cfg.voteThreshold)
    {μs : List (Label AlgAct)} {Q : Proc AlgAct AlgConst}
    (hmtr : (hideLTS (algLTS cfg) boycottSet).MTr (malgorandBoycottState cfg) μs Q)
    (hav : ∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock) :
    Label.obs .commitProposedBlock ∉ μs := by
  have hinit : BoycottBlockCommitInv cfg (malgorandBoycottState cfg) :=
    malgorandBoycottState_blockCommitInv cfg
  generalize malgorandBoycottState cfg = P at hmtr hinit
  induction hmtr with
  | refl => simp
  | @stepL s1 μ s2 μs' s3 htr hrest ih =>
    have hnce : μ ≠ .obs .commitEmptyBlock := hav μ (List.mem_cons_self ..)
    obtain ⟨hinv', hncp⟩ := boycottBlockCommitInv_hide_step cfg hn hm hV hinit hnce htr
    have htail := ih (fun ν hν ↦ hav ν (List.mem_cons_of_mem μ hν)) hinv'
    simp only [List.mem_cons, not_or]
    exact ⟨hncp.symm, htail⟩

/-- Paper 4-node adversarial configuration (`n = 2` honest, `m = 2` malicious, `V = 2`):
after synchronized `boycott`, `commitProposedBlock` is permanently disabled prior to committing
an empty block (`main.tex:2178-2180`). -/
theorem paper_two_malicious_boycott_blocks_proposed_block
    {μs : List (Label AlgAct)} {Q : Proc AlgAct AlgConst}
    (hmtr : (hideLTS (algLTS paperTwoMaliciousParams) boycottSet).MTr
      (malgorandBoycottState paperTwoMaliciousParams) μs Q)
    (hav : ∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock) :
    Label.obs .commitProposedBlock ∉ μs :=
  malgorand_boycott_blocks_proposed_block paperTwoMaliciousParams
    (by simp) (by simp) (by simp) hmtr hav

end BoycottCommitBlocking

end Papers.arxiv_2508_19452
