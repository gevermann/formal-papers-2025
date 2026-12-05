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

public import Papers.arxiv_2508_19452.BoycottReachability

import Mathlib.Data.List.Forall2

/-!
# BSNNI Noninterference Verification & Refutation Analysis

Complete Weak and Branching BSNNI verification and refutation theorems for the Algorand consensus
models (`malgorandProc` and `malgorandSec34Proc`, Sections 3.4 and 4.4 of
Esposito–Rossi–Bernardo–Fabris–Garavel, `arXiv:2508.19452`), together with unconditional joint
non-vacuity witnesses on the paper's 4-node parameterizations.

## Main definitions

- `malgorandMalHonestState`: post-`receiveBlockProposal` state of `malgorandProc` in which all
  malicious nodes adopt honest behavior (`HN'_j`).
- `malgorandSec34AfterReceive`, `malgorandSec34BoycottState`: post-`receiveBlockProposal` and
  post-`boycott` states for the literal Section 3.4 nested-synchronization model.

## Main results

- `malgorand_le_threshold_not_weakBSNNI`, `malgorand_le_threshold_not_branchingBSNNI`,
  `paper_two_malicious_not_weakBSNNI`, `paper_two_malicious_not_branchingBSNNI`: verification that
  both Weak and Branching BSNNI fail whenever `1 ≤ n ≤ V < N, 1 ≤ m` (in particular for the paper's
  `n = 2, m = 2, V = 2` case, `main.tex:2145-2146, 2178-2191`).
- `malgorand_pos_malicious_not_weakBSNNI`, `malgorand_pos_malicious_not_branchingBSNNI`,
  `paper_one_malicious_not_weakBSNNI`, `paper_one_malicious_not_branchingBSNNI`, and their
  Section 3.4 nested-sync counterparts `paper_one_malicious_sec34_not_weakBSNNI` and
  `paper_one_malicious_sec34_not_branchingBSNNI`: refutation under standard Lean axioms of the
  literal `n = 3, m = 1, V = 2` BSNNI pass claim (`main.tex:2193-2205`) when `PROPAGATE` remains
  observable and only `BOYCOTT` is cut/hidden.
- `paper_params_nonvacuous`: unconditional joint non-vacuity witness establishing all paper
  parameter equations (`p_in = 3/4`, `p_0 = 464/625`, `V = 2`, `N = 4`) and theorem hypotheses.
-/

public section

namespace Papers.arxiv_2508_19452

section RestrictPostReceiveAndSec34

/-- Post-`receiveBlockProposal` state of `malgorandProc cfg` in which every malicious node has
taken the `τ` branch into honest-acting mode `HN'_j`. -/
@[expose]
def malgorandMalHonestState (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  .par (fullSyncSet cfg.totalNodes)
    (Proc.bigPar (fullSyncSet cfg.totalNodes)
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
    (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
      ((List.range cfg.nMal).map fun j ↦
        NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩))

/-- Post-`receiveBlockProposal` state of `malgorandSec34Proc cfg`. -/
@[expose]
def malgorandSec34AfterReceive (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  .par (fullSyncSet cfg.totalNodes)
    (Proc.bigPar (globalSyncSet 1 cfg.nHon)
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
    (Proc.bigPar (globalSyncSet (cfg.nHon + 1) cfg.totalNodes ∪ boycottSet)
      ((List.range cfg.nMal).map fun j ↦
        NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩))

/-- Post-`boycott` state of `malgorandSec34Proc cfg`. -/
@[expose]
def malgorandSec34BoycottState (cfg : AlgorandParams) : Proc AlgAct AlgConst :=
  .par (fullSyncSet cfg.totalNodes)
    (Proc.bigPar (globalSyncSet 1 cfg.nHon)
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
    (Proc.bigPar (globalSyncSet (cfg.nHon + 1) cfg.totalNodes ∪ boycottSet)
      ((List.range cfg.nMal).map fun j ↦
        NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .boycott, .idle 0 0⟩))

/-- In `hideLTS (algLTS cfg) boycottSet`, `malgorandSec34Proc cfg` reaches
`malgorandSec34BoycottState cfg` via a single saturated `receiveBlockProposal` transition. -/
theorem malgorandSec34_hide_sTr_to_boycott (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    (hideLTS (algLTS cfg) boycottSet).STr (malgorandSec34Proc cfg)
      (.obs .receiveBlockProposal) (malgorandSec34BoycottState cfg) := by
  have h1 : (algLTS cfg).Tr (malgorandSec34Proc cfg) (.obs .receiveBlockProposal)
      (malgorandSec34AfterReceive cfg) := by
    rw [algLTS_tr_iff, malgorandSec34Proc_eq_par]
    unfold malgorandSec34AfterReceive
    refine .parSync (receiveBlockProposal_mem_fullSyncSet _) ?_ ?_
    · rw [honestNodes_eq_map]
      exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hn (receiveBlockProposal_mem_globalSyncSet _ _) fun i _ ↦ by
          rw [Proc.lts_tr_iff]
          exact .parL (Label.not_inSyncSet_obs (receiveBlockProposal_not_mem_localSyncSet _))
            (Proc.const_tr_iff.mpr (.prefix _ _))
    · rw [maliciousNodes_eq_map]
      exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hm (Or.inl (receiveBlockProposal_mem_globalSyncSet _ _)) fun j _ ↦ by
          rw [Proc.lts_tr_iff]
          exact .parL (Label.not_inSyncSet_obs (receiveBlockProposal_not_mem_localSyncSet _))
            (Proc.const_tr_iff.mpr (.prefix _ _))
  have h2 : (algLTS cfg).Tr (malgorandSec34AfterReceive cfg) (.obs .boycott)
      (malgorandSec34BoycottState cfg) := by
    rw [algLTS_tr_iff]
    unfold malgorandSec34AfterReceive malgorandSec34BoycottState
    have hnot : ¬ (Label.obs .boycott).InSyncSet (fullSyncSet cfg.totalNodes) :=
      Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr (boycott_not_mem_globalSyncSet _ _))
    refine .parR hnot ?_
    exact (Proc.lts_tr_iff _ _ _ _).mp <|
      bigPar_tr_sync_map hm (Or.inr (mem_boycottSet_iff.mpr rfl)) fun j _ ↦ by
        rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
        exact .parL (Label.not_inSyncSet_obs (boycott_not_mem_localSyncSet _))
          (.choiceL (.prefix _ _))
  have h1' : (hideLTS (algLTS cfg) boycottSet).Tr (malgorandSec34Proc cfg)
      (.obs .receiveBlockProposal) (malgorandSec34AfterReceive cfg) := by
    rw [hideLTS_tr_ne_tau_iff (hμ := by simp)]
    exact ⟨Label.not_inSyncSet_obs (by simp), h1⟩
  have h2' : (hideLTS (algLTS cfg) boycottSet).Tr (malgorandSec34AfterReceive cfg)
      .tau (malgorandSec34BoycottState cfg) := by
    rw [hideLTS_tr_tau_iff]
    exact Or.inr ⟨.boycott, mem_boycottSet_iff.mpr rfl, h2⟩
  exact .tr .refl h1' (Relation.ReflTransGen.single h2')

/-- In `malgorandSec34Proc`, once malicious nodes execute `boycott`, no execution avoiding commits
can ever emit `propagate j .b0` for any malicious node `j`. -/
theorem malgorandSec34_boycott_no_mal_propZero (cfg : AlgorandParams) (hm : 1 ≤ cfg.nMal)
    {Q : Proc AlgAct AlgConst} {μs : List (Label AlgAct)}
    (hmtr : (hideLTS (algLTS cfg) boycottSet).MTr (malgorandSec34BoycottState cfg) μs Q)
    (hav : ∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock) :
    ∀ j, cfg.nHon + 1 ≤ j → j ≤ cfg.totalNodes → Label.obs (.propagate j .b0) ∉ μs :=
  parBoycottModeInv_no_mal_propZero cfg hm
    (fun _ hj1 hj2 ↦ Or.inl (propagate_mem_globalSyncSet_iff.mpr ⟨hj1, hj2⟩))
    (parBoycottModeInv_boycottMap cfg _ _) hmtr hav

/-- Helper predicate: every malicious node in `qs` is either at `malDecide` or `prime .malHonest`
with counter `(0, 0)`. -/
private def MalDecideOrHonestList (cfg : AlgorandParams) (qs : List (Proc AlgAct AlgConst)) :
    Prop :=
  qs.length = cfg.nMal ∧
  ∀ (j : ℕ) (hj : j < qs.length),
    qs[j] = NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩ ∨
    qs[j] = NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩

private theorem nodeStart_no_tau (cfg : AlgorandParams) (isMal : Bool) (id : ℕ)
    {Q : Proc AlgAct AlgConst} :
    ¬ Proc.Tr (algDefs cfg) (NodeState.toProc cfg id ⟨.start isMal, .idle 0 0⟩) .tau Q := by
  intro htr
  rw [NodeState.toProc_eq_par] at htr
  cases htr with
  | parL _ hB =>
    cases isMal <;>
    · rw [BehState.toProc_start, Proc.const_tr_iff] at hB
      obtain ⟨h, _⟩ := Proc.actPrefix_tr_iff.mp hB
      cases h
  | parR _ hC =>
    rw [CtrState.toProc_idle, counter_tr_iff] at hC
    rcases hC with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private theorem nodePrime_no_tau (cfg : AlgorandParams) (m : NodeMode) (id : ℕ)
    {Q : Proc AlgAct AlgConst} :
    ¬ Proc.Tr (algDefs cfg) (NodeState.toProc cfg id ⟨.prime m, .idle 0 0⟩) .tau Q := by
  intro htr
  rw [NodeState.toProc_eq_par] at htr
  cases htr with
  | parL _ hB =>
    rw [BehState.toProc_prime, Proc.const_tr_iff] at hB
    obtain ⟨h, _⟩ := Proc.actPrefix_tr_iff.mp hB
    cases h
  | parR _ hC =>
    rw [CtrState.toProc_idle, counter_tr_iff] at hC
    rcases hC with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private theorem nodeMalDecide_tau_unique (cfg : AlgorandParams) (id : ℕ)
    {Q : Proc AlgAct AlgConst}
    (htr : Proc.Tr (algDefs cfg) (NodeState.toProc cfg id ⟨.malDecide, .idle 0 0⟩) .tau Q) :
    Q = NodeState.toProc cfg id ⟨.prime .malHonest, .idle 0 0⟩ := by
  rw [NodeState.toProc_eq_par] at htr
  cases htr with
  | parL _ hB =>
    rw [BehState.toProc_malDecide, Proc.choice_tr_iff] at hB
    rcases hB with hL | hR
    · obtain ⟨h, _⟩ := Proc.actPrefix_tr_iff.mp hL; cases h
    · obtain ⟨_, rfl⟩ := Proc.tauPrefix_tr_iff.mp hR; rfl
  | parR _ hC =>
    rw [CtrState.toProc_idle, counter_tr_iff] at hC
    rcases hC with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private theorem nodeStart_receive_unique (cfg : AlgorandParams) (isMal : Bool) (id : ℕ)
    {Q : Proc AlgAct AlgConst}
    (htr : Proc.Tr (algDefs cfg) (NodeState.toProc cfg id ⟨.start isMal, .idle 0 0⟩)
      (.obs .receiveBlockProposal) Q) :
    Q = NodeState.toProc cfg id ⟨if isMal then .malDecide else .prime .honest, .idle 0 0⟩ := by
  rw [NodeState.toProc_eq_par] at htr
  cases htr with
  | parL _ hB =>
    cases isMal
    · rw [BehState.toProc_start, Proc.const_tr_iff] at hB
      obtain ⟨_, rfl⟩ := Proc.actPrefix_tr_iff.mp hB; rfl
    · rw [BehState.toProc_start, Proc.const_tr_iff] at hB
      obtain ⟨_, rfl⟩ := Proc.actPrefix_tr_iff.mp hB; rfl
  | parR _ hC =>
    rw [CtrState.toProc_idle, counter_tr_iff] at hC
    rcases hC with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | parSync ha _ _ =>
    exact False.elim (receiveBlockProposal_not_mem_localSyncSet _ ha)

/-- Exact characterization of every state `s_r` reachable via `STr _ (.obs .receiveBlockProposal)`
in `restrictLTS (algLTS cfg) boycottSet` from either `malgorandProc` or `malgorandSec34Proc`. -/
private theorem par_restrict_sTr_receive_cases (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal)
    {L_H L_M : Set AlgAct}
    (hrecH : AlgAct.receiveBlockProposal ∈ L_H) (hrecM : AlgAct.receiveBlockProposal ∈ L_M)
    {s_r : Proc AlgAct AlgConst}
    (hsr : (restrictLTS (algLTS cfg) boycottSet).STr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar L_H (honestNodes cfg))
        (Proc.bigPar L_M (maliciousNodes cfg)))
      (.obs .receiveBlockProposal) s_r) :
    ∃ qs, MalDecideOrHonestList cfg qs ∧
      s_r = .par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
        (Proc.bigPar L_M qs) := by
  have hno_tau_init : ∀ Q,
      ¬ (restrictLTS (algLTS cfg) boycottSet).Tr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H (honestNodes cfg))
          (Proc.bigPar L_M (maliciousNodes cfg))) .tau Q := by
    intro Q htr
    have htr' := (algLTS_tr_iff cfg _ _ _).mp ((restrictLTS_tr_iff _ _).mp htr).2
    cases htr' with
    | parL _ hL =>
      obtain ⟨i, hi, p', hti, _⟩ :=
        (Proc.bigPar_tr_unsync_iff (Label.not_inSyncSet_tau L_H)).mp hL
      rw [honestNodes_getElem cfg i hi] at hti
      exact nodeStart_no_tau cfg false (i + 1) hti
    | parR _ hR =>
      obtain ⟨j, hj, q', htj, _⟩ :=
        (Proc.bigPar_tr_unsync_iff (Label.not_inSyncSet_tau L_M)).mp hR
      rw [maliciousNodes_getElem cfg j hj] at htj
      exact nodeStart_no_tau cfg true (j + cfg.nHon + 1) htj
  cases hsr with
  | tr hτ1 hstep hτ2 =>
    have hinit_eq : ∀ {s},
        (restrictLTS (algLTS cfg) boycottSet).τSTr
          (.par (fullSyncSet cfg.totalNodes)
            (Proc.bigPar L_H (honestNodes cfg))
            (Proc.bigPar L_M (maliciousNodes cfg))) s →
        s = .par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H (honestNodes cfg))
          (Proc.bigPar L_M (maliciousNodes cfg)) := by
      intro s h
      cases h using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head h1 _ _ => exact False.elim (hno_tau_init _ h1)
    have hEq1 := hinit_eq hτ1
    subst hEq1
    have hstep' := (algLTS_tr_iff cfg _ _ _).mp ((restrictLTS_tr_iff _ _).mp hstep).2
    have hmid_eq : ∀ {s2},
        Proc.Tr (algDefs cfg)
          (.par (fullSyncSet cfg.totalNodes)
            (Proc.bigPar L_H (honestNodes cfg))
            (Proc.bigPar L_M (maliciousNodes cfg)))
          (.obs .receiveBlockProposal) s2 →
        s2 = .par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
          (Proc.bigPar L_M ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩)) := by
      intro s2 htr
      cases htr with
      | parL hnot _ =>
        exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr
          (receiveBlockProposal_mem_fullSyncSet _)))
      | parR hnot _ =>
        exact False.elim (hnot ((Label.inSyncSet_obs _ _).mpr
          (receiveBlockProposal_mem_fullSyncSet _)))
      | parSync _ hL hR =>
        have hneH : honestNodes cfg ≠ [] := by
          intro h; have := congrArg List.length h; simp [honestNodes_length] at this; omega
        have hneM : maliciousNodes cfg ≠ [] := by
          intro h; have := congrArg List.length h; simp [maliciousNodes_length] at this; omega
        obtain ⟨ps', hfaH, rfl⟩ := (Proc.bigPar_tr_sync_iff hneH hrecH).mp hL
        obtain ⟨qs', hfaM, rfl⟩ := (Proc.bigPar_tr_sync_iff hneM hrecM).mp hR
        congr 2
        · apply List.ext_getElem
          · rw [← hfaH.length_eq, honestNodes_length]; simp
          · intro i hi1 hi2
            have hiH : i < (honestNodes cfg).length := by rw [hfaH.length_eq]; exact hi1
            have hti := (List.forall₂_iff_get.mp hfaH).2 i hiH hi1
            simp only [List.get_eq_getElem] at hti
            rw [honestNodes_getElem cfg i hiH] at hti
            simpa using nodeStart_receive_unique cfg false (i + 1) hti
        · apply List.ext_getElem
          · rw [← hfaM.length_eq, maliciousNodes_length]; simp
          · intro j hj1 hj2
            have hjM : j < (maliciousNodes cfg).length := by rw [hfaM.length_eq]; exact hj1
            have htj := (List.forall₂_iff_get.mp hfaM).2 j hjM hj1
            simp only [List.get_eq_getElem] at htj
            rw [maliciousNodes_getElem cfg j hjM] at htj
            simpa using nodeStart_receive_unique cfg true (j + cfg.nHon + 1) htj
    have hEq2 := hmid_eq hstep'
    subst hEq2
    have hinit_md : MalDecideOrHonestList cfg ((List.range cfg.nMal).map fun j ↦
        NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩) := by
      refine ⟨by simp, ?_⟩
      intro j hj
      simp only [List.length_map, List.length_range] at hj
      exact Or.inl (by simp)
    have htau_step : ∀ {qs Q}, MalDecideOrHonestList cfg qs →
        (restrictLTS (algLTS cfg) boycottSet).Tr
          (.par (fullSyncSet cfg.totalNodes)
            (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
            (Proc.bigPar L_M qs)) .tau Q →
        ∃ qs', MalDecideOrHonestList cfg qs' ∧
          Q = .par (fullSyncSet cfg.totalNodes)
            (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
            (Proc.bigPar L_M qs') := by
      intro qs Q hmd htr
      have htr' := (algLTS_tr_iff cfg _ _ _).mp ((restrictLTS_tr_iff _ _).mp htr).2
      cases htr' with
      | parL _ hL =>
        obtain ⟨i, hi, p', hti, _⟩ :=
          (Proc.bigPar_tr_unsync_iff (Label.not_inSyncSet_tau L_H)).mp hL
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range] at hti
        exact False.elim (nodePrime_no_tau cfg .honest (i + 1) hti)
      | parR _ hR =>
        obtain ⟨j, hj, q', htj, rfl⟩ :=
          (Proc.bigPar_tr_unsync_iff (Label.not_inSyncSet_tau L_M)).mp hR
        rcases hmd.2 j hj with hdec | hhon
        · rw [hdec] at htj
          have hq' := nodeMalDecide_tau_unique cfg (j + cfg.nHon + 1) htj
          subst hq'
          refine ⟨qs.set j (NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩),
            ⟨by rw [List.length_set, hmd.1], ?_⟩, rfl⟩
          intro r hr
          rw [List.length_set] at hr
          by_cases hrj : r = j
          · subst hrj; exact Or.inr (by simp)
          · rw [List.getElem_set_ne (Ne.symm hrj)]; exact hmd.2 r hr
        · rw [hhon] at htj
          exact False.elim (nodePrime_no_tau cfg .malHonest (j + cfg.nHon + 1) htj)
    have hclos : ∀ {s},
        (restrictLTS (algLTS cfg) boycottSet).τSTr
          (.par (fullSyncSet cfg.totalNodes)
            (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
            (Proc.bigPar L_M ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩))) s →
        ∃ qs, MalDecideOrHonestList cfg qs ∧
          s = .par (fullSyncSet cfg.totalNodes)
            (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
            (Proc.bigPar L_M qs) := by
      intro s h
      induction h with
      | refl => exact ⟨_, hinit_md, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨qs, hmd, rfl⟩ := ih
        exact htau_step hmd hbc
    exact hclos hτ2

/-- From any `MalDecideOrHonestList cfg qs`, executing the remaining `τ` choices advances all
malicious nodes to `prime .malHonest` inside `restrictLTS (algLTS cfg) boycottSet` using only `τ`
transitions. -/
private theorem par_restrict_finish_malHonest (cfg : AlgorandParams)
    {L_H L_M : Set AlgAct} {qs : List (Proc AlgAct AlgConst)} (hmd : MalDecideOrHonestList cfg qs) :
    ∃ μs, (∀ μ ∈ μs, μ = .tau) ∧
      (restrictLTS (algLTS cfg) boycottSet).MTr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
          (Proc.bigPar L_M qs))
        μs
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
          (Proc.bigPar L_M ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩))) := by
  have hpref : ∀ k ≤ cfg.nMal, ∃ μs qs',
      (∀ μ ∈ μs, μ = .tau) ∧
      MalDecideOrHonestList cfg qs' ∧
      (∀ j (hj : j < qs'.length), j < k →
        qs'[j] = NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩) ∧
      (algLTS cfg).MTr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
          (Proc.bigPar L_M qs))
        μs
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
          (Proc.bigPar L_M qs')) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], qs, by simp, hmd, fun _ _ h ↦ by omega, .refl⟩
    | succ k ih =>
      obtain ⟨μs, qs', hτ, hmd', hlt, hmtr⟩ := ih (Nat.le_of_succ_le hk)
      have hk_len : k < qs'.length := by rw [hmd'.1]; exact hk
      rcases hmd'.2 k hk_len with hdec | hhon
      · have hstep_k : (algLTS cfg).Tr
            (NodeState.toProc cfg (k + cfg.nHon + 1) ⟨.malDecide, .idle 0 0⟩) .tau
            (NodeState.toProc cfg (k + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩) := by
          rw [algLTS_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_tau _)
            (.choiceR (Proc.tauPrefix_tr_iff.mpr ⟨rfl, rfl⟩))
        have hstep_par : (algLTS cfg).Tr
            (.par (fullSyncSet cfg.totalNodes)
              (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
                NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
              (Proc.bigPar L_M qs'))
            .tau
            (.par (fullSyncSet cfg.totalNodes)
              (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
                NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
              (Proc.bigPar L_M (qs'.set k (NodeState.toProc cfg (k + cfg.nHon + 1)
                ⟨.prime .malHonest, .idle 0 0⟩)))) := by
          rw [algLTS_tr_iff]
          refine .parR (Label.not_inSyncSet_tau _) ?_
          rw [Proc.bigPar_tr_unsync_iff (Label.not_inSyncSet_tau L_M)]
          refine ⟨k, hk_len, _, ?_, rfl⟩
          rw [hdec]
          exact (algLTS_tr_iff cfg _ _ _).mp hstep_k
        refine ⟨μs ++ [.tau],
          qs'.set k (NodeState.toProc cfg (k + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩),
          ?_, ⟨by rw [List.length_set, hmd'.1], ?_⟩, ?_, hmtr.stepR (algLTS cfg) hstep_par⟩
        · intro μ hμ
          rcases List.mem_append.mp hμ with h1 | h2
          · exact hτ μ h1
          · simpa using h2
        · intro j hj
          rw [List.length_set] at hj
          by_cases hjk : j = k
          · subst hjk; exact Or.inr (by simp)
          · rw [List.getElem_set_ne (Ne.symm hjk)]; exact hmd'.2 j hj
        · intro j hj hjlt
          rw [List.length_set] at hj
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [List.getElem_set_ne (Ne.symm hjk)]
            exact hlt j hj (by omega)
      · refine ⟨μs, qs', hτ, hmd', ?_, hmtr⟩
        intro j hj hjlt
        by_cases hjk : j = k
        · subst hjk; exact hhon
        · exact hlt j hj (by omega)
  obtain ⟨μs, qs', hτ, hmd', hall, hmtr⟩ := hpref cfg.nMal le_rfl
  have hqs'_eq : qs' = (List.range cfg.nMal).map fun j ↦
      NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩ := by
    apply List.ext_getElem
    · rw [hmd'.1]; simp
    · intro j hj1 hj2
      have hjlt : j < cfg.nMal := by rw [← hmd'.1]; exact hj1
      simpa using hall j hj1 hjlt
  rw [hqs'_eq] at hmtr
  refine ⟨μs, hτ, mTr_restrict_of_avoid_boycott cfg hmtr fun μ hμ ↦ ?_⟩
  rw [hτ μ hμ]; simp

/-- Unified `restrictLTS` witness for BOTH `malgorandProc` and `malgorandSec34Proc`:
from any post-`receiveBlockProposal` state `s_r` in `restrictLTS (algLTS cfg) boycottSet`,
malicious node `cfg.nHon + 1` can execute `propagate (cfg.nHon + 1) .b0` without any commit. -/
private theorem par_restrict_can_mal_propZero (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal)
    {L_H L_M : Set AlgAct}
    (hrecH : AlgAct.receiveBlockProposal ∈ L_H) (hrecM : AlgAct.receiveBlockProposal ∈ L_M)
    (hsubM : L_M ⊆ fullSyncSet cfg.totalNodes ∪ boycottSet)
    (hpropM : AlgAct.propagate (cfg.nHon + 1) .b0 ∈ L_M)
    {s_r : Proc AlgAct AlgConst}
    (hsr : (restrictLTS (algLTS cfg) boycottSet).STr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar L_H (honestNodes cfg))
        (Proc.bigPar L_M (maliciousNodes cfg)))
      (.obs .receiveBlockProposal) s_r) :
    ∃ μs s', (restrictLTS (algLTS cfg) boycottSet).MTr s_r μs s' ∧
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock) ∧
      Label.obs (.propagate (cfg.nHon + 1) .b0) ∈ μs := by
  obtain ⟨qs, hmd, rfl⟩ := par_restrict_sTr_receive_cases cfg hn hm hrecH hrecM hsr
  obtain ⟨μs₀, hτ₀, hm₀⟩ := par_restrict_finish_malHonest cfg (L_H := L_H) (L_M := L_M) hmd
  -- Malicious node `cfg.nHon + 1` (index 0) transitions `prime .malHonest → secondProp .b0`
  obtain ⟨μs₁, hu₁, hnode⟩ := node_mTr_prime_to_prop cfg .malHonest (cfg.nHon + 1) 0 0 .b0
  let malList := (List.range cfg.nMal).map fun j ↦
    NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩
  have h0_len : 0 < malList.length := by simp [malList]; omega
  have hmal0 : malList[0]'h0_len =
      NodeState.toProc cfg (cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩ := by
    simp [malList]
  rw [← hmal0] at hnode
  have hu₁M : ∀ μ ∈ μs₁, ¬ μ.InSyncSet L_M := fun μ hμ ↦
    not_inSyncSet_of_subset hsubM
      (not_inSyncSet_union (hu₁ μ hμ).1 (not_inSyncSet_boycottSet_of_ne (hu₁ μ hμ).2))
  have hm₁_big := bigPar_mTr_of_node_mTr h0_len hnode hu₁M
  have hm₁_par := par_mTr_right (P := Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
      NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
    (L := fullSyncSet cfg.totalNodes) hm₁_big (fun μ hμ ↦ (hu₁ μ hμ).1)
  have ha_full : AlgAct.propagate (cfg.nHon + 1) .b0 ∈ fullSyncSet cfg.totalNodes := by
    rw [mem_fullSyncSet_iff, propagate_mem_globalSyncSet_iff]
    rw [AlgorandParams.totalNodes_eq_add]; omega
  have hnot_loc : ¬ (Label.obs (.propagate (cfg.nHon + 1) .b0)).InSyncSet
      (localSyncSet cfg.totalNodes) :=
    Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
  have hL_ex : ∃ P_H', Proc.Tr (algDefs cfg)
      (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
      (.obs (.propagate (cfg.nHon + 1) .b0)) P_H' := by
    by_cases haH : AlgAct.propagate (cfg.nHon + 1) .b0 ∈ L_H
    · refine ⟨Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 1 0⟩), ?_⟩
      exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hn haH fun i hi ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          refine .parR hnot_loc ?_
          exact (counter_tr_iff cfg).mpr (Or.inl ⟨cfg.nHon + 1, by omega,
            by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩)
    · have hnotH : ¬ (Label.obs (.propagate (cfg.nHon + 1) .b0)).InSyncSet L_H :=
        Label.not_inSyncSet_obs haH
      let honList := (List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩
      refine ⟨Proc.bigPar L_H (honList.set 0
          (NodeState.toProc cfg 1 ⟨.prime .honest, .idle 1 0⟩)), ?_⟩
      rw [Proc.bigPar_tr_unsync_iff hnotH]
      have h0H : 0 < honList.length := by simp [honList]; omega
      refine ⟨0, h0H, _, ?_, rfl⟩
      simp only [honList, List.getElem_map, List.getElem_range, zero_add]
      rw [NodeState.toProc_eq_par]
      refine .parR hnot_loc ?_
      exact (counter_tr_iff cfg).mpr (Or.inl ⟨cfg.nHon + 1, by omega,
        by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩)
  let malSet := malList.set 0
    (NodeState.toProc cfg (cfg.nHon + 1) ⟨.secondProp .malHonest .sInit .b0, .idle 0 0⟩)
  let malAfter := (List.range cfg.nMal).map fun j ↦
    if j = 0 then NodeState.toProc cfg (cfg.nHon + 1) ⟨.secondSync .malHonest .sInit, .idle 0 0⟩
    else NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 1 0⟩
  have hR_tr : Proc.Tr (algDefs cfg) (Proc.bigPar L_M malSet)
      (.obs (.propagate (cfg.nHon + 1) .b0)) (Proc.bigPar L_M malAfter) := by
    have hne : malSet ≠ [] := by
      intro h; have := congrArg List.length h; simp [malSet, malList] at this; omega
    refine (Proc.bigPar_tr_sync_iff hne hpropM).mpr ⟨malAfter, ?_, rfl⟩
    rw [List.forall₂_iff_get]
    refine ⟨by simp [malSet, malList, malAfter], ?_⟩
    intro j hj1 hj2
    simp only [List.get_eq_getElem]
    simp only [malSet, malList, List.length_set, List.length_map, List.length_range] at hj1
    by_cases hj0 : j = 0
    · subst hj0
      simp only [malSet, malAfter, List.getElem_set_self, List.getElem_map,
        List.getElem_range, ↓reduceIte]
      rw [NodeState.toProc_eq_par]
      exact .parL hnot_loc (.prefix _ _)
    · simp only [malSet, malList, malAfter, List.getElem_set_ne (Ne.symm hj0),
        List.getElem_map, List.getElem_range, hj0, ↓reduceIte]
      rw [NodeState.toProc_eq_par]
      refine .parR hnot_loc ?_
      exact (counter_tr_iff cfg).mpr (Or.inl ⟨cfg.nHon + 1, by omega,
        by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩)
  obtain ⟨P_H', hL_tr⟩ := hL_ex
  have hprop_step : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
        (Proc.bigPar L_M malSet))
      (.obs (.propagate (cfg.nHon + 1) .b0))
      (.par (fullSyncSet cfg.totalNodes) P_H' (Proc.bigPar L_M malAfter)) :=
    (algLTS_tr_iff cfg _ _ _).mpr (.parSync ha_full hL_tr hR_tr)
  have hm_tail : (algLTS cfg).MTr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar L_H ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩))
        (Proc.bigPar L_M malList))
      (μs₁ ++ [.obs (.propagate (cfg.nHon + 1) .b0)])
      (.par (fullSyncSet cfg.totalNodes) P_H' (Proc.bigPar L_M malAfter)) :=
    hm₁_par.stepR (algLTS cfg) hprop_step
  have hm_tail_r := mTr_restrict_of_avoid_boycott cfg hm_tail fun μ hμ ↦ by
    rcases List.mem_append.mp hμ with h1 | h2
    · exact (hu₁ μ h1).2
    · simp only [List.mem_singleton] at h2; rw [h2]; simp
  refine ⟨μs₀ ++ (μs₁ ++ [.obs (.propagate (cfg.nHon + 1) .b0)]), _,
    hm₀.comp (restrictLTS (algLTS cfg) boycottSet) hm_tail_r, ?_, by simp⟩
  intro μ hμ
  simp only [List.mem_append, List.mem_singleton] at hμ
  rcases hμ with h | h | rfl
  · rw [hτ₀ μ h]; exact ⟨by simp, by simp⟩
  · exact ne_commit_of_not_inSyncSet_full cfg (hu₁ μ h).1
  · exact ⟨by simp, by simp⟩

/-- In `restrictLTS (algLTS cfg) boycottSet`, whenever `1 ≤ cfg.nHon`, `1 ≤ cfg.nMal`, and
`cfg.voteThreshold < cfg.totalNodes`, EVERY post-`receiveBlockProposal` state `s_r` of
`malgorandProc cfg` can execute `commitProposedBlock` while avoiding `commitEmptyBlock`. -/
theorem malgorand_restrict_can_commit_proposed (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) (hVlt : cfg.voteThreshold < cfg.totalNodes)
    {s_r : Proc AlgAct AlgConst}
    (hsr : (restrictLTS (algLTS cfg) boycottSet).STr (malgorandProc cfg)
      (.obs .receiveBlockProposal) s_r) :
    ∃ μs s', (restrictLTS (algLTS cfg) boycottSet).MTr s_r μs s' ∧
      (∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock) ∧
      Label.obs .commitProposedBlock ∈ μs := by
  have hm0 : cfg.nMal ≠ 0 := by omega
  have hn0 : cfg.nHon ≠ 0 := by omega
  have hproc : malgorandProc cfg =
      .par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg)) :=
    malgorandProc_eq_par cfg hn0 hm0
  rw [hproc] at hsr
  obtain ⟨qs, hmd, rfl⟩ := par_restrict_sTr_receive_cases cfg hn hm
    (receiveBlockProposal_mem_fullSyncSet _) (Or.inl (receiveBlockProposal_mem_fullSyncSet _)) hsr
  obtain ⟨μs₀, hτ₀, hm₀⟩ := par_restrict_finish_malHonest cfg
    (L_H := fullSyncSet cfg.totalNodes) (L_M := fullSyncSet cfg.totalNodes ∪ boycottSet) hmd
  obtain ⟨μs₁, hu₁, hm₁⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (Pred := fun μ ↦ μ ≠ .obs .boycott) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sInit .b0, .idle 0 0⟩)
    (fun i _ ↦ node_mTr_prime_to_prop cfg .honest (i + 1) 0 0 .b0)
  obtain ⟨μs₂, hu₂, hm₂⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .malHonest, .idle 0 0⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.secondProp .malHonest .sInit .b0, .idle 0 0⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_prime_to_prop cfg .malHonest (j + cfg.nHon + 1) 0 0 .b0
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  obtain ⟨μs₃, hμs₃, hm₃⟩ := par_two_phase_propagate cfg hn hm .malHonest .sInit .b0 rfl
  simp only [CtrState.idleForBit_b0] at hm₃
  have hsync : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1)
              ⟨.secondSync .honest .sInit, .idle (cfg.totalNodes - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.secondSync .malHonest .sInit, .idle (cfg.totalNodes - 1) 0⟩)))
      (.obs .sync)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1)
              ⟨.third .honest .sZero, .idle (cfg.totalNodes - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.third .malHonest .sZero, .idle (cfg.totalNodes - 1) 0⟩))) := by
    rw [algLTS_tr_iff]
    refine .parSync (sync_mem_fullSyncSet _) ?_ ?_
    · exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hn (sync_mem_fullSyncSet _) fun i _ ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_obs (sync_not_mem_localSyncSet _)) (.prefix _ _)
    · exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hm (Or.inl (sync_mem_fullSyncSet _)) fun j _ ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_obs (sync_not_mem_localSyncSet _)) (.prefix _ _)
  obtain ⟨μs₄, hu₄, hm₄⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (Pred := fun μ ↦ μ ≠ .obs .boycott) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1)
      ⟨.third .honest .sZero, .idle (cfg.totalNodes - 1) 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1)
      ⟨.commitProposed .honest, .idle (cfg.totalNodes - 1) 0⟩)
    (fun i _ ↦ node_mTr_thirdZero_to_commit cfg .honest (i + 1) (cfg.totalNodes - 1) 0
      (Nat.sub_le _ _) (by omega))
  obtain ⟨μs₅, hu₅, hm₅⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.third .malHonest .sZero, .idle (cfg.totalNodes - 1) 0⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.commitProposed .malHonest, .idle (cfg.totalNodes - 1) 0⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_thirdZero_to_commit cfg .malHonest (j + cfg.nHon + 1)
        (cfg.totalNodes - 1) 0 (Nat.sub_le _ _) (by omega)
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  have hcp : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1)
              ⟨.commitProposed .honest, .idle (cfg.totalNodes - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.commitProposed .malHonest, .idle (cfg.totalNodes - 1) 0⟩)))
      (.obs .commitProposedBlock)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.start false, .idle (cfg.totalNodes - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.start true, .idle (cfg.totalNodes - 1) 0⟩))) := by
    rw [algLTS_tr_iff]
    refine .parSync (commitProposedBlock_mem_fullSyncSet _) ?_ ?_
    · exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hn (commitProposedBlock_mem_fullSyncSet _) fun i _ ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_obs (commitProposedBlock_not_mem_localSyncSet _))
            (.prefix _ _)
    · exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hm (Or.inl (commitProposedBlock_mem_fullSyncSet _)) fun j _ ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_obs (commitProposedBlock_not_mem_localSyncSet _))
            (.prefix _ _)
  have hp12 := par_mTr_both hm₁ (fun μ hμ ↦ (hu₁ μ hμ).1) hm₂ (fun μ hμ ↦ (hu₂ μ hμ).2.1)
  have hp45 := par_mTr_both hm₄ (fun μ hμ ↦ (hu₄ μ hμ).1) hm₅ (fun μ hμ ↦ (hu₅ μ hμ).2.1)
  have hmid := (hp12.comp (algLTS cfg) hm₃).stepR (algLTS cfg) hsync
  have htail := (hmid.comp (algLTS cfg) hp45).stepR (algLTS cfg) hcp
  have htail_r := mTr_restrict_of_avoid_boycott cfg htail fun μ hμ ↦ by
    simp only [List.mem_append, List.mem_singleton] at hμ
    rcases hμ with ((((h | h) | h) | rfl) | (h | h)) | rfl
    · exact (hu₁ μ h).2
    · exact (hu₂ μ h).2.2
    · exact (hμs₃ μ h).2.2
    · simp
    · exact (hu₄ μ h).2
    · exact (hu₅ μ h).2.2
    · simp
  refine ⟨_, _, hm₀.comp (restrictLTS (algLTS cfg) boycottSet) htail_r, ?_, by simp⟩
  intro μ hμ
  simp only [List.mem_append, List.mem_singleton] at hμ
  rcases hμ with h | ((((h | h) | h) | rfl) | (h | h)) | rfl
  · rw [hτ₀ μ h]; simp
  · exact (ne_commit_of_not_inSyncSet_full cfg (hu₁ μ h).1).2
  · exact (ne_commit_of_not_inSyncSet_full cfg (hu₂ μ h).2.1).2
  · exact (hμs₃ μ h).2.1
  · simp
  · exact (ne_commit_of_not_inSyncSet_full cfg (hu₄ μ h).1).2
  · exact (ne_commit_of_not_inSyncSet_full cfg (hu₅ μ h).2.1).2
  · simp

end RestrictPostReceiveAndSec34

section HeadlineBSNNIResults

/-- **Commit-Level BSNNI Failure (`1 ≤ n ≤ V < N, 1 ≤ m`)** (`main.tex:2145-2146, 2178-2191`):
whenever the honest population does not exceed `voteThreshold` (while total nodes exceed
`voteThreshold`), `malgorandProc cfg` fails `WeakBSNNI` with respect to `{boycott}`, witnessed
directly at the block-commitment level (`commitProposedBlock` vs `commitEmptyBlock`). -/
theorem malgorand_le_threshold_not_weakBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal)
    (hVle : cfg.nHon ≤ cfg.voteThreshold) (hVlt : cfg.voteThreshold < cfg.totalNodes) :
    ¬ WeakBSNNI (algLTS cfg) boycottSet (malgorandProc cfg) :=
  not_weakBSNNI_of_avoiding_reach
    (a := .receiveBlockProposal) (target := .obs .commitProposedBlock)
    (avoid := fun μ ↦ μ = .obs .commitEmptyBlock)
    (by simp) (by simp)
    (malgorand_hide_sTr_to_boycott cfg hn hm)
    (fun _ _ hmtr hav ↦ malgorand_boycott_blocks_proposed_block cfg hn hm hVle hmtr hav)
    (fun _ hsr ↦ malgorand_restrict_can_commit_proposed cfg hn hm hVlt hsr)

/-- Branching BSNNI failure corresponding to `malgorand_le_threshold_not_weakBSNNI`. -/
theorem malgorand_le_threshold_not_branchingBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal)
    (hVle : cfg.nHon ≤ cfg.voteThreshold) (hVlt : cfg.voteThreshold < cfg.totalNodes) :
    ¬ BranchingBSNNI (algLTS cfg) boycottSet (malgorandProc cfg) :=
  fun h ↦ malgorand_le_threshold_not_weakBSNNI cfg hn hm hVle hVlt h.weakBSNNI

/-- **Paper 4-Node Two-Malicious BSNNI Failure (`n = 2, m = 2, V = 2`)**
(`main.tex:2145-2146, 2178-2191`): confirms that Weak BSNNI fails for `paperTwoMaliciousParams`. -/
theorem paper_two_malicious_not_weakBSNNI :
    ¬ WeakBSNNI (algLTS paperTwoMaliciousParams) boycottSet
      (malgorandProc paperTwoMaliciousParams) :=
  malgorand_le_threshold_not_weakBSNNI paperTwoMaliciousParams
    (by simp) (by simp) (by simp) (by simp [AlgorandParams.totalNodes_eq_add])

/-- Paper 4-node two-malicious Branching BSNNI failure (`n = 2, m = 2, V = 2`). -/
theorem paper_two_malicious_not_branchingBSNNI :
    ¬ BranchingBSNNI (algLTS paperTwoMaliciousParams) boycottSet
      (malgorandProc paperTwoMaliciousParams) :=
  fun h ↦ paper_two_malicious_not_weakBSNNI h.weakBSNNI

/-- Syntactic process-level Weak BSNNI failure for `n = 2, m = 2, V = 2`. -/
theorem paper_two_malicious_not_procWeakBSNNI :
    ¬ ProcWeakBSNNI (algDefs paperTwoMaliciousParams) boycottSet
      (malgorandProc paperTwoMaliciousParams) :=
  fun h ↦ paper_two_malicious_not_weakBSNNI ((procWeakBSNNI_iff_weakBSNNI ..).mp h)

/-- Syntactic process-level Branching BSNNI failure for `n = 2, m = 2, V = 2`. -/
theorem paper_two_malicious_not_procBranchingBSNNI :
    ¬ ProcBranchingBSNNI (algDefs paperTwoMaliciousParams) boycottSet
      (malgorandProc paperTwoMaliciousParams) :=
  fun h ↦ paper_two_malicious_not_branchingBSNNI ((procBranchingBSNNI_iff_branchingBSNNI ..).mp h)

/-- **General `m ≥ 1` Observable-`PROPAGATE` BSNNI Refutation (`malgorandProc`)**:
for EVERY configuration with `1 ≤ cfg.nHon` and `1 ≤ cfg.nMal`, `malgorandProc cfg` fails
`WeakBSNNI` (and hence `BranchingBSNNI`) with respect to `{boycott}` whenever `PROPAGATE` remains
observable: after hidden `boycott`, malicious node `cfg.nHon + 1` cannot emit
`propagate (cfg.nHon + 1) .b0` prior to a block commit, whereas every post-`receiveBlockProposal`
state in `restrictLTS` can do so. -/
theorem malgorand_pos_malicious_not_weakBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    ¬ WeakBSNNI (algLTS cfg) boycottSet (malgorandProc cfg) := by
  have hm0 : cfg.nMal ≠ 0 := by omega
  have hn0 : cfg.nHon ≠ 0 := by omega
  have hproc : malgorandProc cfg =
      .par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes) (honestNodes cfg))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) (maliciousNodes cfg)) :=
    malgorandProc_eq_par cfg hn0 hm0
  refine not_weakBSNNI_of_avoiding_reach
    (a := .receiveBlockProposal) (target := .obs (.propagate (cfg.nHon + 1) .b0))
    (avoid := fun μ ↦ μ = .obs .commitProposedBlock ∨ μ = .obs .commitEmptyBlock)
    (by simp) (by simp)
    (malgorand_hide_sTr_to_boycott cfg hn hm)
    (fun _ _ hmtr hav ↦
      malgorand_boycott_no_mal_propZero cfg hm hmtr
        (fun μ hμ ↦ ⟨fun h ↦ hav μ hμ (Or.inl h), fun h ↦ hav μ hμ (Or.inr h)⟩)
        (cfg.nHon + 1) le_rfl (by rw [AlgorandParams.totalNodes_eq_add]; omega))
    (fun s_r hsr ↦ ?_)
  rw [hproc] at hsr
  have hpropM : AlgAct.propagate (cfg.nHon + 1) .b0 ∈
      fullSyncSet cfg.totalNodes ∪ boycottSet :=
    Or.inl ((mem_fullSyncSet_iff).mpr (propagate_mem_globalSyncSet_iff.mpr
      ⟨by omega, by rw [AlgorandParams.totalNodes_eq_add]; omega⟩))
  obtain ⟨μs, s', hm_r, hav_r, hmem_r⟩ := par_restrict_can_mal_propZero cfg hn hm
    (receiveBlockProposal_mem_fullSyncSet _) (Or.inl (receiveBlockProposal_mem_fullSyncSet _))
    (Set.Subset.refl _) hpropM hsr
  refine ⟨μs, s', hm_r, fun μ hμ h ↦ ?_, hmem_r⟩
  rcases h with h1 | h2
  · exact (hav_r μ hμ).1 h1
  · exact (hav_r μ hμ).2 h2

/-- Branching BSNNI refutation corresponding to `malgorand_pos_malicious_not_weakBSNNI`. -/
theorem malgorand_pos_malicious_not_branchingBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    ¬ BranchingBSNNI (algLTS cfg) boycottSet (malgorandProc cfg) :=
  fun h ↦ malgorand_pos_malicious_not_weakBSNNI cfg hn hm h.weakBSNNI

/-- **General `m ≥ 1` Observable-`PROPAGATE` BSNNI Refutation (`malgorandSec34Proc`)**:
the identical disproof holds on the literal Section 3.4 nested-synchronization model
(`main.tex:1557-1559`). -/
theorem malgorandSec34_pos_malicious_not_weakBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    ¬ WeakBSNNI (algLTS cfg) boycottSet (malgorandSec34Proc cfg) := by
  refine not_weakBSNNI_of_avoiding_reach
    (a := .receiveBlockProposal) (target := .obs (.propagate (cfg.nHon + 1) .b0))
    (avoid := fun μ ↦ μ = .obs .commitProposedBlock ∨ μ = .obs .commitEmptyBlock)
    (by simp) (by simp)
    (malgorandSec34_hide_sTr_to_boycott cfg hn hm)
    (fun _ _ hmtr hav ↦
      malgorandSec34_boycott_no_mal_propZero cfg hm hmtr
        (fun μ hμ ↦ ⟨fun h ↦ hav μ hμ (Or.inl h), fun h ↦ hav μ hμ (Or.inr h)⟩)
        (cfg.nHon + 1) le_rfl (by rw [AlgorandParams.totalNodes_eq_add]; omega))
    (fun s_r hsr ↦ ?_)
  have hsubM : globalSyncSet (cfg.nHon + 1) cfg.totalNodes ∪ boycottSet ⊆
      fullSyncSet cfg.totalNodes ∪ boycottSet :=
    Set.union_subset_union_left boycottSet
      (globalSyncSet_subset_fullSyncSet cfg (by omega) le_rfl)
  have hpropM : AlgAct.propagate (cfg.nHon + 1) .b0 ∈
      globalSyncSet (cfg.nHon + 1) cfg.totalNodes ∪ boycottSet :=
    Or.inl (propagate_mem_globalSyncSet_iff.mpr
      ⟨le_rfl, by rw [AlgorandParams.totalNodes_eq_add]; omega⟩)
  obtain ⟨μs, s', hm_r, hav_r, hmem_r⟩ := par_restrict_can_mal_propZero cfg hn hm
    (receiveBlockProposal_mem_globalSyncSet _ _)
    (Or.inl (receiveBlockProposal_mem_globalSyncSet _ _))
    hsubM hpropM hsr
  refine ⟨μs, s', hm_r, fun μ hμ h ↦ ?_, hmem_r⟩
  rcases h with h1 | h2
  · exact (hav_r μ hμ).1 h1
  · exact (hav_r μ hμ).2 h2

/-- Branching BSNNI refutation for `malgorandSec34Proc`. -/
theorem malgorandSec34_pos_malicious_not_branchingBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    ¬ BranchingBSNNI (algLTS cfg) boycottSet (malgorandSec34Proc cfg) :=
  fun h ↦ malgorandSec34_pos_malicious_not_weakBSNNI cfg hn hm h.weakBSNNI

/-- **Refutation of Paper `n = 3, m = 1, V = 2` Weak BSNNI Claim** (`main.tex:2193-2205`):
under the paper's literal process-algebraic and LNT/SVL specification (`ALGORAND.lnt`,
`ALGORAND.svl`, where only `BOYCOTT` is cut/hidden and `PROPAGATE` remains observable), Weak BSNNI
does NOT hold for `paperOneMaliciousParams` (`n = 3, m = 1, V = 2`). -/
theorem paper_one_malicious_not_weakBSNNI :
    ¬ WeakBSNNI (algLTS paperOneMaliciousParams) boycottSet
      (malgorandProc paperOneMaliciousParams) :=
  malgorand_pos_malicious_not_weakBSNNI paperOneMaliciousParams (by simp) (by simp)

/-- Refutation of paper `n = 3, m = 1, V = 2` Branching BSNNI claim (`main.tex:2193-2205`). -/
theorem paper_one_malicious_not_branchingBSNNI :
    ¬ BranchingBSNNI (algLTS paperOneMaliciousParams) boycottSet
      (malgorandProc paperOneMaliciousParams) :=
  malgorand_pos_malicious_not_branchingBSNNI paperOneMaliciousParams (by simp) (by simp)

/-- Syntactic process-level Weak BSNNI refutation for `n = 3, m = 1, V = 2`. -/
theorem paper_one_malicious_not_procWeakBSNNI :
    ¬ ProcWeakBSNNI (algDefs paperOneMaliciousParams) boycottSet
      (malgorandProc paperOneMaliciousParams) :=
  fun h ↦ paper_one_malicious_not_weakBSNNI ((procWeakBSNNI_iff_weakBSNNI ..).mp h)

/-- Syntactic process-level Branching BSNNI refutation for `n = 3, m = 1, V = 2`. -/
theorem paper_one_malicious_not_procBranchingBSNNI :
    ¬ ProcBranchingBSNNI (algDefs paperOneMaliciousParams) boycottSet
      (malgorandProc paperOneMaliciousParams) :=
  fun h ↦ paper_one_malicious_not_branchingBSNNI ((procBranchingBSNNI_iff_branchingBSNNI ..).mp h)

/-- Refutation of paper `n = 3, m = 1, V = 2` Weak BSNNI claim on the literal Section 3.4
nested-synchronization model (`malgorandSec34Proc`). -/
theorem paper_one_malicious_sec34_not_weakBSNNI :
    ¬ WeakBSNNI (algLTS paperOneMaliciousParams) boycottSet
      (malgorandSec34Proc paperOneMaliciousParams) :=
  malgorandSec34_pos_malicious_not_weakBSNNI paperOneMaliciousParams (by simp) (by simp)

/-- Refutation of paper `n = 3, m = 1, V = 2` Branching BSNNI claim on `malgorandSec34Proc`. -/
theorem paper_one_malicious_sec34_not_branchingBSNNI :
    ¬ BranchingBSNNI (algLTS paperOneMaliciousParams) boycottSet
      (malgorandSec34Proc paperOneMaliciousParams) :=
  malgorandSec34_pos_malicious_not_branchingBSNNI paperOneMaliciousParams (by simp) (by simp)

/-- Syntactic process-level Weak BSNNI refutation for `n = 3, m = 1, V = 2` on
`malgorandSec34Proc`. -/
theorem paper_one_malicious_sec34_not_procWeakBSNNI :
    ¬ ProcWeakBSNNI (algDefs paperOneMaliciousParams) boycottSet
      (malgorandSec34Proc paperOneMaliciousParams) :=
  fun h ↦ paper_one_malicious_sec34_not_weakBSNNI ((procWeakBSNNI_iff_weakBSNNI ..).mp h)

/-- Syntactic process-level Branching BSNNI refutation for `n = 3, m = 1, V = 2` on
`malgorandSec34Proc`. -/
theorem paper_one_malicious_sec34_not_procBranchingBSNNI :
    ¬ ProcBranchingBSNNI (algDefs paperOneMaliciousParams) boycottSet
      (malgorandSec34Proc paperOneMaliciousParams) :=
  fun h ↦ paper_one_malicious_sec34_not_branchingBSNNI
    ((procBranchingBSNNI_iff_branchingBSNNI ..).mp h)

end HeadlineBSNNIResults

section NonVacuity

/-- **Joint Non-Vacuity Witness** for all paper parameterizations (`main.tex:1661-1695, 2145-2205`):
confirms unconditionally on the concrete intended-domain 4-node configurations that:
- `paperHonestParams` (`n = 4, m = 0, V = 2`), `paperOneMaliciousParams` (`n = 3, m = 1, V = 2`),
  and `paperTwoMaliciousParams` (`n = 2, m = 2, V = 2`) all have `totalNodes = 4`,
  `voteThreshold = 2 = voteThresholdRat 3`, `pCommitteeIn.val = committeeProb 3 4 = 3 / 4`,
  and `pInitZero.val = honestLeaderProb (4 / 5) = 464 / 625`;
- all hypotheses of the zero-malicious BSNNI pass, one-malicious refutation, two-malicious BSNNI
  failure, honest commit reachability, and boycott commit-resilience dichotomy are jointly
  satisfied on non-degenerate 4-node protocol instances. -/
theorem paper_params_nonvacuous :
    paperHonestParams.totalNodes = 4 ∧
    paperOneMaliciousParams.totalNodes = 4 ∧
    paperTwoMaliciousParams.totalNodes = 4 ∧
    paperHonestParams.voteThreshold = 2 ∧
    paperOneMaliciousParams.voteThreshold = 2 ∧
    paperTwoMaliciousParams.voteThreshold = 2 ∧
    committeeProb 3 4 = 3 / 4 ∧
    honestLeaderProb (4 / 5) = 464 / 625 ∧
    voteThresholdRat 3 = 2 ∧
    paperOneMaliciousParams.pCommitteeIn.val = committeeProb 3 4 ∧
    paperOneMaliciousParams.pInitZero.val = honestLeaderProb (4 / 5) ∧
    (1 ≤ paperHonestParams.nHon ∧ paperHonestParams.nMal = 0 ∧
      0 < paperHonestParams.voteThreshold ∧
      paperHonestParams.voteThreshold < paperHonestParams.nHon) ∧
    (1 ≤ paperOneMaliciousParams.nHon ∧ 1 ≤ paperOneMaliciousParams.nMal ∧
      paperOneMaliciousParams.voteThreshold < paperOneMaliciousParams.nHon) ∧
    (1 ≤ paperTwoMaliciousParams.nHon ∧ 1 ≤ paperTwoMaliciousParams.nMal ∧
      paperTwoMaliciousParams.nHon ≤ paperTwoMaliciousParams.voteThreshold ∧
      paperTwoMaliciousParams.voteThreshold < paperTwoMaliciousParams.totalNodes) := by
  refine ⟨by simp [AlgorandParams.totalNodes_eq_add], by simp [AlgorandParams.totalNodes_eq_add],
    by simp [AlgorandParams.totalNodes_eq_add], by simp, by simp, by simp,
    committeeProb_paper, honestLeaderProb_paper, voteThresholdRat_paper,
    ?_, ?_,
    ⟨by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp [AlgorandParams.totalNodes_eq_add]⟩⟩
  · rw [committeeProb_paper]; simp
  · rw [honestLeaderProb_paper]; simp

end NonVacuity

end Papers.arxiv_2508_19452
