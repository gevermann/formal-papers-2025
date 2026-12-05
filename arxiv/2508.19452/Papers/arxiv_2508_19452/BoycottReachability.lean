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

public import Papers.arxiv_2508_19452.BoycottInvariant

import Mathlib.Data.List.Forall2

/-!
# Adversarial Boycott Reachability & Sharp Commitment-Resilience Threshold

Constructive reachability witnesses and the sharp `voteThreshold < nHon` dichotomy for block
commitment under synchronized malicious boycott (`malgorandBoycottState`) in the Algorand consensus
model (`arXiv:2508.19452`, Sections 3.4 and 4.4).

## Main results

- `mTr_restrict_of_avoid_boycott` and `mTr_hide_of_avoid_boycott`: lifting boycott-free `algLTS`
  executions into `restrictLTS` and `hideLTS`.
- `malgorand_boycott_can_commit_proposed_of_gt`: when `V < nHon` and `1 ≤ nMal`, proposed-block
  commitment remains reachable after synchronized `boycott` without committing an empty block.
- `malgorand_boycott_can_commit_empty`: when `1 ≤ nHon, 1 ≤ nMal, 0 < V < N`, empty-block
  commitment remains reachable after synchronized `boycott`.
- `malgorand_boycott_commit_proposed_iff` and `paper_four_node_boycott_dichotomy`: sharp threshold
  proving that proposed-block commitment survives boycott iff `V < nHon` (for `N = 4, V = 2`,
  iff `nMal ≤ 1`).
- `paper_one_malicious_boycott_can_commit_proposed` and
  `paper_two_malicious_boycott_can_commit_empty`: paper 4-node specializations.
-/

public section

namespace Papers.arxiv_2508_19452

section LiftingAndBuilders

/-- Complement of `InSyncSet` is closed under union of synchronization sets. -/
theorem not_inSyncSet_union {A : Type*} {L₁ L₂ : Set A} {μ : Label A}
    (h1 : ¬ μ.InSyncSet L₁) (h2 : ¬ μ.InSyncSet L₂) : ¬ μ.InSyncSet (L₁ ∪ L₂) := by
  cases μ with
  | tau => exact Label.not_inSyncSet_tau _
  | prob p => exact Label.not_inSyncSet_prob _ p
  | obs a =>
    intro h
    rcases (Label.inSyncSet_obs _ _).mp h with ha1 | ha2
    · exact h1 ((Label.inSyncSet_obs _ _).mpr ha1)
    · exact h2 ((Label.inSyncSet_obs _ _).mpr ha2)

/-- Complement of `InSyncSet` is antimonotone in the synchronization set. -/
theorem not_inSyncSet_of_subset {A : Type*} {L₁ L₂ : Set A} {μ : Label A}
    (hsub : L₁ ⊆ L₂) (h2 : ¬ μ.InSyncSet L₂) : ¬ μ.InSyncSet L₁ := by
  cases μ with
  | tau => exact Label.not_inSyncSet_tau _
  | prob p => exact Label.not_inSyncSet_prob _ p
  | obs a =>
    intro h
    exact h2 ((Label.inSyncSet_obs _ _).mpr (hsub ((Label.inSyncSet_obs _ _).mp h)))

/-- Any range-indexed synchronization set within `1 .. totalNodes` is a subset of `fullSyncSet`. -/
theorem globalSyncSet_subset_fullSyncSet (cfg : AlgorandParams) {l l' : ℕ}
    (hl : 1 ≤ l) (hl' : l' ≤ cfg.totalNodes) :
    globalSyncSet l l' ⊆ fullSyncSet cfg.totalNodes := by
  intro a ha
  rw [mem_fullSyncSet_iff]
  cases a with
  | receiveBlockProposal => exact receiveBlockProposal_mem_globalSyncSet _ _
  | sync => exact sync_mem_globalSyncSet _ _
  | commitProposedBlock => exact commitProposedBlock_mem_globalSyncSet _ _
  | commitEmptyBlock => exact commitEmptyBlock_mem_globalSyncSet _ _
  | propagate id b =>
    obtain ⟨h1, h2⟩ := propagate_mem_globalSyncSet_iff.mp ha
    exact propagate_mem_globalSyncSet_iff.mpr ⟨by omega, by omega⟩
  | computeBit => exact False.elim (computeBit_not_mem_globalSyncSet _ _ ha)
  | adjustBit => exact False.elim (adjustBit_not_mem_globalSyncSet _ _ ha)
  | selfVerify => exact False.elim (selfVerify_not_mem_globalSyncSet _ _ ha)
  | ask b => exact False.elim (ask_not_mem_globalSyncSet _ _ b ha)
  | reply k => exact False.elim (reply_not_mem_globalSyncSet _ _ k ha)
  | boycott => exact False.elim (boycott_not_mem_globalSyncSet _ _ ha)

/-- A label different from `.obs .boycott` does not belong to `boycottSet`. -/
theorem not_inSyncSet_boycottSet_of_ne {μ : Label AlgAct}
    (h : μ ≠ .obs .boycott) : ¬ μ.InSyncSet boycottSet := by
  cases μ with
  | tau => exact Label.not_inSyncSet_tau _
  | prob p => exact Label.not_inSyncSet_prob _ p
  | obs a =>
    intro hmem
    exact h (congrArg Label.obs (mem_boycottSet_iff.mp ((Label.inSyncSet_obs _ _).mp hmem)))

/-- Any label outside `fullSyncSet` is neither `commitProposedBlock` nor `commitEmptyBlock`. -/
theorem ne_commit_of_not_inSyncSet_full (cfg : AlgorandParams) {μ : Label AlgAct}
    (h : ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes)) :
    μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock :=
  ⟨fun hEq ↦ h (hEq ▸ (Label.inSyncSet_obs _ _).mpr (commitProposedBlock_mem_fullSyncSet _)),
   fun hEq ↦ h (hEq ▸ (Label.inSyncSet_obs _ _).mpr (commitEmptyBlock_mem_fullSyncSet _))⟩

/-- Any multi-step execution of `algLTS cfg` avoiding `boycott` lifts to
`restrictLTS (algLTS cfg) boycottSet`. -/
theorem mTr_restrict_of_avoid_boycott (cfg : AlgorandParams)
    {P Q : Proc AlgAct AlgConst} {μs : List (Label AlgAct)}
    (hm : (algLTS cfg).MTr P μs Q) (hnb : ∀ μ ∈ μs, μ ≠ .obs .boycott) :
    (restrictLTS (algLTS cfg) boycottSet).MTr P μs Q := by
  induction hm with
  | refl => exact .refl
  | stepL htr _ ih =>
    have h1 := hnb _ (List.mem_cons_self ..)
    exact .stepL
      ((restrictLTS_tr_iff (algLTS cfg) boycottSet).mpr
        ⟨not_inSyncSet_boycottSet_of_ne h1, htr⟩)
      (ih fun ν hν ↦ hnb ν (List.mem_cons_of_mem _ hν))

/-- Any multi-step execution of `algLTS cfg` avoiding `boycott` lifts to
`hideLTS (algLTS cfg) boycottSet`. -/
theorem mTr_hide_of_avoid_boycott (cfg : AlgorandParams)
    {P Q : Proc AlgAct AlgConst} {μs : List (Label AlgAct)}
    (hm : (algLTS cfg).MTr P μs Q) (hnb : ∀ μ ∈ μs, μ ≠ .obs .boycott) :
    (hideLTS (algLTS cfg) boycottSet).MTr P μs Q := by
  induction hm with
  | refl => exact .refl
  | @stepL s1 μ s2 μs' s3 htr _ ih =>
    have h1 := hnb μ (List.mem_cons_self ..)
    have hstep : (hideLTS (algLTS cfg) boycottSet).Tr s1 μ s2 := by
      by_cases hτ : μ = .tau
      · subst hτ
        exact (hideLTS_tr_tau_iff (algLTS cfg) boycottSet).mpr (Or.inl htr)
      · exact (hideLTS_tr_ne_tau_iff (algLTS cfg) boycottSet hτ).mpr
          ⟨not_inSyncSet_boycottSet_of_ne h1, htr⟩
    exact .stepL hstep (ih fun ν hν ↦ hnb ν (List.mem_cons_of_mem _ hν))

/-- Lifting unsynchronized multi-step transitions on both sides of `P ‖_L Q`. -/
theorem par_mTr_both {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {P P' Q Q' : Proc A Const} {μs₁ μs₂ : List (Label A)}
    (hm₁ : (Proc.lts defs).MTr P μs₁ P') (hu₁ : ∀ μ ∈ μs₁, ¬ μ.InSyncSet L)
    (hm₂ : (Proc.lts defs).MTr Q μs₂ Q') (hu₂ : ∀ μ ∈ μs₂, ¬ μ.InSyncSet L) :
    (Proc.lts defs).MTr (.par L P Q) (μs₁ ++ μs₂) (.par L P' Q') :=
  (par_mTr_left hm₁ hu₁).comp (Proc.lts defs) (par_mTr_right hm₂ hu₂)

/-- Applying a uniform unsynchronized multi-step transition across `bigPar L` while preserving an
arbitrary label predicate `Pred`. -/
theorem bigPar_mTr_all_map_pred {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {Pred : Label A → Prop} {f g : ℕ → Proc A Const} {n : ℕ}
    (hstep : ∀ i < n, ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L ∧ Pred μ) ∧
      (Proc.lts defs).MTr (f i) μs (g i)) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L ∧ Pred μ) ∧
      (Proc.lts defs).MTr
        (Proc.bigPar L ((List.range n).map f))
        μs
        (Proc.bigPar L ((List.range n).map g)) := by
  have hpref : ∀ k ≤ n, ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L ∧ Pred μ) ∧
      (Proc.lts defs).MTr
        (Proc.bigPar L ((List.range n).map f))
        μs
        (Proc.bigPar L ((List.range n).map fun i ↦ if i < k then g i else f i)) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], by simp, by simp⟩
    | succ k ih =>
      obtain ⟨μs₁, hu₁, hm₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨μs₂, hu₂, hm₂⟩ := hstep k hk
      let cur := (List.range n).map fun i ↦ if i < k then g i else f i
      have hk_len : k < cur.length := by
        simp only [cur, List.length_map, List.length_range]; exact hk
      have hcur_k : cur[k]'hk_len = f k := by simp [cur]
      rw [← hcur_k] at hm₂
      have hm_k := bigPar_mTr_of_node_mTr hk_len hm₂ (fun μ hμ ↦ (hu₂ μ hμ).1)
      have hset_eq : cur.set k (g k) =
          (List.range n).map fun i ↦ if i < k + 1 then g i else f i := by
        apply List.ext_getElem
        · simp [cur]
        · intro j hj1 hj2
          simp only [List.length_set, List.length_map, List.length_range, cur] at hj1 hj2
          by_cases hjk : j = k
          · subst hjk; simp [cur]
          · rw [List.getElem_set_ne (Ne.symm hjk)]
            simp only [cur, List.getElem_map, List.getElem_range]
            have : (j < k) ↔ (j < k + 1) := by omega
            simp [this]
      rw [hset_eq] at hm_k
      refine ⟨μs₁ ++ μs₂, ?_, hm₁.comp (Proc.lts defs) hm_k⟩
      intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · exact hu₁ μ h1
      · exact hu₂ μ h2
  obtain ⟨μs, hu, hm⟩ := hpref n le_rfl
  have heq : ((List.range n).map fun i ↦ if i < n then g i else f i) = (List.range n).map g := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  rw [heq] at hm
  exact ⟨μs, hu, hm⟩

/-- Honest nodes `0 .. k - 1` propagate bit `b` while all malicious nodes stay in behavioral state
`behM` (counting every honest broadcast on their local counters). -/
theorem par_hon_propagate_prefix (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) (behM : BehState)
    (step : SecondStep) (b : Bit) :
    ∀ k ≤ cfg.nHon, ∃ μs,
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock ∧
        μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1) ⟨.secondProp .honest step b, .idle 0 0⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨behM, .idle 0 0⟩)))
        μs
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              let cnt := if i < k then k - 1 else k
              let beh := if i < k then BehState.secondSync .honest step
                else BehState.secondProp .honest step b
              NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨behM, CtrState.idleForBit b k⟩))) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    have hfH : (fun i ↦
        let cnt := if i < 0 then 0 - 1 else 0
        let beh := if i < 0 then BehState.secondSync .honest step
          else BehState.secondProp .honest step b
        NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩) =
        (fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest step b, .idle 0 0⟩) := by
      funext i; cases b <;> simp
    have hfM : (fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
        ⟨behM, CtrState.idleForBit b 0⟩) =
        (fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1) ⟨behM, .idle 0 0⟩) := by
      funext j; cases b <;> simp
    rw [hfH, hfM]
    exact .refl
  | succ k ih =>
    obtain ⟨μs, hμs, hmtr⟩ := ih (Nat.le_of_succ_le hk)
    have ha : AlgAct.propagate (k + 1) b ∈ fullSyncSet cfg.totalNodes := by
      rw [mem_fullSyncSet_iff, propagate_mem_globalSyncSet_iff]
      rw [AlgorandParams.totalNodes_eq_add]; omega
    have hstep_k : (algLTS cfg).Tr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              let cnt := if i < k then k - 1 else k
              let beh := if i < k then BehState.secondSync .honest step
                else BehState.secondProp .honest step b
              NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨behM, CtrState.idleForBit b k⟩)))
        (.obs (.propagate (k + 1) b))
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              let cnt := if i < k + 1 then k + 1 - 1 else k + 1
              let beh := if i < k + 1 then BehState.secondSync .honest step
                else BehState.secondProp .honest step b
              NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1)
                ⟨behM, CtrState.idleForBit b (k + 1)⟩))) := by
      rw [algLTS_tr_iff]
      refine .parSync ha ?_ ?_
      · exact (Proc.lts_tr_iff _ _ _ _).mp <|
          bigPar_tr_sync_map hn ha fun i hi ↦ by
            rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
            have hnot : ¬ (Label.obs (.propagate (k + 1) b)).InSyncSet
                (localSyncSet cfg.totalNodes) :=
              Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
            by_cases hik : i = k
            · subst hik
              simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.add_sub_cancel]
              exact .parL hnot (.prefix _ _)
            · by_cases hilt : i < k
              · have hilt1 : i < k + 1 := by omega
                have hsub : k - 1 + 1 = k := by omega
                simp only [hilt, hilt1, ↓reduceIte, Nat.add_sub_cancel]
                cases b with
                | b0 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inl ⟨k + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [hsub]⟩)
                | b1 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inr (Or.inl ⟨k + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [hsub]⟩))
              · have hilt1 : ¬ (i < k + 1) := by omega
                simp only [hilt, hilt1, ↓reduceIte]
                cases b with
                | b0 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inl ⟨k + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩)
                | b1 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inr (Or.inl ⟨k + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩))
      · exact (Proc.lts_tr_iff _ _ _ _).mp <|
          bigPar_tr_sync_map hm (Or.inl ha) fun j hj ↦ by
            rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
            have hnot : ¬ (Label.obs (.propagate (k + 1) b)).InSyncSet
                (localSyncSet cfg.totalNodes) :=
              Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
            cases b with
            | b0 =>
              refine .parR hnot ?_
              simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
              exact (counter_tr_iff cfg).mpr (Or.inl ⟨k + 1, by omega,
                by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩)
            | b1 =>
              refine .parR hnot ?_
              simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
              exact (counter_tr_iff cfg).mpr (Or.inr (Or.inl ⟨k + 1, by omega,
                by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, rfl⟩))
    refine ⟨μs ++ [.obs (.propagate (k + 1) b)], ?_, hmtr.stepR (algLTS cfg) hstep_k⟩
    intro μ hμ
    rcases List.mem_append.mp hμ with h1 | h2
    · exact hμs μ h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨by simp, by simp, by simp⟩

/-- Phase 2 of two-phase broadcast: malicious nodes `0 .. k - 1` propagate `b`
(assuming `effectiveBit modeM b = b`) while honest nodes are at `secondSync` with `nHon - 1`. -/
private theorem par_both_propagate_mal_prefix (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) (modeM : NodeMode)
    (step : SecondStep) (b : Bit) (heff : effectiveBit modeM b = b) :
    ∀ k ≤ cfg.nMal, ∃ μs,
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock ∧
        μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1)
                ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.nHon - 1)⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1)
                ⟨.secondProp modeM step b, CtrState.idleForBit b cfg.nHon⟩)))
        μs
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1)
                ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.nHon - 1 + k)⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              let cnt := if j < k then cfg.nHon + k - 1 else cfg.nHon + k
              let beh := if j < k then BehState.secondSync modeM step
                else BehState.secondProp modeM step b
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨beh, CtrState.idleForBit b cnt⟩))) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    have hfM : (fun j ↦
        let cnt := if j < 0 then cfg.nHon + 0 - 1 else cfg.nHon + 0
        let beh := if j < 0 then BehState.secondSync modeM step
          else BehState.secondProp modeM step b
        NodeState.toProc cfg (j + cfg.nHon + 1) ⟨beh, CtrState.idleForBit b cnt⟩) =
        (fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
          ⟨.secondProp modeM step b, CtrState.idleForBit b cfg.nHon⟩) := by
      funext j; simp
    rw [hfM]
    exact .refl
  | succ k ih =>
    obtain ⟨μs, hμs, hmtr⟩ := ih (Nat.le_of_succ_le hk)
    have ha : AlgAct.propagate (k + cfg.nHon + 1) b ∈ fullSyncSet cfg.totalNodes := by
      rw [mem_fullSyncSet_iff, propagate_mem_globalSyncSet_iff]
      rw [AlgorandParams.totalNodes_eq_add]; omega
    have hstep_k : (algLTS cfg).Tr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1)
                ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.nHon - 1 + k)⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              let cnt := if j < k then cfg.nHon + k - 1 else cfg.nHon + k
              let beh := if j < k then BehState.secondSync modeM step
                else BehState.secondProp modeM step b
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨beh, CtrState.idleForBit b cnt⟩)))
        (.obs (.propagate (k + cfg.nHon + 1) b))
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1)
                ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.nHon - 1 + (k + 1))⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              let cnt := if j < k + 1 then cfg.nHon + (k + 1) - 1 else cfg.nHon + (k + 1)
              let beh := if j < k + 1 then BehState.secondSync modeM step
                else BehState.secondProp modeM step b
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨beh, CtrState.idleForBit b cnt⟩))) := by
      rw [algLTS_tr_iff]
      refine .parSync ha ?_ ?_
      · exact (Proc.lts_tr_iff _ _ _ _).mp <|
          bigPar_tr_sync_map hn ha fun i hi ↦ by
            rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
            have hnot : ¬ (Label.obs (.propagate (k + cfg.nHon + 1) b)).InSyncSet
                (localSyncSet cfg.totalNodes) :=
              Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
            have haddH : cfg.nHon - 1 + k + 1 = cfg.nHon - 1 + (k + 1) := by omega
            cases b with
            | b0 =>
              refine .parR hnot ?_
              simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
              exact (counter_tr_iff cfg).mpr (Or.inl ⟨k + cfg.nHon + 1, by omega,
                by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [haddH]⟩)
            | b1 =>
              refine .parR hnot ?_
              simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
              exact (counter_tr_iff cfg).mpr (Or.inr (Or.inl ⟨k + cfg.nHon + 1, by omega,
                by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [haddH]⟩))
      · exact (Proc.lts_tr_iff _ _ _ _).mp <|
          bigPar_tr_sync_map hm (Or.inl ha) fun j hj ↦ by
            rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
            have hnot : ¬ (Label.obs (.propagate (k + cfg.nHon + 1) b)).InSyncSet
                (localSyncSet cfg.totalNodes) :=
              Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
            by_cases hjk : j = k
            · subst hjk
              have hsub2 : cfg.nHon + (j + 1) - 1 = cfg.nHon + j := by omega
              simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, hsub2]
              refine .parL hnot ?_
              rw [BehState.toProc_secondProp, heff]
              exact .prefix _ _
            · by_cases hjlt : j < k
              · have hjlt1 : j < k + 1 := by omega
                have hsub : cfg.nHon + k - 1 + 1 = cfg.nHon + k := by omega
                have hsub2 : cfg.nHon + (k + 1) - 1 = cfg.nHon + k := by omega
                simp only [hjlt, hjlt1, ↓reduceIte, hsub2]
                cases b with
                | b0 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inl ⟨k + cfg.nHon + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [hsub]⟩)
                | b1 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inr (Or.inl ⟨k + cfg.nHon + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [hsub]⟩))
              · have hjlt1 : ¬ (j < k + 1) := by omega
                have hadd : cfg.nHon + k + 1 = cfg.nHon + (k + 1) := by omega
                simp only [hjlt, hjlt1, ↓reduceIte]
                cases b with
                | b0 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inl ⟨k + cfg.nHon + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [hadd]⟩)
                | b1 =>
                  refine .parR hnot ?_
                  simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
                  exact (counter_tr_iff cfg).mpr (Or.inr (Or.inl ⟨k + cfg.nHon + 1, by omega,
                    by rw [AlgorandParams.totalNodes_eq_add]; omega, by omega, rfl, by rw [hadd]⟩))
    refine ⟨μs ++ [.obs (.propagate (k + cfg.nHon + 1) b)], ?_, hmtr.stepR (algLTS cfg) hstep_k⟩
    intro μ hμ
    rcases List.mem_append.mp hμ with h1 | h2
    · exact hμs μ h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨by simp, by simp, by simp⟩

/-- Complete two-phase broadcast across all `nHon + nMal` nodes when `effectiveBit modeM b = b`:
every node moves from `secondProp _ step b (0, 0)` to `secondSync _ step` with `totalNodes - 1`
votes for bit `b`, avoiding commits and `boycott`. -/
theorem par_two_phase_propagate (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) (modeM : NodeMode)
    (step : SecondStep) (b : Bit) (heff : effectiveBit modeM b = b) :
    ∃ μs,
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock ∧
        μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1) ⟨.secondProp .honest step b, .idle 0 0⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.secondProp modeM step b, .idle 0 0⟩)))
        μs
        (.par (fullSyncSet cfg.totalNodes)
          (Proc.bigPar (fullSyncSet cfg.totalNodes)
            ((List.range cfg.nHon).map fun i ↦
              NodeState.toProc cfg (i + 1)
                ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.totalNodes - 1)⟩))
          (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
            ((List.range cfg.nMal).map fun j ↦
              NodeState.toProc cfg (j + cfg.nHon + 1)
                ⟨.secondSync modeM step, CtrState.idleForBit b (cfg.totalNodes - 1)⟩))) := by
  obtain ⟨μs₁, hμs₁, hm₁⟩ :=
    par_hon_propagate_prefix cfg hn hm (.secondProp modeM step b) step b cfg.nHon le_rfl
  obtain ⟨μs₂, hμs₂, hm₂⟩ :=
    par_both_propagate_mal_prefix cfg hn hm modeM step b heff cfg.nMal le_rfl
  have hmid : ((List.range cfg.nHon).map fun i ↦
      let cnt := if i < cfg.nHon then cfg.nHon - 1 else cfg.nHon
      let beh := if i < cfg.nHon then BehState.secondSync .honest step
        else BehState.secondProp .honest step b
      NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩) =
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1)
          ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.nHon - 1)⟩) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  have hendH : ((List.range cfg.nHon).map fun i ↦
      NodeState.toProc cfg (i + 1)
        ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.nHon - 1 + cfg.nMal)⟩) =
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1)
          ⟨.secondSync .honest step, CtrState.idleForBit b (cfg.totalNodes - 1)⟩) := by
    have hcnt : cfg.nHon - 1 + cfg.nMal = cfg.totalNodes - 1 := by
      rw [AlgorandParams.totalNodes_eq_add]; omega
    simp [hcnt]
  have hendM : ((List.range cfg.nMal).map fun j ↦
      let cnt := if j < cfg.nMal then cfg.nHon + cfg.nMal - 1 else cfg.nHon + cfg.nMal
      let beh := if j < cfg.nMal then BehState.secondSync modeM step
        else BehState.secondProp modeM step b
      NodeState.toProc cfg (j + cfg.nHon + 1) ⟨beh, CtrState.idleForBit b cnt⟩) =
      ((List.range cfg.nMal).map fun j ↦
        NodeState.toProc cfg (j + cfg.nHon + 1)
          ⟨.secondSync modeM step, CtrState.idleForBit b (cfg.totalNodes - 1)⟩) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1, AlgorandParams.totalNodes_eq_add]
  rw [hmid] at hm₁
  rw [hendH, hendM] at hm₂
  refine ⟨μs₁ ++ μs₂, ?_, hm₁.comp (algLTS cfg) hm₂⟩
  intro μ hμ
  rcases List.mem_append.mp hμ with h1 | h2
  · exact hμs₁ μ h1
  · exact hμs₂ μ h2

end LiftingAndBuilders

section BoycottReachabilityAndThreshold

/-- **Proposed-Block Survival under Boycott (`V < nHon`)**:
whenever `cfg.voteThreshold < cfg.nHon` and `1 ≤ cfg.nMal`, `malgorandBoycottState cfg` can still
reach `commitProposedBlock` without committing an empty block or executing `boycott`. -/
theorem malgorand_boycott_can_commit_proposed_of_gt (cfg : AlgorandParams)
    (hm : 1 ≤ cfg.nMal) (hV : cfg.voteThreshold < cfg.nHon) :
    ∃ μs Q, (algLTS cfg).MTr (malgorandBoycottState cfg) μs Q ∧
      (∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock ∧ μ ≠ .obs .boycott) ∧
      Label.obs .commitProposedBlock ∈ μs := by
  have hn : 1 ≤ cfg.nHon := by omega
  obtain ⟨μs₁, hu₁, hm₁⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (Pred := fun μ ↦ μ ≠ .obs .boycott) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sInit .b0, .idle 0 0⟩)
    (fun i _ ↦ node_mTr_prime_to_prop cfg .honest (i + 1) 0 0 .b0)
  obtain ⟨μs₂, hu₂, hm₂⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .boycott, .idle 0 0⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.secondSync .boycott .sInit, .idle 0 0⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_prime_to_sync_out cfg .boycott (j + cfg.nHon + 1) 0 0
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  obtain ⟨μs₃, hμs₃, hm₃⟩ :=
    par_hon_propagate_prefix cfg hn hm (.secondSync .boycott .sInit) .sInit .b0 cfg.nHon le_rfl
  have hsimpl : ((List.range cfg.nHon).map fun i ↦
      let cnt := if i < cfg.nHon then cfg.nHon - 1 else cfg.nHon
      let beh := if i < cfg.nHon then BehState.secondSync .honest .sInit
        else BehState.secondProp .honest .sInit .b0
      NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit .b0 cnt⟩) =
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sInit, .idle (cfg.nHon - 1) 0⟩) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  have hsimplM : ((List.range cfg.nMal).map fun j ↦
      NodeState.toProc cfg (j + cfg.nHon + 1)
        ⟨.secondSync .boycott .sInit, CtrState.idleForBit .b0 cfg.nHon⟩) =
      ((List.range cfg.nMal).map fun j ↦
        NodeState.toProc cfg (j + cfg.nHon + 1)
          ⟨.secondSync .boycott .sInit, .idle cfg.nHon 0⟩) := by
    simp
  rw [hsimpl, hsimplM] at hm₃
  have hsync : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sInit, .idle (cfg.nHon - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.secondSync .boycott .sInit, .idle cfg.nHon 0⟩)))
      (.obs .sync)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle (cfg.nHon - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.third .boycott .sZero, .idle cfg.nHon 0⟩))) := by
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
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle (cfg.nHon - 1) 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.commitProposed .honest, .idle (cfg.nHon - 1) 0⟩)
    (fun i _ ↦ node_mTr_thirdZero_to_commit cfg .honest (i + 1) (cfg.nHon - 1) 0
      (by rw [AlgorandParams.totalNodes_eq_add]; omega) (by omega))
  obtain ⟨μs₅, hu₅, hm₅⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.third .boycott .sZero, .idle cfg.nHon 0⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.commitProposed .boycott, .idle cfg.nHon 0⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_thirdZero_to_commit cfg .boycott (j + cfg.nHon + 1) cfg.nHon 0
        (by rw [AlgorandParams.totalNodes_eq_add]; omega) (by omega)
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  have hcp : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.commitProposed .honest, .idle (cfg.nHon - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.commitProposed .boycott, .idle cfg.nHon 0⟩)))
      (.obs .commitProposedBlock)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.start false, .idle (cfg.nHon - 1) 0⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.start true, .idle cfg.nHon 0⟩))) := by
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
  have hfin := (hmid.comp (algLTS cfg) hp45).stepR (algLTS cfg) hcp
  refine ⟨_, _, hfin, ?_, by simp⟩
  intro μ hμ
  simp only [List.mem_append, List.mem_singleton] at hμ
  rcases hμ with ((((h | h) | h) | rfl) | (h | h)) | rfl
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₁ μ h).1).2, (hu₁ μ h).2⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₂ μ h).2.1).2, (hu₂ μ h).2.2⟩
  · exact ⟨(hμs₃ μ h).2.1, (hμs₃ μ h).2.2⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₄ μ h).1).2, (hu₄ μ h).2⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₅ μ h).2.1).2, (hu₅ μ h).2.2⟩
  · exact ⟨by simp, by simp⟩

/-- **Empty-Block Commit Reachability under Boycott** (`main.tex:1280-1287, 2178-2180`):
for any configuration with `1 ≤ cfg.nHon`, `1 ≤ cfg.nMal`, `0 < cfg.voteThreshold < cfg.totalNodes`,
`malgorandBoycottState cfg` can commit an empty block (`commitEmptyBlock`) without executing
`boycott` or `commitProposedBlock`. -/
theorem malgorand_boycott_can_commit_empty (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal)
    (hVpos : 0 < cfg.voteThreshold) (hVlt : cfg.voteThreshold < cfg.totalNodes) :
    ∃ μs Q, (algLTS cfg).MTr (malgorandBoycottState cfg) μs Q ∧
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .boycott) ∧
      Label.obs .commitEmptyBlock ∈ μs := by
  obtain ⟨μs₁, hu₁, hm₁⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (Pred := fun μ ↦ μ ≠ .obs .boycott) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sInit .b1, .idle 0 0⟩)
    (fun i _ ↦ node_mTr_prime_to_prop cfg .honest (i + 1) 0 0 .b1)
  obtain ⟨μs₂, hu₂, hm₂⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1) ⟨.prime .boycott, .idle 0 0⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.secondProp .boycott .sInit .b1, .idle 0 0⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_prime_to_prop cfg .boycott (j + cfg.nHon + 1) 0 0 .b1
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  obtain ⟨μs₃, hμs₃, hm₃⟩ := par_two_phase_propagate cfg hn hm .boycott .sInit .b1 rfl
  simp only [CtrState.idleForBit_b1] at hm₃
  have hsync₁ : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1)
              ⟨.secondSync .honest .sInit, .idle 0 (cfg.totalNodes - 1)⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.secondSync .boycott .sInit, .idle 0 (cfg.totalNodes - 1)⟩)))
      (.obs .sync)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle 0 (cfg.totalNodes - 1)⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.third .boycott .sZero, .idle 0 (cfg.totalNodes - 1)⟩))) := by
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
      ⟨.third .honest .sZero, .idle 0 (cfg.totalNodes - 1)⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sZero .b1, .idle 0 0⟩)
    (fun i _ ↦ node_mTr_thirdZero_to_secondZeroProp1 cfg .honest (i + 1) 0 (cfg.totalNodes - 1)
      (Nat.zero_le _) (by omega) (Nat.sub_le _ _) (by omega))
  obtain ⟨μs₅, hu₅, hm₅⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.third .boycott .sZero, .idle 0 (cfg.totalNodes - 1)⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.secondProp .boycott .sZero .b1, .idle 0 0⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_thirdZero_to_secondZeroProp1 cfg .boycott (j + cfg.nHon + 1)
        0 (cfg.totalNodes - 1) (Nat.zero_le _) (by omega) (Nat.sub_le _ _) (by omega)
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  obtain ⟨μs₆, hμs₆, hm₆⟩ := par_two_phase_propagate cfg hn hm .boycott .sZero .b1 rfl
  simp only [CtrState.idleForBit_b1] at hm₆
  have hsync₂ : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1)
              ⟨.secondSync .honest .sZero, .idle 0 (cfg.totalNodes - 1)⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.secondSync .boycott .sZero, .idle 0 (cfg.totalNodes - 1)⟩)))
      (.obs .sync)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.third .honest .sOne, .idle 0 (cfg.totalNodes - 1)⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.third .boycott .sOne, .idle 0 (cfg.totalNodes - 1)⟩))) := by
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
  obtain ⟨μs₇, hu₇, hm₇⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (Pred := fun μ ↦ μ ≠ .obs .boycott) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1)
      ⟨.third .honest .sOne, .idle 0 (cfg.totalNodes - 1)⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1)
      ⟨.commitEmpty .honest, .idle 0 (cfg.totalNodes - 1)⟩)
    (fun i _ ↦ node_mTr_thirdOne_to_commit cfg .honest (i + 1) 0 (cfg.totalNodes - 1)
      (Nat.sub_le _ _) (by omega))
  obtain ⟨μs₈, hu₈, hm₈⟩ := bigPar_mTr_all_map_pred (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes ∪ boycottSet)
    (Pred := fun μ ↦ ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott)
    (n := cfg.nMal)
    (f := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.third .boycott .sOne, .idle 0 (cfg.totalNodes - 1)⟩)
    (g := fun j ↦ NodeState.toProc cfg (j + cfg.nHon + 1)
      ⟨.commitEmpty .boycott, .idle 0 (cfg.totalNodes - 1)⟩)
    (fun j _ ↦ by
      obtain ⟨μs, hu, h⟩ := node_mTr_thirdOne_to_commit cfg .boycott (j + cfg.nHon + 1)
        0 (cfg.totalNodes - 1) (Nat.sub_le _ _) (by omega)
      exact ⟨μs, fun μ hμ ↦ ⟨not_inSyncSet_union (hu μ hμ).1
        (not_inSyncSet_boycottSet_of_ne (hu μ hμ).2), hu μ hμ⟩, h⟩)
  have hce : (algLTS cfg).Tr
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.commitEmpty .honest, .idle 0 (cfg.totalNodes - 1)⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.commitEmpty .boycott, .idle 0 (cfg.totalNodes - 1)⟩)))
      (.obs .commitEmptyBlock)
      (.par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.start false, .idle 0 (cfg.totalNodes - 1)⟩))
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet)
          ((List.range cfg.nMal).map fun j ↦
            NodeState.toProc cfg (j + cfg.nHon + 1)
              ⟨.start true, .idle 0 (cfg.totalNodes - 1)⟩))) := by
    rw [algLTS_tr_iff]
    refine .parSync (commitEmptyBlock_mem_fullSyncSet _) ?_ ?_
    · exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hn (commitEmptyBlock_mem_fullSyncSet _) fun i _ ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_obs (commitEmptyBlock_not_mem_localSyncSet _))
            (.prefix _ _)
    · exact (Proc.lts_tr_iff _ _ _ _).mp <|
        bigPar_tr_sync_map hm (Or.inl (commitEmptyBlock_mem_fullSyncSet _)) fun j _ ↦ by
          rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
          exact .parL (Label.not_inSyncSet_obs (commitEmptyBlock_not_mem_localSyncSet _))
            (.prefix _ _)
  have hp12 := par_mTr_both hm₁ (fun μ hμ ↦ (hu₁ μ hμ).1) hm₂ (fun μ hμ ↦ (hu₂ μ hμ).2.1)
  have hp45 := par_mTr_both hm₄ (fun μ hμ ↦ (hu₄ μ hμ).1) hm₅ (fun μ hμ ↦ (hu₅ μ hμ).2.1)
  have hp78 := par_mTr_both hm₇ (fun μ hμ ↦ (hu₇ μ hμ).1) hm₈ (fun μ hμ ↦ (hu₈ μ hμ).2.1)
  have hpart1 := (hp12.comp (algLTS cfg) hm₃).stepR (algLTS cfg) hsync₁
  have hpart2 := ((hpart1.comp (algLTS cfg) hp45).comp (algLTS cfg) hm₆).stepR (algLTS cfg) hsync₂
  have hfin := (hpart2.comp (algLTS cfg) hp78).stepR (algLTS cfg) hce
  refine ⟨_, _, hfin, ?_, by simp⟩
  intro μ hμ
  simp only [List.mem_append, List.mem_singleton] at hμ
  rcases hμ with (((((((h | h) | h) | rfl) | (h | h)) | h) | rfl) | (h | h)) | rfl
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₁ μ h).1).1, (hu₁ μ h).2⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₂ μ h).2.1).1, (hu₂ μ h).2.2⟩
  · exact ⟨(hμs₃ μ h).1, (hμs₃ μ h).2.2⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₄ μ h).1).1, (hu₄ μ h).2⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₅ μ h).2.1).1, (hu₅ μ h).2.2⟩
  · exact ⟨(hμs₆ μ h).1, (hμs₆ μ h).2.2⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₇ μ h).1).1, (hu₇ μ h).2⟩
  · exact ⟨(ne_commit_of_not_inSyncSet_full cfg (hu₈ μ h).2.1).1, (hu₈ μ h).2.2⟩
  · exact ⟨by simp, by simp⟩

/-- **Sharp Block-Commitment Resilience Threshold under Boycott**:
for any configuration with `1 ≤ cfg.nHon` and `1 ≤ cfg.nMal`, proposed-block commitment
(`commitProposedBlock`) remains reachable in `hideLTS (algLTS cfg) boycottSet` after a synchronized
malicious `boycott` without first committing an empty block **if and only if**
`cfg.voteThreshold < cfg.nHon`. -/
theorem malgorand_boycott_commit_proposed_iff (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal) :
    (∃ μs Q, (hideLTS (algLTS cfg) boycottSet).MTr (malgorandBoycottState cfg) μs Q ∧
        (∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock) ∧ Label.obs .commitProposedBlock ∈ μs) ↔
      cfg.voteThreshold < cfg.nHon := by
  constructor
  · rintro ⟨μs, Q, hmtr, hav, hmem⟩
    by_contra hle
    exact malgorand_boycott_blocks_proposed_block cfg hn hm (Nat.le_of_not_lt hle) hmtr hav hmem
  · intro hV
    obtain ⟨μs, Q, hmtr, hav, hmem⟩ := malgorand_boycott_can_commit_proposed_of_gt cfg hm hV
    exact ⟨μs, Q, mTr_hide_of_avoid_boycott cfg hmtr (fun μ hμ ↦ (hav μ hμ).2),
      fun μ hμ ↦ (hav μ hμ).1, hmem⟩

/-- **Sharp 4-Node Resilience Dichotomy (`N = 4, V = 2`)**:
in any 4-node configuration (`n + m = 4`, `n ≥ 1`, `m ≥ 1`, `V = 2`), proposed-block commitment
survives a malicious boycott prior to empty-block commitment if and only if `m ≤ 1` (i.e., `n = 3,
m = 1` survives whereas `n = 2, m = 2` is blocked). -/
theorem paper_four_node_boycott_dichotomy (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : 1 ≤ cfg.nMal)
    (hN : cfg.totalNodes = 4) (hV : cfg.voteThreshold = 2) :
    (∃ μs Q, (hideLTS (algLTS cfg) boycottSet).MTr (malgorandBoycottState cfg) μs Q ∧
        (∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock) ∧ Label.obs .commitProposedBlock ∈ μs) ↔
      cfg.nMal ≤ 1 := by
  rw [malgorand_boycott_commit_proposed_iff cfg hn hm]
  rw [AlgorandParams.totalNodes_eq_add] at hN
  omega

/-- Paper 4-node configuration (`n = 3, m = 1, V = 2`): proposed-block commitment survives
synchronized malicious `boycott`. -/
theorem paper_one_malicious_boycott_can_commit_proposed :
    ∃ μs Q, (hideLTS (algLTS paperOneMaliciousParams) boycottSet).MTr
        (malgorandBoycottState paperOneMaliciousParams) μs Q ∧
      (∀ μ ∈ μs, μ ≠ .obs .commitEmptyBlock) ∧ Label.obs .commitProposedBlock ∈ μs :=
  (malgorand_boycott_commit_proposed_iff paperOneMaliciousParams (by simp) (by simp)).mpr (by simp)

/-- Paper 4-node configuration (`n = 2, m = 2, V = 2`): empty-block commitment remains reachable
after synchronized malicious `boycott` (`main.tex:2178-2180`). -/
theorem paper_two_malicious_boycott_can_commit_empty :
    ∃ μs Q, (hideLTS (algLTS paperTwoMaliciousParams) boycottSet).MTr
        (malgorandBoycottState paperTwoMaliciousParams) μs Q ∧
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock) ∧ Label.obs .commitEmptyBlock ∈ μs := by
  obtain ⟨μs, Q, hmtr, hav, hmem⟩ := malgorand_boycott_can_commit_empty paperTwoMaliciousParams
    (by simp) (by simp) (by simp) (by simp [AlgorandParams.totalNodes_eq_add])
  exact ⟨μs, Q, mTr_hide_of_avoid_boycott paperTwoMaliciousParams hmtr (fun μ hμ ↦ (hav μ hμ).2),
    fun μ hμ ↦ (hav μ hμ).1, hmem⟩

end BoycottReachabilityAndThreshold

end Papers.arxiv_2508_19452
