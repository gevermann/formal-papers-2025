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

public import Papers.arxiv_2508_19452.NodeSemantics

import Mathlib.Data.List.Forall2

/-!
# Honest Protocol Properties, Safety & Zero-Malicious BSNNI (`sec:model_honest`, `sec:cadp`)

Verification of the honest-node Algorand BBA* model (`sec:model_honest`, `main.tex:1277-1279,
1394-1526`), protocol safety across both honest and malicious configurations (`main.tex:1068-1070,
1281`), and the zero-malicious-node BSNNI equivalence claim (`sec:cadp`, `main.tex:2193-2205`).

## Main results

- `algorand_no_conflicting_commit` and `malgorand_no_conflicting_commit`: commit mutual exclusion
  (no reachable state ever enables both `commitProposedBlock` and `commitEmptyBlock`).
- `algorand_can_commit_proposed` and `algorand_can_commit_empty`: concrete complete-round
  reachability of both proposed-block and empty-block commits whenever `voteThreshold < nHon`
  (specialized to `n = 4, V = 2` in `paper_honest_can_commit_proposed` and
  `paper_honest_can_commit_empty`).
- `malgorand_zero_malicious_branchingBSNNI` and `malgorand_zero_malicious_weakBSNNI` (specialized
  to `n = 4, m = 0, V = 2` in `paper_zero_malicious_branchingBSNNI` and
  `paper_zero_malicious_weakBSNNI`): with zero malicious nodes, both `BRANCHING_BSNNI` and
  `WEAK_BSNNI` pass (`main.tex:2193-2205`).
-/

public section

namespace Papers.arxiv_2508_19452

section ProtocolSafety

/-- Reachable states of `algorandProc cfg` satisfy `HonestListInv` for some shared `RoundPhase`. -/
theorem algorand_reachable_inv (cfg : AlgorandParams) (hn : 1 ≤ cfg.nHon)
    {P : Proc AlgAct AlgConst} (hreach : Reachable (algLTS cfg) (algorandProc cfg) P) :
    ∃ phase ps, P = Proc.bigPar (fullSyncSet cfg.totalNodes) ps ∧ HonestListInv cfg phase ps := by
  obtain ⟨μs, hm⟩ := (reachable_iff _ _ _).mp hreach
  clear hreach
  have hinit : ∃ phase ps, algorandProc cfg = Proc.bigPar (fullSyncSet cfg.totalNodes) ps ∧
      HonestListInv cfg phase ps :=
    ⟨.beforeReceive, honestNodes cfg, rfl, honestListInv_init cfg⟩
  generalize algorandProc cfg = Q at hm hinit
  induction hm with
  | refl => exact hinit
  | stepL htr _ ih =>
    obtain ⟨phase, ps, rfl, hinv⟩ := hinit
    obtain ⟨phase', ps', rfl, hinv', _, _, _, _, _, _⟩ :=
      honestListInv_step cfg hn hinv ((algLTS_tr_iff cfg _ _ _).mp htr)
    exact ih ⟨phase', ps', rfl, hinv'⟩

/-- **Honest Protocol Safety (No Conflicting Block Commits)** (`main.tex:1068-1070, 1281`):
no state reachable from `algorandProc cfg` can simultaneously enable both `commitProposedBlock`
and `commitEmptyBlock`. -/
theorem algorand_no_conflicting_commit (cfg : AlgorandParams) (hn : 1 ≤ cfg.nHon)
    {P Q₁ Q₂ : Proc AlgAct AlgConst}
    (hreach : Reachable (algLTS cfg) (algorandProc cfg) P)
    (hcp : (algLTS cfg).Tr P (.obs .commitProposedBlock) Q₁)
    (hce : (algLTS cfg).Tr P (.obs .commitEmptyBlock) Q₂) : False := by
  obtain ⟨phase, ps, rfl, hinv⟩ := algorand_reachable_inv cfg hn hreach
  obtain ⟨_, _, _, _, _, _, _, hph_zero, _, _⟩ :=
    honestListInv_step cfg hn hinv ((algLTS_tr_iff cfg _ _ _).mp hcp)
  obtain ⟨_, _, _, _, _, _, _, _, hph_one, _⟩ :=
    honestListInv_step cfg hn hinv ((algLTS_tr_iff cfg _ _ _).mp hce)
  have h0 : phase = .inZero := (hph_zero rfl).1
  have h1 : phase = .inOne := (hph_one rfl).1
  rw [h0] at h1
  cases h1

/-- Global phase invariant for `malgorandProc cfg` (for any `nHon, nMal` with `1 ≤ nHon + nMal`). -/
def MalgorandPhaseInv (cfg : AlgorandParams) (phase : RoundPhase)
    (P : Proc AlgAct AlgConst) : Prop :=
  if cfg.nMal = 0 then
    ∃ ps, P = Proc.bigPar (fullSyncSet cfg.totalNodes) ps ∧ HonestListInv cfg phase ps
  else if cfg.nHon = 0 then
    ∃ qs, P = Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) qs ∧ MalListInv cfg phase qs
  else
    ∃ ps qs,
      P = .par (fullSyncSet cfg.totalNodes)
        (Proc.bigPar (fullSyncSet cfg.totalNodes) ps)
        (Proc.bigPar (fullSyncSet cfg.totalNodes ∪ boycottSet) qs) ∧
      HonestListInv cfg phase ps ∧ MalListInv cfg phase qs

/-- The initial state `malgorandProc cfg` satisfies `MalgorandPhaseInv cfg .beforeReceive`. -/
theorem malgorandPhaseInv_init (cfg : AlgorandParams) :
    MalgorandPhaseInv cfg .beforeReceive (malgorandProc cfg) := by
  unfold MalgorandPhaseInv
  split_ifs with hm0 hn0
  · exact ⟨honestNodes cfg,
      (malgorandProc_eq_algorand cfg hm0).trans (algorandProc_eq_bigPar cfg),
      honestListInv_init cfg⟩
  · exact ⟨maliciousNodes cfg, malgorandProc_eq_malicious cfg hn0 hm0, malListInv_init cfg⟩
  · exact ⟨honestNodes cfg, maliciousNodes cfg, malgorandProc_eq_par cfg hn0 hm0,
      honestListInv_init cfg, malListInv_init cfg⟩

/-- Single-step preservation of `MalgorandPhaseInv` under `algLTS cfg`. -/
theorem malgorandPhaseInv_step (cfg : AlgorandParams) (htot : 1 ≤ cfg.totalNodes)
    {phase : RoundPhase} {P Q : Proc AlgAct AlgConst} {μ : Label AlgAct}
    (hinv : MalgorandPhaseInv cfg phase P) (htr : (algLTS cfg).Tr P μ Q) :
    ∃ phase', MalgorandPhaseInv cfg phase' Q ∧
      (μ = .obs .commitProposedBlock → phase = .inZero) ∧
      (μ = .obs .commitEmptyBlock → phase = .inOne) := by
  have htr' := (algLTS_tr_iff cfg _ _ _).mp htr
  unfold MalgorandPhaseInv at hinv ⊢
  split_ifs at hinv ⊢ with hm0 hn0
  · obtain ⟨ps, rfl, hps⟩ := hinv
    have hn : 1 ≤ cfg.nHon := by rw [AlgorandParams.totalNodes_eq_add] at htot; omega
    obtain ⟨phase', ps', rfl, hps', _, _, _, hcp, hce, _⟩ := honestListInv_step cfg hn hps htr'
    exact ⟨phase', ⟨ps', rfl, hps'⟩, fun h ↦ (hcp h).1, fun h ↦ (hce h).1⟩
  · obtain ⟨qs, rfl, hqs⟩ := hinv
    have hm : 1 ≤ cfg.nMal := by omega
    obtain ⟨phase', qs', rfl, hqs', _, _, hcp, hce, _⟩ := malListInv_step cfg hm hqs htr'
    exact ⟨phase', ⟨qs', rfl, hqs'⟩, fun h ↦ (hcp h).1, fun h ↦ (hce h).1⟩
  · obtain ⟨ps, qs, rfl, hps, hqs⟩ := hinv
    have hn : 1 ≤ cfg.nHon := by omega
    have hm : 1 ≤ cfg.nMal := by omega
    cases htr' with
    | parL hnot hL =>
      obtain ⟨phase', ps', rfl, hps', _, _, _, _, _, hsame⟩ := honestListInv_step cfg hn hps hL
      have hne_rec : μ ≠ .obs .receiveBlockProposal := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (receiveBlockProposal_mem_fullSyncSet _))
      have hne_sync : μ ≠ .obs .sync := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (sync_mem_fullSyncSet _))
      have hne_cp : μ ≠ .obs .commitProposedBlock := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (commitProposedBlock_mem_fullSyncSet _))
      have hne_ce : μ ≠ .obs .commitEmptyBlock := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (commitEmptyBlock_mem_fullSyncSet _))
      have hph_eq : phase' = phase := hsame hne_rec hne_sync hne_cp hne_ce
      exact ⟨phase, ⟨ps', qs, rfl, hph_eq ▸ hps', hqs⟩,
        fun h ↦ False.elim (hne_cp h), fun h ↦ False.elim (hne_ce h)⟩
    | parR hnot hR =>
      obtain ⟨phase', qs', rfl, hqs', _, _, _, _, hsame⟩ := malListInv_step cfg hm hqs hR
      have hne_rec : μ ≠ .obs .receiveBlockProposal := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (receiveBlockProposal_mem_fullSyncSet _))
      have hne_sync : μ ≠ .obs .sync := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (sync_mem_fullSyncSet _))
      have hne_cp : μ ≠ .obs .commitProposedBlock := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (commitProposedBlock_mem_fullSyncSet _))
      have hne_ce : μ ≠ .obs .commitEmptyBlock := fun h ↦
        hnot (h ▸ (Label.inSyncSet_obs _ _).mpr (commitEmptyBlock_mem_fullSyncSet _))
      have hph_eq : phase' = phase := hsame hne_rec hne_sync hne_cp hne_ce
      exact ⟨phase, ⟨ps, qs', rfl, hps, hph_eq ▸ hqs'⟩,
        fun h ↦ False.elim (hne_cp h), fun h ↦ False.elim (hne_ce h)⟩
    | @parSync _ _ _ _ _ a ha hL hR =>
      obtain ⟨phaseL, ps', rfl, hps', _, hrecL, hsyncL, hcpL, hceL, hsameL⟩ :=
        honestListInv_step cfg hn hps hL
      obtain ⟨phaseR, qs', rfl, hqs', hrecR, hsyncR, hcpR, hceR, hsameR⟩ :=
        malListInv_step cfg hm hqs hR
      have hph_eq : phaseR = phaseL := by
        by_cases h1 : a = .receiveBlockProposal
        · subst h1; rw [(hrecR rfl).2, (hrecL rfl).2]
        · by_cases h2 : a = .sync
          · subst h2; rw [(hsyncR rfl).2, (hsyncL rfl).2]
          · by_cases h3 : a = .commitProposedBlock
            · subst h3; rw [(hcpR rfl).2, (hcpL rfl).2]
            · by_cases h4 : a = .commitEmptyBlock
              · subst h4; rw [(hceR rfl).2, (hceL rfl).2]
              · have e1 : Label.obs a ≠ .obs .receiveBlockProposal := fun h ↦ h1 (Label.obs.inj h)
                have e2 : Label.obs a ≠ .obs .sync := fun h ↦ h2 (Label.obs.inj h)
                have e3 : Label.obs a ≠ .obs .commitProposedBlock := fun h ↦ h3 (Label.obs.inj h)
                have e4 : Label.obs a ≠ .obs .commitEmptyBlock := fun h ↦ h4 (Label.obs.inj h)
                rw [hsameR e1 e2 e3 e4, hsameL e1 e2 e3 e4]
      exact ⟨phaseL, ⟨ps', qs', rfl, hps', hph_eq ▸ hqs'⟩,
        fun h ↦ (hcpL h).1, fun h ↦ (hceL h).1⟩

/-- Every state reachable from `malgorandProc cfg` satisfies `MalgorandPhaseInv` for some shared
`RoundPhase`. -/
theorem malgorand_reachable_phaseInv (cfg : AlgorandParams) (htot : 1 ≤ cfg.totalNodes)
    {P : Proc AlgAct AlgConst} (hreach : Reachable (algLTS cfg) (malgorandProc cfg) P) :
    ∃ phase, MalgorandPhaseInv cfg phase P := by
  obtain ⟨μs, hm⟩ := (reachable_iff _ _ _).mp hreach
  clear hreach
  have hinit : ∃ phase, MalgorandPhaseInv cfg phase (malgorandProc cfg) :=
    ⟨.beforeReceive, malgorandPhaseInv_init cfg⟩
  generalize malgorandProc cfg = Q at hm hinit
  induction hm with
  | refl => exact hinit
  | stepL htr _ ih =>
    obtain ⟨phase, hinv⟩ := hinit
    obtain ⟨phase', hinv', _, _⟩ := malgorandPhaseInv_step cfg htot hinv htr
    exact ih ⟨phase', hinv'⟩

/-- **Protocol Safety with Malicious Nodes (No Conflicting Block Commits)** (`main.tex:1281`):
even in the presence of arbitrary malicious nodes, no reachable state of `malgorandProc cfg` can
simultaneously enable both `commitProposedBlock` and `commitEmptyBlock`. -/
theorem malgorand_no_conflicting_commit (cfg : AlgorandParams) (htot : 1 ≤ cfg.totalNodes)
    {P Q₁ Q₂ : Proc AlgAct AlgConst}
    (hreach : Reachable (algLTS cfg) (malgorandProc cfg) P)
    (hcp : (algLTS cfg).Tr P (.obs .commitProposedBlock) Q₁)
    (hce : (algLTS cfg).Tr P (.obs .commitEmptyBlock) Q₂) : False := by
  obtain ⟨phase, hinv⟩ := malgorand_reachable_phaseInv cfg htot hreach
  obtain ⟨_, _, hph0, _⟩ := malgorandPhaseInv_step cfg htot hinv hcp
  obtain ⟨_, _, _, hph1⟩ := malgorandPhaseInv_step cfg htot hinv hce
  have h0 : phase = .inZero := hph0 rfl
  have h1 : phase = .inOne := hph1 rfl
  rw [h0] at h1
  cases h1

end ProtocolSafety

section ZeroMaliciousBSNNI

/-- When `cfg.nMal = 0`, no reachable transition from `malgorandProc cfg` carries label `boycott`.
-/
theorem malgorand_zero_malicious_noHighActions (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : cfg.nMal = 0) :
    NoHighActions (algLTS cfg) boycottSet (malgorandProc cfg) := by
  rw [noHighActions_iff]
  intro t a t' hreach htr ha
  have ha' : a = .boycott := mem_boycottSet_iff.mp ha
  subst ha'
  have heq : malgorandProc cfg = algorandProc cfg := malgorandProc_eq_algorand cfg hm
  rw [heq] at hreach
  obtain ⟨phase, ps, rfl, hinv⟩ := algorand_reachable_inv cfg hn hreach
  obtain ⟨_, _, _, _, hne, _, _, _, _, _⟩ :=
    honestListInv_step cfg hn hinv ((algLTS_tr_iff cfg _ _ _).mp htr)
  exact hne rfl

/-- With zero malicious nodes (`cfg.nMal = 0`), `MAlgorand` satisfies Branching BSNNI
(`main.tex:2193-2205`). -/
theorem malgorand_zero_malicious_branchingBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : cfg.nMal = 0) :
    ProcBranchingBSNNI (algDefs cfg) boycottSet (malgorandProc cfg) :=
  (procBranchingBSNNI_iff_branchingBSNNI _ _ _).mpr
    (branchingBSNNI_of_noHighActions (malgorand_zero_malicious_noHighActions cfg hn hm))

/-- With zero malicious nodes (`cfg.nMal = 0`), `MAlgorand` satisfies Weak BSNNI
(`main.tex:2193-2205`). -/
theorem malgorand_zero_malicious_weakBSNNI (cfg : AlgorandParams)
    (hn : 1 ≤ cfg.nHon) (hm : cfg.nMal = 0) :
    ProcWeakBSNNI (algDefs cfg) boycottSet (malgorandProc cfg) :=
  (malgorand_zero_malicious_branchingBSNNI cfg hn hm).procWeakBSNNI

/-- Paper 4-node configuration with `0` malicious nodes (`n = 4, m = 0, V = 2`) passes
`BRANCHING_BSNNI` (`main.tex:2193-2205`). -/
theorem paper_zero_malicious_branchingBSNNI :
    ProcBranchingBSNNI (algDefs paperHonestParams) boycottSet
      (malgorandProc paperHonestParams) :=
  malgorand_zero_malicious_branchingBSNNI paperHonestParams (by simp) paperHonestParams_nMal

/-- Paper 4-node configuration with `0` malicious nodes (`n = 4, m = 0, V = 2`) passes
`WEAK_BSNNI` (`main.tex:2193-2205`). -/
theorem paper_zero_malicious_weakBSNNI :
    ProcWeakBSNNI (algDefs paperHonestParams) boycottSet
      (malgorandProc paperHonestParams) :=
  malgorand_zero_malicious_weakBSNNI paperHonestParams (by simp) paperHonestParams_nMal

end ZeroMaliciousBSNNI

section ExecutionBuilders

/-- Lifting a multi-step sequence of unsynchronized transitions of node `i` into `bigPar L ps`. -/
theorem bigPar_mTr_of_node_mTr {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {ps : List (Proc A Const)} {i : ℕ} (hi : i < ps.length) {p' : Proc A Const}
    {μs : List (Label A)}
    (hm : (Proc.lts defs).MTr ps[i] μs p')
    (hunsync : ∀ μ ∈ μs, ¬ μ.InSyncSet L) :
    (Proc.lts defs).MTr (Proc.bigPar L ps) μs (Proc.bigPar L (ps.set i p')) := by
  generalize hp : ps[i] = p at hm
  induction hm generalizing ps with
  | refl =>
    have hset : ps.set i ps[i] = ps := List.set_getElem_self hi
    rw [← hp, hset]
    exact .refl
  | @stepL s1 μ s2 μs' s3 htr hrest ih =>
    have hnot : ¬ μ.InSyncSet L := hunsync μ (List.mem_cons_self ..)
    have hstep : (Proc.lts defs).Tr (Proc.bigPar L ps) μ (Proc.bigPar L (ps.set i s2)) := by
      rw [Proc.lts_tr_iff]
      exact (Proc.bigPar_tr_unsync_iff hnot).mpr
        ⟨i, hi, s2, hp ▸ (Proc.lts_tr_iff defs _ _ _).mp htr, rfl⟩
    have hi' : i < (ps.set i s2).length := by rw [List.length_set]; exact hi
    have hget' : (ps.set i s2)[i] = s2 := by simp
    have hih := ih hi' (fun ν hν ↦ hunsync ν (List.mem_cons_of_mem μ hν)) hget'
    rw [List.set_set] at hih
    exact .stepL hstep hih

/-- Applying a uniform unsynchronized multi-step transition to every node `i ∈ {0, ..., k - 1}`
of a list `ps` in `bigPar L`. -/
theorem bigPar_mTr_prefix_map {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {f g : ℕ → Proc A Const} {n : ℕ}
    (hstep : ∀ i < n, ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L) ∧ (Proc.lts defs).MTr (f i) μs (g i)) :
    ∀ k ≤ n, ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L) ∧
      (Proc.lts defs).MTr
        (Proc.bigPar L ((List.range n).map f))
        μs
        (Proc.bigPar L ((List.range n).map fun i ↦ if i < k then g i else f i)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    have hfn : (fun i ↦ if i < 0 then g i else f i) = f := by funext i; simp
    rw [hfn]
    exact .refl
  | succ k ih =>
    obtain ⟨μs₁, hu₁, hm₁⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨μs₂, hu₂, hm₂⟩ := hstep k hk
    have hk_lt : k < n := by omega
    let cur := (List.range n).map fun i ↦ if i < k then g i else f i
    have hk_len : k < cur.length := by simp [cur, hk_lt]
    have hcur_k : cur[k] = f k := by simp [cur]
    have hm_k := bigPar_mTr_of_node_mTr (defs := defs) (L := L) hk_len (hcur_k ▸ hm₂) hu₂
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

/-- Applying a uniform unsynchronized multi-step transition to every node in `bigPar L`. -/
theorem bigPar_mTr_all_map {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {f g : ℕ → Proc A Const} {n : ℕ}
    (hstep : ∀ i < n, ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L) ∧ (Proc.lts defs).MTr (f i) μs (g i)) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet L) ∧
      (Proc.lts defs).MTr
        (Proc.bigPar L ((List.range n).map f))
        μs
        (Proc.bigPar L ((List.range n).map g)) := by
  obtain ⟨μs, hu, hm⟩ := bigPar_mTr_prefix_map hstep n le_rfl
  have heq : ((List.range n).map fun i ↦ if i < n then g i else f i) = (List.range n).map g := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  rw [heq] at hm
  exact ⟨μs, hu, hm⟩

/-- Lifting a synchronized single-step action `a ∈ L` across `bigPar L ((List.range n).map f)`. -/
theorem bigPar_tr_sync_map {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {f g : ℕ → Proc A Const} {n : ℕ} (hn : 1 ≤ n) {a : A} (ha : a ∈ L)
    (hstep : ∀ i < n, (Proc.lts defs).Tr (f i) (.obs a) (g i)) :
    (Proc.lts defs).Tr
      (Proc.bigPar L ((List.range n).map f))
      (.obs a)
      (Proc.bigPar L ((List.range n).map g)) := by
  have hne : (List.range n).map f ≠ [] := by
    intro h
    have hlen : ((List.range n).map f).length = 0 := by rw [h]; rfl
    simp only [List.length_map, List.length_range] at hlen
    omega
  rw [Proc.lts_tr_iff]
  refine (Proc.bigPar_tr_sync_iff hne ha).mpr ⟨(List.range n).map g, ?_, rfl⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i hi
  exact (Proc.lts_tr_iff defs _ _ _).mp (hstep i (List.mem_range.mp hi))

/-- Lifting a sequence of unsynchronized steps on the left side of `P ‖_L Q`. -/
theorem par_mTr_left {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {P P' Q : Proc A Const} {μs : List (Label A)}
    (hm : (Proc.lts defs).MTr P μs P') (hunsync : ∀ μ ∈ μs, ¬ μ.InSyncSet L) :
    (Proc.lts defs).MTr (.par L P Q) μs (.par L P' Q) := by
  induction hm with
  | refl => exact .refl
  | stepL htr _ ih =>
    have hnot := hunsync _ (List.mem_cons_self ..)
    exact .stepL
      ((Proc.lts_tr_iff defs _ _ _).mpr (.parL hnot ((Proc.lts_tr_iff defs _ _ _).mp htr)))
      (ih fun ν hν ↦ hunsync ν (List.mem_cons_of_mem _ hν))

/-- Lifting a sequence of unsynchronized steps on the right side of `P ‖_L Q`. -/
theorem par_mTr_right {A Const : Type*} {defs : Const → Proc A Const} {L : Set A}
    {P Q Q' : Proc A Const} {μs : List (Label A)}
    (hm : (Proc.lts defs).MTr Q μs Q') (hunsync : ∀ μ ∈ μs, ¬ μ.InSyncSet L) :
    (Proc.lts defs).MTr (.par L P Q) μs (.par L P Q') := by
  induction hm with
  | refl => exact .refl
  | stepL htr _ ih =>
    have hnot := hunsync _ (List.mem_cons_self ..)
    exact .stepL
      ((Proc.lts_tr_iff defs _ _ _).mpr (.parR hnot ((Proc.lts_tr_iff defs _ _ _).mp htr)))
      (ih fun ν hν ↦ hunsync ν (List.mem_cons_of_mem _ hν))

/-- Single-node unsynchronized trajectory from `nodePrime m id` (with arbitrary counter `k₀, k₁`)
through `computeBit`, choosing bit `b`, `selfVerify` (resetting counter to `0, 0`), and `p_in`
to `secondProp m .sInit b` with counter `(0, 0)`. -/
theorem node_mTr_prime_to_prop (cfg : AlgorandParams) (m : NodeMode) (id k₀ k₁ : ℕ) (b : Bit) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (NodeState.toProc cfg id ⟨.prime m, .idle k₀ k₁⟩)
        μs
        (NodeState.toProc cfg id ⟨.secondProp m .sInit b, .idle 0 0⟩) := by
  have h1 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.prime m, .idle k₀ k₁⟩) (.obs .computeBit)
      (NodeState.toProc cfg id ⟨.primeChoice m, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (computeBit_not_mem_localSyncSet _))
      (Proc.const_tr_iff.mpr (.prefix _ _))
  have h2 : ∃ p : ℚ, (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.primeChoice m, .idle k₀ k₁⟩) (.prob p)
      (NodeState.toProc cfg id ⟨.second m .sInit b, .idle k₀ k₁⟩) := by
    cases b with
    | b0 =>
      refine ⟨cfg.pInitZero.val, ?_⟩
      rw [algLTS_tr_iff, NodeState.toProc_eq_par]
      exact .parL (Label.not_inSyncSet_prob _ _) (.probL _ _ _)
    | b1 =>
      refine ⟨cfg.pInitZero.compl.val, ?_⟩
      rw [algLTS_tr_iff, NodeState.toProc_eq_par]
      exact .parL (Label.not_inSyncSet_prob _ _) (.probR _ _ _)
  obtain ⟨p, hp⟩ := h2
  have h3 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.second m .sInit b, .idle k₀ k₁⟩) (.obs .selfVerify)
      (NodeState.toProc cfg id ⟨.secondChoice m .sInit b, .idle 0 0⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (selfVerify_mem_localSyncSet _) (Proc.const_tr_iff.mpr (.prefix _ _)) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h4 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.secondChoice m .sInit b, .idle 0 0⟩) (.prob cfg.pCommitteeIn.val)
      (NodeState.toProc cfg id ⟨.secondProp m .sInit b, .idle 0 0⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_prob _ _) (.probL _ _ _)
  refine ⟨[.obs .computeBit, .prob p, .obs .selfVerify, .prob cfg.pCommitteeIn.val], ?_,
    .stepL h1 (.stepL hp (.stepL h3 (.stepL h4 .refl)))⟩
  intro μ hμ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (computeBit_not_mem_globalSyncSet _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_prob _ _, by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (selfVerify_not_mem_globalSyncSet _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_prob _ _, by simp⟩

/-- Single-node unsynchronized trajectory from `nodePrime m id` opting out (`p_out`) directly to
`secondSync m .sInit` with counter `(0, 0)`. -/
theorem node_mTr_prime_to_sync_out (cfg : AlgorandParams) (m : NodeMode) (id k₀ k₁ : ℕ) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (NodeState.toProc cfg id ⟨.prime m, .idle k₀ k₁⟩)
        μs
        (NodeState.toProc cfg id ⟨.secondSync m .sInit, .idle 0 0⟩) := by
  have h1 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.prime m, .idle k₀ k₁⟩) (.obs .computeBit)
      (NodeState.toProc cfg id ⟨.primeChoice m, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (computeBit_not_mem_localSyncSet _))
      (Proc.const_tr_iff.mpr (.prefix _ _))
  have h2 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.primeChoice m, .idle k₀ k₁⟩) (.prob cfg.pInitZero.val)
      (NodeState.toProc cfg id ⟨.second m .sInit .b0, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_prob _ _) (.probL _ _ _)
  have h3 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.second m .sInit .b0, .idle k₀ k₁⟩) (.obs .selfVerify)
      (NodeState.toProc cfg id ⟨.secondChoice m .sInit .b0, .idle 0 0⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (selfVerify_mem_localSyncSet _) (Proc.const_tr_iff.mpr (.prefix _ _)) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h4 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.secondChoice m .sInit .b0, .idle 0 0⟩)
      (.prob cfg.pCommitteeIn.compl.val)
      (NodeState.toProc cfg id ⟨.secondSync m .sInit, .idle 0 0⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_prob _ _) (.probR _ _ _)
  refine ⟨[.obs .computeBit, .prob cfg.pInitZero.val, .obs .selfVerify,
      .prob cfg.pCommitteeIn.compl.val], ?_,
    .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4 .refl)))⟩
  intro μ hμ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (computeBit_not_mem_globalSyncSet _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_prob _ _, by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (selfVerify_not_mem_globalSyncSet _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_prob _ _, by simp⟩

/-- Single-node unsynchronized trajectory from `third m .sZero` with `k₀ ≤ N` and `V ≤ k₀` to
`commitProposed m`. -/
theorem node_mTr_thirdZero_to_commit (cfg : AlgorandParams) (m : NodeMode) (id k₀ k₁ : ℕ)
    (hkN : k₀ ≤ cfg.totalNodes) (hkV : cfg.voteThreshold ≤ k₀) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (NodeState.toProc cfg id ⟨.third m .sZero, .idle k₀ k₁⟩)
        μs
        (NodeState.toProc cfg id ⟨.commitProposed m, .idle k₀ k₁⟩) := by
  have h1 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.third m .sZero, .idle k₀ k₁⟩) (.obs (.ask .b0))
      (NodeState.toProc cfg id ⟨.thirdReply m .sZero, .replying k₀ k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (ask_mem_localSyncSet _ .b0) (Proc.const_tr_iff.mpr (.prefix _ _)) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h2 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.thirdReply m .sZero, .replying k₀ k₀ k₁⟩) (.obs (.reply k₀))
      (NodeState.toProc cfg id ⟨.commitProposed m, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (reply_mem_localSyncSet_iff.mpr hkN) ?_ (.prefix _ _)
    rw [BehState.toProc_thirdReply_sZero, replySum_tr_iff]
    exact ⟨k₀, hkN, rfl, by simp [hkV, BehState.toProc_commitProposed]⟩
  refine ⟨[.obs (.ask .b0), .obs (.reply k₀)], ?_, .stepL h1 (.stepL h2 .refl)⟩
  intro μ hμ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (ask_not_mem_globalSyncSet _ _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (reply_not_mem_globalSyncSet _ _ _)), by simp⟩

/-- Single-node unsynchronized trajectory from `third m .sZero` with `k₀ < V`, `k₀ ≤ N`, `V ≤ k₁`,
`k₁ ≤ N` through `fourth .sZero`, `second .sZero .b1`, `selfVerify`, and `p_in` to
`secondProp m .sZero .b1` with counter `(0, 0)`. -/
theorem node_mTr_thirdZero_to_secondZeroProp1 (cfg : AlgorandParams) (m : NodeMode)
    (id k₀ k₁ : ℕ) (hk₀N : k₀ ≤ cfg.totalNodes) (hk₀V : ¬ cfg.voteThreshold ≤ k₀)
    (hk₁N : k₁ ≤ cfg.totalNodes) (hk₁V : cfg.voteThreshold ≤ k₁) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (NodeState.toProc cfg id ⟨.third m .sZero, .idle k₀ k₁⟩)
        μs
        (NodeState.toProc cfg id ⟨.secondProp m .sZero .b1, .idle 0 0⟩) := by
  have h1 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.third m .sZero, .idle k₀ k₁⟩) (.obs (.ask .b0))
      (NodeState.toProc cfg id ⟨.thirdReply m .sZero, .replying k₀ k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (ask_mem_localSyncSet _ .b0) (Proc.const_tr_iff.mpr (.prefix _ _)) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h2 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.thirdReply m .sZero, .replying k₀ k₀ k₁⟩) (.obs (.reply k₀))
      (NodeState.toProc cfg id ⟨.fourth m .sZero, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (reply_mem_localSyncSet_iff.mpr hk₀N) ?_ (.prefix _ _)
    rw [BehState.toProc_thirdReply_sZero, replySum_tr_iff]
    exact ⟨k₀, hk₀N, rfl, by simp [hk₀V, BehState.toProc_fourth]⟩
  have h3 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.fourth m .sZero, .idle k₀ k₁⟩) (.obs .adjustBit)
      (NodeState.toProc cfg id ⟨.fourthAsk m .sZero, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (adjustBit_not_mem_localSyncSet _))
      (Proc.const_tr_iff.mpr (.prefix _ _))
  have h4 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.fourthAsk m .sZero, .idle k₀ k₁⟩) (.obs (.ask .b1))
      (NodeState.toProc cfg id ⟨.fourthReply m .sZero, .replying k₁ k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (ask_mem_localSyncSet _ .b1) (.prefix _ _) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h5 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.fourthReply m .sZero, .replying k₁ k₀ k₁⟩) (.obs (.reply k₁))
      (NodeState.toProc cfg id ⟨.second m .sZero .b1, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (reply_mem_localSyncSet_iff.mpr hk₁N) ?_ (.prefix _ _)
    change Proc.Tr (algDefs cfg) (replySum cfg.totalNodes _) _ _
    rw [replySum_tr_iff]
    exact ⟨k₁, hk₁N, rfl, by simp [hk₁V, BehState.toProc_second]⟩
  have h6 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.second m .sZero .b1, .idle k₀ k₁⟩) (.obs .selfVerify)
      (NodeState.toProc cfg id ⟨.secondChoice m .sZero .b1, .idle 0 0⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (selfVerify_mem_localSyncSet _) (Proc.const_tr_iff.mpr (.prefix _ _)) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h7 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.secondChoice m .sZero .b1, .idle 0 0⟩) (.prob cfg.pCommitteeIn.val)
      (NodeState.toProc cfg id ⟨.secondProp m .sZero .b1, .idle 0 0⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_prob _ _) (.probL _ _ _)
  refine ⟨[.obs (.ask .b0), .obs (.reply k₀), .obs .adjustBit, .obs (.ask .b1), .obs (.reply k₁),
      .obs .selfVerify, .prob cfg.pCommitteeIn.val], ?_,
    .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4 (.stepL h5 (.stepL h6 (.stepL h7 .refl))))))⟩
  intro μ hμ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (ask_not_mem_globalSyncSet _ _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (reply_not_mem_globalSyncSet _ _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (adjustBit_not_mem_globalSyncSet _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (ask_not_mem_globalSyncSet _ _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (reply_not_mem_globalSyncSet _ _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (selfVerify_not_mem_globalSyncSet _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_prob _ _, by simp⟩

/-- Single-node unsynchronized trajectory from `third m .sOne` with `k₁ ≤ N` and `V ≤ k₁` to
`commitEmpty m`. -/
theorem node_mTr_thirdOne_to_commit (cfg : AlgorandParams) (m : NodeMode) (id k₀ k₁ : ℕ)
    (hkN : k₁ ≤ cfg.totalNodes) (hkV : cfg.voteThreshold ≤ k₁) :
    ∃ μs, (∀ μ ∈ μs, ¬ μ.InSyncSet (fullSyncSet cfg.totalNodes) ∧ μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (NodeState.toProc cfg id ⟨.third m .sOne, .idle k₀ k₁⟩)
        μs
        (NodeState.toProc cfg id ⟨.commitEmpty m, .idle k₀ k₁⟩) := by
  have h1 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.third m .sOne, .idle k₀ k₁⟩) (.obs (.ask .b1))
      (NodeState.toProc cfg id ⟨.thirdReply m .sOne, .replying k₁ k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (ask_mem_localSyncSet _ .b1) (Proc.const_tr_iff.mpr (.prefix _ _)) ?_
    exact (counter_tr_iff cfg).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h2 : (algLTS cfg).Tr
      (NodeState.toProc cfg id ⟨.thirdReply m .sOne, .replying k₁ k₀ k₁⟩) (.obs (.reply k₁))
      (NodeState.toProc cfg id ⟨.commitEmpty m, .idle k₀ k₁⟩) := by
    rw [algLTS_tr_iff, NodeState.toProc_eq_par]
    refine .parSync (reply_mem_localSyncSet_iff.mpr hkN) ?_ (.prefix _ _)
    rw [BehState.toProc_thirdReply_sOne, replySum_tr_iff]
    exact ⟨k₁, hkN, rfl, by simp [hkV, BehState.toProc_commitEmpty]⟩
  refine ⟨[.obs (.ask .b1), .obs (.reply k₁)], ?_, .stepL h1 (.stepL h2 .refl)⟩
  intro μ hμ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (ask_not_mem_globalSyncSet _ _ _)), by simp⟩
  · exact ⟨Label.not_inSyncSet_obs ((mem_fullSyncSet_iff).not.mpr
      (reply_not_mem_globalSyncSet _ _ _)), by simp⟩

/-- Helper: propagate votes sequentially for nodes `0 .. k - 1` of an honest-only `bigPar`. -/
private theorem honest_all_propagate_prefix (cfg : AlgorandParams) (hm0 : cfg.nMal = 0)
    (step : SecondStep) (b : Bit) :
    ∀ k ≤ cfg.nHon, ∃ μs,
      (∀ μ ∈ μs, μ ≠ .obs .commitProposedBlock ∧ μ ≠ .obs .commitEmptyBlock ∧
        μ ≠ .obs .boycott) ∧
      (algLTS cfg).MTr
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            NodeState.toProc cfg (i + 1) ⟨.secondProp .honest step b, .idle 0 0⟩))
        μs
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            let cnt := if i < k then k - 1 else k
            let beh := if i < k then BehState.secondSync .honest step
              else BehState.secondProp .honest step b
            NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    have hfun : (fun i ↦
        let cnt := if i < 0 then 0 - 1 else 0
        let beh := if i < 0 then BehState.secondSync .honest step
          else BehState.secondProp .honest step b
        NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩) =
        (fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest step b, .idle 0 0⟩) := by
      funext i; cases b <;> simp
    rw [hfun]
    exact .refl
  | succ k ih =>
    obtain ⟨μs, hμs, hm⟩ := ih (Nat.le_of_succ_le hk)
    have hN : cfg.totalNodes = cfg.nHon := by simp [AlgorandParams.totalNodes_eq_add, hm0]
    have hstep_k : (algLTS cfg).Tr
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            let cnt := if i < k then k - 1 else k
            let beh := if i < k then BehState.secondSync .honest step
              else BehState.secondProp .honest step b
            NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩))
        (.obs (.propagate (k + 1) b))
        (Proc.bigPar (fullSyncSet cfg.totalNodes)
          ((List.range cfg.nHon).map fun i ↦
            let cnt := if i < k + 1 then k + 1 - 1 else k + 1
            let beh := if i < k + 1 then BehState.secondSync .honest step
              else BehState.secondProp .honest step b
            NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit b cnt⟩)) := by
      have ha : AlgAct.propagate (k + 1) b ∈ fullSyncSet cfg.totalNodes := by
        rw [mem_fullSyncSet_iff, propagate_mem_globalSyncSet_iff, hN]; omega
      apply bigPar_tr_sync_map (by omega) ha
      intro i hi
      rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
      by_cases hik : i = k
      · subst hik
        have hnot : ¬ (Label.obs (.propagate (i + 1) b)).InSyncSet (localSyncSet cfg.totalNodes) :=
          Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
        simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.add_sub_cancel]
        exact .parL hnot (.prefix _ _)
      · have hnot' : ¬ (Label.obs (.propagate (k + 1) b)).InSyncSet (localSyncSet cfg.totalNodes) :=
          Label.not_inSyncSet_obs (propagate_not_mem_localSyncSet _ _ _)
        by_cases hilt : i < k
        · have hilt1 : i < k + 1 := by omega
          have hsub : k - 1 + 1 = k := by omega
          simp only [hilt, hilt1, ↓reduceIte, Nat.add_sub_cancel]
          cases b with
          | b0 =>
            refine .parR hnot' ?_
            simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
            exact (counter_tr_iff cfg).mpr
              (Or.inl ⟨k + 1, by omega, by rw [hN]; omega, by omega, rfl, by rw [hsub]⟩)
          | b1 =>
            refine .parR hnot' ?_
            simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
            exact (counter_tr_iff cfg).mpr
              (Or.inr (Or.inl ⟨k + 1, by omega, by rw [hN]; omega, by omega, rfl, by rw [hsub]⟩))
        · have hilt1 : ¬ (i < k + 1) := by omega
          simp only [hilt, hilt1, ↓reduceIte]
          cases b with
          | b0 =>
            refine .parR hnot' ?_
            simp only [CtrState.idleForBit_b0, CtrState.toProc_idle]
            exact (counter_tr_iff cfg).mpr
              (Or.inl ⟨k + 1, by omega, by rw [hN]; omega, by omega, rfl, rfl⟩)
          | b1 =>
            refine .parR hnot' ?_
            simp only [CtrState.idleForBit_b1, CtrState.toProc_idle]
            exact (counter_tr_iff cfg).mpr
              (Or.inr (Or.inl ⟨k + 1, by omega, by rw [hN]; omega, by omega, rfl, rfl⟩))
    refine ⟨μs ++ [.obs (.propagate (k + 1) b)], ?_, hm.stepR (algLTS cfg) hstep_k⟩
    intro μ hμ
    rcases List.mem_append.mp hμ with h1 | h2
    · exact hμs μ h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨by simp, by simp, by simp⟩

/-- **Honest Proposed-Block Commit Reachability** (`sec:model_honest`, `main.tex:1277-1279`):
for any honest-only configuration (`cfg.nMal = 0`) with `cfg.voteThreshold < cfg.nHon`,
`algorandProc cfg` can execute a complete round committing `commitProposedBlock`. -/
theorem algorand_can_commit_proposed (cfg : AlgorandParams)
    (hm0 : cfg.nMal = 0) (hV : cfg.voteThreshold < cfg.nHon) :
    ∃ μs Q, (algLTS cfg).MTr (algorandProc cfg) μs Q ∧
      Label.obs .commitProposedBlock ∈ μs := by
  have hn : 1 ≤ cfg.nHon := by omega
  have hN : cfg.totalNodes = cfg.nHon := by simp [AlgorandParams.totalNodes_eq_add, hm0]
  have hrec : (algLTS cfg).Tr (algorandProc cfg) (.obs .receiveBlockProposal)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)) := by
    rw [algorandProc_eq_bigPar, honestNodes_eq_map]
    apply bigPar_tr_sync_map hn (receiveBlockProposal_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff]
    exact .parL (Label.not_inSyncSet_obs (receiveBlockProposal_not_mem_localSyncSet _))
      (Proc.const_tr_iff.mpr (.prefix _ _))
  obtain ⟨μs₁, _, hm₁⟩ := bigPar_mTr_all_map (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sInit .b0, .idle 0 0⟩)
    (fun i _ ↦ by
      obtain ⟨μs, hu, hm⟩ := node_mTr_prime_to_prop cfg .honest (i + 1) 0 0 .b0
      exact ⟨μs, fun μ hμ ↦ (hu μ hμ).1, hm⟩)
  obtain ⟨μs₂, _, hm₂⟩ := honest_all_propagate_prefix cfg hm0 .sInit .b0 cfg.nHon le_rfl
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
  rw [hsimpl] at hm₂
  have hsync : (algLTS cfg).Tr
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sInit, .idle (cfg.nHon - 1) 0⟩))
      (.obs .sync)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle (cfg.nHon - 1) 0⟩)) := by
    apply bigPar_tr_sync_map hn (sync_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (sync_not_mem_localSyncSet _)) (.prefix _ _)
  obtain ⟨μs₃, _, hm₃⟩ := bigPar_mTr_all_map (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle (cfg.nHon - 1) 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.commitProposed .honest, .idle (cfg.nHon - 1) 0⟩)
    (fun i _ ↦ by
      obtain ⟨μs, hu, hm⟩ := node_mTr_thirdZero_to_commit cfg .honest (i + 1) (cfg.nHon - 1) 0
        (by omega) (by omega)
      exact ⟨μs, fun μ hμ ↦ (hu μ hμ).1, hm⟩)
  have hcp : (algLTS cfg).Tr
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.commitProposed .honest, .idle (cfg.nHon - 1) 0⟩))
      (.obs .commitProposedBlock)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.start false, .idle (cfg.nHon - 1) 0⟩)) := by
    apply bigPar_tr_sync_map hn (commitProposedBlock_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (commitProposedBlock_not_mem_localSyncSet _)) (.prefix _ _)
  have htot := ((Cslib.LTS.MTr.stepL hrec hm₁).comp (algLTS cfg) hm₂).stepR (algLTS cfg) hsync
  have hfin := (htot.comp (algLTS cfg) hm₃).stepR (algLTS cfg) hcp
  refine ⟨_, _, hfin, ?_⟩
  simp

/-- **Honest Empty-Block Commit Reachability** (`sec:model_honest`, `main.tex:1277-1279`):
for any honest-only configuration (`cfg.nMal = 0`) with `0 < cfg.voteThreshold < cfg.nHon`,
`algorandProc cfg` can execute a complete round committing `commitEmptyBlock`. -/
theorem algorand_can_commit_empty (cfg : AlgorandParams)
    (hm0 : cfg.nMal = 0) (hVpos : 0 < cfg.voteThreshold) (hV : cfg.voteThreshold < cfg.nHon) :
    ∃ μs Q, (algLTS cfg).MTr (algorandProc cfg) μs Q ∧
      Label.obs .commitEmptyBlock ∈ μs := by
  have hn : 1 ≤ cfg.nHon := by omega
  have hN : cfg.totalNodes = cfg.nHon := by simp [AlgorandParams.totalNodes_eq_add, hm0]
  have hrec : (algLTS cfg).Tr (algorandProc cfg) (.obs .receiveBlockProposal)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)) := by
    rw [algorandProc_eq_bigPar, honestNodes_eq_map]
    apply bigPar_tr_sync_map hn (receiveBlockProposal_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff]
    exact .parL (Label.not_inSyncSet_obs (receiveBlockProposal_not_mem_localSyncSet _))
      (Proc.const_tr_iff.mpr (.prefix _ _))
  obtain ⟨μs₁, _, hm₁⟩ := bigPar_mTr_all_map (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.prime .honest, .idle 0 0⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sInit .b1, .idle 0 0⟩)
    (fun i _ ↦ by
      obtain ⟨μs, hu, hm⟩ := node_mTr_prime_to_prop cfg .honest (i + 1) 0 0 .b1
      exact ⟨μs, fun μ hμ ↦ (hu μ hμ).1, hm⟩)
  obtain ⟨μs₂, _, hm₂⟩ := honest_all_propagate_prefix cfg hm0 .sInit .b1 cfg.nHon le_rfl
  have hsimpl₁ : ((List.range cfg.nHon).map fun i ↦
      let cnt := if i < cfg.nHon then cfg.nHon - 1 else cfg.nHon
      let beh := if i < cfg.nHon then BehState.secondSync .honest .sInit
        else BehState.secondProp .honest .sInit .b1
      NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit .b1 cnt⟩) =
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sInit, .idle 0 (cfg.nHon - 1)⟩) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  rw [hsimpl₁] at hm₂
  have hsync₁ : (algLTS cfg).Tr
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sInit, .idle 0 (cfg.nHon - 1)⟩))
      (.obs .sync)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle 0 (cfg.nHon - 1)⟩)) := by
    apply bigPar_tr_sync_map hn (sync_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (sync_not_mem_localSyncSet _)) (.prefix _ _)
  obtain ⟨μs₃, _, hm₃⟩ := bigPar_mTr_all_map (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.third .honest .sZero, .idle 0 (cfg.nHon - 1)⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.secondProp .honest .sZero .b1, .idle 0 0⟩)
    (fun i _ ↦ by
      obtain ⟨μs, hu, hm⟩ := node_mTr_thirdZero_to_secondZeroProp1 cfg .honest (i + 1) 0
        (cfg.nHon - 1) (by omega) (by omega) (by omega) (by omega)
      exact ⟨μs, fun μ hμ ↦ (hu μ hμ).1, hm⟩)
  obtain ⟨μs₄, _, hm₄⟩ := honest_all_propagate_prefix cfg hm0 .sZero .b1 cfg.nHon le_rfl
  have hsimpl₂ : ((List.range cfg.nHon).map fun i ↦
      let cnt := if i < cfg.nHon then cfg.nHon - 1 else cfg.nHon
      let beh := if i < cfg.nHon then BehState.secondSync .honest .sZero
        else BehState.secondProp .honest .sZero .b1
      NodeState.toProc cfg (i + 1) ⟨beh, CtrState.idleForBit .b1 cnt⟩) =
      ((List.range cfg.nHon).map fun i ↦
        NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sZero, .idle 0 (cfg.nHon - 1)⟩) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  rw [hsimpl₂] at hm₄
  have hsync₂ : (algLTS cfg).Tr
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.secondSync .honest .sZero, .idle 0 (cfg.nHon - 1)⟩))
      (.obs .sync)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.third .honest .sOne, .idle 0 (cfg.nHon - 1)⟩)) := by
    apply bigPar_tr_sync_map hn (sync_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (sync_not_mem_localSyncSet _)) (.prefix _ _)
  obtain ⟨μs₅, _, hm₅⟩ := bigPar_mTr_all_map (defs := algDefs cfg)
    (L := fullSyncSet cfg.totalNodes) (n := cfg.nHon)
    (f := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.third .honest .sOne, .idle 0 (cfg.nHon - 1)⟩)
    (g := fun i ↦ NodeState.toProc cfg (i + 1) ⟨.commitEmpty .honest, .idle 0 (cfg.nHon - 1)⟩)
    (fun i _ ↦ by
      obtain ⟨μs, hu, hm⟩ := node_mTr_thirdOne_to_commit cfg .honest (i + 1) 0 (cfg.nHon - 1)
        (by omega) (by omega)
      exact ⟨μs, fun μ hμ ↦ (hu μ hμ).1, hm⟩)
  have hce : (algLTS cfg).Tr
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.commitEmpty .honest, .idle 0 (cfg.nHon - 1)⟩))
      (.obs .commitEmptyBlock)
      (Proc.bigPar (fullSyncSet cfg.totalNodes)
        ((List.range cfg.nHon).map fun i ↦
          NodeState.toProc cfg (i + 1) ⟨.start false, .idle 0 (cfg.nHon - 1)⟩)) := by
    apply bigPar_tr_sync_map hn (commitEmptyBlock_mem_fullSyncSet _)
    intro i _
    rw [Proc.lts_tr_iff, NodeState.toProc_eq_par]
    exact .parL (Label.not_inSyncSet_obs (commitEmptyBlock_not_mem_localSyncSet _)) (.prefix _ _)
  have hpart1 := ((Cslib.LTS.MTr.stepL hrec hm₁).comp (algLTS cfg) hm₂).stepR (algLTS cfg) hsync₁
  have hpart2 := ((hpart1.comp (algLTS cfg) hm₃).comp (algLTS cfg) hm₄).stepR (algLTS cfg) hsync₂
  have hfin := (hpart2.comp (algLTS cfg) hm₅).stepR (algLTS cfg) hce
  refine ⟨_, _, hfin, ?_⟩
  simp

/-- Paper 4-node honest model (`n = 4, V = 2`) can commit the proposed block. -/
theorem paper_honest_can_commit_proposed :
    ∃ μs Q, (algLTS paperHonestParams).MTr (algorandProc paperHonestParams) μs Q ∧
      Label.obs .commitProposedBlock ∈ μs :=
  algorand_can_commit_proposed paperHonestParams paperHonestParams_nMal (by simp)

/-- Paper 4-node honest model (`n = 4, V = 2`) can commit the empty block. -/
theorem paper_honest_can_commit_empty :
    ∃ μs Q, (algLTS paperHonestParams).MTr (algorandProc paperHonestParams) μs Q ∧
      Label.obs .commitEmptyBlock ∈ μs :=
  algorand_can_commit_empty paperHonestParams paperHonestParams_nMal (by simp) (by simp)

end ExecutionBuilders

end Papers.arxiv_2508_19452
