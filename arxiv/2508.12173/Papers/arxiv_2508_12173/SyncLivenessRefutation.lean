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

public import Papers.arxiv_2508_12173.Refutations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Synchronous (`GST = 0`) Arbitrary-QC Liveness Refutation on `Fin 10`

This module proves `Papers.arxiv_2508_12173.refute_liveness_arbitrary_qc_fin10`, a stronger
`0-sorry` standard-Lean-axioms refutation of Theorem 3 (Liveness, `main.tex:1217-1219`) and
Lemma 4 (`lemma:voteall`, `main.tex:1201-1203`) of `arXiv:2508.12173` on `Fin 10` (`f = 3`,
`n = 10 = 3f + 1`, `F = {1, 2, 3}`, `ρ = 9`, round-robin `rotatingCoordinator`, **`GST = 0`**).

Unlike the zero-equivocation `Fin 4` refutation (which relies on honest leaders attaching
`highQC` per `AttachMetadata`), here honest replica `4` is locked on `QC(blockA10 k)` at every
epoch `k`, so at **every** honest view `v ≥ 1` **no** block `b : Block (Fin 10) Bool` of view
`v` whatsoever (even if the honest leader ignores `AttachMetadata` and chooses an arbitrary QC)
can satisfy `VotingRule` at all honest replicas, and zero honest-leader blocks ever commit.

## Main results

* `Papers.arxiv_2508_12173.refute_liveness_arbitrary_qc_fin10`: `GST = 0`, arbitrary-QC
  disproof of Theorem 3 (Liveness) and Lemma 4 (`lemma:voteall`).
-/

public section

namespace Papers.arxiv_2508_12173

open Finset
open Cslib.Distributed

/-! ### Refutation 3: Stronger Liveness Disproof at `GST = 0` on `Fin 10` (Arbitrary QC Choice) -/

section RefuteLivenessFin10

/-- 10-replica process type (`n = 3f + 1 = 10`, `f = 3`) for the `GST = 0` liveness refutation. -/
abbrev P10 := Fin 10

/-- Byzantine fault set `{1, 2, 3}` of size `f = 3` in the 10-replica system. -/
@[expose] def F10 : Finset P10 := {1, 2, 3}

/-- Exhaustive process list `[0, ..., 9]` for round-robin leader rotation on `Fin 10`. -/
@[expose] def procs10 : List P10 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Round-robin leader schedule `rotatingCoordinator [0, ..., 9] 0` on `Fin 10`. -/
@[expose] def leader10 : ℕ → P10 := rotatingCoordinator procs10 0

private def hon10 : List P10 := [0, 4, 5, 6, 7, 8, 9]
private def qVoters10 : Finset P10 := {1, 2, 3, 4, 5, 6, 7}

private theorem leader10_of_mod {v r : ℕ} (hr : r < 10) (h : v % 10 = r) :
    leader10 v = ⟨r, hr⟩ := by
  unfold leader10 rotatingCoordinator procs10
  have hmod : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
      r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]

private theorem hon10_nodup : hon10.Nodup := by decide
private theorem hon10_not_F10 : ∀ p ∈ hon10, p ∉ F10 := by decide

/-- Epoch-`k` certified Byzantine block `B_a(k)` at view `10k + 1` (`prevQC 0 = genesis`,
`prevQC (k + 1) = B_a k`). -/
private def prevQC10 : ℕ → Block P10 Bool
  | 0 => .genesis
  | k + 1 => Block.direct (10 * k + 1) true (prevQC10 k) (if k = 0 then ∅ else qVoters10) []

private def prevVoters10 : ℕ → Finset P10
  | 0 => ∅
  | _ + 1 => qVoters10

private def blockA10 (k : ℕ) : Block P10 Bool :=
  Block.direct (10 * k + 1) true (prevQC10 k) (prevVoters10 k) []

private def blockB10 (k : ℕ) : Block P10 Bool :=
  Block.direct (10 * k + 1) false (prevQC10 k) (prevVoters10 k) []

private def blockLock10 (k : ℕ) : Block P10 Bool :=
  Block.direct (10 * k + 2) true (blockA10 k) qVoters10 []

private def blockMid10 (k : ℕ) : Block P10 Bool :=
  Block.reinstatedBlock (10 * k + 2) false (prevQC10 k) (prevVoters10 k) (blockB10 k) []

private def blockFork10 (k : ℕ) : Block P10 Bool :=
  Block.reinstatedBlock (10 * k + 3) false (prevQC10 k) (prevVoters10 k) (blockMid10 k) []

private theorem prevQC10_succ (k : ℕ) : prevQC10 (k + 1) = blockA10 k := by
  cases k <;> rfl

private theorem prevQC10_view : ∀ k, (prevQC10 k).view = if k = 0 then 0 else 10 * (k - 1) + 1
  | 0 => rfl
  | k + 1 => by simp [prevQC10]

private theorem blockA10_ne_blockB10 (k : ℕ) : blockA10 k ≠ blockB10 k := by
  intro h; cases h

private theorem blockFork10_not_extends_blockA10 (k : ℕ) :
    ¬ (blockFork10 k).Extends (blockA10 k) := by
  intro hext
  rcases Relation.ReflTransGen.cases_head hext with heq | ⟨y, hxy, hyA⟩
  · cases heq
  · have hy1 : y = blockMid10 k := by simp [blockFork10] at hxy; exact hxy.symm
    subst hy1
    rcases Relation.ReflTransGen.cases_head hyA with heq | ⟨z, hxz, hzA⟩
    · cases heq
    · have hz1 : z = blockB10 k := by simp [blockMid10] at hxz; exact hxz.symm
      subst hz1
      rcases Relation.ReflTransGen.cases_head hzA with heq | ⟨w, hxw, hwA⟩
      · exact blockA10_ne_blockB10 k heq.symm
      · have hw1 : w = prevQC10 k := by simp [blockB10] at hxw; exact hxw.symm
        subst hw1
        have hlt : (blockA10 k).height ≤ (prevQC10 k).height := Block.height_le_of_extends hwA
        simp [blockA10] at hlt

private theorem blockA10_not_extends_blockFork10 (k : ℕ) :
    ¬ (blockA10 k).Extends (blockFork10 k) := by
  intro hext
  have hle := Block.height_le_of_extends hext
  simp only [blockA10, blockFork10, blockMid10, blockB10, Block.height_direct,
    Block.height_reinstatedBlock] at hle
  omega

private def epoch10Step (v : ℕ) (st : CarryState P10 Bool) : CarryState P10 Bool :=
  let k := (v - 1) / 10
  if v % 10 = 1 then
    -- Byzantine view `10k + 1` (`leader10 = 1 ∈ F10`): equivocate `blockA10 k` & `blockB10 k`;
    -- honest `4, 5, 6, 7` and Byzantine `1, 2, 3` vote for `blockA10 k` -> `QC(blockA10 k)`!
    let s1 := pByz (CarryMsg.proposal (blockB10 k)) (pByz (CarryMsg.proposal (blockA10 k)) st)
    let s2 := pVote (blockA10 k) 7 (pVote (blockA10 k) 6
      (pVote (blockA10 k) 5 (pVote (blockA10 k) 4 s1)))
    let s3 := pByz (CarryMsg.vote (blockA10 k) 3) (pByz (CarryMsg.vote (blockA10 k) 2)
      (pByz (CarryMsg.vote (blockA10 k) 1) s2))
    pExitAll 9 hon10 s3
  else if v % 10 = 2 then
    -- Byzantine view `10k + 2` (`leader10 = 2 ∈ F10`): propose `blockLock10 k` & `blockMid10 k`;
    -- only honest `4` votes for `blockLock10 k` -> replica `4` LOCKS on `blockA10 k`!
    let s1 := pByz (CarryMsg.proposal (blockMid10 k))
      (pByz (CarryMsg.proposal (blockLock10 k)) st)
    pExitAll 9 hon10 (pVote (blockLock10 k) 4 s1)
  else if v % 10 = 3 then
    -- Byzantine view `10k + 3` (`leader10 = 3 ∈ F10`): propose `blockFork10 k`; only honest `9`
    -- votes (with lock `≤ prevQC10 k`), leaving at most 6 `< 7` empty shares for view `10k + 3`!
    pExitAll 9 hon10 (pVote (blockFork10 k) 9 (pByz (CarryMsg.proposal (blockFork10 k)) st))
  else
    -- Honest views `10k + 4 .. 10k + 10` (`leader10 ∈ {4,5,6,7,8,9,0}`): NO block of view `v`
    -- whatsoever can satisfy `VotingRule` at all honest replicas! All honest exit.
    pExitAll 9 hon10 st

private def trace10State : ℕ → CarryState P10 Bool
  | 0 => initCarryState P10 Bool
  | 1 => initCarryState P10 Bool
  | v + 2 => epoch10Step (v + 1) (trace10State (v + 1))

/-- **Stronger Refutation of Theorem 3 (Liveness)** (`main.tex:1217-1219`) at **`GST = 0`**
(fully synchronous from view `1`) and against **arbitrary QC selection**:
on `Fin 10` (`f = 3`, `n = 10 = 3f + 1`, `F = {1, 2, 3}`, `ρ = 9`, round-robin `leader10`),
there exists an infinite synchronized `ViewTrace` in which:
1. At **every** honest view `v ≥ 1` (`leader10 v ∉ F10`), for **every** block
   `b : Block (Fin 10) Bool` of view `v` whatsoever (even if the honest leader drops `highQC`
   and chooses an arbitrary QC), **not all honest replicas satisfy `VotingRule`** — in fact,
   honest replica `4` rejects every `b` with `b.qcBlock.view < 10 * ((v - 1) / 10) + 1`, while
   no Carry-valid `b` of view `v` with `b.qcBlock.view ≥ 10 * ((v - 1) / 10) + 1` exists at all.
2. **No** positive-view block proposed by an honest leader ever obtains a valid QC or is ever
   committed (`∀ v i b, Committed (tr.state v) i b → b = .genesis`), hence
   `¬ SatisfiesLiveness tr`. -/
theorem refute_liveness_arbitrary_qc_fin10 :
    3 * 3 + 1 = Fintype.card P10 ∧
      F10.card ≤ 3 ∧
      quorumSize P10 3 = 7 ∧
      (∀ p : P10, p ∈ procs10) ∧
      ∃ tr : ViewTrace Bool leader10 3 9 F10,
        (∀ v ≥ 1, leader10 v ∉ F10 → ∀ b : Block P10 Bool, b.view = v →
          ¬ (∀ i ∉ F10, VotingRule 3 9 (tr.state v).network (tr.state v |>.replicas i) b)) ∧
        (∀ v i b, Committed (tr.state v) i b → ¬ (0 < b.view ∧ leader10 b.view ∉ F10)) ∧
        ¬ SatisfiesLiveness tr := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  -- Master inductive invariant of `trace10State (v + 1)` (start of view `v + 1`).
  have hinv10 : ∀ v : ℕ,
      let st := trace10State (v + 1)
      CarryReachable leader10 3 9 F10 st ∧
        (∀ i ∉ F10, (st.replicas i).currentView = v + 1) ∧
        (∀ i ∉ F10, ∀ w, v + 1 ≤ w → (st.replicas i).votedIn w = none) ∧
        (∀ i b, ¬ Committed st i b) ∧
        (∀ k, 10 * k + 1 ≤ v → HasValidQC 3 st.network (blockA10 k) qVoters10 ∧
          (blockA10 k).CarryValidIn 3 9 st.network ∧
          CarryMsg.proposal (blockB10 k) ∈ st.network ∧
          (blockB10 k).CarryValidIn 3 9 st.network) ∧
        (∀ k, 10 * k + 2 ≤ v → (st.replicas 4).lock.view ≥ 10 * k + 1 ∧
          CarryMsg.proposal (blockMid10 k) ∈ st.network ∧
          (blockMid10 k).CarryValidIn 3 9 st.network) ∧
        (∀ i ∈ ({4, 5, 6, 7} : Finset P10),
          (st.replicas i).lock.view ≤ (prevQC10 (v / 10)).view ∨
          (10 * (v / 10) + 1 ≤ v ∧ (st.replicas i).lock.view ≤ 10 * (v / 10) + 1)) ∧
        (st.replicas 9).lock.view ≤ (prevQC10 (v / 10)).view ∧
        (∀ b, CarryMsg.proposal b ∈ st.network →
          (∃ k, 10 * k + 1 ≤ v ∧ (b = blockA10 k ∨ b = blockB10 k)) ∨
          (∃ k, 10 * k + 2 ≤ v ∧ (b = blockLock10 k ∨ b = blockMid10 k)) ∨
          (∃ k, 10 * k + 3 ≤ v ∧ b = blockFork10 k)) ∧
        (∀ b q, CarryMsg.vote b q ∈ st.network →
          (∃ k, 10 * k + 1 ≤ v ∧ b = blockA10 k) ∨
          (∃ k, 10 * k + 2 ≤ v ∧ b = blockLock10 k ∧ q = 4) ∨
          (∃ k, 10 * k + 3 ≤ v ∧ b = blockFork10 k ∧ q = 9)) ∧
        (∀ k q, CarryMsg.emptyShare (10 * k + 3) q ∈ st.network →
          q ∈ ({0, 4, 5, 6, 7, 8} : Finset P10)) ∧
        ((trace10State v).network ⊆ st.network ∧
          ∀ i, ((trace10State v).replicas i).committed ⊆ (st.replicas i).committed) := by
    intro v
    induction v with
    | zero =>
      refine ⟨CarryReachable.init, fun _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ h => False.elim h, fun k hk => by omega, fun k hk => by omega,
        fun _ _ => Or.inl (Nat.le_refl 0), Nat.le_refl 0,
        fun _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ h => False.elim h,
        Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
    | succ v ih =>
      obtain ⟨hr, hcv, hnv, hncm, hqcA, hlock4, hlock47, hlock9, hprops, hvts, hemp3, _⟩ := ih
      set st := trace10State (v + 1)
      have hst_succ : trace10State (v + 2) = epoch10Step (v + 1) st := rfl
      rw [hst_succ]
      unfold epoch10Step
      dsimp only
      rw [Nat.add_sub_cancel]
      set k0 := v / 10 with hk0
      by_cases hm1 : (v + 1) % 10 = 1
      · -- View `v + 1 = 10k₀ + 1`: Byz #1 equivocates `blockA10 k0` & `blockB10 k0`.
        simp only [hm1, ↓reduceIte]
        have hv_eq : v = 10 * k0 := by omega
        have hprev_qc : HasValidQC 3 st.network (prevQC10 k0) (prevVoters10 k0) ∧
            (prevQC10 k0).CarryValidIn 3 9 st.network := by
          cases hk0_c : k0 with
          | zero => exact ⟨Or.inl rfl, trivial⟩
          | succ m =>
            rw [prevQC10_succ]
            have hm := hqcA m (by omega)
            exact ⟨hm.1, hm.2.1⟩
        set s1 := pByz (CarryMsg.proposal (blockB10 k0))
          (pByz (CarryMsg.proposal (blockA10 k0)) st)
        have hrs1 : CarryReachable leader10 3 9 F10 s1 := by
          have hleadA : leader10 (blockA10 k0).view = 1 :=
            leader10_of_mod (by decide) (by simp [blockA10])
          have hleadB : leader10 (blockB10 k0).view = 1 :=
            leader10_of_mod (by decide) (by simp [blockB10])
          have hr1 : CarryReachable leader10 3 9 F10 (pByz (CarryMsg.proposal (blockA10 k0)) st) :=
            CarryReachable.step hr (CarryStep.byzSend (by simp [hleadA, F10]))
          exact CarryReachable.step hr1 (CarryStep.byzSend (by simp [hleadB, F10]))
        have hsub1 : st.network ⊆ s1.network :=
          (Set.subset_insert _ _).trans (Set.subset_insert _ _)
        have hA_val : (blockA10 k0).CarryValidIn 3 9 s1.network := by
          refine ⟨?_, hprev_qc.1.mono hsub1, hprev_qc.2.mono hsub1, fun hwin u hlu huv => ?_⟩
          · simp only [prevQC10_view]; split_ifs <;> omega
          · simp only [prevQC10_view] at hwin hlu huv
            split_ifs at hwin hlu <;> omega
        have hB_val : (blockB10 k0).CarryValidIn 3 9 s1.network := by
          refine ⟨?_, hprev_qc.1.mono hsub1, hprev_qc.2.mono hsub1, fun hwin u hlu huv => ?_⟩
          · simp only [prevQC10_view]; split_ifs <;> omega
          · simp only [prevQC10_view] at hwin hlu huv
            split_ifs at hwin hlu <;> omega
        have hlock47_le : ∀ i ∈ ({4, 5, 6, 7} : Finset P10),
            (st.replicas i).lock.view ≤ (prevQC10 k0).view := fun i hi => by
          rcases hlock47 i hi with hle | ⟨hge, _⟩
          · exact hle
          · omega
        set sv4 := pVote (blockA10 k0) 4 s1
        have hrv4 : CarryReachable leader10 3 9 F10 sv4 := CarryReachable.step hrs1
          (CarryStep.honestVote (by decide)
            (by
              simp only [s1, pByz_replicas, hcv 4 (by decide), hv_eq, blockA10, Block.view_direct])
            (by
              simp only [s1, pByz_replicas, blockA10, Block.view_direct,
                hnv 4 (by decide) (10 * k0 + 1) (by omega)])
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            ⟨by
              simp only [s1, pByz_replicas, blockA10, Block.qcBlock_direct,
                hlock47_le 4 (by decide)],
              hA_val⟩)
        have hsub4 : s1.network ⊆ sv4.network := Set.subset_insert _ _
        set sv5 := pVote (blockA10 k0) 5 sv4
        have hrv5 : CarryReachable leader10 3 9 F10 sv5 := CarryReachable.step hrv4
          (CarryStep.honestVote (by decide)
            (by
              simp only [sv4, s1, pVote_currentView, pByz_replicas,
                hcv 5 (by decide), hv_eq, blockA10, Block.view_direct])
            (by
              simp only [sv4, s1, pVote_votedIn_ne _ _ _ (by decide : (5 : P10) ≠ 4),
                pByz_replicas, blockA10, Block.view_direct,
                hnv 5 (by decide) (10 * k0 + 1) (by omega)])
            (hsub4 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            ⟨by
              simp only [sv4, s1, pVote_lock_ne _ _ _ (by decide : (5 : P10) ≠ 4),
                pByz_replicas, blockA10, Block.qcBlock_direct, hlock47_le 5 (by decide)],
              hA_val.mono hsub4⟩)
        have hsub5 : sv4.network ⊆ sv5.network := Set.subset_insert _ _
        set sv6 := pVote (blockA10 k0) 6 sv5
        have hrv6 : CarryReachable leader10 3 9 F10 sv6 := CarryReachable.step hrv5
          (CarryStep.honestVote (by decide)
            (by
              simp only [sv5, sv4, s1, pVote_currentView, pByz_replicas,
                hcv 6 (by decide), hv_eq, blockA10, Block.view_direct])
            (by
              simp only [sv5, sv4, s1,
                pVote_votedIn_ne _ _ _ (by decide : (6 : P10) ≠ 5),
                pVote_votedIn_ne _ _ _ (by decide : (6 : P10) ≠ 4),
                pByz_replicas, blockA10, Block.view_direct,
                hnv 6 (by decide) (10 * k0 + 1) (by omega)])
            (hsub5 (hsub4 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
            ⟨by
              simp only [sv5, sv4, s1,
                pVote_lock_ne _ _ _ (by decide : (6 : P10) ≠ 5),
                pVote_lock_ne _ _ _ (by decide : (6 : P10) ≠ 4),
                pByz_replicas, blockA10, Block.qcBlock_direct, hlock47_le 6 (by decide)],
              hA_val.mono (hsub4.trans hsub5)⟩)
        have hsub6 : sv5.network ⊆ sv6.network := Set.subset_insert _ _
        set sv7 := pVote (blockA10 k0) 7 sv6
        have hrv7 : CarryReachable leader10 3 9 F10 sv7 := CarryReachable.step hrv6
          (CarryStep.honestVote (by decide)
            (by
              simp only [sv6, sv5, sv4, s1, pVote_currentView, pByz_replicas,
                hcv 7 (by decide), hv_eq, blockA10, Block.view_direct])
            (by
              simp only [sv6, sv5, sv4, s1,
                pVote_votedIn_ne _ _ _ (by decide : (7 : P10) ≠ 6),
                pVote_votedIn_ne _ _ _ (by decide : (7 : P10) ≠ 5),
                pVote_votedIn_ne _ _ _ (by decide : (7 : P10) ≠ 4),
                pByz_replicas, blockA10, Block.view_direct,
                hnv 7 (by decide) (10 * k0 + 1) (by omega)])
            (hsub6 (hsub5 (hsub4 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
            ⟨by
              simp only [sv6, sv5, sv4, s1,
                pVote_lock_ne _ _ _ (by decide : (7 : P10) ≠ 6),
                pVote_lock_ne _ _ _ (by decide : (7 : P10) ≠ 5),
                pVote_lock_ne _ _ _ (by decide : (7 : P10) ≠ 4),
                pByz_replicas, blockA10, Block.qcBlock_direct, hlock47_le 7 (by decide)],
              hA_val.mono (hsub4.trans (hsub5.trans hsub6))⟩)
        have hsub7 : sv6.network ⊆ sv7.network := Set.subset_insert _ _
        set s3 := pByz (CarryMsg.vote (blockA10 k0) 3)
          (pByz (CarryMsg.vote (blockA10 k0) 2) (pByz (CarryMsg.vote (blockA10 k0) 1) sv7))
        have hrs3 : CarryReachable leader10 3 9 F10 s3 :=
          CarryReachable.step
            (CarryReachable.step
              (CarryReachable.step hrv7 (CarryStep.byzSend (by simp [F10])))
              (CarryStep.byzSend (by simp [F10])))
            (CarryStep.byzSend (by simp [F10]))
        have hsub3 : sv7.network ⊆ s3.network :=
          (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
        have hex := pExitAll_spec hon10 hon10_nodup s3 hon10_not_F10 hrs3
        have hsub_all : st.network ⊆ (pExitAll 9 hon10 s3).network :=
          hsub1.trans (hsub4.trans (hsub5.trans (hsub6.trans (hsub7.trans (hsub3.trans hex.2.1)))))
        have hqc_k0 : HasValidQC 3 (pExitAll 9 hon10 s3).network (blockA10 k0) qVoters10 := by
          refine Or.inr ⟨by simp [blockA10],
            hex.2.1 (hsub3 (hsub7 (hsub6 (hsub5 (hsub4
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))),
            by decide, fun q hq => ?_⟩
          simp only [qVoters10, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hex.2.1 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          · exact hex.2.1 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact hex.2.1 (Set.mem_insert _ _)
          · exact hex.2.1 (hsub3 (hsub7 (hsub6 (hsub5 (Set.mem_insert _ _)))))
          · exact hex.2.1 (hsub3 (hsub7 (hsub6 (Set.mem_insert _ _))))
          · exact hex.2.1 (hsub3 (hsub7 (Set.mem_insert _ _)))
          · exact hex.2.1 (hsub3 (Set.mem_insert _ _))
        have hdiv : (v + 1) / 10 = k0 := by omega
        refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub_all, ?_⟩
        · intro i hi
          have hi10 : i ∈ hon10 := by
            fin_cases i <;> first | decide | exact (hi (by decide)).elim
          rw [hex.2.2.1 i hi10]
          simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_replicas, pVote_currentView, hcv i hi]
        · intro i hi w hw
          rw [hex.2.2.2.2.1 i]
          have hne : w ≠ (blockA10 k0).view := by simp [blockA10]; omega
          have hi_cases : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
            fin_cases i <;> first | decide | exact (hi (by decide)).elim
          simp only [s3, pByz_replicas]
          rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_ne _ _ _ (by decide : (0 : P10) ≠ 7),
              pVote_votedIn_ne _ _ _ (by decide : (0 : P10) ≠ 6),
              pVote_votedIn_ne _ _ _ (by decide : (0 : P10) ≠ 5),
              pVote_votedIn_ne _ _ _ (by decide : (0 : P10) ≠ 4),
              pByz_replicas, hnv 0 (by decide) w (by omega)]
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_ne _ _ _ (by decide : (4 : P10) ≠ 7),
              pVote_votedIn_ne _ _ _ (by decide : (4 : P10) ≠ 6),
              pVote_votedIn_ne _ _ _ (by decide : (4 : P10) ≠ 5),
              pVote_votedIn_self, Function.update_of_ne hne,
              pByz_replicas, hnv 4 (by decide) w (by omega)]
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_ne _ _ _ (by decide : (5 : P10) ≠ 7),
              pVote_votedIn_ne _ _ _ (by decide : (5 : P10) ≠ 6),
              pVote_votedIn_self, Function.update_of_ne hne,
              pVote_votedIn_ne _ _ _ (by decide : (5 : P10) ≠ 4),
              pByz_replicas, hnv 5 (by decide) w (by omega)]
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_ne _ _ _ (by decide : (6 : P10) ≠ 7),
              pVote_votedIn_self, Function.update_of_ne hne,
              pVote_votedIn_ne _ _ _ (by decide : (6 : P10) ≠ 5),
              pVote_votedIn_ne _ _ _ (by decide : (6 : P10) ≠ 4),
              pByz_replicas, hnv 6 (by decide) w (by omega)]
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_self, Function.update_of_ne hne,
              pVote_votedIn_ne _ _ _ (by decide : (7 : P10) ≠ 6),
              pVote_votedIn_ne _ _ _ (by decide : (7 : P10) ≠ 5),
              pVote_votedIn_ne _ _ _ (by decide : (7 : P10) ≠ 4),
              pByz_replicas, hnv 7 (by decide) w (by omega)]
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_ne _ _ _ (by decide : (8 : P10) ≠ 7),
              pVote_votedIn_ne _ _ _ (by decide : (8 : P10) ≠ 6),
              pVote_votedIn_ne _ _ _ (by decide : (8 : P10) ≠ 5),
              pVote_votedIn_ne _ _ _ (by decide : (8 : P10) ≠ 4),
              pByz_replicas, hnv 8 (by decide) w (by omega)]
          · simp only [sv7, sv6, sv5, sv4, s1,
              pVote_votedIn_ne _ _ _ (by decide : (9 : P10) ≠ 7),
              pVote_votedIn_ne _ _ _ (by decide : (9 : P10) ≠ 6),
              pVote_votedIn_ne _ _ _ (by decide : (9 : P10) ≠ 5),
              pVote_votedIn_ne _ _ _ (by decide : (9 : P10) ≠ 4),
              pByz_replicas, hnv 9 (by decide) w (by omega)]
        · intro i x
          rw [committed_iff, hex.2.2.2.2.2.2.1 i]
          simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_replicas, pVote_committed]
          exact hncm i x
        · intro k hk
          by_cases hkk : k = k0
          · subst hkk
            have hsub_from1 : s1.network ⊆ (pExitAll 9 hon10 s3).network :=
              hsub4.trans (hsub5.trans (hsub6.trans (hsub7.trans (hsub3.trans hex.2.1))))
            exact ⟨hqc_k0, hA_val.mono hsub_from1,
              hsub_from1 (Set.mem_insert _ _), hB_val.mono hsub_from1⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hqcA k (by omega)
            exact ⟨h1.mono hsub_all, h2.mono hsub_all, hsub_all h3, h4.mono hsub_all⟩
        · intro k hk
          obtain ⟨h1, h2, h3⟩ := hlock4 k (by omega)
          refine ⟨?_, hsub_all h2, h3.mono hsub_all⟩
          rw [hex.2.2.2.1 4]
          have h4_eq : (s3.replicas 4).lock = prevQC10 k0 := by
            simp only [s3, sv7, sv6, sv5, sv4, pByz_replicas,
              pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 7),
              pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 6),
              pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 5),
              pVote_lock_self, blockA10, Block.qcBlock_direct]
          rw [h4_eq, prevQC10_view]
          split_ifs <;> omega
        · intro i hi
          rw [hdiv, hex.2.2.2.1 i]
          left
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · simp only [s3, sv7, sv6, sv5, sv4, pByz_replicas,
              pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 7),
              pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 6),
              pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 5),
              pVote_lock_self, blockA10, Block.qcBlock_direct, le_rfl]
          · simp only [s3, sv7, sv6, sv5, pByz_replicas,
              pVote_lock_ne _ _ _ (by decide : (5 : P10) ≠ 7),
              pVote_lock_ne _ _ _ (by decide : (5 : P10) ≠ 6),
              pVote_lock_self, blockA10, Block.qcBlock_direct, le_rfl]
          · simp only [s3, sv7, sv6, pByz_replicas,
              pVote_lock_ne _ _ _ (by decide : (6 : P10) ≠ 7),
              pVote_lock_self, blockA10, Block.qcBlock_direct, le_rfl]
          · simp only [s3, sv7, pByz_replicas, pVote_lock_self, blockA10,
              Block.qcBlock_direct, le_rfl]
        · rw [hdiv, hex.2.2.2.1 9]
          simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_replicas,
            pVote_lock_ne _ _ _ (by decide : (9 : P10) ≠ 7),
            pVote_lock_ne _ _ _ (by decide : (9 : P10) ≠ 6),
            pVote_lock_ne _ _ _ (by decide : (9 : P10) ≠ 5),
            pVote_lock_ne _ _ _ (by decide : (9 : P10) ≠ 4)]
          exact hlock9
        · intro b hb
          rw [hex.2.2.2.2.2.2.2.2.1 b] at hb
          simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_network, pVote_network, Set.mem_insert_iff,
            reduceCtorEq, false_or, CarryMsg.proposal.injEq] at hb
          rcases hb with rfl | rfl | hb
          · exact Or.inl ⟨k0, by omega, Or.inr rfl⟩
          · exact Or.inl ⟨k0, by omega, Or.inl rfl⟩
          · rcases hprops b hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
            · exact Or.inl ⟨k, by omega, h⟩
            · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
            · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
        · intro b q hb
          rw [hex.2.2.2.2.2.2.2.2.2.1 b q] at hb
          simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_network, pVote_network, Set.mem_insert_iff,
            CarryMsg.vote.injEq, reduceCtorEq, false_or] at hb
          rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
              ⟨rfl, _⟩ | ⟨rfl, _⟩ | hb
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · exact Or.inl ⟨k0, by omega, rfl⟩
          · rcases hvts b q hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
            · exact Or.inl ⟨k, by omega, h⟩
            · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
            · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
        · intro k q hm
          rw [hex.2.2.2.2.2.2.2.2.2.2 (10 * k + 3) q] at hm
          rcases hm with hm | ⟨hq10, hw, _⟩
          · simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_network, pVote_network, Set.mem_insert_iff,
              reduceCtorEq, false_or] at hm
            exact hemp3 k q hm
          · have hqcv : (s3.replicas q).currentView = v + 1 := by
              simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_replicas, pVote_currentView,
                hcv q (hon10_not_F10 q hq10)]
            omega
        · intro i
          rw [hex.2.2.2.2.2.2.1 i]
          simp only [s3, sv7, sv6, sv5, sv4, s1, pByz_replicas, pVote_committed, Set.Subset.rfl]
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : (v + 1) % 10 = 2
        · -- View `v + 1 = 10k₀ + 2`: Byz #2 proposes `blockLock10 k0` & `blockMid10 k0`; `4` votes!
          simp only [hm2, ↓reduceIte]
          have hv_eq : v = 10 * k0 + 1 := by omega
          have hdiv : (v + 1) / 10 = k0 := by omega
          obtain ⟨hqcA_k0, hvalA_k0, hpropB_k0, hvalB_k0⟩ := hqcA k0 (by omega)
          have hprev_qc : HasValidQC 3 st.network (prevQC10 k0) (prevVoters10 k0) ∧
              (prevQC10 k0).CarryValidIn 3 9 st.network := by
            cases hk0_c : k0 with
            | zero => exact ⟨Or.inl rfl, trivial⟩
            | succ m =>
              rw [prevQC10_succ]
              have hm := hqcA m (by omega)
              exact ⟨hm.1, hm.2.1⟩
          set s1 := pByz (CarryMsg.proposal (blockMid10 k0))
            (pByz (CarryMsg.proposal (blockLock10 k0)) st)
          have hrs1 : CarryReachable leader10 3 9 F10 s1 := by
            have hleadL : leader10 (blockLock10 k0).view = 2 :=
              leader10_of_mod (by decide) (by simp [blockLock10])
            have hleadM : leader10 (blockMid10 k0).view = 2 :=
              leader10_of_mod (by decide) (by simp [blockMid10])
            have hr1 : CarryReachable leader10 3 9 F10
                (pByz (CarryMsg.proposal (blockLock10 k0)) st) :=
              CarryReachable.step hr (CarryStep.byzSend (by simp [hleadL, F10]))
            exact CarryReachable.step hr1 (CarryStep.byzSend (by simp [hleadM, F10]))
          have hsub1 : st.network ⊆ s1.network :=
            (Set.subset_insert _ _).trans (Set.subset_insert _ _)
          have hmid_val : (blockMid10 k0).CarryValidIn 3 9 s1.network := by
            refine ⟨?_, hprev_qc.1.mono hsub1, hprev_qc.2.mono hsub1, hsub1 hpropB_k0,
              ?_, by simp [blockB10], Block.extends_of_parent rfl,
              hvalB_k0.mono hsub1, fun hwin u hlu huv => ?_⟩
            · simp only [prevQC10_view]; split_ifs <;> omega
            · simp only [blockB10, Block.view_direct, prevQC10_view]; split_ifs <;> omega
            · simp only [prevQC10_view] at hwin hlu huv
              split_ifs at hwin hlu
              · refine Or.inl ⟨blockB10 k0, Block.extends_of_parent rfl, ?_⟩
                simp only [blockB10, Block.view_direct]; omega
              · omega
          have hlock_val : (blockLock10 k0).CarryValidIn 3 9 s1.network :=
            ⟨by simp [blockA10], hqcA_k0.mono hsub1, hvalA_k0.mono hsub1,
              fun _ u hlu huv => by simp [blockA10] at hlu huv; omega⟩
          have h4_le : (st.replicas 4).lock.view ≤ 10 * k0 + 1 := by
            rcases hlock47 4 (by decide) with hle | ⟨_, hle⟩
            · simp only [prevQC10_view] at hle; split_ifs at hle <;> omega
            · exact hle
          set sv4 := pVote (blockLock10 k0) 4 s1
          have hrv4 : CarryReachable leader10 3 9 F10 sv4 := CarryReachable.step hrs1
            (CarryStep.honestVote (by decide)
              (by
                simp only [s1, pByz_replicas, hcv 4 (by decide), hv_eq, blockLock10,
                  Block.view_direct])
              (by
                simp only [s1, pByz_replicas, blockLock10, Block.view_direct,
                  hnv 4 (by decide) (10 * k0 + 2) (by omega)])
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
              ⟨by
                simp only [s1, pByz_replicas, blockLock10, Block.qcBlock_direct, blockA10,
                  Block.view_direct]
                exact h4_le,
                hlock_val⟩)
          have hsub4 : s1.network ⊆ sv4.network := Set.subset_insert _ _
          have hex := pExitAll_spec hon10 hon10_nodup sv4 hon10_not_F10 hrv4
          have hsub_all : st.network ⊆ (pExitAll 9 hon10 sv4).network :=
            hsub1.trans (hsub4.trans hex.2.1)
          refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub_all, ?_⟩
          · intro i hi
            have hi10 : i ∈ hon10 := by
              fin_cases i <;> first | decide | exact (hi (by decide)).elim
            rw [hex.2.2.1 i hi10]
            simp only [sv4, s1, pVote_currentView, pByz_replicas, hcv i hi]
          · intro i hi w hw
            rw [hex.2.2.2.2.1 i]
            have hne : w ≠ (blockLock10 k0).view := by simp [blockLock10]; omega
            by_cases hi4 : i = 4
            · subst hi4
              simp only [sv4, s1, pVote_votedIn_self, Function.update_of_ne hne,
                pByz_replicas, hnv 4 (by decide) w (by omega)]
            · simp only [sv4, s1, pVote_votedIn_ne _ _ _ hi4, pByz_replicas,
                hnv i hi w (by omega)]
          · intro i x
            rw [committed_iff, hex.2.2.2.2.2.2.1 i]
            simp only [sv4, s1, pVote_committed, pByz_replicas]
            exact hncm i x
          · intro k hk
            obtain ⟨h1, h2, h3, h4⟩ := hqcA k (by omega)
            exact ⟨h1.mono hsub_all, h2.mono hsub_all, hsub_all h3, h4.mono hsub_all⟩
          · intro k hk
            have hlock_ge : 10 * k + 1 ≤ ((pExitAll 9 hon10 sv4).replicas 4).lock.view := by
              rw [hex.2.2.2.1 4]
              simp only [sv4, pVote_lock_self, blockLock10, Block.qcBlock_direct, blockA10,
                Block.view_direct]
              omega
            by_cases hkk : k = k0
            · subst hkk
              have hsub_from1 : s1.network ⊆ (pExitAll 9 hon10 sv4).network :=
                hsub4.trans hex.2.1
              exact ⟨hlock_ge, hsub_from1 (Set.mem_insert _ _), hmid_val.mono hsub_from1⟩
            · obtain ⟨_, h2, h3⟩ := hlock4 k (by omega)
              exact ⟨hlock_ge, hsub_all h2, h3.mono hsub_all⟩
          · intro i hi
            rw [hdiv, hex.2.2.2.1 i]
            right
            refine ⟨by omega, ?_⟩
            by_cases hi4 : i = 4
            · subst hi4
              simp only [sv4, pVote_lock_self, blockLock10, Block.qcBlock_direct, blockA10,
                Block.view_direct, le_rfl]
            · simp only [sv4, s1, pVote_lock_ne _ _ _ hi4, pByz_replicas]
              rcases hlock47 i hi with hle | ⟨_, hle⟩
              · simp only [prevQC10_view] at hle; split_ifs at hle <;> omega
              · exact hle
          · rw [hdiv, hex.2.2.2.1 9]
            simp only [sv4, s1, pVote_lock_ne _ _ _ (by decide : (9 : P10) ≠ 4), pByz_replicas]
            exact hlock9
          · intro b hb
            rw [hex.2.2.2.2.2.2.2.2.1 b] at hb
            simp only [sv4, s1, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
              false_or, CarryMsg.proposal.injEq] at hb
            rcases hb with rfl | rfl | hb
            · exact Or.inr (Or.inl ⟨k0, by omega, Or.inr rfl⟩)
            · exact Or.inr (Or.inl ⟨k0, by omega, Or.inl rfl⟩)
            · rcases hprops b hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
              · exact Or.inl ⟨k, by omega, h⟩
              · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
              · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
          · intro b q hb
            rw [hex.2.2.2.2.2.2.2.2.2.1 b q] at hb
            simp only [sv4, s1, pVote_network, pByz_network, Set.mem_insert_iff,
              CarryMsg.vote.injEq, reduceCtorEq, false_or] at hb
            rcases hb with ⟨rfl, rfl⟩ | hb
            · exact Or.inr (Or.inl ⟨k0, by omega, rfl, rfl⟩)
            · rcases hvts b q hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
              · exact Or.inl ⟨k, by omega, h⟩
              · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
              · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
          · intro k q hm
            rw [hex.2.2.2.2.2.2.2.2.2.2 (10 * k + 3) q] at hm
            rcases hm with hm | ⟨hq10, hw, _⟩
            · simp only [sv4, s1, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
                false_or] at hm
              exact hemp3 k q hm
            · have hqcv : (sv4.replicas q).currentView = v + 1 := by
                simp only [sv4, s1, pVote_currentView, pByz_replicas, hcv q (hon10_not_F10 q hq10)]
              omega
          · intro i
            rw [hex.2.2.2.2.2.2.1 i]
            simp only [sv4, s1, pVote_committed, pByz_replicas, Set.Subset.rfl]
        · simp only [hm2, ↓reduceIte]
          by_cases hm3 : (v + 1) % 10 = 3
          · -- View `v + 1 = 10k₀ + 3`: Byz #3 proposes `blockFork10 k0`; honest `9` votes!
            simp only [hm3, ↓reduceIte]
            have hv_eq : v = 10 * k0 + 2 := by omega
            have hdiv : (v + 1) / 10 = k0 := by omega
            have hprev_qc : HasValidQC 3 st.network (prevQC10 k0) (prevVoters10 k0) ∧
                (prevQC10 k0).CarryValidIn 3 9 st.network := by
              cases hk0_c : k0 with
              | zero => exact ⟨Or.inl rfl, trivial⟩
              | succ m =>
                rw [prevQC10_succ]
                have hm := hqcA m (by omega)
                exact ⟨hm.1, hm.2.1⟩
            obtain ⟨_, hpropMid, hvalMid⟩ := hlock4 k0 (by omega)
            set sp := pByz (CarryMsg.proposal (blockFork10 k0)) st
            have hrp : CarryReachable leader10 3 9 F10 sp := by
              have hleadF : leader10 (blockFork10 k0).view = 3 :=
                leader10_of_mod (by decide) (by simp [blockFork10])
              exact CarryReachable.step hr (CarryStep.byzSend (by simp [hleadF, F10]))
            have hsubp : st.network ⊆ sp.network := Set.subset_insert _ _
            have hfork_val : (blockFork10 k0).CarryValidIn 3 9 sp.network := by
              refine ⟨?_, hprev_qc.1.mono hsubp, hprev_qc.2.mono hsubp, hsubp hpropMid,
                ?_, by simp [blockMid10],
                Block.extends_trans (Block.extends_of_parent rfl) (Block.extends_of_parent rfl),
                hvalMid.mono hsubp, fun hwin u hlu huv => ?_⟩
              · simp only [prevQC10_view]; split_ifs <;> omega
              · simp only [blockMid10, Block.view_reinstatedBlock, prevQC10_view]
                split_ifs <;> omega
              · simp only [prevQC10_view] at hwin hlu huv
                split_ifs at hwin hlu
                · by_cases hu2 : u = 10 * k0 + 2
                  · exact Or.inl ⟨blockMid10 k0, Block.extends_of_parent rfl, by
                      simp [blockMid10, hu2]⟩
                  · exact Or.inl ⟨blockB10 k0,
                      Block.extends_trans (Block.extends_of_parent rfl)
                        (Block.extends_of_parent rfl),
                      by simp only [blockB10, Block.view_direct]; omega⟩
                · omega
            set sv9 := pVote (blockFork10 k0) 9 sp
            have hrv9 : CarryReachable leader10 3 9 F10 sv9 := CarryReachable.step hrp
              (CarryStep.honestVote (by decide)
                (by
                  simp only [sp, pByz_replicas, hcv 9 (by decide), hv_eq, blockFork10,
                    Block.view_reinstatedBlock])
                (by
                  simp only [sp, pByz_replicas, blockFork10, Block.view_reinstatedBlock,
                    hnv 9 (by decide) (10 * k0 + 3) (by omega)])
                (Set.mem_insert _ _)
                ⟨by
                  simp only [sp, pByz_replicas, blockFork10, Block.qcBlock_reinstatedBlock, hlock9],
                  hfork_val⟩)
            have hsub9 : sp.network ⊆ sv9.network := Set.subset_insert _ _
            have hex := pExitAll_spec hon10 hon10_nodup sv9 hon10_not_F10 hrv9
            have hsub_all : st.network ⊆ (pExitAll 9 hon10 sv9).network :=
              hsubp.trans (hsub9.trans hex.2.1)
            refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub_all, ?_⟩
            · intro i hi
              have hi10 : i ∈ hon10 := by
                fin_cases i <;> first | decide | exact (hi (by decide)).elim
              rw [hex.2.2.1 i hi10]
              simp only [sv9, sp, pVote_currentView, pByz_replicas, hcv i hi]
            · intro i hi w hw
              rw [hex.2.2.2.2.1 i]
              have hne : w ≠ (blockFork10 k0).view := by simp [blockFork10]; omega
              by_cases hi9 : i = 9
              · subst hi9
                simp only [sv9, sp, pVote_votedIn_self, Function.update_of_ne hne,
                  pByz_replicas, hnv 9 (by decide) w (by omega)]
              · simp only [sv9, sp, pVote_votedIn_ne _ _ _ hi9, pByz_replicas,
                  hnv i hi w (by omega)]
            · intro i x
              rw [committed_iff, hex.2.2.2.2.2.2.1 i]
              simp only [sv9, sp, pVote_committed, pByz_replicas]
              exact hncm i x
            · intro k hk
              obtain ⟨h1, h2, h3, h4⟩ := hqcA k (by omega)
              exact ⟨h1.mono hsub_all, h2.mono hsub_all, hsub_all h3, h4.mono hsub_all⟩
            · intro k hk
              obtain ⟨h1, h2, h3⟩ := hlock4 k (by omega)
              refine ⟨?_, hsub_all h2, h3.mono hsub_all⟩
              rw [hex.2.2.2.1 4]
              simp only [sv9, sp, pVote_lock_ne _ _ _ (by decide : (4 : P10) ≠ 9), pByz_replicas]
              exact h1
            · intro i hi
              rw [hdiv, hex.2.2.2.1 i]
              have hne9 : i ≠ 9 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl | rfl | rfl <;> decide
              simp only [sv9, sp, pVote_lock_ne _ _ _ hne9, pByz_replicas]
              rcases hlock47 i hi with hle | ⟨_, hle⟩
              · exact Or.inl hle
              · exact Or.inr ⟨by omega, hle⟩
            · rw [hdiv, hex.2.2.2.1 9]
              simp only [sv9, pVote_lock_self, blockFork10, Block.qcBlock_reinstatedBlock, le_rfl]
            · intro b hb
              rw [hex.2.2.2.2.2.2.2.2.1 b] at hb
              simp only [sv9, sp, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
                false_or, CarryMsg.proposal.injEq] at hb
              rcases hb with rfl | hb
              · exact Or.inr (Or.inr ⟨k0, by omega, rfl⟩)
              · rcases hprops b hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
                · exact Or.inl ⟨k, by omega, h⟩
                · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
                · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
            · intro b q hb
              rw [hex.2.2.2.2.2.2.2.2.2.1 b q] at hb
              simp only [sv9, sp, pVote_network, pByz_network, Set.mem_insert_iff,
                CarryMsg.vote.injEq, reduceCtorEq, false_or] at hb
              rcases hb with ⟨rfl, rfl⟩ | hb
              · exact Or.inr (Or.inr ⟨k0, by omega, rfl, rfl⟩)
              · rcases hvts b q hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
                · exact Or.inl ⟨k, by omega, h⟩
                · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
                · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
            · intro k q hm
              rw [hex.2.2.2.2.2.2.2.2.2.2 (10 * k + 3) q] at hm
              rcases hm with hm | ⟨hq10, hw, hvn⟩
              · simp only [sv9, sp, pVote_network, pByz_network, Set.mem_insert_iff, reduceCtorEq,
                  false_or] at hm
                exact hemp3 k q hm
              · have hqnot : q ∉ F10 := hon10_not_F10 q hq10
                by_cases hq9 : q = 9
                · subst hq9
                  have h9cv : (sv9.replicas 9).currentView = 10 * k0 + 3 := by
                    simp only [sv9, sp, pVote_currentView, pByz_replicas, hcv 9 (by decide), hv_eq]
                  have hk_eq : k = k0 := by omega
                  subst hk_eq
                  simp only [sv9, pVote_votedIn_self, blockFork10, Block.view_reinstatedBlock,
                    Function.update_self, reduceCtorEq] at hvn
                · fin_cases q <;> first
                    | decide
                    | exact (hqnot (by decide)).elim
                    | exact (hq9 rfl).elim
            · intro i
              rw [hex.2.2.2.2.2.2.1 i]
              simp only [sv9, sp, pVote_committed, pByz_replicas, Set.Subset.rfl]
          · -- Honest views `10k₀ + 4 .. 10k₀ + 10`: all honest replicas exit!
            simp only [hm3, ↓reduceIte]
            have hex := pExitAll_spec hon10 hon10_nodup st hon10_not_F10 hr
            refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hex.2.1, ?_⟩
            · intro i hi
              have hi10 : i ∈ hon10 := by
                fin_cases i <;> first | decide | exact (hi (by decide)).elim
              rw [hex.2.2.1 i hi10, hcv i hi]
            · intro i hi w hw; rw [hex.2.2.2.2.1 i]; exact hnv i hi w (by omega)
            · intro i x; rw [committed_iff, hex.2.2.2.2.2.2.1 i]; exact hncm i x
            · intro k hk
              obtain ⟨h1, h2, h3, h4⟩ := hqcA k (by omega)
              exact ⟨h1.mono hex.2.1, h2.mono hex.2.1, hex.2.1 h3, h4.mono hex.2.1⟩
            · intro k hk
              obtain ⟨h1, h2, h3⟩ := hlock4 k (by omega)
              exact ⟨by rw [hex.2.2.2.1 4]; exact h1, hex.2.1 h2, h3.mono hex.2.1⟩
            · intro i hi
              rw [hex.2.2.2.1 i]
              by_cases hwrap : (v + 1) % 10 = 0
              · -- Wrapping from `10k₀ + 9` to `10(k₀ + 1)`: `prevQC10 (k₀ + 1).view = 10k₀ + 1`!
                have hdiv_succ : (v + 1) / 10 = k0 + 1 := by omega
                rw [hdiv_succ, prevQC10_view]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
                left
                rcases hlock47 i hi with hle | ⟨_, hle⟩
                · simp only [prevQC10_view] at hle
                  split_ifs at hle <;> omega
                · exact hle
              · have hdiv_same : (v + 1) / 10 = k0 := by omega
                rw [hdiv_same]
                rcases hlock47 i hi with hle | ⟨hge, hle⟩
                · exact Or.inl hle
                · exact Or.inr ⟨by omega, hle⟩
            · rw [hex.2.2.2.1 9]
              by_cases hwrap : (v + 1) % 10 = 0
              · have hdiv_succ : (v + 1) / 10 = k0 + 1 := by omega
                rw [hdiv_succ, prevQC10_view]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
                simp only [prevQC10_view] at hlock9
                split_ifs at hlock9 <;> omega
              · have hdiv_same : (v + 1) / 10 = k0 := by omega
                rw [hdiv_same]
                exact hlock9
            · intro b hb
              rw [hex.2.2.2.2.2.2.2.2.1 b] at hb
              rcases hprops b hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
              · exact Or.inl ⟨k, by omega, h⟩
              · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
              · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
            · intro b q hb
              rw [hex.2.2.2.2.2.2.2.2.2.1 b q] at hb
              rcases hvts b q hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
              · exact Or.inl ⟨k, by omega, h⟩
              · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
              · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
            · intro k q hm
              rw [hex.2.2.2.2.2.2.2.2.2.2 (10 * k + 3) q] at hm
              rcases hm with hm | ⟨hq10, hw, _⟩
              · exact hemp3 k q hm
              · rw [hcv q (hon10_not_F10 q hq10)] at hw; omega
            · intro i; rw [hex.2.2.2.2.2.2.1 i]
  -- Package `trace10State` into a `ViewTrace`.
  let tr : ViewTrace Bool leader10 3 9 F10 :=
    { state := trace10State
      reachable := fun v => by
        cases v with
        | zero => exact CarryReachable.init
        | succ m => exact (hinv10 m).1
      net_mono := fun v => (hinv10 v).2.2.2.2.2.2.2.2.2.2.2.1
      committed_mono := fun v i => (hinv10 v).2.2.2.2.2.2.2.2.2.2.2.2 i
      view_sync := fun v hv i hi => by
        cases v with
        | zero => omega
        | succ m => exact (hinv10 m).2.1 i hi }
  have hzero_comm : ∀ v i b, ¬ Committed (tr.state v) i b := by
    intro v i b
    cases v with
    | zero => exact False.elim
    | succ m => exact (hinv10 m).2.2.2.1 i b
  refine ⟨tr, ?_, fun v i b hc => (hzero_comm v i b hc).elim, ?_⟩
  · -- At EVERY honest view `v ≥ 1`, NO block `b` of view `v` satisfies `VotingRule` at all
    -- honest replicas!
    intro v hv hlead b hbv hall
    obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
    obtain ⟨hr, _, _, _, hqcA, hlock4, _, _, hprops, hvts, hemp3, _⟩ := hinv10 m
    have hnot123 : (m + 1) % 10 ≠ 1 ∧ (m + 1) % 10 ≠ 2 ∧ (m + 1) % 10 ≠ 3 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro hm <;> apply hlead <;>
        rw [leader10_of_mod (by decide) hm] <;> decide
    set k := m / 10
    have hrange : 10 * k + 4 ≤ m + 1 ∧ m + 1 ≤ 10 * k + 10 := by omega
    -- Honest replica `4` holds `lock.view ≥ 10 * k + 1`!
    have hr4 := hall 4 (by decide)
    have hlock4_ge : 10 * k + 1 ≤ ((tr.state (m + 1)).replicas 4).lock.view :=
      (hlock4 k (by omega)).1
    have hqc_ge : 10 * k + 1 ≤ b.qcBlock.view := le_trans hlock4_ge hr4.1
    obtain ⟨hqc_lt, hqc_val, _⟩ := Block.qc_valid_of_carryValid hr4.2 (by omega)
    -- Any valid QC in `(tr.state (m + 1)).network` with view `≥ 10k + 1` and `< m + 1 ≤ 10k + 10`
    -- MUST be `blockA10 k` (view `10k + 1`)!
    have hqc_eq : b.qcBlock = blockA10 k := by
      rcases hqc_val with hgen | ⟨_, _, hcard, hvot⟩
      · rw [hgen] at hqc_ge; simp at hqc_ge
      · have hcard' : 7 ≤ b.qcVoters.card := hcard
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < b.qcVoters.card)
        rcases hvts b.qcBlock q (hvot q hq) with ⟨j, hj, hbq⟩ | ⟨j, _, hbq, _⟩ | ⟨j, _, hbq, _⟩
        · have hjk : j = k := by rw [hbq] at hqc_ge hqc_lt; simp [blockA10] at hqc_ge hqc_lt; omega
          subst j; exact hbq
        · exfalso
          have hsub : b.qcVoters ⊆ ({4} : Finset P10) := by
            intro p hp
            have hv := hvot p hp
            rw [hbq] at hv
            rcases hvts (blockLock10 j) p hv with
                ⟨_, _, heq⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, heq, _⟩
            · have := congrArg Block.view heq; simp [blockLock10, blockA10] at this; omega
            · decide
            · have := congrArg Block.view heq; simp [blockLock10, blockFork10] at this; omega
          have hle : b.qcVoters.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by decide)
          omega
        · exfalso
          have hsub : b.qcVoters ⊆ ({9} : Finset P10) := by
            intro p hp
            have hv := hvot p hp
            rw [hbq] at hv
            rcases hvts (blockFork10 j) p hv with
                ⟨_, _, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, _, rfl⟩
            · have := congrArg Block.view heq; simp [blockFork10, blockA10] at this; omega
            · have := congrArg Block.view heq; simp [blockFork10, blockLock10] at this; omega
            · decide
          have hle : b.qcVoters.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by decide)
          omega
    -- Since `b.view = m + 1 ≤ (10k + 1) + 9 = b.qcBlock.view + 9`, Carry Rule applies at `10k + 3`.
    have hwin : b.view ≤ b.qcBlock.view + 9 := by rw [hbv, hqc_eq]; simp [blockA10]; omega
    rcases Block.carry_justification (u := 10 * k + 3) hr4.2 hwin
        (by rw [hqc_eq]; simp [blockA10]) (by omega) with
        ⟨c, hbc, hcv⟩ | ⟨ec, _, hev, heval⟩
    · have hne : c ≠ b := fun h => by rw [h, hbv] at hcv; omega
      have hpropc := (Block.ancestor_carryValid_and_proposal hr4.2 hbc).2.2 hne (by omega)
      rcases hprops c hpropc with ⟨j, _, rfl | rfl⟩ | ⟨j, _, rfl | rfl⟩ | ⟨j, _, rfl⟩
      · simp [blockA10] at hcv; omega
      · simp [blockB10] at hcv; omega
      · simp [blockLock10] at hcv; omega
      · simp [blockMid10] at hcv; omega
      · have hjk : j = k := by simp [blockFork10] at hcv; omega
        subst j
        have hbA : b.Extends (blockA10 k) := hqc_eq ▸ Block.extends_qcBlock_of_carryValid hr4.2
        rcases Block.extends_linear_of_common hbc hbA with hFA | hAF
        · exact blockFork10_not_extends_blockA10 k hFA
        · exact blockA10_not_extends_blockFork10 k hAF
    · have hsub : ec.signers ⊆ ({0, 4, 5, 6, 7, 8} : Finset P10) := by
        intro q hq
        have hm := heval.2 q hq
        rw [hev] at hm
        exact hemp3 k q hm
      have hle : ec.signers.card ≤ 6 := le_trans (Finset.card_le_card hsub) (by decide)
      have hge : 7 ≤ ec.signers.card := heval.1
      omega
  · intro hlive
    obtain ⟨v, i, S, _, hcard, hmem⟩ := hlive 1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact hzero_comm v i b (hmem b hb).1

end RefuteLivenessFin10

end Papers.arxiv_2508_12173
