module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutao Chen, Wei Chen, "An Efficient
   Reservation Protocol for Medium Access: When Tree Splitting Meets Reinforcement Learning",
   arXiv:2504.02376 (v1), https://arxiv.org/abs/2504.02376v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02376.ZeroClusterSupport

import Mathlib.Tactic.FinCases

/-!
# Lemma 1 (`lem:RemoveZeros`) and Reduced Subproblem Count $\mathcal{N}_1$

This module completes the formalization of Lemma 1 (`lem:RemoveZeros`, Eqs. 36–39) in Section IV-B
of Chen and Chen (`arXiv:2504.02376v1`):

* `lemma_1_transitionProb_pad` and mutual inverse identities
  `projectToSupport_padZerosOutsideSupport`, `padZerosOutsideSupport_projectToSupport`.
* `lemma_1_removeZeros_via`: $V_i(\mathscr{R}(s)) = V_i(s)$ for every VIA iteration $i \ge 0$ and
  every state $s \in \mathcal{S} \cup \mathcal{T}$.
* `lemma_1_removeZeros_value`: $V(\mathscr{R}(s)) = V(s)$ for the converged genie-aided value
  function.
* `nonZeroTruncatedProblemCount` ($\mathcal{N}_1$, Eq. 39) and `card_positiveStateSlice`: the
  number of VIA optimization problems per iteration after eliminating empty clusters is
  $\mathcal{N}_1 = \sum_{N=1}^{N_{\max}} \sum_{m=1}^{N} \binom{N - 1}{m - 1}$.
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators

private theorem removeZeros_counts_eq_orderIso {s : ClusterState} (hs : s.IsNonTarget)
    (j : Fin (removeZeros s).numClusters) :
    (removeZeros s).counts j =
      s.counts (((nonZeroClusters s).orderIsoOfFin rfl)
        (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1 := by
  have h1 : ∀ (r : ClusterState) (h : r = (⟨(nonZeroClusters s).card,
      (card_nonZeroClusters_pos_iff _).mpr hs,
      fun k ↦ s.counts (((nonZeroClusters s).orderIsoOfFin rfl) k).1⟩ : ClusterState))
      (k : Fin r.numClusters),
      r.counts k = s.counts (((nonZeroClusters s).orderIsoOfFin rfl)
        (k.cast (congrArg ClusterState.numClusters h))).1 := by
    rintro r rfl k
    rfl
  exact h1 _ (removeZeros_eq_orderIso hs) j

theorem lemma_1_transitionProb_pad {s : ClusterState} (hs : s.IsNonTarget)
    (q : Fin (removeZeros s).numClusters → ℝ) {u : ClusterState}
    (hu : u ∈ reachableStates (removeZeros s)) :
    transitionProb s (extendActionWithZeros s hs q) (padZerosOutsideSupport s hs u) =
      transitionProb (removeZeros s) q u ∧
    padZerosOutsideSupport s hs u ∈ reachableStates s ∧
    removeZeros (padZerosOutsideSupport s hs u) = removeZeros u := by
  have hnum_r := congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  rcases Finset.mem_union.mp hu with hu_same | hu_next
  · rcases Finset.mem_image.mp hu_same with ⟨c, hc, rfl⟩
    have hle_c : ∀ j, c j ≤ (removeZeros s).counts j := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hc) j))
    let u0 : ClusterState := ⟨(removeZeros s).numClusters, (removeZeros s).numClusters_pos, c⟩
    have h1_u : u0.numClusters ≠ (removeZeros s).numClusters + 1 :=
      Nat.ne_of_lt (Nat.lt_succ_self _)
    have h2_u : u0.numClusters = (removeZeros s).numClusters := rfl
    have hpad_eq : padZerosOutsideSupport s hs u0 =
        ⟨s.numClusters, s.numClusters_pos, fun i ↦
          if hi : i ∈ nonZeroClusters s then
            c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
          else 0⟩ := by
      rw [padZerosOutsideSupport_def]
      rw [dite_eq_right h1_u, dite_eq_left h2_u]
      rfl
    have h1_p : (padZerosOutsideSupport s hs u0).numClusters ≠ s.numClusters + 1 := by
      rw [hpad_eq]; dsimp only; omega
    have h2_p : (padZerosOutsideSupport s hs u0).numClusters = s.numClusters := by
      rw [hpad_eq]
    have hact_pad : (padZerosOutsideSupport s hs u0).activeTerminals = u0.activeTerminals := by
      rw [hpad_eq]
      rw [ClusterState.activeTerminals_def]
      dsimp only
      have hsum_nz := sum_nonZeroClusters_eq hs
        (fun i ↦ if hi : i ∈ nonZeroClusters s then c ((e.symm ⟨i, hi⟩).cast hnum_r.symm) else 0)
        (fun i hi ↦ by simp [hi])
      rw [hsum_nz]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set idx := e (j.cast hnum_r)
      rw [dite_eq_left idx.2]
      have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
        have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
        rw [heq, OrderIso.symm_apply_apply]
      rw [hsymm]
      congr 1
    have hdiff_pad : ∑ i : Fin s.numClusters,
        (s.counts i - (padZerosOutsideSupport s hs u0).counts (i.cast h2_p.symm)) =
        ∑ j : Fin (removeZeros s).numClusters, ((removeZeros s).counts j - c j) := by
      have hsum_nz := sum_nonZeroClusters_eq hs
        (fun i ↦ s.counts i - (padZerosOutsideSupport s hs u0).counts (i.cast h2_p.symm))
        fun i hi ↦ by
          have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
          omega
      rw [hsum_nz]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [removeZeros_counts_eq_orderIso hs j]
      congr 1
      clear hsum_nz
      revert h2_p
      rw [hpad_eq]
      intro h2_p
      dsimp only
      set idx := e (j.cast hnum_r)
      have hcast_idx : idx.1.cast h2_p.symm = idx.1 := Fin.ext rfl
      rw [hcast_idx, dite_eq_left idx.2]
      have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
        have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
        rw [heq, OrderIso.symm_apply_apply]
      rw [hsymm]
      exact congrArg c (Fin.ext rfl)
    have hprod_pad : transitionProd s (extendActionWithZeros s hs q)
        (fun i ↦ (padZerosOutsideSupport s hs u0).counts (i.cast h2_p.symm)) =
        transitionProd (removeZeros s) q c := by
      rw [transitionProd_def]
      refine (prod_nonZeroClusters_eq hs _ fun i hi ↦ ?_).trans ?_
      · have hi0 : s.counts i = 0 := by
          simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        have hp0 : (padZerosOutsideSupport s hs u0).counts (i.cast h2_p.symm) = 0 := by
          clear hdiff_pad
          revert h2_p
          rw [hpad_eq]
          intro h2_p
          dsimp only
          simp [hi]
        simp [hi0, hp0]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [removeZeros_counts_eq_orderIso hs j]
        set idx := e (j.cast hnum_r)
        have hact_eq : extendActionWithZeros s hs q idx.1 = q j := by
          rw [extendActionWithZeros_def]
          dsimp only
          rw [dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          exact congrArg q (Fin.ext rfl)
        have hcnt_eq : (padZerosOutsideSupport s hs u0).counts (idx.1.cast h2_p.symm) = c j := by
          clear hdiff_pad
          revert h2_p
          rw [hpad_eq]
          intro h2_p
          dsimp only
          have hcast_idx : idx.1.cast h2_p.symm = idx.1 := Fin.ext rfl
          rw [hcast_idx, dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          exact congrArg c (Fin.ext rfl)
        rw [hact_eq]
        simp only [hcnt_eq]
    have hself_iff : padZerosOutsideSupport s hs u0 = s ↔ u0 = removeZeros s := by
      constructor
      · intro heq_s
        refine clusterState_eq_of_cast h2_u fun j ↦ ?_
        have hcnt_l : (padZerosOutsideSupport s hs u0).counts
            ((e ((j.cast h2_u).cast hnum_r)).1.cast h2_p.symm) =
            s.counts (e ((j.cast h2_u).cast hnum_r)).1 := by
          have hcast_eq : ∀ (p : ClusterState) (hp : p.numClusters = s.numClusters) (heq : p = s)
              (k : Fin s.numClusters), p.counts (k.cast hp.symm) = s.counts k := by
            rintro p hp rfl k
            rfl
          exact hcast_eq _ h2_p heq_s _
        rw [removeZeros_counts_eq_orderIso hs (j.cast h2_u), ← hcnt_l]
        clear hdiff_pad hprod_pad hcnt_l
        revert h2_p
        rw [hpad_eq]
        intro h2_p
        dsimp only
        set idx := e ((j.cast h2_u).cast hnum_r)
        have hcast_idx : idx.1.cast h2_p.symm = idx.1 := Fin.ext rfl
        rw [hcast_idx, dite_eq_left idx.2]
        have hsymm : e.symm ⟨idx.1, idx.2⟩ = (j.cast h2_u).cast hnum_r := by
          have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
          rw [heq, OrderIso.symm_apply_apply]
        rw [hsymm]
        exact congrArg c (Fin.ext rfl)
      · intro heq_u
        refine clusterState_eq_of_cast h2_p fun i ↦ ?_
        have hcnt_pad : (padZerosOutsideSupport s hs u0).counts i =
            if hi : (i.cast h2_p) ∈ nonZeroClusters s then
              c ((e.symm ⟨i.cast h2_p, hi⟩).cast hnum_r.symm)
            else 0 := by
          clear hdiff_pad hprod_pad
          revert i h2_p
          rw [hpad_eq]
          intro h2_p i
          rfl
        rw [hcnt_pad]
        split_ifs with hi
        · have hj_eq : u0.counts ((e.symm ⟨i.cast h2_p, hi⟩).cast hnum_r.symm) =
              (removeZeros s).counts ((e.symm ⟨i.cast h2_p, hi⟩).cast hnum_r.symm) := by
            have hcast_eq : ∀ (u r : ClusterState) (hur : u = r) (k : Fin u.numClusters),
                u.counts k = r.counts (k.cast (congrArg ClusterState.numClusters hur)) := by
              rintro u r rfl k
              rfl
            exact (hcast_eq u0 (removeZeros s) heq_u _).trans (congrArg _ (Fin.ext rfl))
          have hr_cnt : (removeZeros s).counts ((e.symm ⟨i.cast h2_p, hi⟩).cast hnum_r.symm) =
              s.counts (e (e.symm ⟨i.cast h2_p, hi⟩)).1 := by
            rw [removeZeros_counts_eq_orderIso hs]
            congr 1
          have hek : (e (e.symm ⟨i.cast h2_p, hi⟩)).1 = i.cast h2_p :=
            congrArg Subtype.val (e.apply_symm_apply ⟨i.cast h2_p, hi⟩)
          have h_u0 : u0.counts ((e.symm ⟨i.cast h2_p, hi⟩).cast hnum_r.symm) =
              c ((e.symm ⟨i.cast h2_p, hi⟩).cast hnum_r.symm) := rfl
          rw [← h_u0, hj_eq, hr_cnt, hek]
        · simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
    have hrem_eq : removeZeros (padZerosOutsideSupport s hs u0) = removeZeros u0 := by
      rw [removeZeros_def]
      congr 1
      rw [nonZeroCountList_def]
      rw [hpad_eq]
      dsimp only
      symm
      refine filter_ne_zero_ofFn_eq_of_strictMono c _
        (fun j ↦ (e (j.cast hnum_r)).1)
        (fun a b hab ↦ e.strictMono hab)
        (fun j ↦ by
          set idx := e (j.cast hnum_r)
          rw [dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          congr 1)
        (fun i hi ↦ by
          have hmem : i ∈ nonZeroClusters s := by
            by_contra hnot
            simp [hnot] at hi
          refine ⟨(e.symm ⟨i, hmem⟩).cast hnum_r.symm, ?_⟩
          exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hmem⟩))
    refine ⟨?_, ?_, hrem_eq⟩
    · dsimp only [u0] at h1_p h1_u hact_pad hdiff_pad hself_iff hprod_pad ⊢
      simp_rw [transitionProb_def]
      rw [dite_eq_right h1_p, dite_eq_left h2_p, dite_eq_right h1_u]
      simp only [↓reduceDIte]
      rw [hact_pad, removeZeros_activeTerminals, hdiff_pad, hprod_pad]
      simp only [hself_iff, Fin.cast_refl, id_eq]
    · rw [reachableStates_def]
      rw [Finset.mem_union]
      left
      rw [Finset.mem_image]
      refine ⟨fun i ↦ if hi : i ∈ nonZeroClusters s then
          c ((e.symm ⟨i, hi⟩).cast hnum_r.symm) else 0, ?_, hpad_eq.symm⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      split_ifs with hi
      · have hle := hle_c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
        have hr_cnt : (removeZeros s).counts ((e.symm ⟨i, hi⟩).cast hnum_r.symm) =
            s.counts (e (e.symm ⟨i, hi⟩)).1 := by
          rw [removeZeros_counts_eq_orderIso hs]
          congr 1
        have hek : (e (e.symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        rw [hr_cnt, hek] at hle
        exact hle
      · exact Nat.zero_le _
  · rcases Finset.mem_image.mp hu_next with ⟨c, hc, rfl⟩
    have hle_c : ∀ j, c j ≤ (removeZeros s).counts j := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hc) j))
    let u0 : ClusterState := ⟨(removeZeros s).numClusters + 1, Nat.succ_pos _,
      Fin.snoc c (∑ j, ((removeZeros s).counts j - c j))⟩
    have h1_u : u0.numClusters = (removeZeros s).numClusters + 1 := rfl
    have hpad_eq : padZerosOutsideSupport s hs u0 =
        ⟨s.numClusters + 1, Nat.succ_pos _,
          Fin.snoc (fun i ↦
            if hi : i ∈ nonZeroClusters s then
              c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
            else 0)
            (∑ j, ((removeZeros s).counts j - c j))⟩ := by
      rw [padZerosOutsideSupport_def]
      rw [dite_eq_left h1_u]
      dsimp only [u0]
      congr 1
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp [Fin.snoc_last]
      · intro i
        simp only [Fin.cast_refl, id_eq, Fin.snoc_castSucc]
        split_ifs with hi <;> rfl
    have h1_p : (padZerosOutsideSupport s hs u0).numClusters = s.numClusters + 1 := by
      rw [hpad_eq]
    have hact_pad : (padZerosOutsideSupport s hs u0).activeTerminals = u0.activeTerminals := by
      rw [hpad_eq]
      rw [ClusterState.activeTerminals_def, ClusterState.activeTerminals_def]
      dsimp only [u0]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      have hsum_nz := sum_nonZeroClusters_eq hs
        (fun i ↦ if hi : i ∈ nonZeroClusters s then c ((e.symm ⟨i, hi⟩).cast hnum_r.symm) else 0)
        (fun i hi ↦ by simp [hi])
      rw [hsum_nz]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set idx := e (j.cast hnum_r)
      rw [dite_eq_left idx.2]
      have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
        have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
        rw [heq, OrderIso.symm_apply_apply]
      rw [hsymm]
      congr 1
    have hlast_pad :
        (padZerosOutsideSupport s hs u0).counts ((Fin.last s.numClusters).cast h1_p.symm) =
        u0.counts ((Fin.last (removeZeros s).numClusters).cast h1_u.symm) := by
      revert h1_p
      rw [hpad_eq]
      intro h1_p
      dsimp only [u0]
      simp [Fin.snoc_last]
    have hsum_diff_pad : ∑ i : Fin s.numClusters,
        (s.counts i - (padZerosOutsideSupport s hs u0).counts (i.castSucc.cast h1_p.symm)) =
        ∑ j : Fin (removeZeros s).numClusters, ((removeZeros s).counts j - c j) := by
      have hsum_nz := sum_nonZeroClusters_eq hs
        (fun i ↦ s.counts i - (padZerosOutsideSupport s hs u0).counts (i.castSucc.cast h1_p.symm))
        fun i hi ↦ by
          have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
          omega
      rw [hsum_nz]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [removeZeros_counts_eq_orderIso hs j]
      congr 1
      clear hlast_pad hsum_nz
      revert h1_p
      rw [hpad_eq]
      intro h1_p
      dsimp only
      have hcast_j : (e (j.cast hnum_r)).1.castSucc.cast h1_p.symm =
          (e (j.cast hnum_r)).1.castSucc := Fin.ext rfl
      rw [hcast_j, Fin.snoc_castSucc]
      set idx := e (j.cast hnum_r)
      rw [dite_eq_left idx.2]
      have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
        have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
        rw [heq, OrderIso.symm_apply_apply]
      rw [hsymm]
      exact congrArg c (Fin.ext rfl)
    have hprod_pad : transitionProd s (extendActionWithZeros s hs q)
        (fun i ↦ (padZerosOutsideSupport s hs u0).counts (i.castSucc.cast h1_p.symm)) =
        transitionProd (removeZeros s) q c := by
      rw [transitionProd_def]
      refine (prod_nonZeroClusters_eq hs _ fun i hi ↦ ?_).trans ?_
      · have hi0 : s.counts i = 0 := by
          simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        have hp0 : (padZerosOutsideSupport s hs u0).counts (i.castSucc.cast h1_p.symm) = 0 := by
          clear hlast_pad hsum_diff_pad
          revert h1_p
          rw [hpad_eq]
          intro h1_p
          dsimp only
          have hcast_i : i.castSucc.cast h1_p.symm = i.castSucc := Fin.ext rfl
          rw [hcast_i, Fin.snoc_castSucc]
          simp [hi]
        simp [hi0, hp0]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [removeZeros_counts_eq_orderIso hs j]
        set idx := e (j.cast hnum_r)
        have hact_eq : extendActionWithZeros s hs q idx.1 = q j := by
          rw [extendActionWithZeros_def]
          dsimp only
          rw [dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          exact congrArg q (Fin.ext rfl)
        have hcnt_eq :
            (padZerosOutsideSupport s hs u0).counts (idx.1.castSucc.cast h1_p.symm) = c j := by
          clear hlast_pad hsum_diff_pad
          revert h1_p
          rw [hpad_eq]
          intro h1_p
          dsimp only
          have hcast_idx : (idx.1.castSucc).cast h1_p.symm = idx.1.castSucc := Fin.ext rfl
          rw [hcast_idx, Fin.snoc_castSucc, dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          exact congrArg c (Fin.ext rfl)
        rw [hact_eq]
        simp only [hcnt_eq]
    have hrem_eq : removeZeros (padZerosOutsideSupport s hs u0) = removeZeros u0 := by
      rw [removeZeros_def]
      congr 1
      rw [nonZeroCountList_def]
      rw [hpad_eq]
      dsimp only [u0]
      symm
      let ι : Fin ((removeZeros s).numClusters + 1) → Fin (s.numClusters + 1) := fun k ↦
        if hk : k.1 < (removeZeros s).numClusters then
          (e ((⟨k.1, hk⟩ : Fin (removeZeros s).numClusters).cast hnum_r)).1.castSucc
        else
          Fin.last s.numClusters
      refine filter_ne_zero_ofFn_eq_of_strictMono _ _ ι ?_ ?_ ?_
      · intro a b hab
        dsimp only [ι]
        split_ifs with ha hb hb
        · exact e.strictMono hab
        · have hlt := (e ((⟨a.1, ha⟩ : Fin (removeZeros s).numClusters).cast hnum_r)).1.isLt
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          exact hlt
        · omega
        · have ha_lt := a.isLt; have hb_lt := b.isLt; dsimp only [u0] at ha_lt hb_lt; omega
      · intro k
        dsimp only [ι]
        split_ifs with hk
        · have hk_eq : k = (⟨k.1, hk⟩ : Fin (removeZeros s).numClusters).castSucc := Fin.ext rfl
          set idx := e ((⟨k.1, hk⟩ : Fin (removeZeros s).numClusters).cast hnum_r)
          have hlhs :
              (Fin.snoc (α := fun _ ↦ ℕ) c
                (∑ j, ((removeZeros s).counts j - c j)) k) = c ⟨k.1, hk⟩ := by
            have hsnoc := Fin.snoc_castSucc (α := fun _ ↦ ℕ)
              (∑ j, ((removeZeros s).counts j - c j)) c ⟨k.1, hk⟩
            exact (congrArg (Fin.snoc (α := fun _ ↦ ℕ) c
              (∑ j, ((removeZeros s).counts j - c j))) hk_eq).trans hsnoc
          rw [hlhs, Fin.snoc_castSucc, dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ =
              (⟨k.1, hk⟩ : Fin (removeZeros s).numClusters).cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          congr 1
        · have hk_eq : k = Fin.last (removeZeros s).numClusters := by
            ext; dsimp; have := k.isLt; omega
          rw [hk_eq, Fin.snoc_last, Fin.snoc_last]
      · intro i hi
        rcases Fin.lastCases
          (motive := fun x ↦ x = Fin.last s.numClusters ∨ ∃ i₀ : Fin s.numClusters, x = i₀.castSucc)
          (Or.inl rfl) (fun i₀ ↦ Or.inr ⟨i₀, rfl⟩) i with hlast | ⟨i₀, rfl⟩
        · refine ⟨Fin.last (removeZeros s).numClusters, ?_⟩
          dsimp only [ι]
          simp [hlast]
        · rw [Fin.snoc_castSucc] at hi
          have hmem : i₀ ∈ nonZeroClusters s := by
            by_contra hnot
            simp [hnot] at hi
          refine ⟨((e.symm ⟨i₀, hmem⟩).cast hnum_r.symm).castSucc, ?_⟩
          dsimp only [ι]
          simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte]
          have hcast_id :
              (Fin.cast hnum_r
                (⟨((e.symm ⟨i₀, hmem⟩).cast hnum_r.symm).1,
                  ((e.symm ⟨i₀, hmem⟩).cast hnum_r.symm).2⟩ :
                  Fin (removeZeros s).numClusters)) =
              e.symm ⟨i₀, hmem⟩ := Fin.ext rfl
          rw [hcast_id]
          exact congrArg Fin.castSucc (congrArg Subtype.val (e.apply_symm_apply ⟨i₀, hmem⟩))
    refine ⟨?_, ?_, hrem_eq⟩
    · dsimp only [u0] at h1_p h1_u hact_pad hsum_diff_pad hprod_pad ⊢
      simp_rw [transitionProb_def]
      rw [dite_eq_left h1_p]
      simp only [↓reduceDIte]
      rw [hact_pad, removeZeros_activeTerminals, hsum_diff_pad, hprod_pad]
      simp [Fin.snoc_castSucc]
    · rw [reachableStates_def]
      rw [Finset.mem_union]
      right
      rw [Finset.mem_image]
      let c_pad : Fin s.numClusters → ℕ := fun i ↦
        if hi : i ∈ nonZeroClusters s then
          c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
        else 0
      refine ⟨c_pad, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range, Nat.lt_succ_iff]
        dsimp only [c_pad]
        split_ifs with hi
        · have hle := hle_c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
          have hr_cnt : (removeZeros s).counts ((e.symm ⟨i, hi⟩).cast hnum_r.symm) =
              s.counts (e (e.symm ⟨i, hi⟩)).1 := by
            rw [removeZeros_counts_eq_orderIso hs]
            congr 1
          have hek : (e (e.symm ⟨i, hi⟩)).1 = i :=
            congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          rw [hr_cnt, hek] at hle
          exact hle
        · exact Nat.zero_le _
      · rw [hpad_eq]
        congr 1
        funext i
        rcases Fin.lastCases
          (motive := fun x ↦ x = Fin.last s.numClusters ∨ ∃ i₀ : Fin s.numClusters, x = i₀.castSucc)
          (Or.inl rfl) (fun i₀ ↦ Or.inr ⟨i₀, rfl⟩) i with hlast | ⟨i₀, rfl⟩
        · rw [hlast, Fin.snoc_last, Fin.snoc_last]
          dsimp only [c_pad]
          have hsum_nz := sum_nonZeroClusters_eq hs
            (fun i ↦ s.counts i - if hi : i ∈ nonZeroClusters s then
              c ((e.symm ⟨i, hi⟩).cast hnum_r.symm) else 0)
            fun i hi ↦ by
              have hi0 : s.counts i = 0 := by
                simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                omega
              simp [hi, hi0]
          rw [hsum_nz]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [removeZeros_counts_eq_orderIso hs j]
          congr 1
          set idx := e (j.cast hnum_r)
          rw [dite_eq_left idx.2]
          have hsymm : e.symm ⟨idx.1, idx.2⟩ = j.cast hnum_r := by
            have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
            rw [heq, OrderIso.symm_apply_apply]
          rw [hsymm]
          congr 1
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem projectToSupport_padZerosOutsideSupport {s : ClusterState} (hs : s.IsNonTarget)
    {u : ClusterState} (hu : u ∈ reachableStates (removeZeros s)) :
    projectToSupport s hs (padZerosOutsideSupport s hs u) = u := by
  have hnum_r := congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)
  have hnum_r_card : (removeZeros s).numClusters = (nonZeroClusters s).card := hnum_r
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  rcases Finset.mem_union.mp hu with hu_same | hu_next
  · rcases Finset.mem_image.mp hu_same with ⟨c, _, rfl⟩
    let u0 : ClusterState := ⟨(removeZeros s).numClusters, (removeZeros s).numClusters_pos, c⟩
    have h1_u : u0.numClusters ≠ (removeZeros s).numClusters + 1 :=
      Nat.ne_of_lt (Nat.lt_succ_self _)
    have h2_u : u0.numClusters = (removeZeros s).numClusters := rfl
    have hpad_eq : padZerosOutsideSupport s hs u0 =
        ⟨s.numClusters, s.numClusters_pos, fun i ↦
          if hi : i ∈ nonZeroClusters s then
            c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
          else 0⟩ := by
      rw [padZerosOutsideSupport_def]
      rw [dite_eq_right h1_u, dite_eq_left h2_u]
      rfl
    have h1_p : (padZerosOutsideSupport s hs u0).numClusters ≠ s.numClusters + 1 := by
      rw [hpad_eq]; dsimp only; omega
    have h2_p : (padZerosOutsideSupport s hs u0).numClusters = s.numClusters := by
      rw [hpad_eq]
    rw [projectToSupport_def]
    rw [dite_eq_right h1_p, dite_eq_left h2_p]
    refine clusterState_eq_of_cast hnum_r.symm fun j ↦ ?_
    revert j h2_p
    rw [hpad_eq]
    intro h2_p j
    dsimp only [u0]
    set idx := e j
    have hcast_idx : idx.1.cast h2_p.symm = idx.1 := Fin.ext rfl
    rw [hcast_idx, dite_eq_left idx.2]
    have hsymm : e.symm ⟨idx.1, idx.2⟩ = j := by
      have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
      rw [heq, OrderIso.symm_apply_apply]
    rw [hsymm]
  · rcases Finset.mem_image.mp hu_next with ⟨c, _, rfl⟩
    let u0 : ClusterState := ⟨(removeZeros s).numClusters + 1, Nat.succ_pos _,
      Fin.snoc c (∑ j, ((removeZeros s).counts j - c j))⟩
    have h1_u : u0.numClusters = (removeZeros s).numClusters + 1 := rfl
    have hpad_eq : padZerosOutsideSupport s hs u0 =
        ⟨s.numClusters + 1, Nat.succ_pos _,
          Fin.snoc (fun i ↦
            if hi : i ∈ nonZeroClusters s then
              c ((e.symm ⟨i, hi⟩).cast hnum_r.symm)
            else 0)
            (∑ j, ((removeZeros s).counts j - c j))⟩ := by
      rw [padZerosOutsideSupport_def]
      rw [dite_eq_left h1_u]
      dsimp only [u0]
      congr 1
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp [Fin.snoc_last]
      · intro i
        simp only [Fin.cast_refl, id_eq, Fin.snoc_castSucc]
        split_ifs with hi <;> rfl
    have h1_p : (padZerosOutsideSupport s hs u0).numClusters = s.numClusters + 1 := by
      rw [hpad_eq]
    have hnum_r1 : (nonZeroClusters s).card + 1 = (removeZeros s).numClusters + 1 :=
      congrArg (· + 1) hnum_r_card.symm
    rw [projectToSupport_def]
    rw [dite_eq_left h1_p]
    refine clusterState_eq_of_cast hnum_r1 fun k ↦ ?_
    revert k h1_p
    rw [hpad_eq]
    intro h1_p k
    dsimp only [u0]
    rcases Fin.lastCases
      (motive := fun x ↦ x = Fin.last (nonZeroClusters s).card ∨
        ∃ j : Fin (nonZeroClusters s).card, x = j.castSucc)
      (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) k with hkl | ⟨j, rfl⟩
    · rw [hkl, Fin.snoc_last]
      have hcast_lhs :
          (Fin.last s.numClusters).cast h1_p.symm = Fin.last s.numClusters := Fin.ext rfl
      have hcast_rhs : (Fin.last (nonZeroClusters s).card).cast hnum_r1 =
          Fin.last (removeZeros s).numClusters := Fin.ext hnum_r_card.symm
      rw [hcast_lhs, hcast_rhs, Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      set idx := e j
      have hcast_idx : (idx.1.castSucc).cast h1_p.symm = idx.1.castSucc := Fin.ext rfl
      rw [hcast_idx, Fin.snoc_castSucc, dite_eq_left idx.2]
      have hcast_j : j.castSucc.cast hnum_r1 = (j.cast hnum_r.symm).castSucc := by
        ext; rfl
      rw [hcast_j, Fin.snoc_castSucc]
      have hsymm : e.symm ⟨idx.1, idx.2⟩ = j := by
        have heq : (⟨idx.1, idx.2⟩ : nonZeroClusters s) = idx := Subtype.ext rfl
        rw [heq, OrderIso.symm_apply_apply]
      rw [hsymm]

theorem padZerosOutsideSupport_projectToSupport {s : ClusterState} (hs : s.IsNonTarget)
    {p : Fin s.numClusters → ℝ} {s' : ClusterState} (hprob : transitionProb s p s' ≠ 0) :
    padZerosOutsideSupport s hs (projectToSupport s hs s') = s' := by
  have hpos : 0 < (nonZeroClusters s).card := (card_nonZeroClusters_pos_iff s).mpr hs
  have hnum_r := congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)
  have hnum_r_card : (removeZeros s).numClusters = (nonZeroClusters s).card := hnum_r
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  have hcounts_le := transitionProb_ne_zero_counts_le hprob
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · have hproj_eq : projectToSupport s hs s' =
        ⟨(nonZeroClusters s).card + 1, Nat.succ_pos _,
          Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
            (s'.counts ((Fin.last s.numClusters).cast h1.symm))⟩ := by
      rw [projectToSupport_def]; rw [dite_eq_left h1]
    have h1' : (projectToSupport s hs s').numClusters = (removeZeros s).numClusters + 1 := by
      rw [hproj_eq, hnum_r_card]
    rw [padZerosOutsideSupport_def]
    rw [dite_eq_left h1']
    refine clusterState_eq_of_cast h1.symm fun k ↦ ?_
    revert k h1'
    rw [hproj_eq]
    intro h1' k
    dsimp only
    rcases Fin.lastCases
      (motive := fun x ↦ x = Fin.last s.numClusters ∨ ∃ i : Fin s.numClusters, x = i.castSucc)
      (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) k with hkl | ⟨i, rfl⟩
    · rw [hkl, Fin.snoc_last]
      have hlast_eq : (Fin.last (removeZeros s).numClusters).cast h1'.symm =
          Fin.last (nonZeroClusters s).card := by ext; dsimp; omega
      rw [hlast_eq, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      split_ifs with hi
      · have hcast_eq : (((e.symm ⟨i, hi⟩).cast hnum_r.symm).castSucc).cast h1'.symm =
            (e.symm ⟨i, hi⟩).castSucc := by ext; rfl
        rw [hcast_eq, Fin.snoc_castSucc]
        have hek : (e (e.symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        congr 1
        simp only [Fin.ext_iff, Fin.val_cast, Fin.val_castSucc]
        exact congrArg Fin.val hek
      · have hi0 : s.counts i = 0 := by
          simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        have hle := hcounts_le.1 h1 i
        omega
  · have h2 : s'.numClusters = s.numClusters := by
      rw [transitionProb_def] at hprob
      rw [dite_eq_right h1] at hprob
      by_contra h2
      rw [dite_eq_right h2] at hprob
      exact hprob rfl
    have hproj_eq : projectToSupport s hs s' =
        ⟨(nonZeroClusters s).card, hpos, fun j ↦ s'.counts ((e j).1.cast h2.symm)⟩ := by
      rw [projectToSupport_def]; rw [dite_eq_right h1, dite_eq_left h2]
    have h1' : (projectToSupport s hs s').numClusters ≠ (removeZeros s).numClusters + 1 := by
      rw [hproj_eq, hnum_r_card]; dsimp only; omega
    have h2' : (projectToSupport s hs s').numClusters = (removeZeros s).numClusters := by
      rw [hproj_eq, hnum_r_card]
    rw [padZerosOutsideSupport_def]
    rw [dite_eq_right h1', dite_eq_left h2']
    refine clusterState_eq_of_cast h2.symm fun i ↦ ?_
    revert i h2'
    rw [hproj_eq]
    intro h2' i
    dsimp only
    split_ifs with hi
    · have hek : (e (e.symm ⟨i, hi⟩)).1 = i :=
        congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      congr 1
      simp only [Fin.ext_iff, Fin.val_cast]
      exact congrArg Fin.val hek
    · have hi0 : s.counts i = 0 := by
          simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
      have hle := hcounts_le.2 h2 i
      omega

private theorem transitionProd_eq_extendActionWithZeros {s : ClusterState} (hs : s.IsNonTarget)
    (p : Fin s.numClusters → ℝ) (c : Fin s.numClusters → ℕ) :
    transitionProd s p c =
      transitionProd s (extendActionWithZeros s hs (restrictActionToNonZero s hs p)) c := by
  rw [transitionProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ nonZeroClusters s
  · have heq : extendActionWithZeros s hs (restrictActionToNonZero s hs p) i = p i := by
      rw [extendActionWithZeros_def, restrictActionToNonZero_def]
      dsimp only
      rw [dite_eq_left hi]
      congr 1
      exact congrArg Subtype.val
        (OrderIso.apply_symm_apply ((nonZeroClusters s).orderIsoOfFin rfl) ⟨i, hi⟩)
    rw [heq]
  · have hi0 : s.counts i = 0 := by
      simp only [nonZeroClusters_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    cases hc : c i with
    | zero => rw [hi0]; simp
    | succ k => rw [hi0]; simp

theorem transitionProb_eq_extendActionWithZeros {s : ClusterState} (hs : s.IsNonTarget)
    (p : Fin s.numClusters → ℝ) (s' : ClusterState) :
    transitionProb s p s' =
      transitionProb s (extendActionWithZeros s hs (restrictActionToNonZero s hs p)) s' := by
  simp_rw [transitionProb_def]
  simp only [transitionProd_eq_extendActionWithZeros hs p]

theorem lemma_1_transitionProb_pad_anyAction {s : ClusterState} (hs : s.IsNonTarget)
    (p : Fin s.numClusters → ℝ) {u : ClusterState}
    (hu : u ∈ reachableStates (removeZeros s)) :
    transitionProb s p (padZerosOutsideSupport s hs u) =
      transitionProb (removeZeros s) (restrictActionToNonZero s hs p) u := by
  rw [transitionProb_eq_extendActionWithZeros hs p]
  exact (lemma_1_transitionProb_pad hs (restrictActionToNonZero s hs p) hu).1

/-- **Lemma 1 (`lem:RemoveZeros`)**: For every VIA iteration $i \ge 0$ and every state
$s \in \mathcal{S} \cup \mathcal{T}$, $V_i(\mathscr{R}(s)) = V_i(s)$. -/
theorem lemma_1_removeZeros_via (i : ℕ) (s : ClusterState) :
    genieVIAIter i (removeZeros s) = genieVIAIter i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    by_cases hs : s.IsTarget
    · have hr : (removeZeros s).IsTarget := (removeZeros_isTarget_iff s).mpr hs
      rw [genieVIAIter_of_isTarget (i + 1) hr, genieVIAIter_of_isTarget (i + 1) hs]
    · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp hs
      have hr_non : (removeZeros s).IsNonTarget :=
        (ClusterState.not_isTarget_iff (removeZeros s)).mp
          (mt (removeZeros_isTarget_iff s).mp hs)
      simp only [genieVIAIter_succ, genieBellmanOp_of_isNonTarget _ hr_non,
        genieBellmanOp_of_isNonTarget _ hnon]
      apply le_antisymm
      · refine le_csInf (genieBackupSet_nonempty _ s) ?_
        rintro val ⟨p, hp, rfl⟩
        let q := restrictActionToNonZero s hnon p
        have hq := isValidAction_restrictActionToNonZero hnon hp
        refine (csInf_le (genieBackupSet_bddBelow (genieVIAIter_nonneg i) (removeZeros s))
          ⟨q, hq, rfl⟩).trans (le_of_eq ?_)
        rw [stateCost_of_isNonTarget hr_non, stateCost_of_isNonTarget hnon]
        congr 1
        let S₁ := (reachableStates (removeZeros s)).filter
          (fun u ↦ transitionProb (removeZeros s) q u ≠ 0)
        let S₂ := (reachableStates s).filter
          (fun s' ↦ transitionProb s p s' ≠ 0)
        have hsum1 : ∑ u ∈ reachableStates (removeZeros s),
            transitionProb (removeZeros s) q u * genieVIAIter i u =
            ∑ u ∈ S₁, transitionProb (removeZeros s) q u * genieVIAIter i u := by
          symm
          exact Finset.sum_filter_of_ne fun u _ hne ↦ by
            intro h0; exact hne (by simp [h0])
        have hsum2 : ∑ s' ∈ reachableStates s,
            transitionProb s p s' * genieVIAIter i s' =
            ∑ s' ∈ S₂, transitionProb s p s' * genieVIAIter i s' := by
          symm
          exact Finset.sum_filter_of_ne fun s' _ hne ↦ by
            intro h0; exact hne (by simp [h0])
        rw [hsum1, hsum2]
        refine Finset.sum_nbij'
          (fun u ↦ padZerosOutsideSupport s hnon u)
          (fun s' ↦ projectToSupport s hnon s')
          ?_ ?_ ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_p⟩
          obtain ⟨_, hpad_r, _⟩ := lemma_1_transitionProb_pad hnon q hu_r
          refine Finset.mem_filter.mpr ⟨hpad_r, ?_⟩
          rw [lemma_1_transitionProb_pad_anyAction hnon p hu_r]
          exact hu_p
        · intro s' hs'
          rcases Finset.mem_filter.mp hs' with ⟨_, hs'_p⟩
          obtain ⟨hproj_eq, hproj_r⟩ := lemma_1_transitionProb_project hnon hs'_p
          refine Finset.mem_filter.mpr ⟨hproj_r, ?_⟩
          rwa [hproj_eq]
        · intro u hu
          exact projectToSupport_padZerosOutsideSupport hnon (Finset.mem_filter.mp hu).1
        · intro s' hs'
          exact padZerosOutsideSupport_projectToSupport hnon (Finset.mem_filter.mp hs').2
        · intro u hu
          have hu_r := (Finset.mem_filter.mp hu).1
          obtain ⟨_, _, hrem_eq⟩ := lemma_1_transitionProb_pad hnon q hu_r
          rw [lemma_1_transitionProb_pad_anyAction hnon p hu_r]
          congr 1
          calc genieVIAIter i u
              = genieVIAIter i (removeZeros u) := (ih u).symm
            _ = genieVIAIter i (removeZeros (padZerosOutsideSupport s hnon u)) := by rw [hrem_eq]
            _ = genieVIAIter i (padZerosOutsideSupport s hnon u) := ih _
      · refine le_csInf (genieBackupSet_nonempty _ (removeZeros s)) ?_
        rintro val ⟨q, hq, rfl⟩
        let p := extendActionWithZeros s hnon q
        have hp := isValidAction_extendActionWithZeros hnon hq
        refine (csInf_le (genieBackupSet_bddBelow (genieVIAIter_nonneg i) s)
          ⟨p, hp, rfl⟩).trans (le_of_eq ?_)
        rw [stateCost_of_isNonTarget hr_non, stateCost_of_isNonTarget hnon]
        congr 1
        let S₁ := (reachableStates (removeZeros s)).filter
          (fun u ↦ transitionProb (removeZeros s) q u ≠ 0)
        let S₂ := (reachableStates s).filter
          (fun s' ↦ transitionProb s p s' ≠ 0)
        have hsum1 : ∑ u ∈ reachableStates (removeZeros s),
            transitionProb (removeZeros s) q u * genieVIAIter i u =
            ∑ u ∈ S₁, transitionProb (removeZeros s) q u * genieVIAIter i u := by
          symm
          exact Finset.sum_filter_of_ne fun u _ hne ↦ by
            intro h0; exact hne (by simp [h0])
        have hsum2 : ∑ s' ∈ reachableStates s,
            transitionProb s p s' * genieVIAIter i s' =
            ∑ s' ∈ S₂, transitionProb s p s' * genieVIAIter i s' := by
          symm
          exact Finset.sum_filter_of_ne fun s' _ hne ↦ by
            intro h0; exact hne (by simp [h0])
        rw [hsum1, hsum2]
        symm
        refine Finset.sum_nbij'
          (fun u ↦ padZerosOutsideSupport s hnon u)
          (fun s' ↦ projectToSupport s hnon s')
          ?_ ?_ ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_p⟩
          obtain ⟨hprob_eq, hpad_r, _⟩ := lemma_1_transitionProb_pad hnon q hu_r
          refine Finset.mem_filter.mpr ⟨hpad_r, ?_⟩
          rwa [hprob_eq]
        · intro s' hs'
          rcases Finset.mem_filter.mp hs' with ⟨_, hs'_p⟩
          have hs'_r := padZerosOutsideSupport_projectToSupport hnon hs'_p
          obtain ⟨_, hproj_r⟩ := lemma_1_transitionProb_project hnon hs'_p
          obtain ⟨hprob_eq, _, _⟩ := lemma_1_transitionProb_pad hnon q hproj_r
          refine Finset.mem_filter.mpr ⟨hproj_r, ?_⟩
          rw [← hprob_eq, hs'_r]
          exact hs'_p
        · intro u hu
          exact projectToSupport_padZerosOutsideSupport hnon (Finset.mem_filter.mp hu).1
        · intro s' hs'
          exact padZerosOutsideSupport_projectToSupport hnon (Finset.mem_filter.mp hs').2
        · intro u hu
          have hu_r := (Finset.mem_filter.mp hu).1
          obtain ⟨hprob_eq, _, hrem_eq⟩ := lemma_1_transitionProb_pad hnon q hu_r
          rw [hprob_eq]
          congr 1
          calc genieVIAIter i u
              = genieVIAIter i (removeZeros u) := (ih u).symm
            _ = genieVIAIter i (removeZeros (padZerosOutsideSupport s hnon u)) := by rw [hrem_eq]
            _ = genieVIAIter i (padZerosOutsideSupport s hnon u) := ih _

/-- Corollary of Lemma 1: $V(\mathscr{R}(s)) = V(s)$ for the converged genie value function. -/
theorem lemma_1_removeZeros_value (s : ClusterState) :
    genieValueFunction (removeZeros s) = genieValueFunction s := by
  simp_rw [genieValueFunction_def, lemma_1_removeZeros_via]

/-- Slice of states with $N$ active terminals across $m$ non-empty clusters. -/
def positiveStateSlice (N m : ℕ) (hm : 0 < m) : Finset ClusterState :=
  (stateSlice N m hm).filter (fun s ↦ ∀ i, 0 < s.counts i)

private theorem mem_stateSlice {N m : ℕ} {hm : 0 < m} {s : ClusterState} :
    s ∈ stateSlice N m hm ↔ s.numClusters = m ∧ s.activeTerminals = N := by
  rw [stateSlice_def]
  simp only [Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨c, ⟨_, hsum⟩, rfl⟩
    exact ⟨rfl, hsum⟩
  · rintro ⟨hnum, hact⟩
    rcases s with ⟨m', hm', c'⟩
    dsimp only at hnum hact
    subst hnum
    refine ⟨c', ⟨fun i ↦ ?_, hact⟩, rfl⟩
    have hact' : ∑ j : Fin m', c' j = N := hact
    have hle : c' i ≤ ∑ j : Fin m', c' j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c' j)) (Finset.mem_univ i)
    omega

/-- Cardinality of `positiveStateSlice N m hm` for $1 \le m \le N$ is $\binom{N - 1}{m - 1}$. -/
theorem card_positiveStateSlice {N m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ N) :
    (positiveStateSlice N m (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)).card =
      Nat.choose (N - 1) (m - 1) := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hbij : (positiveStateSlice N m hm_pos).card = (stateSlice (N - m) m hm_pos).card := by
    refine Finset.card_bij
      (fun s hs ↦
        have hmem := (Finset.mem_filter.mp hs).1
        (⟨m, hm_pos, fun j ↦ s.counts (j.cast (mem_stateSlice.mp hmem).1.symm) - 1⟩ : ClusterState))
      ?_ ?_ ?_
    · intro s hs
      obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hs
      obtain ⟨hnum, hact⟩ := mem_stateSlice.mp hmem
      refine mem_stateSlice.mpr ⟨rfl, ?_⟩
      rw [ClusterState.activeTerminals_def]
      dsimp only
      have hsum_eq : ∑ j : Fin m, (s.counts (j.cast hnum.symm) - 1) =
          (∑ j : Fin m, s.counts (j.cast hnum.symm)) - ∑ _ : Fin m, 1 := by
        have hadd : (∑ j : Fin m, (s.counts (j.cast hnum.symm) - 1)) + ∑ _ : Fin m, 1 =
            ∑ j : Fin m, s.counts (j.cast hnum.symm) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hpos _)
        omega
      have hcast_sum : ∑ j : Fin m, s.counts (j.cast hnum.symm) = s.activeTerminals :=
        Equiv.sum_comp (finCongr hnum.symm) s.counts
      rw [hsum_eq, hcast_sum, hact]
      simp
    · intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨hmem₁, hpos₁⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hmem₂, hpos₂⟩ := Finset.mem_filter.mp hs₂
      obtain ⟨hnum₁, _⟩ := mem_stateSlice.mp hmem₁
      obtain ⟨hnum₂, _⟩ := mem_stateSlice.mp hmem₂
      refine clusterState_eq_of_cast (hnum₁.trans hnum₂.symm) fun i ↦ ?_
      let j : Fin m := i.cast hnum₁
      have hj_eq : s₁.counts (j.cast hnum₁.symm) - 1 = s₂.counts (j.cast hnum₂.symm) - 1 := by
        have := congrArg (fun st : ClusterState ↦
          ∑ k : Fin m, if k = j then
            (if hk : k.1 < st.numClusters then st.counts ⟨k.1, hk⟩ else 0)
          else 0) heq
        simpa using this
      have hp₁ := hpos₁ (j.cast hnum₁.symm)
      have hp₂ := hpos₂ (j.cast hnum₂.symm)
      have hi₁ : (j.cast hnum₁.symm) = i := by ext; rfl
      have hi₂ : (j.cast hnum₂.symm) = i.cast (hnum₁.trans hnum₂.symm) := by ext; rfl
      rw [hi₁] at hj_eq hp₁
      rw [hi₂] at hj_eq hp₂
      omega
    · intro u hu
      obtain ⟨hnum, hact⟩ := mem_stateSlice.mp hu
      let s : ClusterState := ⟨m, hm_pos, fun j ↦ u.counts (j.cast hnum.symm) + 1⟩
      refine ⟨s, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_stateSlice.mpr ⟨rfl, ?_⟩, fun j ↦ Nat.succ_pos _⟩
        rw [ClusterState.activeTerminals_def]
        dsimp only [s]
        rw [Finset.sum_add_distrib]
        have hcast_sum : ∑ j : Fin m, u.counts (j.cast hnum.symm) = u.activeTerminals :=
          Equiv.sum_comp (finCongr hnum.symm) u.counts
        rw [hcast_sum, hact]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      · refine clusterState_eq_of_cast hnum.symm fun j ↦ ?_
        dsimp only [s]
        simp
  rw [hbij, card_stateSlice (N - m) m hm_pos]
  congr 1
  omega

/-- Eq. (39): Number of optimization problems per VIA iteration after removing empty clusters,
$\mathcal{N}_1 = \sum_{N=1}^{N_{\max}} \sum_{m=1}^{N} \binom{N - 1}{m - 1}$. -/
def nonZeroTruncatedProblemCount (nMax : ℕ) : ℕ :=
  ∑ N ∈ Finset.Icc 1 nMax, ∑ m ∈ Finset.Icc 1 N, Nat.choose (N - 1) (m - 1)

end Papers.arxiv_2504_02376
