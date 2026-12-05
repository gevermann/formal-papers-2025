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

public import Papers.arxiv_2504_02376.ZeroClusterReduction

import Mathlib.Tactic.FinCases

/-!
# Cluster Permutation Symmetry $\mathscr{S}$, Lemma 2, and Partition Count $\mathcal{N}_2$

This module formalizes the second structural symmetry property in Section IV-B
(`sec:StructualProperty`, Lemma 2 `lem:SwapPosition`, Eqs. 40–42) of Chen and Chen
(`arXiv:2504.02376v1`):

* Cluster permutation operator `permuteClusters` and two-cluster swap operator `swapClusters`
  ($\mathscr{S}$), together with action permutation `permuteAction` ($\mathscr{S}(\mathbf{p}^s)$).
* **Lemma 2 (`lem:SwapPosition`)**: $V_i(\mathscr{S}(s)) = V_i(s)$ (`lemma_2_swapPosition_via`)
  and $V(\mathscr{S}(s)) = V(s)$ (`lemma_2_swapPosition_value`), proved via invariance of
  transition probabilities under arbitrary cluster permutations (`lemma_2_permuteClusters_via`).
* Integer partition count `partitionCount` $p(N, m)$ satisfying
  $p(N, m) = p(N - m, m) + p(N - 1, m - 1)$ (`partitionCount_rec`, Eq. 42), and the reduced VIA
  subproblem count $\mathcal{N}_2$ (`reducedTruncatedProblemCount`, Eq. 41).
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators

/-! ### Cluster Permutation & Swap Operator $\mathscr{S}$ -/

/-- Permute the clusters of state $s$ by $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, s_M)$,
moving cluster $i$ to position $\sigma(i)$. -/
def permuteClusters (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters)) : ClusterState :=
  ⟨s.numClusters, s.numClusters_pos, fun i ↦ s.counts (σ.symm i)⟩

/-- Operator $\mathscr{S}(s)$ swapping the positions of clusters $a$ and $b$ in state $s$. -/
def swapClusters (s : ClusterState) (a b : Fin s.numClusters) : ClusterState :=
  permuteClusters s (Equiv.swap a b)

/-- Action $\mathscr{S}(\mathbf{p}^s)$ permuted correspondingly by $\sigma$. -/
def permuteAction (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters))
    (p : Fin s.numClusters → ℝ) : Fin (permuteClusters s σ).numClusters → ℝ :=
  fun i ↦ p (σ.symm i)

theorem permuteAction_def (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters))
    (p : Fin s.numClusters → ℝ) :
    permuteAction s σ p = fun i ↦ p (σ.symm i) := rfl

@[simp]
theorem permuteClusters_numClusters (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters)) :
    (permuteClusters s σ).numClusters = s.numClusters := rfl

@[simp]
theorem permuteClusters_counts (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters))
    (i : Fin s.numClusters) :
    (permuteClusters s σ).counts i = s.counts (σ.symm i) := rfl

@[simp]
theorem permuteClusters_refl (s : ClusterState) :
    permuteClusters s (Equiv.refl _) = s := by
  rcases s with ⟨m, hm, c⟩
  rfl

theorem permuteClusters_mul (s : ClusterState)
    (σ₁ σ₂ : Equiv.Perm (Fin s.numClusters)) :
    permuteClusters s (σ₁ * σ₂) = permuteClusters (permuteClusters s σ₂) σ₁ := by
  rcases s with ⟨m, hm, c⟩
  rfl

theorem permuteClusters_symm_apply (s : ClusterState)
    (σ : Equiv.Perm (Fin s.numClusters)) :
    permuteClusters (permuteClusters s σ) σ.symm = s := by
  rcases s with ⟨m, hm, c⟩
  unfold permuteClusters
  simp

theorem permuteClusters_apply_symm (s : ClusterState)
    (σ : Equiv.Perm (Fin s.numClusters)) :
    permuteClusters (permuteClusters s σ.symm) σ = s := by
  rcases s with ⟨m, hm, c⟩
  unfold permuteClusters
  simp

theorem permuteClusters_activeTerminals (s : ClusterState)
    (σ : Equiv.Perm (Fin s.numClusters)) :
    (permuteClusters s σ).activeTerminals = s.activeTerminals :=
  Equiv.sum_comp σ.symm s.counts

@[simp]
theorem permuteClusters_isTarget_iff (s : ClusterState)
    (σ : Equiv.Perm (Fin s.numClusters)) :
    (permuteClusters s σ).IsTarget ↔ s.IsTarget := by
  simp only [ClusterState.isTarget_def, permuteClusters_activeTerminals]

theorem isValidAction_permuteAction {s : ClusterState}
    (σ : Equiv.Perm (Fin s.numClusters)) {p : Fin s.numClusters → ℝ} (hp : IsValidAction s p) :
    IsValidAction (permuteClusters s σ) (permuteAction s σ p) :=
  fun i ↦ hp (σ.symm i)

/-- Extend a permutation on `Fin m` to `Fin (m + 1)` by fixing the newly created last cluster. -/
def extendPermSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun k :=
    Fin.lastCases (Fin.last m) (fun i ↦ (σ i).castSucc) k
  invFun k :=
    Fin.lastCases (Fin.last m) (fun i ↦ (σ.symm i).castSucc) k
  left_inv k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp
    · simp
  right_inv k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp
    · simp

@[simp]
theorem extendPermSucc_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    extendPermSucc σ (Fin.last m) = Fin.last m := by
  simp [extendPermSucc]

@[simp]
theorem extendPermSucc_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendPermSucc σ i.castSucc = (σ i).castSucc := by
  simp [extendPermSucc]

@[simp]
theorem extendPermSucc_symm_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (extendPermSucc σ).symm (Fin.last m) = Fin.last m := by
  simp [extendPermSucc]

@[simp]
theorem extendPermSucc_symm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (extendPermSucc σ).symm i.castSucc = (σ.symm i).castSucc := by
  simp [extendPermSucc]

/-- Induced permutation on a successor state $s'$ when permuting clusters of $s$ by $\sigma$. -/
def extendPermState (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters))
    (s' : ClusterState) : Equiv.Perm (Fin s'.numClusters) :=
  if h1 : s'.numClusters = s.numClusters + 1 then
    (finCongr h1).trans ((extendPermSucc σ).trans (finCongr h1.symm))
  else if h2 : s'.numClusters = s.numClusters then
    (finCongr h2).trans (σ.trans (finCongr h2.symm))
  else
    Equiv.refl _

theorem extendPermState_def (s : ClusterState) (σ : Equiv.Perm (Fin s.numClusters))
    (s' : ClusterState) :
    extendPermState s σ s' =
      if h1 : s'.numClusters = s.numClusters + 1 then
        (finCongr h1).trans ((extendPermSucc σ).trans (finCongr h1.symm))
      else if h2 : s'.numClusters = s.numClusters then
        (finCongr h2).trans (σ.trans (finCongr h2.symm))
      else
        Equiv.refl _ := rfl

private theorem transitionProb_eq_of_succ {s s' : ClusterState} (p : Fin s.numClusters → ℝ)
    (h1 : s'.numClusters = s.numClusters + 1) :
    transitionProb s p s' =
      if s'.activeTerminals = s.activeTerminals ∧
          1 < ∑ i : Fin s.numClusters, (s.counts i - s'.counts (i.castSucc.cast h1.symm)) then
        transitionProd s p (fun i ↦ s'.counts (i.castSucc.cast h1.symm))
      else 0 := by
  rw [transitionProb_def]
  exact dite_eq_left h1

private theorem transitionProb_eq_of_eq {s s' : ClusterState} (p : Fin s.numClusters → ℝ)
    (h1 : ¬ s'.numClusters = s.numClusters + 1) (h2 : s'.numClusters = s.numClusters) :
    transitionProb s p s' =
      if (s'.activeTerminals + 1 = s.activeTerminals ∧
            ∑ i : Fin s.numClusters, (s.counts i - s'.counts (i.cast h2.symm)) = 1) ∨
          s' = s then
        transitionProd s p (fun i ↦ s'.counts (i.cast h2.symm))
      else 0 := by
  rw [transitionProb_def]
  rw [dite_eq_right h1, dite_eq_left h2]

private theorem transitionProb_eq_of_ne {s s' : ClusterState} (p : Fin s.numClusters → ℝ)
    (h1 : ¬ s'.numClusters = s.numClusters + 1) (h2 : ¬ s'.numClusters = s.numClusters) :
    transitionProb s p s' = 0 := by
  rw [transitionProb_def]
  rw [dite_eq_right h1, dite_eq_right h2]

/-- Transition probabilities are invariant under simultaneous cluster permutation of $s$,
$\mathbf{p}^s$, and $s'$. -/
theorem transitionProb_permuteClusters (s : ClusterState)
    (σ : Equiv.Perm (Fin s.numClusters)) (p : Fin s.numClusters → ℝ) (s' : ClusterState) :
    transitionProb (permuteClusters s σ) (permuteAction s σ p)
      (permuteClusters s' (extendPermState s σ s')) = transitionProb s p s' := by
  rcases s with ⟨m, hm, c⟩
  rcases s' with ⟨m', hm', c'⟩
  dsimp only at σ p
  change transitionProb ⟨m, hm, fun i ↦ c (σ.symm i)⟩ (fun i ↦ p (σ.symm i))
      (permuteClusters ⟨m', hm', c'⟩ (extendPermState ⟨m, hm, c⟩ σ ⟨m', hm', c'⟩)) =
    transitionProb ⟨m, hm, c⟩ p ⟨m', hm', c'⟩
  by_cases h1 : m' = m + 1
  · have hperm_s' : permuteClusters ⟨m', hm', c'⟩
        (extendPermState ⟨m, hm, c⟩ σ ⟨m', hm', c'⟩) =
        ⟨m', hm', fun j ↦ c' (((finCongr h1).trans
          ((extendPermSucc σ).trans (finCongr h1.symm))).symm j)⟩ := by
      unfold permuteClusters extendPermState
      rw [dite_eq_left h1]
    rw [hperm_s', transitionProb_eq_of_succ _ h1, transitionProb_eq_of_succ _ h1]
    dsimp only
    have hidx : ∀ i : Fin m,
        ((finCongr h1).trans ((extendPermSucc σ).trans (finCongr h1.symm))).symm
          (i.castSucc.cast h1.symm) = (σ.symm i).castSucc.cast h1.symm := by
      intro i
      ext
      simp
    have hact :
        (⟨m', hm', fun j ↦ c' (((finCongr h1).trans
          ((extendPermSucc σ).trans (finCongr h1.symm))).symm j)⟩ : ClusterState).activeTerminals =
        (⟨m', hm', c'⟩ : ClusterState).activeTerminals :=
      Equiv.sum_comp ((finCongr h1).trans ((extendPermSucc σ).trans (finCongr h1.symm))).symm c'
    have hdiff : ∑ i : Fin m,
        (c (σ.symm i) - c' (((finCongr h1).trans
          ((extendPermSucc σ).trans (finCongr h1.symm))).symm (i.castSucc.cast h1.symm))) =
        ∑ i : Fin m, (c i - c' (i.castSucc.cast h1.symm)) := by
      refine Eq.trans ?_
        (Equiv.sum_comp σ.symm (fun i ↦ c i - c' (i.castSucc.cast h1.symm)))
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hidx]
    have hprod : transitionProd ⟨m, hm, fun i ↦ c (σ.symm i)⟩ (fun i ↦ p (σ.symm i))
        (fun i ↦ c' (((finCongr h1).trans
          ((extendPermSucc σ).trans (finCongr h1.symm))).symm (i.castSucc.cast h1.symm))) =
        transitionProd ⟨m, hm, c⟩ p (fun i ↦ c' (i.castSucc.cast h1.symm)) := by
      rw [transitionProd_def]
      refine Eq.trans ?_ (Equiv.prod_comp σ.symm (fun i ↦
        (Nat.choose (c i) (c' (i.castSucc.cast h1.symm)) : ℝ) *
          (1 - p i) ^ c' (i.castSucc.cast h1.symm) *
          p i ^ (c i - c' (i.castSucc.cast h1.symm))))
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      simp only [hidx]
    have hcond_iff :
        ((⟨m', hm', fun j ↦ c' (((finCongr h1).trans
            ((extendPermSucc σ).trans (finCongr h1.symm))).symm j)⟩ :
            ClusterState).activeTerminals =
          (⟨m, hm, fun i ↦ c (σ.symm i)⟩ : ClusterState).activeTerminals ∧
          1 < ∑ i : Fin m, (c (σ.symm i) - c' (((finCongr h1).trans
            ((extendPermSucc σ).trans (finCongr h1.symm))).symm (i.castSucc.cast h1.symm)))) ↔
        ((⟨m', hm', c'⟩ : ClusterState).activeTerminals =
          (⟨m, hm, c⟩ : ClusterState).activeTerminals ∧
          1 < ∑ i : Fin m, (c i - c' (i.castSucc.cast h1.symm))) := by
      rw [hact, show (⟨m, hm, fun i ↦ c (σ.symm i)⟩ : ClusterState).activeTerminals =
        (⟨m, hm, c⟩ : ClusterState).activeTerminals from Equiv.sum_comp σ.symm c, hdiff]
    by_cases hr : (⟨m', hm', c'⟩ : ClusterState).activeTerminals =
        (⟨m, hm, c⟩ : ClusterState).activeTerminals ∧
      1 < ∑ i : Fin m, (c i - c' (i.castSucc.cast h1.symm))
    · rw [ite_eq_left (hcond_iff.mpr hr), ite_eq_left hr]
      exact hprod
    · rw [ite_eq_right (mt hcond_iff.mp hr), ite_eq_right hr]
  · by_cases h2 : m' = m
    · subst m'
      have hperm_s' : permuteClusters ⟨m, hm', c'⟩
          (extendPermState ⟨m, hm, c⟩ σ ⟨m, hm', c'⟩) =
          ⟨m, hm', fun j ↦ c' (σ.symm j)⟩ := by
        unfold permuteClusters extendPermState
        rw [dite_eq_right h1, dite_eq_left rfl]
        rfl
      rw [hperm_s',
        @transitionProb_eq_of_eq ⟨m, hm, fun i ↦ c (σ.symm i)⟩
          ⟨m, hm', fun j ↦ c' (σ.symm j)⟩ (fun i ↦ p (σ.symm i)) h1 rfl,
        @transitionProb_eq_of_eq ⟨m, hm, c⟩ ⟨m, hm', c'⟩ p h1 rfl]
      dsimp only
      have hact :
          (⟨m, hm', fun j ↦ c' (σ.symm j)⟩ : ClusterState).activeTerminals =
          (⟨m, hm', c'⟩ : ClusterState).activeTerminals := Equiv.sum_comp σ.symm c'
      have hact0 :
          (⟨m, hm, fun i ↦ c (σ.symm i)⟩ : ClusterState).activeTerminals =
          (⟨m, hm, c⟩ : ClusterState).activeTerminals := Equiv.sum_comp σ.symm c
      have hdiff : ∑ i : Fin m, (c (σ.symm i) - c' (σ.symm (i.cast rfl))) =
          ∑ i : Fin m, (c i - c' (i.cast rfl)) :=
        Equiv.sum_comp σ.symm (fun i ↦ c i - c' (i.cast rfl))
      have hself : (⟨m, hm', fun j ↦ c' (σ.symm j)⟩ : ClusterState) =
          ⟨m, hm, fun i ↦ c (σ.symm i)⟩ ↔
          (⟨m, hm', c'⟩ : ClusterState) = ⟨m, hm, c⟩ := by
        constructor
        · intro heq
          have hce : c' = c := by
            funext j
            have hi := congrArg (fun st : ClusterState ↦
              if h : st.numClusters = m then st.counts ((σ j).cast h.symm) else 0) heq
            dsimp only at hi
            simp only [↓reduceDIte, Fin.cast_eq_self, Equiv.symm_apply_apply] at hi
            exact hi
          subst c'
          rfl
        · intro heq
          cases heq
          rfl
      have hprod : transitionProd ⟨m, hm, fun i ↦ c (σ.symm i)⟩ (fun i ↦ p (σ.symm i))
          (fun i ↦ c' (σ.symm (i.cast rfl))) =
          transitionProd ⟨m, hm, c⟩ p (fun i ↦ c' (i.cast rfl)) :=
        Equiv.prod_comp σ.symm (fun i ↦
          (Nat.choose (c i) (c' (i.cast rfl)) : ℝ) *
            (1 - p i) ^ c' (i.cast rfl) *
            p i ^ (c i - c' (i.cast rfl)))
      have hcond_iff :
          (((⟨m, hm', fun j ↦ c' (σ.symm j)⟩ : ClusterState).activeTerminals + 1 =
              (⟨m, hm, fun i ↦ c (σ.symm i)⟩ : ClusterState).activeTerminals ∧
              ∑ i : Fin m, (c (σ.symm i) - c' (σ.symm (i.cast rfl))) = 1) ∨
            (⟨m, hm', fun j ↦ c' (σ.symm j)⟩ : ClusterState) =
              ⟨m, hm, fun i ↦ c (σ.symm i)⟩) ↔
          (((⟨m, hm', c'⟩ : ClusterState).activeTerminals + 1 =
              (⟨m, hm, c⟩ : ClusterState).activeTerminals ∧
              ∑ i : Fin m, (c i - c' (i.cast rfl)) = 1) ∨
            (⟨m, hm', c'⟩ : ClusterState) = ⟨m, hm, c⟩) := by
        rw [hact, hact0, hdiff, hself]
      by_cases hr : ((⟨m, hm', c'⟩ : ClusterState).activeTerminals + 1 =
            (⟨m, hm, c⟩ : ClusterState).activeTerminals ∧
          ∑ i : Fin m, (c i - c' (i.cast rfl)) = 1) ∨
        (⟨m, hm', c'⟩ : ClusterState) = ⟨m, hm, c⟩
      · rw [ite_eq_left (hcond_iff.mpr hr), ite_eq_left hr]
        exact hprod
      · rw [ite_eq_right (mt hcond_iff.mp hr), ite_eq_right hr]
    · rw [transitionProb_eq_of_ne _ h1 h2, transitionProb_eq_of_ne _ h1 h2]

theorem mem_reachableStates_permuteClusters {s s' : ClusterState}
    (σ : Equiv.Perm (Fin s.numClusters)) (hs' : s' ∈ reachableStates s) :
    permuteClusters s' (extendPermState s σ s') ∈ reachableStates (permuteClusters s σ) := by
  rcases s with ⟨m, hm, c⟩
  dsimp only at σ
  rw [reachableStates_def] at hs' ⊢
  dsimp only at hs'
  rcases Finset.mem_union.mp hs' with hsame | hnext
  · rcases Finset.mem_image.mp hsame with ⟨d, hd, rfl⟩
    rw [Finset.mem_union]
    left
    rw [Finset.mem_image]
    refine ⟨fun i ↦ d (σ.symm i), ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hd ⊢
      intro i
      exact hd (σ.symm i)
    · unfold permuteClusters extendPermState
      rw [dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)), dite_eq_left rfl]
      rfl
  · rcases Finset.mem_image.mp hnext with ⟨d, hd, rfl⟩
    rw [Finset.mem_union]
    right
    rw [Finset.mem_image]
    refine ⟨fun i ↦ d (σ.symm i), ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hd ⊢
      intro i
      exact hd (σ.symm i)
    · unfold permuteClusters extendPermState
      rw [dite_eq_left rfl]
      have hlast :
          ((finCongr (rfl : m + 1 = m + 1)).trans
            ((extendPermSucc σ).trans (finCongr (rfl : m + 1 = m + 1)))).symm (Fin.last m) =
          Fin.last m := by
        ext
        simp
      have hcast : ∀ i : Fin m,
          ((finCongr (rfl : m + 1 = m + 1)).trans
            ((extendPermSucc σ).trans (finCongr (rfl : m + 1 = m + 1)))).symm i.castSucc =
          (σ.symm i).castSucc := by
        intro i
        ext
        simp
      refine clusterState_eq_of_cast rfl fun k : Fin (m + 1) ↦ ?_
      dsimp only
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [Fin.cast_eq_self, Fin.snoc_last, hlast]
        exact Equiv.sum_comp σ.symm (fun i ↦ c i - d i)
      · simp only [Fin.cast_eq_self, Fin.snoc_castSucc, hcast]

/-- General permutation invariance of genie-aided VIA iterates:
$V_i(\sigma \cdot s) = V_i(s)$ for every permutation $\sigma$ and iteration $i \ge 0$. -/
theorem lemma_2_permuteClusters_via (i : ℕ) (s : ClusterState)
    (σ : Equiv.Perm (Fin s.numClusters)) :
    genieVIAIter i (permuteClusters s σ) = genieVIAIter i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    by_cases hs : s.IsTarget
    · have hp : (permuteClusters s σ).IsTarget := (permuteClusters_isTarget_iff s σ).mpr hs
      rw [genieVIAIter_of_isTarget (i + 1) hp, genieVIAIter_of_isTarget (i + 1) hs]
    · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp hs
      have hp_non : (permuteClusters s σ).IsNonTarget :=
        (ClusterState.not_isTarget_iff (permuteClusters s σ)).mp
          (mt (permuteClusters_isTarget_iff s σ).mp hs)
      suffices hle : ∀ (t : ClusterState) (ht : t.IsNonTarget)
          (τ : Equiv.Perm (Fin t.numClusters)),
          genieVIAIter (i + 1) (permuteClusters t τ) ≤ genieVIAIter (i + 1) t by
        apply le_antisymm (hle s hnon σ)
        have hback := hle (permuteClusters s σ) hp_non σ.symm
        rwa [permuteClusters_symm_apply] at hback
      intro t ht τ
      have hpt_non : (permuteClusters t τ).IsNonTarget :=
        (ClusterState.not_isTarget_iff (permuteClusters t τ)).mp
          (mt (permuteClusters_isTarget_iff t τ).mp ((ClusterState.not_isTarget_iff t).mpr ht))
      simp only [genieVIAIter_succ, genieBellmanOp_of_isNonTarget _ hpt_non,
        genieBellmanOp_of_isNonTarget _ ht]
      refine le_csInf (genieBackupSet_nonempty _ t) ?_
      rintro val ⟨p, hp, rfl⟩
      let q := permuteAction t τ p
      have hq := isValidAction_permuteAction τ hp
      refine (csInf_le (genieBackupSet_bddBelow (genieVIAIter_nonneg i) (permuteClusters t τ))
        ⟨q, hq, rfl⟩).trans (le_of_eq ?_)
      rw [stateCost_of_isNonTarget hpt_non, stateCost_of_isNonTarget ht]
      congr 1
      let S₁ := (reachableStates (permuteClusters t τ)).filter
        (fun u ↦ transitionProb (permuteClusters t τ) q u ≠ 0)
      let S₂ := (reachableStates t).filter
        (fun t' ↦ transitionProb t p t' ≠ 0)
      have hsum1 : ∑ u ∈ reachableStates (permuteClusters t τ),
          transitionProb (permuteClusters t τ) q u * genieVIAIter i u =
          ∑ u ∈ S₁, transitionProb (permuteClusters t τ) q u * genieVIAIter i u := by
        symm
        exact Finset.sum_filter_of_ne fun u _ hne ↦ by
          intro h0; exact hne (by simp [h0])
      have hsum2 : ∑ t' ∈ reachableStates t,
          transitionProb t p t' * genieVIAIter i t' =
          ∑ t' ∈ S₂, transitionProb t p t' * genieVIAIter i t' := by
        symm
        exact Finset.sum_filter_of_ne fun t' _ hne ↦ by
          intro h0; exact hne (by simp [h0])
      rw [hsum1, hsum2]
      symm
      refine Finset.sum_nbij'
        (fun t' ↦ permuteClusters t' (extendPermState t τ t'))
        (fun u ↦ permuteClusters u (extendPermState t τ u).symm)
        ?_ ?_ ?_ ?_ ?_
      · intro t' ht'
        rcases Finset.mem_filter.mp ht' with ⟨ht'_r, ht'_p⟩
        refine Finset.mem_filter.mpr ⟨mem_reachableStates_permuteClusters τ ht'_r, ?_⟩
        rw [transitionProb_permuteClusters]
        exact ht'_p
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, hu_p⟩
        have hinv_back : permuteClusters (permuteClusters u (extendPermState t τ u).symm)
            (extendPermState t τ (permuteClusters u (extendPermState t τ u).symm)) = u := by
          have heq_ext : extendPermState t τ (permuteClusters u (extendPermState t τ u).symm) =
              extendPermState t τ u := rfl
          rw [heq_ext]
          exact permuteClusters_apply_symm u (extendPermState t τ u)
        have hprob_back : transitionProb t p (permuteClusters u (extendPermState t τ u).symm) =
            transitionProb (permuteClusters t τ) q u := by
          calc transitionProb t p (permuteClusters u (extendPermState t τ u).symm)
              = transitionProb (permuteClusters t τ) q
                  (permuteClusters (permuteClusters u (extendPermState t τ u).symm)
                    (extendPermState t τ (permuteClusters u (extendPermState t τ u).symm))) :=
                (transitionProb_permuteClusters t τ p _).symm
            _ = transitionProb (permuteClusters t τ) q u := by rw [hinv_back]
        refine Finset.mem_filter.mpr
          ⟨mem_reachableStates_of_transitionProb_ne_zero (by rwa [hprob_back]), ?_⟩
        rwa [hprob_back]
      · intro t' _
        have heq_ext : extendPermState t τ (permuteClusters t' (extendPermState t τ t')) =
            extendPermState t τ t' := rfl
        rw [heq_ext]
        exact permuteClusters_symm_apply t' (extendPermState t τ t')
      · intro u _
        have heq_ext : extendPermState t τ (permuteClusters u (extendPermState t τ u).symm) =
            extendPermState t τ u := rfl
        rw [heq_ext]
        exact permuteClusters_apply_symm u (extendPermState t τ u)
      · intro t' _
        rw [transitionProb_permuteClusters, ih t' (extendPermState t τ t')]

/-- **Lemma 2 (`lem:SwapPosition`)**: For every VIA iteration $i \ge 0$, every state
$s \in \mathcal{S} \cup \mathcal{T}$, and any two clusters $a, b$,
$V_i(\mathscr{S}(s)) = V_i(s)$. -/
theorem lemma_2_swapPosition_via (i : ℕ) (s : ClusterState) (a b : Fin s.numClusters) :
    genieVIAIter i (swapClusters s a b) = genieVIAIter i s :=
  lemma_2_permuteClusters_via i s (Equiv.swap a b)

/-- Corollary of Lemma 2: $V(\mathscr{S}(s)) = V(s)$ for the converged genie value function. -/
theorem lemma_2_swapPosition_value (s : ClusterState) (a b : Fin s.numClusters) :
    genieValueFunction (swapClusters s a b) = genieValueFunction s := by
  simp_rw [genieValueFunction_def, lemma_2_swapPosition_via]

/-! ### Integer Partition Function $p(N, m)$ and $\mathcal{N}_2$ -/

/-- Number $p(N, m)$ of integer partitions of $N$ into $m$ positive parts (Eq. 42):
$p(N, m) = p(N - m, m) + p(N - 1, m - 1)$ for $1 \le m \le N$, with base cases
$p(N, 1) = p(N, N) = 1$ for $N \ge 1$ and $p(N, m) = 0$ when $N = 0$, $m = 0$, or $m > N$. -/
def partitionCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | n + 1, m + 2 =>
    if m + 2 > n + 1 then
      0
    else if m + 2 = n + 1 then
      1
    else
      partitionCount (n + 1 - (m + 2)) (m + 2) + partitionCount n (m + 1)
termination_by n _ => n

@[simp]
theorem partitionCount_zero_left (m : ℕ) : partitionCount 0 m = 0 := by
  simp [partitionCount]

@[simp]
theorem partitionCount_zero_right (n : ℕ) : partitionCount n 0 = 0 := by
  cases n <;> simp [partitionCount]

theorem partitionCount_of_gt {n m : ℕ} (h : m > n) : partitionCount n m = 0 := by
  cases n with
  | zero => simp
  | succ n' =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        rw [partitionCount]
        simp [h]

theorem partitionCount_one {n : ℕ} (hn : 1 ≤ n) : partitionCount n 1 = 1 := by
  cases n with
  | zero => omega
  | succ n' => simp [partitionCount]

theorem partitionCount_self {n : ℕ} (hn : 1 ≤ n) : partitionCount n n = 1 := by
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => simp [partitionCount]
    | succ n'' =>
      rw [partitionCount]
      simp

/-- Eq. (42) recurrence: $p(N, m) = p(N - m, m) + p(N - 1, m - 1)$ for all $2 \le m \le N$. -/
theorem partitionCount_rec {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    partitionCount n m = partitionCount (n - m) m + partitionCount (n - 1) (m - 1) := by
  cases n with
  | zero => omega
  | succ n' =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        rw [partitionCount]
        have hnotgt : ¬ (m'' + 2 > n' + 1) := by omega
        rw [ite_eq_right hnotgt]
        by_cases heq : m'' + 2 = n' + 1
        · rw [ite_eq_left heq]
          have hsub1 : n' + 1 - (m'' + 2) = 0 := by omega
          have hsub2 : n' + 1 - 1 = m'' + 1 := by omega
          have hsub3 : m'' + 2 - 1 = m'' + 1 := by omega
          rw [hsub1, hsub2, hsub3, partitionCount_zero_left, zero_add,
            partitionCount_self (by omega)]
        · rw [ite_eq_right heq]
          rfl

/-- Slice of sorted positive states with $N$ active terminals across $m$ clusters
(forming $\tilde{G}^N_M$ in Section IV-B). -/
def sortedPositiveStateSlice (N m : ℕ) (hm : 0 < m) : Finset ClusterState :=
  (positiveStateSlice N m hm).filter (fun s ↦ Monotone s.counts)

/-- Eq. (41): Number of optimization problems per VIA iteration in the reduced Goal-MDP
$\mathcal{M}^-$, $\mathcal{N}_2 = \sum_{N=1}^{N_{\max}} \sum_{m=1}^{N} p(N, m)$. -/
def reducedTruncatedProblemCount (nMax : ℕ) : ℕ :=
  ∑ N ∈ Finset.Icc 1 nMax, ∑ m ∈ Finset.Icc 1 N, partitionCount N m

end Papers.arxiv_2504_02376
