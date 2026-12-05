module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06578.HomogeneousBellmanOp

/-!
# Inductive Step and Bellman Optimality Conditions on Complete Homogeneous Networks

Inductive preservation of the eight simultaneous structural invariants `(I1)`–`(I4)`, `(J1)`–`(J2)`
for `optVal k` and characterization of one-step Bellman-optimal actions on complete homogeneous
scheduling networks (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.completeInvariants_all`: all-horizon preservation of
  `completeInvariants P k` on complete homogeneous graphs.
* `Papers.arxiv_2509_06578.SchedulingNetwork.optVal_succ_of_demand_pos`: remaining at a
  non-empty demand point minimizes the one-step Bellman operator.
* `Papers.arxiv_2509_06578.SchedulingNetwork.optVal_succ_of_max_demand`: switching to a
  maximum-queue demand point minimizes the one-step Bellman operator at empty demand points or
  intermediate stages.
* `Papers.arxiv_2509_06578.SchedulingNetwork.optVal_succ_of_demand_zero_stay`: remaining at an
  empty demand point minimizes the one-step Bellman operator when all queues are zero.

## Source correspondence

* Theorem 3.5 (`\label{homogeneous_thm}`, Part 2) and Appendix E (`\label{App_homsystem}`,
  L1286–1314) of `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2509_06578
open SimpleGraph

section CompleteBellmanStep
variable {V : Type*} [Fintype V]

private lemma add_basis_right_comm (P : SchedulingNetwork V) (z : P.DemandPoint → ℕ)
    (a l : P.DemandPoint) :
    z + basisVec P a + basisVec P l = z + basisVec P l + basisVec P a :=
  add_right_comm z (basisVec P a) (basisVec P l)

private lemma sum_add_basis_eq (P : SchedulingNetwork V) (z : P.DemandPoint → ℕ)
    (p : P.DemandPoint) :
    ∑ m : P.DemandPoint, ((z + basisVec P p) m : ℝ) = (∑ m : P.DemandPoint, (z m : ℝ)) + 1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
    ← Finset.sum_erase_add (Finset.univ : Finset P.DemandPoint) (fun m ↦ (z m : ℝ))
      (Finset.mem_univ p)]
  have hother : ∑ m ∈ Finset.univ.erase p, ((z + basisVec P p) m : ℝ) =
      ∑ m ∈ Finset.univ.erase p, (z m : ℝ) := Finset.sum_congr rfl fun m hm ↦ by
    simp [basisVec_ne P (Finset.ne_of_mem_erase hm)]
  rw [hother]; simp [basisVec_self]; ring

private lemma state_moveTo_eq (P : SchedulingNetwork V) (v : V) (q : P.DemandPoint → ℕ) (a : V) :
    (⟨v, q⟩ : State P).moveTo P a = ⟨a, q⟩ :=
  State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)

private lemma queue_eq_update_add_basis [DecidableEq V] (P : SchedulingNetwork V)
    (q : P.DemandPoint → ℕ) (i : P.DemandPoint) (hq : 1 ≤ q i) :
    q = Function.update q i (q i - 1) + basisVec P i := by
  funext m; by_cases hm : m = i
  · subst hm; simp [basisVec_self]; omega
  · simp [hm, basisVec_ne P hm]

private lemma decrQueue_self_eq_update [DecidableEq V] (P : SchedulingNetwork V) (v : V)
    (q : P.DemandPoint → ℕ) (i : P.DemandPoint) :
    (⟨v, q⟩ : State P).decrQueue P i = ⟨v, Function.update q i (q i - 1)⟩ := by
  ext1
  · exact State.decrQueue_loc P _ i
  · funext m; by_cases hm : m = i
    · subst hm; rw [State.decrQueue_queue_same]; simp
    · rw [State.decrQueue_queue_ne P _ hm]; simp [hm]

private lemma decrQueue_add_basis_of_ne [DecidableEq V] (P : SchedulingNetwork V) (v : V)
    (q : P.DemandPoint → ℕ) {i j : P.DemandPoint} (hij : i ≠ j) :
    (⟨v, q + basisVec P j⟩ : State P).decrQueue P i =
      ⟨v, Function.update q i (q i - 1) + basisVec P j⟩ := by
  ext1
  · exact State.decrQueue_loc P _ i
  · funext m; by_cases hmi : m = i
    · rw [hmi, State.decrQueue_queue_same]; simp [basisVec_ne P hij]
    · rw [State.decrQueue_queue_ne P _ hmi]; simp [hmi]

private lemma optVal_decrQueue_le_of_I2 (P : SchedulingNetwork V) {k : ℕ}
    (hI2 : ∀ (v : V) (q : P.DemandPoint → ℕ) (l : P.DemandPoint),
      P.optVal k ⟨v, q⟩ ≤ P.optVal k ⟨v, q + basisVec P l⟩)
    (i : P.DemandPoint) (q : P.DemandPoint → ℕ) (hq : 1 ≤ q i) :
    P.optVal k ((⟨(i : V), q⟩ : State P).decrQueue P i) ≤ P.optVal k ⟨(i : V), q⟩ := by
  classical
  rw [decrQueue_self_eq_update]
  conv_rhs => rw [queue_eq_update_add_basis P q i hq]
  exact hI2 (i : V) _ i

private lemma basis_add_le_of_lt (P : SchedulingNetwork V) {q : P.DemandPoint → ℕ}
    {i j : P.DemandPoint} (hlt : q j < q i) (l : P.DemandPoint) :
    q j + basisVec P l j ≤ q i + basisVec P l i := by
  by_cases hlj : l = j
  · subst hlj; simp [basisVec_self, basisVec_ne P (by rintro rfl; omega : i ≠ l)]; omega
  · simp [basisVec_ne P (Ne.symm hlj)]; omega

private lemma complete_step_I1 (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (σ : Equiv.Perm P.DemandPoint) (v : V) (q : P.DemandPoint → ℕ) :
    P.optVal (k + 1) ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩ = P.optVal (k + 1) ⟨v, q⟩ := by
  rcases hk with ⟨hI1, _, _, _, _, _, _, _⟩
  have hc : P.holdingCostFn ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩ = P.holdingCostFn ⟨v, q⟩ := by
    rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq]
    congr 1; exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  rw [P.optVal_succ, P.optVal_succ, hc, inf'_perm_eq P hG k hI1 hhom σ v q]

private lemma complete_step_I1u (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (u₁ u₂ : V) (hu₁ : u₁ ∉ P.demandPoints) (hu₂ : u₂ ∉ P.demandPoints)
    (q : P.DemandPoint → ℕ) : P.optVal (k + 1) ⟨u₁, q⟩ = P.optVal (k + 1) ⟨u₂, q⟩ := by
  rcases hk with ⟨_, hI1u, _, _, _, _, _, _⟩
  have hc : P.holdingCostFn ⟨u₁, q⟩ = P.holdingCostFn ⟨u₂, q⟩ := by
    rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq]
  rw [P.optVal_succ, P.optVal_succ, hc, inf'_interm_eq P hG k hI1u hu₁ hu₂ q]

private lemma complete_step_I2 (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (v : V) (q : P.DemandPoint → ℕ) (l : P.DemandPoint) :
    P.optVal (k + 1) ⟨v, q⟩ ≤ P.optVal (k + 1) ⟨v, q + basisVec P l⟩ := by
  rcases hk with ⟨_, _, hI2, _, _, _, _, _⟩
  rw [P.optVal_succ, P.optVal_succ]
  have hc : P.holdingCostFn ⟨v, q⟩ ≤ P.holdingCostFn ⟨v, q + basisVec P l⟩ := by
    rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) P.homCost_pos.le
    exact_mod_cast (Nat.le_add_right (q m) (basisVec P l m))
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_inf'
    (P.actionSet_nonempty ⟨v, q + basisVec P l⟩)
    fun a ↦ P.stepExpect ⟨v, q + basisVec P l⟩ a (P.optVal k)
  have ha_mem' : a ∈ P.actionSet ⟨v, q⟩ := by
    simpa [SchedulingNetwork.mem_actionSet_iff] using ha_mem
  refine add_le_add hc ?_
  rw [ha_eq]
  exact (Finset.inf'_le _ ha_mem').trans (stepExpect_mono_basis P hG k hI2 v q l a)

private lemma complete_step_I3a (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (i j : P.DemandPoint) (q : P.DemandPoint → ℕ) (hq : q j ≤ q i) :
    P.optVal (k + 1) ⟨(i : V), q⟩ ≤ P.optVal (k + 1) ⟨(j : V), q⟩ := by
  classical
  rcases eq_or_lt_of_le hq with heq | hlt
  · set σ := Equiv.swap i j
    have hperm : (fun l ↦ q (σ.symm l)) = q := by
      funext l; by_cases hli : l = i
      · subst hli; simp [σ, heq]
      · by_cases hlj : l = j
        · subst hlj; simp [σ, heq]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hli hlj]
    have hloc : permNode P σ (j : V) = (i : V) := by rw [permNode_demand]; simp [σ]
    have h1 := complete_step_I1 P hG hhom hk σ (j : V) q
    rw [hloc, hperm] at h1; exact le_of_eq h1
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    have hji_ne : (i : V) ≠ (j : V) := fun h ↦ hij (Subtype.ext h)
    have hc : P.holdingCostFn ⟨(i : V), q⟩ = P.holdingCostFn ⟨(j : V), q⟩ := by
      rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq]
    have hk' := hk
    rcases hk with ⟨hI1, _, hI2, hI3a, _, hJ1, _, _⟩
    have harr_p : 0 ≤ ∑ l : P.DemandPoint, P.lam l *
        (P.optVal k ⟨(j : V), q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.lam_pos l).le
        (sub_nonneg.mpr (hI3a i j _ (basis_add_le_of_lt P hlt l)))
    have hI3a_k := hI3a i j q hq
    rw [P.optVal_succ, P.optVal_succ, hc]; refine add_le_add le_rfl ?_
    rcases Nat.eq_zero_or_pos (q j) with hj0 | hjpos
    · have hipos : 1 ≤ q i := by omega
      obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf'
        (P.actionSet_nonempty ⟨(j : V), q⟩) fun a ↦ P.stepExpect ⟨(j : V), q⟩ a (P.optVal k)
      rw [ha_eq]
      by_cases haj : a = (j : V)
      · subst haj
        refine (Finset.inf'_le _ (P.loc_mem_actionSet _)).trans ?_
        have hself_bd := self_bd_arr P
        have hdec := optVal_decrQueue_le_of_I2 P hI2 i q hipos
        have hdiff : P.stepExpect ⟨(j : V), q⟩ (j : V) (P.optVal k) -
            P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
            (1 - P.totalArrivalRate * P.uniformizationStep) *
              (P.optVal k ⟨(j : V), q⟩ - P.optVal k ⟨(i : V), q⟩) +
            P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
              (P.optVal k ⟨(j : V), q + basisVec P l⟩ -
                P.optVal k ⟨(i : V), q + basisVec P l⟩) +
            P.uniformizationStep * P.mu i *
              (P.optVal k ⟨(i : V), q⟩ - P.optVal k ((⟨(i : V), q⟩ : State P).decrQueue P i)) := by
          rw [stepExpect_complete_idle P (Or.inr ⟨j.2, hj0⟩),
            stepExpect_complete_serve P i.2 hipos, P.totalArrivalRate_def]
          simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr hI3a_k),
          mul_nonneg P.uniformizationStep_pos.le harr_p,
          mul_nonneg (mul_nonneg P.uniformizationStep_pos.le (P.mu_pos i).le) (sub_nonneg.mpr hdec)]
      · by_cases hai : a = (i : V)
        · subst hai
          refine (Finset.inf'_le _ (P.loc_mem_actionSet _)).trans ?_
          have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
          have hdec := optVal_decrQueue_le_of_I2 P hI2 i q hipos
          have hdiff : P.stepExpect ⟨(j : V), q⟩ (i : V) (P.optVal k) -
              P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
              (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
                (P.optVal k ⟨(j : V), q⟩ - P.optVal k ⟨(i : V), q⟩) +
              P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
                (P.optVal k ⟨(j : V), q + basisVec P l⟩ -
                  P.optVal k ⟨(i : V), q + basisVec P l⟩) +
              P.uniformizationStep * P.mu i *
                (P.optVal k ⟨(i : V), q⟩ -
                  P.optVal k ((⟨(i : V), q⟩ : State P).decrQueue P i)) := by
            rw [stepExpect_complete_switch P hG hji_ne, stepExpect_complete_serve P i.2 hipos,
              state_moveTo_eq, P.totalArrivalRate_def]
            simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          linarith [mul_nonneg hself_bd (sub_nonneg.mpr hI3a_k),
            mul_nonneg P.uniformizationStep_pos.le harr_p,
            mul_nonneg (mul_nonneg P.uniformizationStep_pos.le (P.mu_pos i).le)
              (sub_nonneg.mpr hdec)]
        · have ha_mem_i : a ∈ P.actionSet ⟨(i : V), q⟩ := by
            rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; exact Or.inr (Ne.symm hai)
          refine (Finset.inf'_le _ ha_mem_i).trans ?_
          have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
          have hdiff : P.stepExpect ⟨(j : V), q⟩ a (P.optVal k) -
              P.stepExpect ⟨(i : V), q⟩ a (P.optVal k) =
              (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
                (P.optVal k ⟨(j : V), q⟩ - P.optVal k ⟨(i : V), q⟩) +
              P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
                (P.optVal k ⟨(j : V), q + basisVec P l⟩ -
                  P.optVal k ⟨(i : V), q + basisVec P l⟩) := by
            rw [stepExpect_complete_switch P hG haj, stepExpect_complete_switch P hG hai,
              state_moveTo_eq, state_moveTo_eq, P.totalArrivalRate_def]
            simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          linarith [mul_nonneg hself_bd (sub_nonneg.mpr hI3a_k),
            mul_nonneg P.uniformizationStep_pos.le harr_p]
    · have hipos : 1 ≤ q i := by omega
      have hmin_i : (P.actionSet ⟨(i : V), q⟩).inf' (P.actionSet_nonempty _)
            (fun a ↦ P.stepExpect ⟨(i : V), q⟩ a (P.optVal k)) =
          P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) :=
        le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _))
          (Finset.le_inf' _ _ fun a _ ↦ complete_bellman_serve_optimal P hG hhom hk' hipos a)
      have hmin_j : (P.actionSet ⟨(j : V), q⟩).inf' (P.actionSet_nonempty _)
            (fun a ↦ P.stepExpect ⟨(j : V), q⟩ a (P.optVal k)) =
          P.stepExpect ⟨(j : V), q⟩ (j : V) (P.optVal k) :=
        le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _))
          (Finset.le_inf' _ _ fun a _ ↦ complete_bellman_serve_optimal P hG hhom hk' hjpos a)
      rw [hmin_i, hmin_j]
      set qi := Function.update q i (q i - 1)
      set z : P.DemandPoint → ℕ := Function.update qi j (q j - 1)
      have hqi_eq : q = qi + basisVec P i := queue_eq_update_add_basis P q i hipos
      have hqi_j : qi j = q j := Function.update_of_ne hij.symm _ _
      have hqi_eq2 : qi = z + basisVec P j := by
        simpa [z, hqi_j] using queue_eq_update_add_basis P qi j (hqi_j ▸ hjpos)
      have hdec_i : (⟨(i : V), q⟩ : State P).decrQueue P i = ⟨(i : V), z + basisVec P j⟩ := by
        rw [decrQueue_self_eq_update, ← hqi_eq2]
      have hdec_j : (⟨(j : V), q⟩ : State P).decrQueue P j = ⟨(j : V), z + basisVec P i⟩ := by
        rw [hqi_eq, decrQueue_add_basis_of_ne P (j : V) qi hij.symm, hqi_j]
      have hz_le : z j ≤ z i := by
        have hzi : z i = q i - 1 := by simp [z, qi, hij]
        have hzj : z j = q j - 1 := by simp [z]
        omega
      have hdec_le := optVal_swap_ge_le P hI1 hJ1 z hz_le
      have hself_bd := self_bd_of_le P (hhom.mu_eq i ▸ P.mu_le_maxServiceSwitchRate i)
      have hdiff : P.stepExpect ⟨(j : V), q⟩ (j : V) (P.optVal k) -
          P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
          (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
            (P.optVal k ⟨(j : V), q⟩ - P.optVal k ⟨(i : V), q⟩) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
            (P.optVal k ⟨(j : V), q + basisVec P l⟩ -
              P.optVal k ⟨(i : V), q + basisVec P l⟩) +
          P.uniformizationStep * P.homMu *
            (P.optVal k ⟨(j : V), z + basisVec P i⟩ -
              P.optVal k ⟨(i : V), z + basisVec P j⟩) := by
        rw [stepExpect_complete_serve P j.2 (by exact hjpos),
          stepExpect_complete_serve P i.2 (by exact hipos),
          hhom.mu_eq j, hhom.mu_eq i, hdec_i, hdec_j, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr hI3a_k),
        mul_nonneg P.uniformizationStep_pos.le harr_p,
        mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le)
          (sub_nonneg.mpr hdec_le)]

private lemma complete_step_I3b (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (i : P.DemandPoint) (u : V) (hu : u ∉ P.demandPoints) (q : P.DemandPoint → ℕ) :
    P.optVal (k + 1) ⟨(i : V), q⟩ ≤ P.optVal (k + 1) ⟨u, q⟩ := by
  classical
  rcases hk with ⟨_, _, hI2, _, hI3b, _, _, _⟩
  have hc : P.holdingCostFn ⟨(i : V), q⟩ = P.holdingCostFn ⟨u, q⟩ := by
    rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq]
  rw [P.optVal_succ, P.optVal_succ, hc]; refine add_le_add le_rfl ?_
  obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty ⟨u, q⟩)
    fun a ↦ P.stepExpect ⟨u, q⟩ a (P.optVal k)
  rw [ha_eq]
  have hI3b_k := hI3b i u hu
  have harr_p : 0 ≤ ∑ l : P.DemandPoint, P.lam l *
      (P.optVal k ⟨u, q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.lam_pos l).le (sub_nonneg.mpr (hI3b_k _))
  by_cases hau : a = u
  · rw [hau]
    refine (Finset.inf'_le _ (P.loc_mem_actionSet _)).trans ?_
    have hself_bd := self_bd_arr P
    rcases Nat.eq_zero_or_pos (q i) with hi0 | hipos
    · have hdiff : P.stepExpect ⟨u, q⟩ u (P.optVal k) -
          P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
          (1 - P.totalArrivalRate * P.uniformizationStep) *
            (P.optVal k ⟨u, q⟩ - P.optVal k ⟨(i : V), q⟩) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
            (P.optVal k ⟨u, q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) := by
        rw [stepExpect_complete_idle P (Or.inl hu),
          stepExpect_complete_idle P (Or.inr ⟨i.2, hi0⟩), P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI3b_k q)),
        mul_nonneg P.uniformizationStep_pos.le harr_p]
    · have hipos1 : 1 ≤ q i := hipos
      have hdec := optVal_decrQueue_le_of_I2 P hI2 i q hipos1
      have hdiff : P.stepExpect ⟨u, q⟩ u (P.optVal k) -
          P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
          (1 - P.totalArrivalRate * P.uniformizationStep) *
            (P.optVal k ⟨u, q⟩ - P.optVal k ⟨(i : V), q⟩) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
            (P.optVal k ⟨u, q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) +
          P.uniformizationStep * P.mu i *
            (P.optVal k ⟨(i : V), q⟩ - P.optVal k ((⟨(i : V), q⟩ : State P).decrQueue P i)) := by
        rw [stepExpect_complete_idle P (Or.inl hu),
          stepExpect_complete_serve P (x := ⟨(i : V), q⟩) i.2 hipos1, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI3b_k q)),
        mul_nonneg P.uniformizationStep_pos.le harr_p,
        mul_nonneg (mul_nonneg P.uniformizationStep_pos.le (P.mu_pos i).le) (sub_nonneg.mpr hdec)]
  · by_cases hai : a = (i : V)
    · subst hai
      refine (Finset.inf'_le _ (P.loc_mem_actionSet _)).trans ?_
      have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
      rcases Nat.eq_zero_or_pos (q i) with hi0 | hipos
      · have hdiff : P.stepExpect ⟨u, q⟩ (i : V) (P.optVal k) -
            P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
            (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
              (P.optVal k ⟨u, q⟩ - P.optVal k ⟨(i : V), q⟩) +
            P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
              (P.optVal k ⟨u, q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) := by
          rw [stepExpect_complete_switch P hG hau,
            stepExpect_complete_idle P (Or.inr ⟨i.2, hi0⟩), state_moveTo_eq,
            P.totalArrivalRate_def]
          simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI3b_k q)),
          mul_nonneg P.uniformizationStep_pos.le harr_p]
      · have hipos1 : 1 ≤ q i := hipos
        have hdec := optVal_decrQueue_le_of_I2 P hI2 i q hipos1
        have hdiff : P.stepExpect ⟨u, q⟩ (i : V) (P.optVal k) -
            P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
            (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
              (P.optVal k ⟨u, q⟩ - P.optVal k ⟨(i : V), q⟩) +
            P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
              (P.optVal k ⟨u, q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) +
            P.uniformizationStep * P.mu i *
              (P.optVal k ⟨(i : V), q⟩ - P.optVal k ((⟨(i : V), q⟩ : State P).decrQueue P i)) := by
          rw [stepExpect_complete_switch P hG hau,
            stepExpect_complete_serve P (x := ⟨(i : V), q⟩) i.2 hipos1,
            state_moveTo_eq, P.totalArrivalRate_def]
          simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI3b_k q)),
          mul_nonneg P.uniformizationStep_pos.le harr_p,
          mul_nonneg (mul_nonneg P.uniformizationStep_pos.le (P.mu_pos i).le) (sub_nonneg.mpr hdec)]
    · have ha_mem_i : a ∈ P.actionSet ⟨(i : V), q⟩ := by
        rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; exact Or.inr (Ne.symm hai)
      refine (Finset.inf'_le _ ha_mem_i).trans ?_
      have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
      have hdiff : P.stepExpect ⟨u, q⟩ a (P.optVal k) -
          P.stepExpect ⟨(i : V), q⟩ a (P.optVal k) =
          (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
            (P.optVal k ⟨u, q⟩ - P.optVal k ⟨(i : V), q⟩) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
            (P.optVal k ⟨u, q + basisVec P l⟩ - P.optVal k ⟨(i : V), q + basisVec P l⟩) := by
        rw [stepExpect_complete_switch P hG hau, stepExpect_complete_switch P hG hai,
          state_moveTo_eq, state_moveTo_eq, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI3b_k q)),
        mul_nonneg P.uniformizationStep_pos.le harr_p]

private lemma complete_step_J1 (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (i j : P.DemandPoint) (z : P.DemandPoint → ℕ) :
    P.optVal (k + 1) ⟨(j : V), z + basisVec P j⟩ ≤
      P.optVal (k + 1) ⟨(j : V), z + basisVec P i⟩ := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  · have hc : P.holdingCostFn ⟨(j : V), z + basisVec P j⟩ =
        P.holdingCostFn ⟨(j : V), z + basisVec P i⟩ := by
      rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq, sum_add_basis_eq, sum_add_basis_eq]
    rw [P.optVal_succ, P.optVal_succ, hc]; refine add_le_add le_rfl ?_
    rcases hk with ⟨hI1, hI1u, hI2, hI3a, hI3b, hJ1, hJ2, hI4⟩
    have hk' : completeInvariants P k := ⟨hI1, hI1u, hI2, hI3a, hI3b, hJ1, hJ2, hI4⟩
    have hJ1_k := hJ1 i j
    have harr_p : 0 ≤ ∑ l : P.DemandPoint, P.lam l *
        (P.optVal k ⟨(j : V), z + basisVec P i + basisVec P l⟩ -
          P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩) := by
      refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.lam_pos l).le (sub_nonneg.mpr ?_)
      rw [add_basis_right_comm P z j l, add_basis_right_comm P z i l]
      exact hJ1_k (z + basisVec P l)
    have hqj_pos : 1 ≤ (z + basisVec P j) j := by
      change 1 ≤ z j + basisVec P j j; simp [basisVec_self]
    refine (Finset.inf'_le _ (P.loc_mem_actionSet _)).trans ?_
    rcases Nat.eq_zero_or_pos (z j) with hzj0 | hzj_pos
    · have hzi0 : (z + basisVec P i) j = 0 := by simp [hzj0, basisVec_ne P hij.symm]
      obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf'
        (P.actionSet_nonempty ⟨(j : V), z + basisVec P i⟩)
        fun a ↦ P.stepExpect ⟨(j : V), z + basisVec P i⟩ a (P.optVal k)
      rw [ha_eq]
      by_cases haj : a = (j : V)
      · subst haj
        have hself_bd := self_bd_of_le P (hhom.mu_eq j ▸ P.mu_le_maxServiceSwitchRate j)
        have h_le : P.optVal k ⟨(j : V), z⟩ ≤ P.optVal k ⟨(j : V), z + basisVec P i⟩ :=
          (hI2 (j : V) z j).trans (hJ1_k z)
        have hdiff : P.stepExpect ⟨(j : V), z + basisVec P i⟩ (j : V) (P.optVal k) -
            P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k) =
            (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
              (P.optVal k ⟨(j : V), z + basisVec P i⟩ - P.optVal k ⟨(j : V), z + basisVec P j⟩) +
            P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
              (P.optVal k ⟨(j : V), z + basisVec P i + basisVec P l⟩ -
                P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩) +
            P.uniformizationStep * P.homMu *
              (P.optVal k ⟨(j : V), z + basisVec P i⟩ - P.optVal k ⟨(j : V), z⟩) := by
          rw [stepExpect_complete_idle P (Or.inr ⟨j.2, hzi0⟩),
            stepExpect_complete_serve P j.2 hqj_pos, hhom.mu_eq j, decrQueue_add_basis,
            P.totalArrivalRate_def]
          simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hJ1_k z)),
          mul_nonneg P.uniformizationStep_pos.le harr_p,
          mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le) (sub_nonneg.mpr h_le)]
      · have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
        have hbr : P.switchRate * (P.optVal k ⟨(j : V), z + basisVec P j⟩ -
              P.optVal k ⟨a, z + basisVec P i⟩) ≤
            P.homMu * (P.optVal k ⟨(j : V), z + basisVec P j⟩ - P.optVal k ⟨(j : V), z⟩) := by
          by_cases haD : a ∈ P.demandPoints
          · set l : P.DemandPoint := ⟨a, haD⟩
            have hjl : j ≠ l := fun h ↦ haj (congrArg Subtype.val h.symm)
            have h1 := hI4 j l z hjl
            have h2 := hJ1 i l z
            linarith [mul_le_mul_of_nonneg_left h2 P.switchRate_pos.le]
          · have h1 := (hJ1_k z).trans (hI3b j a haD (z + basisVec P i))
            have h2 := hI2 (j : V) z j
            linarith [mul_nonpos_of_nonneg_of_nonpos P.switchRate_pos.le (sub_nonpos.mpr h1),
              mul_nonneg P.homMu_pos.le (sub_nonneg.mpr h2)]
        have hdiff : P.stepExpect ⟨(j : V), z + basisVec P i⟩ a (P.optVal k) -
            P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k) =
            (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
              (P.optVal k ⟨(j : V), z + basisVec P i⟩ - P.optVal k ⟨(j : V), z + basisVec P j⟩) +
            P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
              (P.optVal k ⟨(j : V), z + basisVec P i + basisVec P l⟩ -
                P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩) +
            P.uniformizationStep * (P.homMu *
                (P.optVal k ⟨(j : V), z + basisVec P j⟩ - P.optVal k ⟨(j : V), z⟩) -
              P.switchRate * (P.optVal k ⟨(j : V), z + basisVec P j⟩ -
                P.optVal k ⟨a, z + basisVec P i⟩)) := by
          rw [stepExpect_complete_switch P hG haj, stepExpect_complete_serve P j.2 hqj_pos,
            hhom.mu_eq j, decrQueue_add_basis, state_moveTo_eq, P.totalArrivalRate_def]
          simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hJ1_k z)),
          mul_nonneg P.uniformizationStep_pos.le harr_p,
          mul_nonneg P.uniformizationStep_pos.le (sub_nonneg.mpr hbr)]
    · have hqi_pos : 1 ≤ (z + basisVec P i) j := by change 1 ≤ z j + basisVec P i j; omega
      have hmin_i : (P.actionSet ⟨(j : V), z + basisVec P i⟩).inf' (P.actionSet_nonempty _)
            (fun a ↦ P.stepExpect ⟨(j : V), z + basisVec P i⟩ a (P.optVal k)) =
          P.stepExpect ⟨(j : V), z + basisVec P i⟩ (j : V) (P.optVal k) :=
        le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _)) (Finset.le_inf' _ _ fun a _ ↦
          complete_bellman_serve_optimal P hG hhom hk' (i := j) hqi_pos a)
      rw [hmin_i]
      set z' : P.DemandPoint → ℕ := Function.update z j (z j - 1)
      have hz_eq : z = z' + basisVec P j := queue_eq_update_add_basis P z j hzj_pos
      have hdec_i : (⟨(j : V), z + basisVec P i⟩ : State P).decrQueue P j =
          ⟨(j : V), z' + basisVec P i⟩ := decrQueue_add_basis_of_ne P (j : V) z hij.symm
      have hself_bd := self_bd_of_le P (hhom.mu_eq j ▸ P.mu_le_maxServiceSwitchRate j)
      have hdiff : P.stepExpect ⟨(j : V), z + basisVec P i⟩ (j : V) (P.optVal k) -
          P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k) =
          (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
            (P.optVal k ⟨(j : V), z + basisVec P i⟩ - P.optVal k ⟨(j : V), z + basisVec P j⟩) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
            (P.optVal k ⟨(j : V), z + basisVec P i + basisVec P l⟩ -
              P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩) +
          P.uniformizationStep * P.homMu *
            (P.optVal k ⟨(j : V), z' + basisVec P i⟩ -
              P.optVal k ⟨(j : V), z' + basisVec P j⟩) := by
        rw [stepExpect_complete_serve P j.2 (by exact hqi_pos),
          stepExpect_complete_serve P j.2 (by exact hqj_pos),
          hhom.mu_eq j, decrQueue_add_basis, hdec_i, hz_eq, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hJ1_k z)),
        mul_nonneg P.uniformizationStep_pos.le harr_p,
        mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le)
          (sub_nonneg.mpr (hJ1 i j z'))]

private lemma complete_step_J2 (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (u : V) (a b : P.DemandPoint) (z : P.DemandPoint → ℕ)
    (hua : u ≠ (a : V)) (hub : u ≠ (b : V)) (hz : z b ≤ z a) :
    P.optVal (k + 1) ⟨u, z + basisVec P a⟩ ≤ P.optVal (k + 1) ⟨u, z + basisVec P b⟩ := by
  classical
  rcases eq_or_lt_of_le hz with heq | hlt
  · set σ := Equiv.swap a b
    have hloc : permNode P σ u = u := by
      by_cases hu : u ∈ P.demandPoints
      · rw [permNode_demand P σ ⟨u, hu⟩]; set d : P.DemandPoint := ⟨u, hu⟩
        have hda : d ≠ a := fun h ↦ hua (congrArg Subtype.val h)
        have hdb : d ≠ b := fun h ↦ hub (congrArg Subtype.val h)
        simp [σ, Equiv.swap_apply_of_ne_of_ne hda hdb, d]
      · exact permNode_notMem P σ hu
    have hq_perm : (fun l ↦ (z + basisVec P b) (σ.symm l)) = z + basisVec P a := by
      funext l; by_cases hla : l = a
      · subst hla; by_cases hab : l = b
        · subst hab; simp [σ]
        · simp [σ, heq, basisVec_self]
      · by_cases hlb : l = b
        · subst hlb; simp [σ, heq, basisVec_ne P hla, basisVec_ne P (Ne.symm hla)]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hla hlb, basisVec_ne P hla, basisVec_ne P hlb]
    have h1 := complete_step_I1 P hG hhom hk σ u (z + basisVec P b)
    rw [hloc, hq_perm] at h1; exact le_of_eq h1
  · have hc : P.holdingCostFn ⟨u, z + basisVec P a⟩ = P.holdingCostFn ⟨u, z + basisVec P b⟩ := by
      rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq, sum_add_basis_eq, sum_add_basis_eq]
    rw [P.optVal_succ, P.optVal_succ, hc]; refine add_le_add le_rfl ?_
    rcases hk with ⟨hI1, hI1u, hI2, hI3a, hI3b, hJ1, hJ2, hI4⟩
    have hk' : completeInvariants P k := ⟨hI1, hI1u, hI2, hI3a, hI3b, hJ1, hJ2, hI4⟩
    have hJ2_k := hJ2 u a b
    have harr_p : 0 ≤ ∑ l : P.DemandPoint, P.lam l *
        (P.optVal k ⟨u, z + basisVec P b + basisVec P l⟩ -
          P.optVal k ⟨u, z + basisVec P a + basisVec P l⟩) := by
      refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.lam_pos l).le (sub_nonneg.mpr ?_)
      rw [add_basis_right_comm P z a l, add_basis_right_comm P z b l]
      exact hJ2_k (z + basisVec P l) hua hub (basis_add_le_of_lt P hlt l)
    have hu_le_k := hJ2_k z hua hub hz
    by_cases hserve : ∃ huD : u ∈ P.demandPoints, 1 ≤ z ⟨u, huD⟩
    · rcases hserve with ⟨huD, hzu⟩
      set iu : P.DemandPoint := ⟨u, huD⟩
      have hau : iu ≠ a := fun h ↦ hua (congrArg Subtype.val h)
      have hbu : iu ≠ b := fun h ↦ hub (congrArg Subtype.val h)
      have ha_pos : 1 ≤ (z + basisVec P a) iu := by change 1 ≤ z iu + basisVec P a iu; omega
      have hb_pos : 1 ≤ (z + basisVec P b) iu := by change 1 ≤ z iu + basisVec P b iu; omega
      rw [le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _)) (Finset.le_inf' _ _ fun c _ ↦
          complete_bellman_serve_optimal P hG hhom hk' (i := iu) ha_pos c),
        le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _)) (Finset.le_inf' _ _ fun c _ ↦
          complete_bellman_serve_optimal P hG hhom hk' (i := iu) hb_pos c)]
      set z' : P.DemandPoint → ℕ := Function.update z iu (z iu - 1)
      have hdec_a := decrQueue_add_basis_of_ne P u z hau
      have hdec_b := decrQueue_add_basis_of_ne P u z hbu
      have hdec_le := hJ2_k z' hua hub (by
        simp only [z', Function.update_of_ne hau.symm, Function.update_of_ne hbu.symm]
        exact hz)
      have hself_bd := self_bd_of_le P (hhom.mu_eq iu ▸ P.mu_le_maxServiceSwitchRate iu)
      have hdiff : P.stepExpect ⟨u, z + basisVec P b⟩ u (P.optVal k) -
          P.stepExpect ⟨u, z + basisVec P a⟩ u (P.optVal k) =
          (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
            (P.optVal k ⟨u, z + basisVec P b⟩ - P.optVal k ⟨u, z + basisVec P a⟩) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
            (P.optVal k ⟨u, z + basisVec P b + basisVec P l⟩ -
              P.optVal k ⟨u, z + basisVec P a + basisVec P l⟩) +
          P.uniformizationStep * P.homMu *
            (P.optVal k ⟨u, z' + basisVec P b⟩ - P.optVal k ⟨u, z' + basisVec P a⟩) := by
        rw [stepExpect_complete_serve P huD hb_pos, stepExpect_complete_serve P huD ha_pos,
          hhom.mu_eq iu, hdec_a, hdec_b, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr hu_le_k),
        mul_nonneg P.uniformizationStep_pos.le harr_p,
        mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le)
          (sub_nonneg.mpr hdec_le)]
    · have hu_idle : u ∉ P.demandPoints ∨ ∃ hD : u ∈ P.demandPoints, z ⟨u, hD⟩ = 0 := by
        by_cases huD : u ∈ P.demandPoints
        · exact Or.inr ⟨huD, Nat.eq_zero_of_not_pos fun hp ↦ hserve ⟨huD, hp⟩⟩
        · exact Or.inl huD
      have ha_idle : u ∉ P.demandPoints ∨
          ∃ hD : u ∈ P.demandPoints, (z + basisVec P a) ⟨u, hD⟩ = 0 :=
        hu_idle.imp_right fun ⟨huD, hz0⟩ ↦ ⟨huD, by
          change z ⟨u, huD⟩ + basisVec P a ⟨u, huD⟩ = 0
          rw [hz0, basisVec_ne P fun h ↦ hua (congrArg Subtype.val h)]⟩
      have hb_idle : u ∉ P.demandPoints ∨
          ∃ hD : u ∈ P.demandPoints, (z + basisVec P b) ⟨u, hD⟩ = 0 :=
        hu_idle.imp_right fun ⟨huD, hz0⟩ ↦ ⟨huD, by
          change z ⟨u, huD⟩ + basisVec P b ⟨u, huD⟩ = 0
          rw [hz0, basisVec_ne P fun h ↦ hub (congrArg Subtype.val h)]⟩
      obtain ⟨c, _, hc_eq⟩ := Finset.exists_mem_eq_inf'
        (P.actionSet_nonempty ⟨u, z + basisVec P b⟩)
        fun act ↦ P.stepExpect ⟨u, z + basisVec P b⟩ act (P.optVal k)
      rw [hc_eq]
      by_cases hcu : c = u
      · rw [hcu]
        refine (Finset.inf'_le _ (P.loc_mem_actionSet _)).trans ?_
        have hself_bd := self_bd_arr P
        have hdiff : P.stepExpect ⟨u, z + basisVec P b⟩ u (P.optVal k) -
            P.stepExpect ⟨u, z + basisVec P a⟩ u (P.optVal k) =
            (1 - P.totalArrivalRate * P.uniformizationStep) *
              (P.optVal k ⟨u, z + basisVec P b⟩ - P.optVal k ⟨u, z + basisVec P a⟩) +
            P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
              (P.optVal k ⟨u, z + basisVec P b + basisVec P l⟩ -
                P.optVal k ⟨u, z + basisVec P a + basisVec P l⟩) := by
          rw [stepExpect_complete_idle P hb_idle, stepExpect_complete_idle P ha_idle,
            P.totalArrivalRate_def]
          simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr hu_le_k),
          mul_nonneg P.uniformizationStep_pos.le harr_p]
      · have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
        by_cases hcb : c = (b : V)
        · rw [hcb]
          have ha_mem : (a : V) ∈ P.actionSet ⟨u, z + basisVec P a⟩ := by
            rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; exact Or.inr hua
          refine (Finset.inf'_le _ ha_mem).trans ?_
          have hdest : P.optVal k ⟨(a : V), z + basisVec P a⟩ ≤
              P.optVal k ⟨(b : V), z + basisVec P b⟩ := by
            have hab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt
            refine (hJ1 b a z).trans (hI3a a b (z + basisVec P b) ?_)
            change z b + basisVec P b b ≤ z a + basisVec P b a
            rw [basisVec_self, basisVec_ne P hab]; omega
          have hdiff : P.stepExpect ⟨u, z + basisVec P b⟩ (b : V) (P.optVal k) -
              P.stepExpect ⟨u, z + basisVec P a⟩ (a : V) (P.optVal k) =
              (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
                (P.optVal k ⟨u, z + basisVec P b⟩ - P.optVal k ⟨u, z + basisVec P a⟩) +
              P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
                (P.optVal k ⟨u, z + basisVec P b + basisVec P l⟩ -
                  P.optVal k ⟨u, z + basisVec P a + basisVec P l⟩) +
              P.uniformizationStep * P.switchRate *
                (P.optVal k ⟨(b : V), z + basisVec P b⟩ -
                  P.optVal k ⟨(a : V), z + basisVec P a⟩) := by
            rw [stepExpect_complete_switch P hG hub.symm, stepExpect_complete_switch P hG hua.symm,
              state_moveTo_eq, state_moveTo_eq, P.totalArrivalRate_def]
            simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          linarith [mul_nonneg hself_bd (sub_nonneg.mpr hu_le_k),
            mul_nonneg P.uniformizationStep_pos.le harr_p,
            mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.switchRate_pos.le)
              (sub_nonneg.mpr hdest)]
        · have hc_mem_a : c ∈ P.actionSet ⟨u, z + basisVec P a⟩ := by
            rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; exact Or.inr (Ne.symm hcu)
          refine (Finset.inf'_le _ hc_mem_a).trans ?_
          have hdest : P.optVal k ⟨c, z + basisVec P a⟩ ≤ P.optVal k ⟨c, z + basisVec P b⟩ := by
            by_cases hca : c = (a : V)
            · rw [hca]; exact hJ1 b a z
            · exact hJ2 c a b z hca hcb hz
          have hdiff : P.stepExpect ⟨u, z + basisVec P b⟩ c (P.optVal k) -
              P.stepExpect ⟨u, z + basisVec P a⟩ c (P.optVal k) =
              (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
                (P.optVal k ⟨u, z + basisVec P b⟩ - P.optVal k ⟨u, z + basisVec P a⟩) +
              P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l *
                (P.optVal k ⟨u, z + basisVec P b + basisVec P l⟩ -
                  P.optVal k ⟨u, z + basisVec P a + basisVec P l⟩) +
              P.uniformizationStep * P.switchRate *
                (P.optVal k ⟨c, z + basisVec P b⟩ - P.optVal k ⟨c, z + basisVec P a⟩) := by
            rw [stepExpect_complete_switch P hG hcu, stepExpect_complete_switch P hG hcu,
              state_moveTo_eq, state_moveTo_eq, P.totalArrivalRate_def]
            simp only [incrQueue_eq_add_basis, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          linarith [mul_nonneg hself_bd (sub_nonneg.mpr hu_le_k),
            mul_nonneg P.uniformizationStep_pos.le harr_p,
            mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.switchRate_pos.le)
              (sub_nonneg.mpr hdest)]

private lemma complete_step_I4 (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    (i j : P.DemandPoint) (z : P.DemandPoint → ℕ) (hij : i ≠ j) :
    P.switchRate * (P.optVal (k + 1) ⟨(i : V), z + basisVec P i⟩ -
        P.optVal (k + 1) ⟨(j : V), z + basisVec P j⟩) ≤
      P.homMu * (P.optVal (k + 1) ⟨(i : V), z + basisVec P i⟩ -
        P.optVal (k + 1) ⟨(i : V), z⟩) := by
  classical
  have hc_sub : P.holdingCostFn ⟨(i : V), z + basisVec P i⟩ - P.holdingCostFn ⟨(i : V), z⟩ =
      P.homCost := by
    rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq, sum_add_basis_eq]; ring
  have hc_eq : P.holdingCostFn ⟨(i : V), z + basisVec P i⟩ =
      P.holdingCostFn ⟨(j : V), z + basisVec P j⟩ := by
    rw [hhom.holdingCostFn_eq, hhom.holdingCostFn_eq, sum_add_basis_eq, sum_add_basis_eq]
  have hqi_pos : 1 ≤ (z + basisVec P i) i := by
    change 1 ≤ z i + basisVec P i i; simp only [basisVec_self]; omega
  have hqj_pos : 1 ≤ (z + basisVec P j) j := by
    change 1 ≤ z j + basisVec P j j; simp only [basisVec_self]; omega
  have hmin_i : (P.actionSet ⟨(i : V), z + basisVec P i⟩).inf' (P.actionSet_nonempty _)
        (fun a ↦ P.stepExpect ⟨(i : V), z + basisVec P i⟩ a (P.optVal k)) =
      P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) :=
    le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _))
      (Finset.le_inf' _ _ fun a _ ↦ complete_bellman_serve_optimal P hG hhom hk hqi_pos a)
  have hmin_j : (P.actionSet ⟨(j : V), z + basisVec P j⟩).inf' (P.actionSet_nonempty _)
        (fun a ↦ P.stepExpect ⟨(j : V), z + basisVec P j⟩ a (P.optVal k)) =
      P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k) :=
    le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _))
      (Finset.le_inf' _ _ fun a _ ↦ complete_bellman_serve_optimal P hG hhom hk hqj_pos a)
  rw [P.optVal_succ, P.optVal_succ, P.optVal_succ, hmin_i, hmin_j]
  have hhc : P.homMu * (P.holdingCostFn ⟨(i : V), z + basisVec P i⟩ -
        P.holdingCostFn ⟨(i : V), z⟩) -
      P.switchRate * (P.holdingCostFn ⟨(i : V), z + basisVec P i⟩ -
        P.holdingCostFn ⟨(j : V), z + basisVec P j⟩) = P.homMu * P.homCost := by
    rw [hc_sub, hc_eq, sub_self, mul_zero, sub_zero]
  suffices hstep : P.switchRate * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
        P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k)) ≤
      P.homMu * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
        (P.actionSet ⟨(i : V), z⟩).inf' (P.actionSet_nonempty _)
          fun a ↦ P.stepExpect ⟨(i : V), z⟩ a (P.optVal k)) by
    nlinarith [mul_nonneg P.homMu_pos.le P.homCost_pos.le]
  rcases hk with ⟨hI1, hI1u, hI2, hI3a, hI3b, hJ1, hJ2, hI4⟩
  have hk' : completeInvariants P k := ⟨hI1, hI1u, hI2, hI3a, hI3b, hJ1, hJ2, hI4⟩
  have harr_p : 0 ≤ ∑ l : P.DemandPoint, P.lam l * (P.homMu *
        (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
          P.optVal k ⟨(i : V), z + basisVec P l⟩) - P.switchRate *
        (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
          P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩)) := by
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.lam_pos l).le (sub_nonneg.mpr ?_)
    rw [add_basis_right_comm P z i l, add_basis_right_comm P z j l]
    exact hI4 i j (z + basisVec P l) hij
  have hself_bd := self_bd_of_le P (hhom.mu_eq i ▸ P.mu_le_maxServiceSwitchRate i)
  have hSkz := hI4 i j z hij
  obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf'
    (P.actionSet_nonempty ⟨(i : V), z⟩) fun a ↦ P.stepExpect ⟨(i : V), z⟩ a (P.optVal k)
  rcases Nat.eq_zero_or_pos (z i) with hzi0 | hzi_pos
  · rw [ha_eq]
    have ha_le_j : P.stepExpect ⟨(i : V), z⟩ a (P.optVal k) ≤
        P.stepExpect ⟨(i : V), z⟩ (j : V) (P.optVal k) := by
      rw [← ha_eq]; refine Finset.inf'_le _ ?_
      rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]
      exact Or.inr fun h ↦ hij (Subtype.ext h)
    by_cases hai : a = (i : V)
    · rw [hai] at ha_le_j
      rw [hai]
      have h_ji : P.optVal k ⟨(i : V), z⟩ ≤ P.optVal k ⟨(j : V), z⟩ := by
        rw [stepExpect_complete_idle P (x := ⟨(i : V), z⟩) (Or.inr ⟨i.2, hzi0⟩),
          stepExpect_complete_switch P hG (fun h ↦ hij (Subtype.ext h.symm)),
          state_moveTo_eq] at ha_le_j
        nlinarith [mul_pos P.uniformizationStep_pos P.switchRate_pos]
      have hdiff : P.homMu * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
            P.stepExpect ⟨(i : V), z⟩ (i : V) (P.optVal k)) -
          P.switchRate * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
            P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k)) =
          (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
            (P.homMu * (P.optVal k ⟨(i : V), z + basisVec P i⟩ - P.optVal k ⟨(i : V), z⟩) -
              P.switchRate * (P.optVal k ⟨(i : V), z + basisVec P i⟩ -
                P.optVal k ⟨(j : V), z + basisVec P j⟩)) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l * (P.homMu *
            (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
              P.optVal k ⟨(i : V), z + basisVec P l⟩) - P.switchRate *
            (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
              P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩)) +
          P.uniformizationStep * P.homMu * P.switchRate *
            (P.optVal k ⟨(j : V), z⟩ - P.optVal k ⟨(i : V), z⟩) := by
        rw [stepExpect_complete_serve P i.2 hqi_pos,
          stepExpect_complete_idle P (x := ⟨(i : V), z⟩) (Or.inr ⟨i.2, hzi0⟩),
          stepExpect_complete_serve P j.2 hqj_pos, hhom.mu_eq i, hhom.mu_eq j,
          decrQueue_add_basis, decrQueue_add_basis, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_mul]; ring
      nlinarith [mul_nonneg hself_bd (sub_nonneg.mpr hSkz),
        mul_nonneg P.uniformizationStep_pos.le harr_p,
        mul_nonneg (mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le)
          P.switchRate_pos.le) (sub_nonneg.mpr h_ji)]
    · have h_ja : P.optVal k ⟨a, z⟩ ≤ P.optVal k ⟨(j : V), z⟩ := by
        rw [stepExpect_complete_switch P hG hai,
          stepExpect_complete_switch P hG (fun h ↦ hij (Subtype.ext h.symm)),
          state_moveTo_eq, state_moveTo_eq] at ha_le_j
        nlinarith [mul_pos P.uniformizationStep_pos P.switchRate_pos]
      have hdiff : P.homMu * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
            P.stepExpect ⟨(i : V), z⟩ a (P.optVal k)) -
          P.switchRate * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
            P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k)) =
          (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
            (P.homMu * (P.optVal k ⟨(i : V), z + basisVec P i⟩ - P.optVal k ⟨(i : V), z⟩) -
              P.switchRate * (P.optVal k ⟨(i : V), z + basisVec P i⟩ -
                P.optVal k ⟨(j : V), z + basisVec P j⟩)) +
          P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l * (P.homMu *
            (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
              P.optVal k ⟨(i : V), z + basisVec P l⟩) - P.switchRate *
            (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
              P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩)) +
          P.uniformizationStep * P.homMu * P.switchRate *
            (P.optVal k ⟨(j : V), z⟩ - P.optVal k ⟨a, z⟩) := by
        rw [stepExpect_complete_serve P i.2 hqi_pos, stepExpect_complete_serve P j.2 hqj_pos,
          stepExpect_complete_switch P hG hai, hhom.mu_eq i, hhom.mu_eq j,
          decrQueue_add_basis, decrQueue_add_basis, state_moveTo_eq, P.totalArrivalRate_def]
        simp only [incrQueue_eq_add_basis, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_mul]; ring
      nlinarith [mul_nonneg hself_bd (sub_nonneg.mpr hSkz),
        mul_nonneg P.uniformizationStep_pos.le harr_p,
        mul_nonneg (mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le)
          P.switchRate_pos.le) (sub_nonneg.mpr h_ja)]
  · have hmin_iz : (P.actionSet ⟨(i : V), z⟩).inf' (P.actionSet_nonempty _)
          (fun c ↦ P.stepExpect ⟨(i : V), z⟩ c (P.optVal k)) =
        P.stepExpect ⟨(i : V), z⟩ (i : V) (P.optVal k) :=
      le_antisymm (Finset.inf'_le _ (P.loc_mem_actionSet _)) (Finset.le_inf' _ _ fun c _ ↦
        complete_bellman_serve_optimal P hG hhom hk' (i := i) hzi_pos c)
    rw [hmin_iz]
    set z' : P.DemandPoint → ℕ := Function.update z i (z i - 1)
    have hz_eq : z = z' + basisVec P i := queue_eq_update_add_basis P z i hzi_pos
    have hdec_i := decrQueue_self_eq_update P (i : V) z i
    have hrem : P.switchRate * (P.optVal k ⟨(i : V), z⟩ - P.optVal k ⟨(j : V), z⟩) ≤
        P.homMu * (P.optVal k ⟨(i : V), z⟩ - P.optVal k ⟨(i : V), z'⟩) := by
      have h1 := hI4 i j z' hij
      have h2 := hJ1 i j z'
      rw [← hz_eq] at h1 h2
      linarith [mul_le_mul_of_nonneg_left h2 P.switchRate_pos.le]
    have hdiff : P.homMu * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
          P.stepExpect ⟨(i : V), z⟩ (i : V) (P.optVal k)) -
        P.switchRate * (P.stepExpect ⟨(i : V), z + basisVec P i⟩ (i : V) (P.optVal k) -
          P.stepExpect ⟨(j : V), z + basisVec P j⟩ (j : V) (P.optVal k)) =
        (1 - (P.totalArrivalRate + P.homMu) * P.uniformizationStep) *
          (P.homMu * (P.optVal k ⟨(i : V), z + basisVec P i⟩ - P.optVal k ⟨(i : V), z⟩) -
            P.switchRate * (P.optVal k ⟨(i : V), z + basisVec P i⟩ -
              P.optVal k ⟨(j : V), z + basisVec P j⟩)) +
        P.uniformizationStep * ∑ l : P.DemandPoint, P.lam l * (P.homMu *
          (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
            P.optVal k ⟨(i : V), z + basisVec P l⟩) - P.switchRate *
          (P.optVal k ⟨(i : V), z + basisVec P i + basisVec P l⟩ -
            P.optVal k ⟨(j : V), z + basisVec P j + basisVec P l⟩)) +
        P.uniformizationStep * P.homMu *
          (P.homMu * (P.optVal k ⟨(i : V), z⟩ - P.optVal k ⟨(i : V), z'⟩) -
            P.switchRate * (P.optVal k ⟨(i : V), z⟩ - P.optVal k ⟨(j : V), z⟩)) := by
      rw [stepExpect_complete_serve P i.2 hqi_pos,
        stepExpect_complete_serve P i.2 (Nat.succ_le_of_lt hzi_pos),
        stepExpect_complete_serve P j.2 hqj_pos, hhom.mu_eq i, hhom.mu_eq j,
        decrQueue_add_basis, decrQueue_add_basis, hdec_i, P.totalArrivalRate_def]
      dsimp only [z']
      simp only [incrQueue_eq_add_basis, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_mul]; ring
    nlinarith [mul_nonneg hself_bd (sub_nonneg.mpr hSkz),
      mul_nonneg P.uniformizationStep_pos.le harr_p,
      mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.homMu_pos.le) (sub_nonneg.mpr hrem)]

/-- All-horizon preservation of the eight simultaneous structural invariants `(I1)`–`(I4)`,
`(J1)`–`(J2)` for `P.optVal k` on a complete homogeneous network. -/
theorem completeInvariants_all (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) : ∀ k : ℕ, completeInvariants P k
  | 0 => by
    rw [completeInvariants_def]
    refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      fun _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  | k + 1 => by
    have hk := completeInvariants_all P hG hhom k
    rw [completeInvariants_def]
    refine ⟨complete_step_I1 P hG hhom hk, complete_step_I1u P hG hhom hk,
      complete_step_I2 P hG hhom hk, complete_step_I3a P hG hhom hk,
      complete_step_I3b P hG hhom hk, complete_step_J1 P hG hhom hk,
      complete_step_J2 P hG hhom hk, complete_step_I4 P hG hhom hk⟩

private lemma complete_bellman_switch_le (P : SchedulingNetwork V) (hG : P.graph = ⊤) {k : ℕ}
    (hk : completeInvariants P k) {v : V} {q : P.DemandPoint → ℕ}
    (hv_idle : v ∉ P.demandPoints ∨ ∃ hD : v ∈ P.demandPoints, q ⟨v, hD⟩ = 0)
    {jStar : P.DemandPoint} (hj_max : ∀ l : P.DemandPoint, q l ≤ q jStar)
    (hj_ne : (jStar : V) ≠ v) (a : V) :
    P.stepExpect ⟨v, q⟩ (jStar : V) (P.optVal k) ≤ P.stepExpect ⟨v, q⟩ a (P.optVal k) := by
  rcases hk with ⟨_, _, _, hI3a, hI3b, _, _, _⟩
  by_cases ha : a = v
  · rw [ha, stepExpect_complete_switch P hG hj_ne, stepExpect_complete_idle P hv_idle,
      state_moveTo_eq]
    have hdest : P.optVal k ⟨(jStar : V), q⟩ ≤ P.optVal k ⟨v, q⟩ := by
      rcases hv_idle with hnot | ⟨hD, _⟩
      · exact hI3b jStar v hnot q
      · exact hI3a jStar ⟨v, hD⟩ q (hj_max ⟨v, hD⟩)
    nlinarith [mul_nonneg P.uniformizationStep_pos.le P.switchRate_pos.le]
  · rw [stepExpect_complete_switch P hG hj_ne, stepExpect_complete_switch P hG ha,
      state_moveTo_eq, state_moveTo_eq]
    have hdest : P.optVal k ⟨(jStar : V), q⟩ ≤ P.optVal k ⟨a, q⟩ := by
      by_cases haD : a ∈ P.demandPoints
      · exact hI3a jStar ⟨a, haD⟩ q (hj_max ⟨a, haD⟩)
      · exact hI3b jStar a haD q
    nlinarith [mul_nonneg P.uniformizationStep_pos.le P.switchRate_pos.le]

/-- On a complete homogeneous graph, remaining at a non-empty demand point minimizes the
Bellman one-step expected cost `stepExpect · a (optVal k)`. -/
theorem SchedulingNetwork.optVal_succ_of_demand_pos (P : SchedulingNetwork V)
    (hG : P.graph = ⊤) (hhom : P.IsHomogeneous) (k : ℕ) {x : State P}
    (hD : x.loc ∈ P.demandPoints) (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) :
    P.stepExpect x x.loc (P.optVal k) =
      (P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a (P.optVal k) := by
  have hk := completeInvariants_all P hG hhom k
  rcases x with ⟨v, q⟩; dsimp only at hD hq
  exact le_antisymm
    (Finset.le_inf' _ _ fun a _ ↦ complete_bellman_serve_optimal P hG hhom hk
      (i := ⟨v, hD⟩) hq a)
    (Finset.inf'_le _ (P.loc_mem_actionSet ⟨v, q⟩))

/-- On a complete homogeneous graph, at an empty demand point or intermediate stage, switching
directly to any demand point maximizing the queue length (distinct from `x.loc`) minimizes the
Bellman one-step expected cost `stepExpect · a (optVal k)`. -/
theorem SchedulingNetwork.optVal_succ_of_max_demand (P : SchedulingNetwork V)
    (hG : P.graph = ⊤) (hhom : P.IsHomogeneous) (k : ℕ) {x : State P}
    (hx_idle : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0)
    {jStar : P.DemandPoint} (hj_max : ∀ l : P.DemandPoint, x.queue l ≤ x.queue jStar)
    (hj_ne : (jStar : V) ≠ x.loc) :
    P.stepExpect x (jStar : V) (P.optVal k) =
      (P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a (P.optVal k) := by
  have hk := completeInvariants_all P hG hhom k
  have ha_mem : (jStar : V) ∈ P.actionSet x := by
    rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; exact Or.inr hj_ne.symm
  rcases x with ⟨v, q⟩; dsimp only at hx_idle hj_max hj_ne ha_mem
  exact le_antisymm
    (Finset.le_inf' _ _ fun a _ ↦ complete_bellman_switch_le P hG hk hx_idle hj_max hj_ne a)
    (Finset.inf'_le _ ha_mem)

/-- On a complete homogeneous graph, remaining at an empty demand point $i \in D$ minimizes the
Bellman one-step expected cost whenever $q_i = 0$ (covering the single-demand-point case
$|D| = 1$ even in the presence of intermediate stages). -/
theorem SchedulingNetwork.optVal_succ_of_demand_zero_stay (P : SchedulingNetwork V)
    (hG : P.graph = ⊤) (hhom : P.IsHomogeneous) (k : ℕ) {x : State P}
    (hD : x.loc ∈ P.demandPoints) (hq : x.queue ⟨x.loc, hD⟩ = 0)
    (hzero : ∀ j : P.DemandPoint, (j : V) ≠ x.loc → x.queue j = 0) :
    P.stepExpect x x.loc (P.optVal k) =
      (P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a (P.optVal k) := by
  rcases completeInvariants_all P hG hhom k with ⟨_, _, _, hI3a, hI3b, _, _, _⟩
  rcases x with ⟨v, q⟩; dsimp only at hD hq hzero
  refine le_antisymm (Finset.le_inf' _ _ fun a _ ↦ ?_) (Finset.inf'_le _ (P.loc_mem_actionSet _))
  by_cases ha : a = v
  · rw [ha]
  · rw [stepExpect_complete_idle P (Or.inr ⟨hD, hq⟩), stepExpect_complete_switch P hG ha,
      state_moveTo_eq]
    have hdest : P.optVal k ⟨v, q⟩ ≤ P.optVal k ⟨a, q⟩ := by
      by_cases haD : a ∈ P.demandPoints
      · exact hI3a ⟨v, hD⟩ ⟨a, haD⟩ q (by rw [hzero ⟨a, haD⟩ ha]; exact Nat.zero_le _)
      · exact hI3b ⟨v, hD⟩ a haD q
    nlinarith [mul_nonneg P.uniformizationStep_pos.le P.switchRate_pos.le]

end CompleteBellmanStep
end Papers.arxiv_2509_06578
