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

public import Papers.arxiv_2509_06578.HomogeneousBellmanStep
public import Papers.arxiv_2509_06578.PathwiseCounterexample
public import Papers.arxiv_2509_06578.SennottLimit

/-!
# SLQ Equivalence, Complete-Graph Optimality, and Intended-Domain Witnesses

Property (ii) ("Serve the Longest Queue") equivalence of the $K$-stop heuristic at empty demand
points and intermediate stages on complete homogeneous graphs, Bellman optimality of `kStopPolicy`,
the complete Theorem 3.5 (`homogeneous_thm`), and joint intended-domain non-vacuity witnesses
(`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.homogeneous_kStop_eq_max_queue`: Property (ii) SLQ
  equivalence at idle demand points and intermediate stages when $G = K_{|V|}$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.homogeneous_kStop_stepExpect_eq_optVal`:
  $K$-stop attains the finite-horizon Bellman minimum at every horizon and state on $K_{|V|}$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.homogeneous_kStop_isOptimal`,
  `SchedulingNetwork.homogeneous_thm`: Theorem 3.5 combining general-graph stability and
  complete-graph average-cost
  optimality for all $K \ge 1$.
* `Papers.arxiv_2509_06578.tree4_joint_witness`,
  `Papers.arxiv_2509_06578.homComplete_joint_witness`,
  `Papers.arxiv_2509_06578.cyclicCounterexample_standing_witness`: joint intended-domain
  non-vacuity witnesses across all main theorems and the cyclic counterexample.

## Source correspondence

* Section 3.2 and Appendix E (`\label{App_homsystem}`, Property (ii)
  and Theorem 3.5) of `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section CompleteSLQEquivalence

variable {V : Type*} [Fintype V]

private lemma shortestPathNext_eq_of_top [LinearOrder V] (P : SchedulingNetwork V)
    (hG : P.graph = ⊤) {u w : V} (hne : u ≠ w) :
    P.shortestPathNext u w = w := by
  have hadj : P.graph.Adj u w := by rw [hG, SimpleGraph.top_adj]; exact hne
  have hd1 : P.graph.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hstep := P.dist_shortestPathNext_add_one hne
  have hd0 : P.graph.dist (P.shortestPathNext u w) w = 0 := by omega
  exact P.connected.dist_eq_zero_iff.mp hd0

private lemma stepSwitchTime_complete_cand (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    {x : State P} {s : List P.DemandPoint} (hnd : s.Nodup)
    (hhead : ∀ i, s.head? = some i → (i : V) ≠ x.loc) {k : ℕ} (hk : k < s.length) :
    P.stepSwitchTime x s k = 1 / P.switchRate := by
  rw [P.stepSwitchTime_of_lt x s hk]
  have hne : seqPrevNode P x s k ≠ (s[k] : V) := by
    cases k with
    | zero =>
      rw [seqPrevNode_zero]
      have h0 : s.head? = some s[0] := by cases s with | nil => cases hk | cons _ _ => rfl
      exact (hhead s[0] h0).symm
    | succ k' =>
      rw [seqPrevNode_succ_of_lt P x s (Nat.lt_of_succ_lt hk)]
      exact fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp (Subtype.ext heq)) (by omega)
  have hadj : P.graph.Adj (seqPrevNode P x s k) (s[k] : V) := by
    rw [hG, SimpleGraph.top_adj]; exact hne
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]

private lemma stepSwitchTime_complete_moveTo_head (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (x : State P) {i₀ : P.DemandPoint} {tail : List P.DemandPoint}
    (hnd : (i₀ :: tail).Nodup) {k : ℕ} (hk : k < (i₀ :: tail).length) :
    P.stepSwitchTime (x.moveTo P i₀) (i₀ :: tail) k =
      if k = 0 then 0 else 1 / P.switchRate := by
  rw [P.stepSwitchTime_of_lt _ _ hk]
  cases k with
  | zero => simp [seqPrevNode_zero]
  | succ k' =>
    have hlt : k' < (i₀ :: tail).length := Nat.lt_of_succ_lt hk
    rw [seqPrevNode_succ_of_lt P (x.moveTo P i₀) (i₀ :: tail) hlt]
    have hne : ((i₀ :: tail)[k'] : V) ≠ ((i₀ :: tail)[k' + 1] : V) := fun heq ↦
      absurd ((List.Nodup.getElem_inj_iff hnd).mp (Subtype.ext heq)) (by omega)
    have hadj : P.graph.Adj ((i₀ :: tail)[k'] : V) ((i₀ :: tail)[k' + 1] : V) := by
      rw [hG, SimpleGraph.top_adj]; exact hne
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one, ite_eq_right (Nat.succ_ne_zero k')]

private lemma seqSwitchTime_complete_cand_eq (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    {x : State P} {s : List P.DemandPoint} (hnd : s.Nodup)
    (hhead : ∀ i, s.head? = some i → (i : V) ≠ x.loc) :
    P.seqSwitchTime x s = (s.length : ℝ) / P.switchRate := by
  rw [P.seqSwitchTime_def, Finset.sum_congr rfl fun k hk ↦
      stepSwitchTime_complete_cand P hG hnd hhead (Finset.mem_range.mp hk)]
  simp [div_eq_mul_inv]

private lemma homSwitchAmp_complete_cand_eq (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    {x : State P} {s : List P.DemandPoint} (hnd : s.Nodup)
    (hhead : ∀ i, s.head? = some i → (i : V) ≠ x.loc) :
    P.homSwitchAmp x s =
      ∑ k ∈ Finset.range s.length, P.homRatio ^ (s.length - k) * (1 / P.switchRate) := by
  rw [P.homSwitchAmp_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [stepSwitchTime_complete_cand P hG hnd hhead (Finset.mem_range.mp hk)]

private lemma seqSwitchTime_complete_moveTo_eq (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (x : State P) {i₀ : P.DemandPoint} {tail : List P.DemandPoint} (hnd : (i₀ :: tail).Nodup) :
    P.seqSwitchTime (x.moveTo P i₀) (i₀ :: tail) =
      ∑ k ∈ Finset.range (i₀ :: tail).length, (if k = 0 then 0 else 1 / P.switchRate) := by
  rw [P.seqSwitchTime_def]
  exact Finset.sum_congr rfl fun k hk ↦
    stepSwitchTime_complete_moveTo_head P hG x hnd (Finset.mem_range.mp hk)

private lemma homSwitchAmp_complete_moveTo_eq (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (x : State P) {i₀ : P.DemandPoint} {tail : List P.DemandPoint} (hnd : (i₀ :: tail).Nodup) :
    P.homSwitchAmp (x.moveTo P i₀) (i₀ :: tail) =
      ∑ k ∈ Finset.range (i₀ :: tail).length,
        P.homRatio ^ ((i₀ :: tail).length - k) * (if k = 0 then 0 else 1 / P.switchRate) := by
  rw [P.homSwitchAmp_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [stepSwitchTime_complete_moveTo_head P hG x hnd (Finset.mem_range.mp hk)]

private lemma better_seq_eligible_and_higher_reward (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} {x : State P}
    (hx_idle : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0)
    {sStar sNew : List P.DemandPoint} (hsStar_el : sStar ∈ P.kStopEligible K x)
    (hsNew_cand : sNew ∈ P.candidateSeqs K x) (hsNew_len : sNew.length = sStar.length)
    (hsNew_Q : P.homQueueTerm x sStar < P.homQueueTerm x sNew) :
    sNew ∈ P.kStopEligible K x ∧ P.seqAvgReward x sStar 0 < P.seqAvgReward x sNew 0 := by
  have hlt := hhom.homLam_lt_homMu hsub
  have hElig : P.kStopEligible K x =
      if (P.kStopSigma1 K x).Nonempty then P.kStopSigma1 K x else P.kStopSigma2 K x := by
    rw [P.kStopEligible_def, P.kStopSigma1_def, P.kStopSigma2_def]
    exact hx_idle.elim (P.eligibleSeqsOn_of_notMem_demandPoints _)
      fun ⟨hD, hq0⟩ ↦ P.eligibleSeqsOn_of_demand_zero _ hD hq0
  have hstar_pair : sStar ∈ P.candidateSeqs K x ∧ deriv (P.seqAvgReward x sStar) 0 ≤ 0 := by
    rw [hElig] at hsStar_el
    split_ifs at hsStar_el
    · rw [P.kStopSigma1_def, P.mem_sigma1On_iff] at hsStar_el
      exact ⟨hsStar_el.1, hsStar_el.2.1⟩
    · rw [P.kStopSigma2_def, P.mem_sigma2On_iff] at hsStar_el
      exact hsStar_el.1
  rcases hstar_pair with ⟨hsStar_cand, hsStar_deriv⟩
  rcases P.mem_candidateSeqs_iff.mp hsStar_cand with ⟨hs1_star, _, hnd_star, hhead_star⟩
  rcases P.mem_candidateSeqs_iff.mp hsNew_cand with ⟨hs1_new, _, hnd_new, hhead_new⟩
  have hW_x : P.seqSwitchTime x sNew = P.seqSwitchTime x sStar := by
    rw [seqSwitchTime_complete_cand_eq P hG hnd_new hhead_new,
      seqSwitchTime_complete_cand_eq P hG hnd_star hhead_star, hsNew_len]
  have hW_pos : 0 < P.seqSwitchTime x sStar := by
    rw [seqSwitchTime_complete_cand_eq P hG hnd_star hhead_star]
    exact div_pos (Nat.cast_pos.mpr hs1_star) P.switchRate_pos
  have hAmp_x : P.homSwitchAmp x sNew = P.homSwitchAmp x sStar := by
    rw [homSwitchAmp_complete_cand_eq P hG hnd_new hhead_new,
      homSwitchAmp_complete_cand_eq P hG hnd_star hhead_star, hsNew_len]
  have hE_star_pos := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hsStar_cand
  have hE_new_pos := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hsNew_cand
  have hE_lt : P.seqTotalTime x sStar 0 < P.seqTotalTime x sNew 0 := by
    rw [hhom.seqTotalTime_zero_eq hsub x sStar, hhom.seqTotalTime_zero_eq hsub x sNew, hAmp_x]
    linarith
  have hpsi_lt : P.seqAvgReward x sStar 0 < P.seqAvgReward x sNew 0 := by
    rw [hhom.seqAvgReward_eq x sStar 0 hE_star_pos.ne',
      hhom.seqAvgReward_eq x sNew 0 hE_new_pos.ne', zero_add, zero_add, hW_x]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos P.homCost_pos P.homMu_pos)
    linarith [div_lt_div_of_pos_left hW_pos hE_star_pos hE_lt]
  have hsNew_deriv : deriv (P.seqAvgReward x sNew) 0 ≤ 0 := by
    rw [hhom.deriv_seqAvgReward_zero_nonpos_iff hsub x sNew hE_new_pos, hsNew_len, hW_x]
    have hds := (hhom.deriv_seqAvgReward_zero_nonpos_iff hsub x sStar hE_star_pos).mp hsStar_deriv
    exact hds.trans hE_lt.le
  refine ⟨?_, hpsi_lt⟩
  by_cases h1 : (P.kStopSigma1 K x).Nonempty
  · simp only [hElig, h1, ↓reduceIte] at hsStar_el ⊢
    rw [P.kStopSigma1_def, P.mem_sigma1On_iff] at hsStar_el ⊢
    rcases hsStar_el with ⟨_, _, hγ_star, hlen_star⟩
    have hserv_star : 0 < ∑ k ∈ Finset.range sStar.length, P.fluidServiceTime x sStar 0 k :=
      P.sum_fluidServiceTime_pos hsub x sStar (Or.inl ⟨hs1_star, hhead_star⟩) le_rfl
    have hserv_new : 0 < ∑ k ∈ Finset.range sNew.length, P.fluidServiceTime x sNew 0 k :=
      P.sum_fluidServiceTime_pos hsub x sNew (Or.inl ⟨hs1_new, hhead_new⟩) le_rfl
    have hγ_new : P.gammaThreshold x sNew 0 ≤ P.seqAvgReward x sNew 0 := by
      rw [hhom.gammaThreshold_eq x sNew 0 hserv_new,
        ← hhom.gammaThreshold_eq x sStar 0 hserv_star]
      exact hγ_star.trans hpsi_lt.le
    refine ⟨hsNew_cand, hsNew_deriv, hγ_new, ?_⟩
    rcases hlen_star with hlen1 | ⟨hs2, hhead_cond⟩
    · exact Or.inl (hsNew_len.trans hlen1)
    · right
      refine ⟨hsNew_len ▸ hs2, fun jNew hjNew ↦ ?_⟩
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hs1_star) with
        ⟨jStar, tailStar, hconsStar⟩
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hs1_new) with
        ⟨jNew', tailNew, hconsNew⟩
      have hj_eq : jNew = jNew' := Option.some.inj (by simpa [hconsNew] using hjNew.symm)
      subst hj_eq
      set yStar := x.moveTo P jStar; set yNew := x.moveTo P jNew
      have hsStar_head : sStar.head? = some jStar := by simp [hconsStar]
      have hγ_yStar := hhead_cond jStar hsStar_head
      have hvy_star : (1 ≤ sStar.length ∧ ∀ u, sStar.head? = some u → (u : V) ≠ yStar.loc) ∨
          (2 ≤ sStar.length ∧ sStar.Nodup) := Or.inr ⟨hs2, hnd_star⟩
      have hvy_new : (1 ≤ sNew.length ∧ ∀ u, sNew.head? = some u → (u : V) ≠ yNew.loc) ∨
          (2 ≤ sNew.length ∧ sNew.Nodup) := Or.inr ⟨hsNew_len ▸ hs2, hnd_new⟩
      have hserv_yStar := P.sum_fluidServiceTime_pos hsub yStar sStar hvy_star le_rfl
      have hserv_yNew := P.sum_fluidServiceTime_pos hsub yNew sNew hvy_new le_rfl
      have hEy_star_pos := P.seqTotalTime_pos hsub yStar sStar hvy_star le_rfl
      have hEy_new_pos := P.seqTotalTime_pos hsub yNew sNew hvy_new le_rfl
      have hWy_eq : P.seqSwitchTime yNew sNew = P.seqSwitchTime yStar sStar := by
        dsimp only [yNew, yStar]; rw [hconsNew, hconsStar]
        rw [seqSwitchTime_complete_moveTo_eq P hG x (hconsNew ▸ hnd_new),
          seqSwitchTime_complete_moveTo_eq P hG x (hconsStar ▸ hnd_star),
          ← hconsNew, ← hconsStar, hsNew_len]
      have hAmpy_eq : P.homSwitchAmp yNew sNew = P.homSwitchAmp yStar sStar := by
        dsimp only [yNew, yStar]; rw [hconsNew, hconsStar]
        rw [homSwitchAmp_complete_moveTo_eq P hG x (hconsNew ▸ hnd_new),
          homSwitchAmp_complete_moveTo_eq P hG x (hconsStar ▸ hnd_star),
          ← hconsNew, ← hconsStar, hsNew_len]
      have hEy_lt : P.seqTotalTime yStar sStar 0 < P.seqTotalTime yNew sNew 0 := by
        rw [hhom.seqTotalTime_zero_eq hsub yStar sStar,
          hhom.seqTotalTime_zero_eq hsub yNew sNew, hAmpy_eq,
          P.homQueueTerm_congr_queue (State.moveTo_queue P x jStar) sStar,
          P.homQueueTerm_congr_queue (State.moveTo_queue P x jNew) sNew]
        linarith
      have hpsi_y_le : P.seqAvgReward yStar sStar 0 ≤ P.seqAvgReward yNew sNew 0 := by
        rw [hhom.seqAvgReward_eq yStar sStar 0 hEy_star_pos.ne',
          hhom.seqAvgReward_eq yNew sNew 0 hEy_new_pos.ne', zero_add, zero_add, hWy_eq]
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos P.homCost_pos P.homMu_pos).le
        linarith [div_le_div_of_nonneg_left (P.seqSwitchTime_nonneg yStar sStar) hEy_star_pos
          hEy_lt.le]
      rw [hhom.gammaThreshold_eq yNew sNew 0 hserv_yNew,
        ← hhom.gammaThreshold_eq yStar sStar 0 hserv_yStar]
      exact hγ_yStar.trans hpsi_y_le
  · simp only [hElig, h1, ↓reduceIte]
    rw [P.kStopSigma2_def, P.mem_sigma2On_iff]
    exact ⟨⟨hsNew_cand, hsNew_deriv⟩, fun hm ↦ h1 ⟨sNew, (P.kStopSigma1_def K x).symm ▸ hm⟩⟩

private lemma exists_better_candidate_of_queue_lt (P : SchedulingNetwork V) (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} {x : State P}
    (hx_idle : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0)
    {sStar : List P.DemandPoint} (hsStar_cand : sStar ∈ P.candidateSeqs K x)
    {hs1 : 0 < sStar.length} {jMax : P.DemandPoint}
    (hlt_q : x.queue sStar[0] < x.queue jMax) :
    ∃ sNew ∈ P.candidateSeqs K x,
      sNew.length = sStar.length ∧ P.homQueueTerm x sStar < P.homQueueTerm x sNew := by
  classical
  have hlt := hhom.homLam_lt_homMu hsub
  have hden := sub_pos.mpr hlt
  have hq_ratio := P.one_lt_homRatio hlt
  have hjMax_pos : 1 ≤ x.queue jMax := by omega
  have hjMax_ne : (jMax : V) ≠ x.loc := by
    rcases hx_idle with hnot | ⟨hD, hq0⟩
    · exact fun heq ↦ hnot (heq ▸ jMax.2)
    · intro heq; have : jMax = ⟨x.loc, hD⟩ := Subtype.ext heq; rw [this, hq0] at hjMax_pos; omega
  rcases P.mem_candidateSeqs_iff.mp hsStar_cand with ⟨_, hsK, hnd, _⟩
  by_cases hj_mem : jMax ∈ sStar
  · obtain ⟨k₀, hk₀, hsk₀⟩ := List.getElem_of_mem hj_mem
    have hk0_pos : 0 < k₀ := by
      by_contra h0; have heq : k₀ = 0 := by omega
      subst heq; simp only [hsk₀] at hlt_q; exact absurd hlt_q (lt_irrefl _)
    set m := sStar.length
    have hs1_m : 0 < m := hs1
    have hk₀_m : k₀ < m := hk₀
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hs1_m⟩ ⟨k₀, hk₀_m⟩
    let sNew : List P.DemandPoint := List.ofFn fun idx : Fin m ↦ sStar[(σ idx).1]
    have hsNew_len : sNew.length = m := List.length_ofFn
    have hsNew_nd : sNew.Nodup := List.nodup_ofFn.mpr fun a b hab ↦
      σ.injective (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab))
    have hsNew_get : ∀ {r : ℕ} (hr : r < m),
        sNew[r]'(hsNew_len ▸ hr) = sStar[(σ ⟨r, hr⟩).1] := fun hr ↦ List.getElem_ofFn _
    have hsNew_head : ∀ i, sNew.head? = some i → (i : V) ≠ x.loc := fun i hi ↦ by
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (hsNew_len ▸ hs1_m)) with
        ⟨a, as, has⟩
      have hi0 : i = sNew[0]'(hsNew_len ▸ hs1_m) :=
        Option.some.inj (hi.symm.trans (by simp [has]))
      have hget0 : sNew[0]'(hsNew_len ▸ hs1_m) = jMax := by
        have hswap0 : (σ ⟨0, hs1_m⟩).1 = k₀ := congrArg Fin.val (Equiv.swap_apply_left _ _)
        rw [hsNew_get hs1_m]; simp only [hswap0, hsk₀]
      rw [hi0, hget0]; exact hjMax_ne
    have hsNew_cand : sNew ∈ P.candidateSeqs K x :=
      P.mem_candidateSeqs_iff.mpr ⟨hsNew_len ▸ hs1_m, hsNew_len ▸ hsK, hsNew_nd, hsNew_head⟩
    refine ⟨sNew, hsNew_cand, hsNew_len, ?_⟩
    let term (s : List P.DemandPoint) (r : ℕ) : ℝ :=
      P.homRatio ^ (m - 1 - r) * ((P.seqStopQueue x s r : ℝ) / (P.homMu - P.homLam))
    have hQ_star : P.homQueueTerm x sStar = ∑ r ∈ Finset.range m, term sStar r :=
      P.homQueueTerm_def x sStar
    have hQ_new : P.homQueueTerm x sNew = ∑ r ∈ Finset.range m, term sNew r := by
      rw [P.homQueueTerm_def, hsNew_len]
    let T := (Finset.range m).erase 0 |>.erase k₀
    have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hs1_m
    have hk_mem : k₀ ∈ (Finset.range m).erase 0 :=
      Finset.mem_erase.mpr ⟨hk0_pos.ne', Finset.mem_range.mpr hk₀_m⟩
    have hsplit (s : List P.DemandPoint) :
        ∑ r ∈ Finset.range m, term s r = term s 0 + (term s k₀ + ∑ r ∈ T, term s r) := by
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hk_mem]
    have hT_eq : ∑ r ∈ T, term sNew r = ∑ r ∈ T, term sStar r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≠ k₀ := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hrm : r < m := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
      have hr_swap : (σ ⟨r, hrm⟩).1 = r := congrArg Fin.val
        (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hr0 (congrArg Fin.val h))
          (fun h ↦ hrk (congrArg Fin.val h)))
      dsimp only [term]
      rw [P.seqStopQueue_of_lt x sNew (hsNew_len ▸ hrm), P.seqStopQueue_of_lt x sStar hrm,
        hsNew_get hrm]
      simp only [hr_swap]
    have ht_star0 : term sStar 0 =
        P.homRatio ^ (m - 1) * ((x.queue sStar[0] : ℝ) / (P.homMu - P.homLam)) := by
      dsimp only [term]; rw [P.seqStopQueue_of_lt x sStar hs1_m, Nat.sub_zero]
    have ht_stark : term sStar k₀ =
        P.homRatio ^ (m - 1 - k₀) * ((x.queue jMax : ℝ) / (P.homMu - P.homLam)) := by
      dsimp only [term]; rw [P.seqStopQueue_of_lt x sStar hk₀_m, hsk₀]
    have ht_new0 : term sNew 0 =
        P.homRatio ^ (m - 1) * ((x.queue jMax : ℝ) / (P.homMu - P.homLam)) := by
      dsimp only [term]
      have hswap0 : (σ ⟨0, hs1_m⟩).1 = k₀ := congrArg Fin.val (Equiv.swap_apply_left _ _)
      rw [P.seqStopQueue_of_lt x sNew (hsNew_len ▸ hs1_m), hsNew_get hs1_m, Nat.sub_zero]
      simp only [hswap0, hsk₀]
    have ht_newk : term sNew k₀ =
        P.homRatio ^ (m - 1 - k₀) * ((x.queue sStar[0] : ℝ) / (P.homMu - P.homLam)) := by
      dsimp only [term]
      have hswapk : (σ ⟨k₀, hk₀_m⟩).1 = 0 := congrArg Fin.val (Equiv.swap_apply_right _ _)
      rw [P.seqStopQueue_of_lt x sNew (hsNew_len ▸ hk₀_m), hsNew_get hk₀_m]
      simp only [hswapk]
    have hpow_lt : P.homRatio ^ (m - 1 - k₀) < P.homRatio ^ (m - 1) :=
      pow_lt_pow_right₀ hq_ratio (by omega)
    have hdiff_q : ((x.queue sStar[0] : ℝ) / (P.homMu - P.homLam)) <
        ((x.queue jMax : ℝ) / (P.homMu - P.homLam)) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt_q) hden
    have hmul := mul_pos (sub_pos.mpr hpow_lt) (sub_pos.mpr hdiff_q)
    rw [hQ_star, hQ_new, hsplit sStar, hsplit sNew, hT_eq, ht_star0, ht_stark, ht_new0, ht_newk]
    linarith
  · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hs1) with ⟨j₀, tail, rfl⟩
    let sNew : List P.DemandPoint := jMax :: tail
    have hsNew_nd : sNew.Nodup := List.nodup_cons.mpr
      ⟨fun hm ↦ hj_mem (List.mem_cons_of_mem j₀ hm), (List.nodup_cons.mp hnd).2⟩
    have hsNew_head : ∀ i, sNew.head? = some i → (i : V) ≠ x.loc := fun i hi ↦ by
      have hi_eq : i = jMax := Option.some.inj (by simpa [sNew] using hi.symm)
      rw [hi_eq]; exact hjMax_ne
    have hsNew_cand : sNew ∈ P.candidateSeqs K x :=
      P.mem_candidateSeqs_iff.mpr ⟨by simp [sNew], by simpa [sNew] using hsK, hsNew_nd, hsNew_head⟩
    refine ⟨sNew, hsNew_cand, rfl, ?_⟩
    rw [P.homQueueTerm_cons, P.homQueueTerm_cons]
    have hlt_hd : P.homRatio ^ tail.length * ((x.queue j₀ : ℝ) / (P.homMu - P.homLam)) <
        P.homRatio ^ tail.length * ((x.queue jMax : ℝ) / (P.homMu - P.homLam)) := by
      refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ hden)
        (pow_pos (P.homRatio_pos hlt) _)
      exact_mod_cast (by simpa using hlt_q : x.queue j₀ < x.queue jMax)
    linarith

/-- **Property (ii) ("Serve the Longest Queue" equivalence, Appendix E L1278–1285)**: on a
complete homogeneous scheduling network with $\lambda < \mu$ and $K \ge 1$, whenever the server
is at an empty demand point (with $d \ge 2$) or an intermediate stage, `kStopPolicy K x` selects
a demand point $j^* \neq v(\mathbf{x})$ attaining the maximum queue length $\max_{l \in D} x_l$.
-/
theorem SchedulingNetwork.homogeneous_kStop_eq_max_queue [LinearOrder V] (P : SchedulingNetwork V)
    (hG : P.graph = ⊤) (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i)
    {K : ℕ} (hK : 1 ≤ K) {x : State P}
    (hx_idle : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0)
    (hne_single : x.loc ∉ P.demandPoints ∨ 2 ≤ P.numDemandPoints) :
    ∃ jStar : P.DemandPoint, (jStar : V) ≠ x.loc ∧
      (∀ l : P.DemandPoint, x.queue l ≤ x.queue jStar) ∧
      P.kStopPolicy K x = (jStar : V) := by
  have hσ : (P.kStopEligible K x).Nonempty := by
    rcases hne_single with hnot | hd2
    · exact P.kStopEligible_nonempty_of_mem_intermediateStages hK hsub
        (P.mem_intermediateStages_iff.mpr hnot)
    · rcases hx_idle with hnot | ⟨hD, hq0⟩
      · exact P.kStopEligible_nonempty_of_mem_intermediateStages hK hsub
          (P.mem_intermediateStages_iff.mpr hnot)
      · exact P.kStopEligible_nonempty_of_demand_zero hK hd2 hsub hD hq0
  let sStar := P.selectBestSeq x (P.kStopEligible K x) hσ
  have hsStar_el : sStar ∈ P.kStopEligible K x := P.selectBestSeq_mem x _ hσ
  have hsStar_cand : sStar ∈ P.candidateSeqs K x := by
    rcases hx_idle with hnot | ⟨hD, hq0⟩
    · rw [P.kStopEligible_def, P.eligibleSeqsOn_of_notMem_demandPoints _ hnot] at hsStar_el
      split_ifs at hsStar_el
      · exact (P.mem_sigma1On_iff.mp hsStar_el).1
      · exact (P.mem_sigma2On_iff.mp hsStar_el).1.1
    · rw [P.kStopEligible_def, P.eligibleSeqsOn_of_demand_zero _ hD hq0] at hsStar_el
      split_ifs at hsStar_el
      · exact (P.mem_sigma1On_iff.mp hsStar_el).1
      · exact (P.mem_sigma2On_iff.mp hsStar_el).1.1
  rcases P.mem_candidateSeqs_iff.mp hsStar_cand with ⟨hs1, _, _, hhead⟩
  let j₀ := sStar[0]
  have hs_head : sStar.head? = some j₀ := by
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hs1) with ⟨a, as, has⟩
    simp [j₀, has]
  have hj₀_ne : (j₀ : V) ≠ x.loc := hhead j₀ hs_head
  have hpol : P.kStopPolicy K x = (j₀ : V) := by
    rw [P.kStopPolicy_apply, P.seqHeuristicActionOn_def, ← P.kStopEligible_def,
      dite_eq_left hσ]
    change (match sStar.head? with | some j => P.shortestPathNext x.loc (j : V) | none => x.loc) = _
    rw [hs_head]; exact shortestPathNext_eq_of_top P hG hj₀_ne.symm
  refine ⟨j₀, hj₀_ne, ?_, hpol⟩
  by_contra! hnot_max
  rcases hnot_max with ⟨jMax, hjMax⟩
  obtain ⟨sNew, hsNew_cand, hsNew_len, hsNew_Q⟩ :=
    exists_better_candidate_of_queue_lt P hhom hsub hx_idle hsStar_cand (hs1 := hs1) hjMax
  rcases better_seq_eligible_and_higher_reward P hG hhom hsub hx_idle hsStar_el hsNew_cand
    hsNew_len hsNew_Q with ⟨hsNew_el, hpsi_lt⟩
  have hle := P.seqAvgReward_le_selectBestSeq x (P.kStopEligible K x) hσ hsNew_el
  linarith

private lemma homogeneous_kStop_single_demand_zero_stay [LinearOrder V] (P : SchedulingNetwork V)
    (hd : P.numDemandPoints = 1) (K : ℕ) {x : State P} (hD : x.loc ∈ P.demandPoints) :
    P.kStopPolicy K x = x.loc ∧ ∀ j : P.DemandPoint, (j : V) ≠ x.loc → x.queue j = 0 := by
  have hsub_D : Subsingleton P.DemandPoint :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [P.card_demandPoint, hd])
  have hall_eq : ∀ j : P.DemandPoint, (j : V) = x.loc := fun j ↦
    congrArg Subtype.val (hsub_D.elim j ⟨x.loc, hD⟩)
  have hcand_empty : P.candidateSeqs K x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rcases P.mem_candidateSeqs_iff.mp hs with ⟨hs1, _, _, hhead⟩
    cases s with
    | nil => cases hs1
    | cons j _ => exact absurd (hall_eq j) (hhead j rfl)
  have helig_empty : P.kStopEligible K x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [P.kStopEligible_def] at hs
    rcases Nat.eq_zero_or_pos (x.queue ⟨x.loc, hD⟩) with hq0 | hq1
    · rw [P.eligibleSeqsOn_of_demand_zero _ hD hq0] at hs
      split_ifs at hs <;> simp [hcand_empty] at hs
    · rw [P.eligibleSeqsOn_of_demand_pos _ hD hq1, P.mem_eligibleCase1On_iff, hcand_empty] at hs
      exact Finset.notMem_empty s hs.1
  refine ⟨?_, fun j hne ↦ absurd (hall_eq j) hne⟩
  rw [P.kStopPolicy_apply, P.seqHeuristicActionOn_def, ← P.kStopEligible_def, helig_empty]
  simp

end CompleteSLQEquivalence

section HomogeneousTheorem

variable {V : Type*} [Fintype V]

/-- On a complete homogeneous network with $\lambda < \mu$ and $K \ge 1$, `kStopPolicy K`
attains the finite-horizon Bellman minimum `optVal` at every stage $k$ and state $x$. -/
theorem SchedulingNetwork.homogeneous_kStop_stepExpect_eq_optVal [LinearOrder V]
    (P : SchedulingNetwork V) (hG : P.graph = ⊤) (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} (hK : 1 ≤ K) (k : ℕ) (x : State P) :
    P.stepExpect x (P.kStopPolicy K x) (P.optVal k) =
      (P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a (P.optVal k) := by
  by_cases hcase1 : ∃ hD : x.loc ∈ P.demandPoints, 1 ≤ x.queue ⟨x.loc, hD⟩
  · rcases hcase1 with ⟨hD, hq⟩
    rw [P.homogeneous_kStop_serves_nonempty hhom hsub K hD hq]
    exact P.optVal_succ_of_demand_pos hG hhom k hD hq
  · have hx_idle : x.loc ∉ P.demandPoints ∨
        ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0 := by
      by_cases hD : x.loc ∈ P.demandPoints
      · exact Or.inr ⟨hD, Nat.eq_zero_of_not_pos fun hp ↦ hcase1 ⟨hD, hp⟩⟩
      · exact Or.inl hD
    by_cases hsingle : x.loc ∈ P.demandPoints ∧ P.numDemandPoints = 1
    · rcases hsingle with ⟨hD, hd1⟩
      have hq0 : x.queue ⟨x.loc, hD⟩ = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hcase1 ⟨hD, hp⟩
      rcases homogeneous_kStop_single_demand_zero_stay P hd1 K hD with ⟨hpol, hzero⟩
      rw [hpol]
      exact P.optVal_succ_of_demand_zero_stay hG hhom k hD hq0 hzero
    · have hne_single : x.loc ∉ P.demandPoints ∨ 2 ≤ P.numDemandPoints := by
        by_cases hD : x.loc ∈ P.demandPoints
        · right
          have hd1 := P.numDemandPoints_pos
          have hdne : P.numDemandPoints ≠ 1 := fun h1 ↦ hsingle ⟨hD, h1⟩
          omega
        · exact Or.inl hD
      obtain ⟨jStar, hj_ne, hj_max, hpol⟩ :=
        P.homogeneous_kStop_eq_max_queue hG hhom hsub hK hx_idle hne_single
      rw [hpol]
      exact P.optVal_succ_of_max_demand hG hhom k hx_idle hj_max hj_ne

/-- On a complete homogeneous network with $\rho < 1$, the $K$-stop heuristic policy ($K \ge 1$)
is average-cost optimal over all admissible policies `AdmissiblePolicy`. -/
theorem SchedulingNetwork.homogeneous_kStop_isOptimal [LinearOrder V] (P : SchedulingNetwork V)
    (hG : P.graph = ⊤) (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1)
    {K : ℕ} (hK : 1 ≤ K) : P.IsOptimalStationaryPolicy (P.kStopPolicy K) := by
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ
  rw [P.isOptimalStationaryPolicy_iff]
  intro π x
  rw [P.stationaryAvgCost_def, P.avgCost_def, P.avgCost_def]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun T ↦ ?_)
  refine ENNReal.div_le_div_right ?_ _
  rw [P.finiteHorizonCost_eq_optVal_of_stepExpect (P.kStopPolicy K)
    (P.homogeneous_kStop_stepExpect_eq_optVal hG hhom hsub hK) T x]
  exact P.finiteHorizonCost_ge_optVal π T x

/-- **Theorem 3.5**: in a homogeneous scheduling system with $\rho < 1$
and any $K \ge 1$, the $K$-stop heuristic policy is stable on every connected network, and if the
network graph is complete (`P.graph = ⊤`), the $K$-stop heuristic policy is average-cost optimal
among all admissible policies. -/
theorem SchedulingNetwork.homogeneous_thm [LinearOrder V] (P : SchedulingNetwork V)
    (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K) :
    P.IsStablePolicy (P.kStopPolicy K) ∧
      (P.graph = ⊤ → P.IsOptimalStationaryPolicy (P.kStopPolicy K)) :=
  ⟨P.homogeneous_kStop_isStable hhom hρ hK, fun hG ↦ P.homogeneous_kStop_isOptimal hG hhom hρ hK⟩

end HomogeneousTheorem

section JointIntendedDomainWitnesses

/-- Boolean adjacency matrix for the 4-vertex path tree `0 -- 2 -- 3 -- 1` (`D = {0, 1}`,
`N = {2, 3}`, $M = 2$). -/
@[expose]
def tree4EdgeBool (u v : Fin 4) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 1) || (u == 1 && v == 3)

/-- Concrete 4-vertex path graph `0 -- 2 -- 3 -- 1`. -/
@[expose]
def tree4Graph : SimpleGraph (Fin 4) where
  Adj u v := tree4EdgeBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance on `tree4Graph`. -/
instance instDecidableRelTree4Adj : DecidableRel tree4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (tree4EdgeBool u v = true))

private lemma tree4Graph_connected : tree4Graph.Connected := by
  have hreach2 : ∀ v : Fin 4, tree4Graph.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact (Walk.cons (by decide : tree4Graph.Adj 2 3)
        (Walk.cons (by decide : tree4Graph.Adj 3 1) .nil)).reachable
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (hreach2 u).symm.trans (hreach2 v)⟩

private lemma tree4Graph_isTree : tree4Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨tree4Graph_connected, ?_⟩
  have hcardV : Nat.card (Fin 4) = 4 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcardE : Nat.card tree4Graph.edgeSet = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr
      (Equiv.subtypeEquivRight fun e ↦ (tree4Graph.mem_edgeFinset).symm)]
    change tree4Graph.edgeFinset.card = 3
    have hfin : tree4Graph.edgeFinset = {s(0, 2), s(2, 3), s(3, 1)} := by
      ext e; rw [tree4Graph.mem_edgeFinset]
      induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide
    rw [hfin]; decide
  omega

/-- Concrete 4-vertex tree scheduling network (`D = {0, 1}`, `N = {2, 3}`, $M = 2$,
$\rho = 1/2 < 1$) jointly satisfying the stability theorem, Theorem 3.3, and Corollary 3.4. -/
noncomputable def tree4Net : SchedulingNetwork (Fin 4) where
  graph := tree4Graph
  connected := tree4Graph_connected
  demandPoints := {0, 1}
  demandPoints_nonempty := ⟨0, by decide⟩
  arrivalRate _ := 1 / 4
  serviceRate _ := 1
  holdingCost _ := 1
  switchRate := 1
  arrivalRate_pos _ _ := by norm_num
  serviceRate_pos _ _ := by norm_num
  holdingCost_pos _ _ := by norm_num
  switchRate_pos := by norm_num

private lemma tree4Net_trafficIntensity : tree4Net.trafficIntensity = 1 / 2 := by
  rw [tree4Net.trafficIntensity_def]
  have huniv : (Finset.univ : Finset tree4Net.DemandPoint) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext j; have hv : j.1 ∈ ({0, 1} : Finset (Fin 4)) := j.2
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp hv with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))
  have hne : (⟨0, by decide⟩ : tree4Net.DemandPoint) ≠ ⟨1, by decide⟩ := fun h ↦ by
    have : (0 : Fin 4) = 1 := congrArg Subtype.val h; exact absurd this (by decide)
  rw [huniv, Finset.sum_pair hne]
  have hl : ∀ i : tree4Net.DemandPoint, tree4Net.lam i = 1 / 4 := fun i ↦ by
    rw [tree4Net.lam_def]; rfl
  have hm : ∀ i : tree4Net.DemandPoint, tree4Net.mu i = 1 := fun i ↦ by
    rw [tree4Net.mu_def]; rfl
  rw [hl, hm, hl, hm]; norm_num

private lemma tree4Net_interm_2 : (2 : Fin 4) ∈ tree4Net.intermediateStages := by
  rw [tree4Net.mem_intermediateStages_iff]; change (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)); decide

private lemma tree4Net_maxIntermDist : tree4Net.maxIntermDist = 2 := by
  have hd20 : tree4Graph.dist 2 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd31 : tree4Graph.dist 3 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd23 : tree4Graph.dist 2 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd21 : tree4Graph.dist 2 1 = 2 := by
    have hle : tree4Graph.dist 2 1 ≤ 2 :=
      (SimpleGraph.dist_le (Walk.cons (by decide : tree4Graph.Adj 2 3)
        (Walk.cons (by decide : tree4Graph.Adj 3 1) .nil))).trans_eq rfl
    have h0 : tree4Graph.dist 2 1 ≠ 0 :=
      fun h ↦ absurd (tree4Graph_connected.dist_eq_zero_iff.mp h) (by decide)
    have h1 : tree4Graph.dist 2 1 ≠ 1 :=
      fun h ↦ absurd (SimpleGraph.dist_eq_one_iff_adj.mp h) (by decide)
    omega
  have hd30 : tree4Graph.dist 3 0 = 2 := by
    have hle : tree4Graph.dist 3 0 ≤ 2 :=
      (SimpleGraph.dist_le (Walk.cons (by decide : tree4Graph.Adj 3 2)
        (Walk.cons (by decide : tree4Graph.Adj 2 0) .nil))).trans_eq rfl
    have h0 : tree4Graph.dist 3 0 ≠ 0 :=
      fun h ↦ absurd (tree4Graph_connected.dist_eq_zero_iff.mp h) (by decide)
    have h1 : tree4Graph.dist 3 0 ≠ 1 :=
      fun h ↦ absurd (SimpleGraph.dist_eq_one_iff_adj.mp h) (by decide)
    omega
  refine le_antisymm ?_ ?_
  · rw [tree4Net.maxIntermDist_def]
    refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hp
    rw [tree4Net.mem_intermediateStages_iff] at hu
    rcases p with ⟨u, w⟩
    change u ∉ ({0, 1} : Finset (Fin 4)) at hu
    change w ∈ ({0, 1} : Finset (Fin 4)) at hw
    have hu' : u = 2 ∨ u = 3 := by fin_cases u <;> simp_all
    have hw' : w = 0 ∨ w = 1 := by fin_cases w <;> simp_all
    change tree4Graph.dist u w ≤ 2
    rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl <;> omega
  · exact hd21 ▸ tree4Net.dist_le_maxIntermDist tree4Net_interm_2 (by decide)

/-- Joint intended-domain witness verifying non-vacuity of `stability_theorem`, `pathwise_thm`,
and `pathwise_corollary` on the 4-vertex tree `tree4Net` ($M = 2$, $K = 2$). -/
theorem tree4_joint_witness :
    tree4Net.graph.IsTree ∧ tree4Net.maxIntermDist = 2 ∧ tree4Net.trafficIntensity < 1 ∧
      (∃ θ : StationaryPolicy tree4Net,
        tree4Net.IsStablePolicy θ ∧ tree4Net.IsOptimalStationaryPolicy θ) ∧
      (∃ jStar : tree4Net.DemandPoint,
        tree4Net.graph.dist 2 (jStar : Fin 4) ≤ tree4Net.maxIntermDist ∧
        ∀ᵐ ω ∂(tree4Net.policyTrajMeasure (tree4Net.kStopPolicy 2).toAdmissible ⟨2, fun _ ↦ 1⟩),
          ω 0 = ⟨2, fun _ ↦ 1⟩ ∧
          ∀ t : ℕ, (∀ s ≤ t, (ω s).loc ∈ tree4Net.intermediateStages) →
            (∀ s ≤ t, (ω (s + 1)).queue = (ω s).queue) →
            ((ω (t + 1)).loc = (ω t).loc ∨
              (ω (t + 1) = (ω t).moveTo tree4Net (tree4Net.kStopPolicy 2 (ω t)) ∧
                tree4Net.graph.Adj (ω t).loc (ω (t + 1)).loc ∧
                tree4Net.graph.dist (ω (t + 1)).loc (jStar : Fin 4) + 1 =
                  tree4Net.graph.dist (ω t).loc (jStar : Fin 4)))) ∧
      tree4Net.expectedSwitchTime 2 ⟨2, fun _ ↦ 1⟩ < ⊤ := by
  have hρ : tree4Net.trafficIntensity < 1 := by rw [tree4Net_trafficIntensity]; norm_num
  have hsub := tree4Net.lam_lt_mu_of_trafficIntensity_lt_one hρ
  exact ⟨tree4Graph_isTree, tree4Net_maxIntermDist, hρ, tree4Net.stability_theorem hρ,
    tree4Net.pathwise_thm (Or.inl tree4Graph_isTree) (by norm_num) hsub
      (x := ⟨2, fun _ ↦ 1⟩) tree4Net_interm_2,
    (tree4Net.pathwise_corollary (Or.inl tree4Graph_isTree) (by norm_num) hsub
      (x := ⟨2, fun _ ↦ 1⟩) tree4Net_interm_2).1⟩

/-- Concrete 4-vertex complete homogeneous network (`K_4`, `D = {0, 1, 2}`, `N = {3}`,
$\lambda = 1/4, \mu = 1, c = 1, \tau = 1$, $\rho = 3/4 < 1$). -/
noncomputable def homCompleteNet : SchedulingNetwork (Fin 4) where
  graph := ⊤
  connected := ⟨fun u v ↦ by
    rcases eq_or_ne u v with rfl | hne
    · exact Reachable.rfl
    · exact Adj.reachable (by simp [hne])⟩
  demandPoints := {0, 1, 2}
  demandPoints_nonempty := ⟨0, by decide⟩
  arrivalRate _ := 1 / 4
  serviceRate _ := 1
  holdingCost _ := 1
  switchRate := 1
  arrivalRate_pos _ _ := by norm_num
  serviceRate_pos _ _ := by norm_num
  holdingCost_pos _ _ := by norm_num
  switchRate_pos := by norm_num

/-- Joint intended-domain witness verifying non-vacuity of `homogeneous_thm` and
`stability_theorem` on `homCompleteNet` ($K_4$, $d = 3$, $|N| = 1$, $\rho = 3/4 < 1$, $K = 2$). -/
theorem homComplete_joint_witness :
    homCompleteNet.graph = ⊤ ∧ homCompleteNet.IsHomogeneous ∧
      homCompleteNet.trafficIntensity = 3 / 4 ∧ homCompleteNet.trafficIntensity < 1 ∧
      homCompleteNet.IsStablePolicy (homCompleteNet.kStopPolicy 2) ∧
      homCompleteNet.IsOptimalStationaryPolicy (homCompleteNet.kStopPolicy 2) := by
  have hG : homCompleteNet.graph = ⊤ := rfl
  have hhom : homCompleteNet.IsHomogeneous := (homCompleteNet.isHomogeneous_iff).mpr
    ⟨fun _ _ ↦ by simp only [homCompleteNet.lam_def]; rfl,
     fun _ _ ↦ by simp only [homCompleteNet.mu_def]; rfl,
     fun _ _ ↦ by simp only [homCompleteNet.cost_def]; rfl⟩
  have hρ_eq : homCompleteNet.trafficIntensity = 3 / 4 := by
    rw [hhom.trafficIntensity_eq, homCompleteNet.numDemandPoints_def]
    have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    have hl : homCompleteNet.homLam = 1 / 4 := by
      rw [← hhom.lam_eq ⟨0, by decide⟩, homCompleteNet.lam_mk]; rfl
    have hm : homCompleteNet.homMu = 1 := by
      rw [← hhom.mu_eq ⟨0, by decide⟩, homCompleteNet.mu_mk]; rfl
    change ((({0, 1, 2} : Finset (Fin 4)).card : ℕ) : ℝ) *
      (homCompleteNet.homLam / homCompleteNet.homMu) = _
    rw [hcard, hl, hm]; norm_num
  have hρ : homCompleteNet.trafficIntensity < 1 := by rw [hρ_eq]; norm_num
  rcases homCompleteNet.homogeneous_thm hhom hρ (K := 2) (by norm_num) with ⟨hstab, hopt⟩
  exact ⟨hG, hhom, hρ_eq, hρ, hstab, hopt hG⟩

/-- Joint standing-hypothesis and counterexample witness confirming that `cyclicCounterexampleNet`
satisfies all positive network assumptions ($\rho < 1$, connected, $M = 3$, starting at $2 \in N$)
while refuting the unguarded $M$-step formulations of Theorem 3.3 and Corollary 3.4. -/
theorem cyclicCounterexample_standing_witness :
    cyclicCounterexampleNet.graph.Connected ∧
      cyclicCounterexampleNet.demandPoints.Nonempty ∧
      cyclicCounterexampleNet.trafficIntensity = 7 / 1000 ∧
      cyclicCounterexampleNet.trafficIntensity < 1 ∧
      cyclicCounterexampleNet.maxIntermDist = 3 ∧
      ¬ cyclicCounterexampleNet.graph.IsTree ∧
      cyclicInitialState.loc ∈ cyclicCounterexampleNet.intermediateStages ∧
      (¬ ∃ jStar : cyclicCounterexampleNet.DemandPoint,
        ∀ k < 4,
          cyclicCounterexampleNet.graph.dist
            (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState (k + 1)).loc
            (jStar : Fin 7) + 1 =
          cyclicCounterexampleNet.graph.dist
            (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState k).loc
            (jStar : Fin 7)) ∧
      ENNReal.ofReal ((cyclicCounterexampleNet.maxIntermDist : ℝ) /
        cyclicCounterexampleNet.switchRate *
        ((cyclicCounterexampleNet.totalArrivalRate + cyclicCounterexampleNet.switchRate) /
          cyclicCounterexampleNet.switchRate) ^ (2 * (cyclicCounterexampleNet.maxIntermDist - 1))) <
        cyclicCounterexampleNet.expectedSwitchTime 1 cyclicInitialState :=
  ⟨cyclicCounterexampleNet.connected, cyclicCounterexampleNet.demandPoints_nonempty,
    cyclicCounterexampleNet_trafficIntensity,
    by rw [cyclicCounterexampleNet_trafficIntensity]; norm_num,
    cyclicCounterexampleNet_maxIntermDist, cyclicCounterexampleNet_not_isTree,
    cyclicInitialState_loc_mem_intermediateStages,
    cyclicCounterexample_refutes_pathwise_thm.1,
    cyclicCounterexample_refutes_pathwise_corollary⟩

end JointIntendedDomainWitnesses

end Papers.arxiv_2509_06578
