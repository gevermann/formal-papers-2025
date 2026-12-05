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

public import Papers.arxiv_2509_06578.RewardHeuristics

/-!
# Pathwise Consistency and Switching-Time Bounds for the $K$-Stop Heuristic

One-step consistency and strict Lyapunov increase at intermediate stages, unconditional arrival-free
acyclicity and hitting on all connected graphs, pathwise consistency along shortest paths on tree
networks and $M \le 1$ networks (Theorem 3.3), and expected switching-time bounds with exact
equality characterization (Corollary 3.4) (`arXiv:2509.06578`).
-/

public section

namespace Papers.arxiv_2509_06578

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section OneStepConsistency

variable {V : Type*} [Fintype V]

/-- Equivalence $\gamma(\mathbf{x}, s, t) \le \psi(\mathbf{x}, s, t) \iff \rho \le
\xi(\mathbf{x}, s, t)$ under `hvalid` for $t \ge 0$ (Appendix C, Eq. `\label{xi_condition}`). -/
theorem SchedulingNetwork.gammaThreshold_le_seqAvgReward_iff (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {t : ℝ} (ht : 0 ≤ t) :
    P.gammaThreshold x s t ≤ P.seqAvgReward x s t ↔ P.trafficIntensity ≤ P.seqWorkProp x s t := by
  have hR := P.sum_fluidReward_pos hsub x s hvalid ht
  have hT := P.sum_fluidServiceTime_pos hsub x s hvalid ht
  have hE := P.seqTotalTime_pos hsub x s hvalid ht
  rw [P.gammaThreshold_def, P.seqAvgReward_def, P.seqWorkProp_def, ← P.seqTotalTime_def,
    div_mul_eq_mul_div, mul_div_assoc,
    show (∑ k ∈ Finset.range s.length, P.fluidReward x s t k) / P.seqTotalTime x s t =
      (∑ k ∈ Finset.range s.length, P.fluidReward x s t k) * (1 / P.seqTotalTime x s t) from
      div_eq_mul_one_div _ _,
    mul_le_mul_iff_right₀ hR, div_le_div_iff₀ hT hE, one_mul, le_div_iff₀ hE]

/-- Single-stop high-priority threshold $\gamma(\mathbf{x}, (j), 0) = c_j \mu_j \rho$. -/
lemma SchedulingNetwork.gammaThreshold_singleton_zero (P : SchedulingNetwork V)
    (hsub : ∀ k : P.DemandPoint, P.lam k < P.mu k) (x : State P) {j : P.DemandPoint}
    (hne : (j : V) ≠ x.loc) :
    P.gammaThreshold x [j] 0 = P.cost j * P.mu j * P.trafficIntensity := by
  have hT : 0 < P.fluidServiceTime x [j] 0 0 := by
    simpa using P.sum_fluidServiceTime_pos hsub x [j]
      (Or.inl ⟨by simp, fun u hu ↦ by injection hu with hu'; exact hu' ▸ hne⟩) le_rfl
  rw [P.gammaThreshold_def, List.length_singleton, Finset.range_one, Finset.sum_singleton,
    Finset.sum_singleton, P.fluidReward_of_lt x [j] 0 (by simp), List.getElem_singleton,
    mul_div_cancel_right₀ _ hT.ne']
private lemma valid_of_mem_candidateSeqs {P : SchedulingNetwork V} {K : ℕ} {x : State P}
    {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x) :
    (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup) :=
  Or.inl ⟨(P.mem_candidateSeqs_iff.mp hs).1, (P.mem_candidateSeqs_iff.mp hs).2.2.2⟩
private lemma kStopEligible_interm_eq {P : SchedulingNetwork V} {K : ℕ} {z : State P}
    (hz : z.loc ∈ P.intermediateStages) : P.kStopEligible K z =
      if (P.kStopSigma1 K z).Nonempty then P.kStopSigma1 K z else P.kStopSigma2 K z := by
  classical
  rw [P.kStopEligible_def, P.kStopSigma1_def, P.kStopSigma2_def,
    P.eligibleSeqsOn_of_notMem_demandPoints _ (P.mem_intermediateStages_iff.mp hz)]
private lemma mem_kStopSigma2_of_empty {P : SchedulingNetwork V} {K : ℕ} {z : State P}
    (h1 : ¬ (P.kStopSigma1 K z).Nonempty) {s : List P.DemandPoint} (hc : s ∈ P.candidateSeqs K z)
    (hd : deriv (P.seqAvgReward z s) 0 ≤ 0) : s ∈ P.kStopSigma2 K z :=
  (P.kStopSigma2_def K z).symm ▸ P.mem_sigma2On_iff.mpr
    ⟨⟨hc, hd⟩, fun hm ↦ h1 ⟨s, (P.kStopSigma1_def K z).symm ▸ hm⟩⟩
private lemma nonneg_deriv_nonempty_sigma (P : SchedulingNetwork V) {K : ℕ} {x : State P}
    (hN : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0)
    {s : List P.DemandPoint} (hcand : s ∈ P.candidateSeqs K x)
    (hderiv : deriv (P.seqAvgReward x s) 0 ≤ 0) : (P.kStopEligible K x).Nonempty := by
  classical
  have hcase : P.kStopEligible K x =
      if (P.kStopSigma1 K x).Nonempty then P.kStopSigma1 K x else P.kStopSigma2 K x := by
    rw [P.kStopEligible_def, P.kStopSigma1_def, P.kStopSigma2_def]
    exact hN.elim (P.eligibleSeqsOn_of_notMem_demandPoints _)
      fun ⟨hD, hq0⟩ ↦ P.eligibleSeqsOn_of_demand_zero _ hD hq0
  rw [hcase]; split_ifs with h1
  · exact h1
  · exact ⟨s, mem_kStopSigma2_of_empty h1 hcand hderiv⟩

/-- Non-emptiness of `kStopEligible K x` at any intermediate stage when $K \ge 1$. -/
theorem SchedulingNetwork.kStopEligible_nonempty_of_mem_intermediateStages (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) : (P.kStopEligible K x).Nonempty := by
  have hxD := P.mem_intermediateStages_iff.mp hx; obtain ⟨v, hv⟩ := P.demandPoints_nonempty
  have hne : (⟨v, hv⟩ : P.DemandPoint).1 ≠ x.loc := fun h ↦ hxD (h ▸ hv)
  exact nonneg_deriv_nonempty_sigma P (Or.inl hxD) (P.singleton_mem_candidateSeqs_iff.mpr ⟨hK, hne⟩)
    (P.deriv_seqAvgReward_singleton_nonpos hsub x hne le_rfl)

/-- Non-emptiness of `kStopEligible K x` at an empty demand point when $K \ge 1$ and $d \ge 2$. -/
theorem SchedulingNetwork.kStopEligible_nonempty_of_demand_zero (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hd : 2 ≤ P.numDemandPoints)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hD : x.loc ∈ P.demandPoints) (hq : x.queue ⟨x.loc, hD⟩ = 0) :
    (P.kStopEligible K x).Nonempty := by
  classical
  have hcard : 1 < (Finset.univ : Finset P.DemandPoint).card := by
    rw [Finset.card_univ, Fintype.card_coe, ← P.numDemandPoints_def]; omega
  obtain ⟨j, _, hj_ne⟩ := Finset.exists_mem_ne hcard ⟨x.loc, hD⟩
  have hne : (j : V) ≠ x.loc := fun h ↦ hj_ne (Subtype.ext h)
  exact nonneg_deriv_nonempty_sigma P (Or.inr ⟨hD, hq⟩)
    (P.singleton_mem_candidateSeqs_iff.mpr ⟨hK, hne⟩)
    (P.deriv_seqAvgReward_singleton_nonpos hsub x hne le_rfl)

private lemma mem_eligible_subset_cand {P : SchedulingNetwork V} {K : ℕ} {x : State P}
    (hx : x.loc ∈ P.intermediateStages) {s : List P.DemandPoint} (hs : s ∈ P.kStopEligible K x) :
    s ∈ P.candidateSeqs K x ∧ deriv (P.seqAvgReward x s) 0 ≤ 0 := by
  classical
  rw [P.kStopEligible_def,
    P.eligibleSeqsOn_of_notMem_demandPoints _ (P.mem_intermediateStages_iff.mp hx)] at hs
  split_ifs at hs with h1
  · exact ⟨(P.mem_sigma1On_iff.mp hs).1, (P.mem_sigma1On_iff.mp hs).2.1⟩
  · exact (P.mem_sigma2On_iff.mp hs).1

private lemma deriv_nonpos_invariant_interm (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} {x z : State P}
    (hx : x.loc ∈ P.intermediateStages) (hz : z.loc ∈ P.intermediateStages)
    (hq : z.queue = x.queue) {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x) :
    deriv (P.seqAvgReward z s) 0 ≤ 0 ↔ deriv (P.seqAvgReward x s) 0 ≤ 0 := by
  have hsz : s ∈ P.candidateSeqs K z :=
    (P.candidateSeqs_eq_of_mem_intermediateStages K hx hz) ▸ hs
  rcases P.mem_candidateSeqs_iff.mp hs with ⟨hs1, _, hnd, hhead_x⟩
  rcases P.mem_candidateSeqs_iff.mp hsz with ⟨_, _, _, hhead_z⟩
  cases s with
  | nil => simp at hs1
  | cons i tail =>
    by_cases hlen : tail = []
    · subst hlen
      exact ⟨fun _ ↦ P.deriv_seqAvgReward_singleton_nonpos hsub x (hhead_x i rfl) le_rfl,
        fun _ ↦ P.deriv_seqAvgReward_singleton_nonpos hsub z (hhead_z i rfl) le_rfl⟩
    · have hs2 : 2 ≤ (i :: tail).length := by
        cases tail with | nil => exact absurd rfl hlen | cons _ _ => simp
      let y := x.moveTo P (i : V)
      have hvy : (1 ≤ (i :: tail).length ∧ ∀ u, (i :: tail).head? = some u → (u : V) ≠ y.loc) ∨
          (2 ≤ (i :: tail).length ∧ (i :: tail).Nodup) := Or.inr ⟨hs2, hnd⟩
      have hmove_eq : z.moveTo P (i : V) = y := State.ext (by simp [y]) (by simp [y, hq])
      let dx := (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate
      let dz := (P.graph.dist z.loc (i : V) : ℝ) / P.switchRate
      have hdx0 : 0 ≤ dx := div_nonneg (Nat.cast_nonneg _) P.switchRate_pos.le
      have hdz0 : 0 ≤ dz := div_nonneg (Nat.cast_nonneg _) P.switchRate_pos.le
      rw [P.deriv_seqAvgReward_zero_nonpos_iff hsub z _ (valid_of_mem_candidateSeqs hsz) one_pos,
        P.deriv_seqAvgReward_zero_nonpos_iff hsub x _ (valid_of_mem_candidateSeqs hs) one_pos,
        P.seqAvgReward_cons_eq_moveTo z i tail 1, P.seqAvgReward_cons_eq_moveTo z i tail 0,
        P.seqAvgReward_cons_eq_moveTo x i tail 1, P.seqAvgReward_cons_eq_moveTo x i tail 0,
        hmove_eq, zero_add, zero_add]
      change P.seqAvgReward y (i :: tail) (1 + dz) ≤ P.seqAvgReward y (i :: tail) dz ↔
        P.seqAvgReward y (i :: tail) (1 + dx) ≤ P.seqAvgReward y (i :: tail) dx
      have hEz0 := P.seqTotalTime_pos hsub y _ hvy hdz0
      have hEz1 := P.seqTotalTime_pos hsub y _ hvy (t := 1 + dz) (by linarith)
      have hEx0 := P.seqTotalTime_pos hsub y _ hvy hdx0
      have hEx1 := P.seqTotalTime_pos hsub y _ hvy (t := 1 + dx) (by linarith)
      have hsub_z := P.seqAvgReward_sub_seqAvgReward y (i :: tail) hEz0.ne' hEz1.ne'
      have hsub_x := P.seqAvgReward_sub_seqAvgReward y (i :: tail) hEx0.ne' hEx1.ne'
      rw [add_sub_cancel_right, mul_one] at hsub_z hsub_x
      rw [← sub_nonpos, hsub_z, ← sub_nonpos (a := P.seqAvgReward y _ (1 + dx)), hsub_x]
      have hpz := mul_pos hEz0 hEz1; have hpx := mul_pos hEx0 hEx1
      exact ⟨fun h ↦ div_nonpos_of_nonpos_of_nonneg
          ((div_nonpos_iff.mp h).elim (fun ⟨_, hle⟩ ↦ by linarith) And.left) hpx.le,
        fun h ↦ div_nonpos_of_nonpos_of_nonneg
          ((div_nonpos_iff.mp h).elim (fun ⟨_, hle⟩ ↦ by linarith) And.left) hpz.le⟩

/-- Sequence $s^* \in \sigma(\mathbf{x})$ selected by the $K$-stop heuristic at `x` ($K \ge 1$). -/
noncomputable def SchedulingNetwork.kStopSelectedSeq [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) : List P.DemandPoint :=
  P.selectBestSeq x (P.kStopEligible K x)
    (P.kStopEligible_nonempty_of_mem_intermediateStages hK hsub hx)

lemma SchedulingNetwork.kStopSelectedSeq_mem [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    P.kStopSelectedSeq K hK hsub hx ∈ P.kStopEligible K x := P.selectBestSeq_mem x _ _

/-- First stop $s_1^* \in D$ of the sequence selected by the $K$-stop heuristic at `x`. -/
noncomputable def SchedulingNetwork.kStopTargetDemand [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) : P.DemandPoint :=
  (P.kStopSelectedSeq K hK hsub hx).head <| List.ne_nil_of_length_pos <|
    (P.mem_candidateSeqs_iff.mp (mem_eligible_subset_cand hx
      (P.kStopSelectedSeq_mem K hK hsub hx)).1).1

lemma SchedulingNetwork.kStopSelectedSeq_eq_cons [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    ∃ tail, P.kStopSelectedSeq K hK hsub hx = P.kStopTargetDemand K hK hsub hx :: tail :=
  ⟨(P.kStopSelectedSeq K hK hsub hx).tail, (List.cons_head_tail _).symm⟩

lemma SchedulingNetwork.kStopPolicy_eq_shortestPathNext [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    P.kStopPolicy K x = P.shortestPathNext x.loc (P.kStopTargetDemand K hK hsub hx : V) := by
  classical
  have hσ := P.kStopEligible_nonempty_of_mem_intermediateStages hK hsub hx
  obtain ⟨tail, hcons⟩ := P.kStopSelectedSeq_eq_cons K hK hsub hx
  rw [P.kStopPolicy_apply, P.seqHeuristicActionOn_def, ← P.kStopEligible_def, dite_eq_left hσ]
  change (match (P.kStopSelectedSeq K hK hsub hx).head? with
    | some j => P.shortestPathNext x.loc (j : V) | none => x.loc) = _
  rw [hcons]; rfl

lemma SchedulingNetwork.adj_kStopPolicy_of_mem_intermediateStages [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i)
    {x : State P} (hx : x.loc ∈ P.intermediateStages) : P.graph.Adj x.loc (P.kStopPolicy K x) := by
  rw [P.kStopPolicy_eq_shortestPathNext K hK hsub hx]
  exact P.adj_shortestPathNext_of_ne fun h ↦
    (P.mem_intermediateStages_iff.mp hx) (h ▸ (P.kStopTargetDemand K hK hsub hx).2)

lemma SchedulingNetwork.dist_kStopPolicy_add_one [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    P.graph.dist (P.kStopPolicy K x) (P.kStopTargetDemand K hK hsub hx : V) + 1 =
      P.graph.dist x.loc (P.kStopTargetDemand K hK hsub hx : V) := by
  rw [P.kStopPolicy_eq_shortestPathNext K hK hsub hx]
  exact P.dist_shortestPathNext_add_one fun h ↦
    (P.mem_intermediateStages_iff.mp hx) (h ▸ (P.kStopTargetDemand K hK hsub hx).2)

private lemma seqAvgReward_le_moveTo_of_dist_le (P : SchedulingNetwork V) {K : ℕ}
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) {v₁ : V} (hv₁ : v₁ ∈ P.intermediateStages)
    {s : List P.DemandPoint} (hcand : s ∈ P.candidateSeqs K x)
    (hderiv : deriv (P.seqAvgReward x s) 0 ≤ 0) {i : P.DemandPoint} {tail : List P.DemandPoint}
    (hcons : s = i :: tail) (hd : P.graph.dist v₁ (i : V) ≤ P.graph.dist x.loc (i : V)) :
    P.seqAvgReward x s 0 ≤ P.seqAvgReward (x.moveTo P v₁) s 0 := by
  let x₁ := x.moveTo P v₁
  have hx₁ : x₁.loc ∈ P.intermediateStages := by simpa [x₁] using hv₁
  have hcand₁ : s ∈ P.candidateSeqs K x₁ :=
    (P.candidateSeqs_eq_of_mem_intermediateStages K hx hx₁) ▸ hcand
  have hderiv₁ : deriv (P.seqAvgReward x₁ s) 0 ≤ 0 :=
    (deriv_nonpos_invariant_interm P hsub hx hx₁ (State.moveTo_queue P x v₁) hcand).mpr hderiv
  rcases eq_or_lt_of_le hd with heq | hlt
  · subst hcons
    rw [P.seqAvgReward_cons_eq_moveTo x i tail 0, P.seqAvgReward_cons_eq_moveTo x₁ i tail 0,
      State.moveTo_moveTo, State.moveTo_loc, heq]
  · let ε := ((P.graph.dist x.loc (i : V) : ℝ) - (P.graph.dist v₁ (i : V) : ℝ)) / P.switchRate
    have hε : 0 < ε := div_pos (sub_pos.mpr (by exact_mod_cast hlt)) P.switchRate_pos
    have hidle : P.seqAvgReward x s 0 = P.seqAvgReward x₁ s ε := by
      subst hcons
      rw [P.seqAvgReward_cons_eq_moveTo x i tail 0, P.seqAvgReward_cons_eq_moveTo x₁ i tail ε,
        State.moveTo_moveTo, State.moveTo_loc]
      congr 1; dsimp [ε]; field_simp [P.switchRate_pos.ne']; ring
    rw [hidle]
    exact (P.deriv_seqAvgReward_zero_nonpos_iff hsub x₁ s (valid_of_mem_candidateSeqs hcand₁)
      hε).mp hderiv₁

private lemma mem_kStopSigma1_moveTo_of_dist_le (P : SchedulingNetwork V) {K : ℕ}
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) {s : List P.DemandPoint} (hs : s ∈ P.kStopSigma1 K x)
    {i : P.DemandPoint} {tail : List P.DemandPoint} (hcons : s = i :: tail) {v₁ : V}
    (hv₁ : v₁ ∈ P.intermediateStages)
    (hd : P.graph.dist v₁ (i : V) ≤ P.graph.dist x.loc (i : V)) :
    s ∈ P.kStopSigma1 K (x.moveTo P v₁) := by
  let x₁ := x.moveTo P v₁
  have hx₁ : x₁.loc ∈ P.intermediateStages := by simpa [x₁] using hv₁
  have hs' := hs; rw [P.kStopSigma1_def, P.mem_sigma1On_iff] at hs' ⊢
  rcases hs' with ⟨hcand, hderiv, hγ_x, hlen_cond⟩
  have hcand₁ : s ∈ P.candidateSeqs K x₁ :=
    (P.candidateSeqs_eq_of_mem_intermediateStages K hx hx₁) ▸ hcand
  have hderiv₁ : deriv (P.seqAvgReward x₁ s) 0 ≤ 0 :=
    (deriv_nonpos_invariant_interm P hsub hx hx₁ (State.moveTo_queue P x v₁) hcand).mpr hderiv
  refine ⟨hcand₁, hderiv₁, ?_, hlen_cond.imp id fun ⟨hs2, hh⟩ ↦
    ⟨hs2, fun j hj ↦ by rw [State.moveTo_moveTo]; exact hh j hj⟩⟩
  rcases hlen_cond with hlen1 | ⟨hs2, hhead_y⟩
  · have hpsi_le := seqAvgReward_le_moveTo_of_dist_le P hsub hx hv₁ hcand hderiv hcons hd
    have htail : tail = [] := by
      cases tail with | nil => rfl | cons _ _ => simp [hcons] at hlen1
    subst htail; subst hcons
    rw [P.gammaThreshold_singleton_zero hsub x₁ ((P.mem_candidateSeqs_iff.mp hcand₁).2.2.2 i rfl),
      ← P.gammaThreshold_singleton_zero hsub x ((P.mem_candidateSeqs_iff.mp hcand).2.2.2 i rfl)]
    exact hγ_x.trans hpsi_le
  · subst hcons
    let y := x.moveTo P (i : V)
    have hvy : (1 ≤ (i :: tail).length ∧ ∀ u, (i :: tail).head? = some u → (u : V) ≠ y.loc) ∨
        (2 ≤ (i :: tail).length ∧ (i :: tail).Nodup) :=
      Or.inr ⟨hs2, (P.mem_candidateSeqs_iff.mp hcand).2.2.1⟩
    rw [P.gammaThreshold_le_seqAvgReward_iff hsub x₁ _ (valid_of_mem_candidateSeqs hcand₁) le_rfl,
      P.seqWorkProp_cons_eq_moveTo, zero_add, State.moveTo_moveTo, State.moveTo_loc]
    have hξ_x : P.trafficIntensity ≤
        P.seqWorkProp y (i :: tail) ((P.graph.dist x.loc (i : V) : ℝ) / P.switchRate) := by
      simpa [P.seqWorkProp_cons_eq_moveTo, y] using
        (P.gammaThreshold_le_seqAvgReward_iff hsub x _ (valid_of_mem_candidateSeqs hcand)
          le_rfl).mp hγ_x
    have hξ_y : P.trafficIntensity ≤ P.seqWorkProp y (i :: tail) 0 :=
      (P.gammaThreshold_le_seqAvgReward_iff hsub y _ hvy le_rfl).mp (hhead_y i rfl)
    let d₁ := (P.graph.dist v₁ (i : V) : ℝ) / P.switchRate
    let d₀ := (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate
    have hd₁0 : 0 ≤ d₁ := div_nonneg (Nat.cast_nonneg _) P.switchRate_pos.le
    have hd₁_le : d₁ ≤ d₀ := div_le_div_of_nonneg_right (by exact_mod_cast hd) P.switchRate_pos.le
    rcases P.seqWorkProp_monotoneOn_or_antitoneOn hsub y (i :: tail) hvy with hmono | hanti
    · exact hξ_y.trans (hmono (Set.mem_Ici.mpr le_rfl) hd₁0 hd₁0)
    · exact hξ_x.trans (hanti hd₁0 (hd₁0.trans hd₁_le) hd₁_le)

/-- Strict Lyapunov 4-tuple `(tier, ψ(x, s*, 0), toDual s*, -dist(x.loc, s*₁))`. -/
noncomputable def SchedulingNetwork.kStopLyapunovKey [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) : ℕ ×ₗ (ℝ ×ₗ ((List P.DemandPoint)ᵒᵈ ×ₗ ℤ)) := by
  classical exact toLex (if (P.kStopSigma1 K x).Nonempty then 1 else 0,
    toLex (P.seqAvgReward x (P.kStopSelectedSeq K hK hsub hx) 0,
      toLex (OrderDual.toDual (P.kStopSelectedSeq K hK hsub hx),
        -(P.graph.dist x.loc (P.kStopTargetDemand K hK hsub hx : V) : ℤ))))

/-- Appendix C one-step pathwise consistency and strict lexicographic Lyapunov increase. -/
theorem SchedulingNetwork.kStop_oneStep_consistency [LinearOrder V] (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages)
    (hx₁ : (x.moveTo P (P.kStopPolicy K x)).loc ∈ P.intermediateStages) :
    P.graph.dist (x.moveTo P (P.kStopPolicy K x)).loc
        (P.kStopTargetDemand K hK hsub hx₁ : V) + 1 =
      P.graph.dist x.loc (P.kStopTargetDemand K hK hsub hx₁ : V) ∧
    P.kStopLyapunovKey K hK hsub hx < P.kStopLyapunovKey K hK hsub hx₁ := by
  classical
  set v₁ := P.kStopPolicy K x; set x₁ := x.moveTo P v₁
  have hv₁ : v₁ ∈ P.intermediateStages := by simpa [x₁] using hx₁
  have hqx₁ : x₁.queue = x.queue := State.moveTo_queue P x v₁
  have hadj : P.graph.Adj x.loc v₁ := P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub hx
  set sStar := P.kStopSelectedSeq K hK hsub hx; set iStar := P.kStopTargetDemand K hK hsub hx
  set sTilde := P.kStopSelectedSeq K hK hsub hx₁; set jTilde := P.kStopTargetDemand K hK hsub hx₁
  obtain ⟨tailStar, hconsStar⟩ : ∃ t, sStar = iStar :: t := P.kStopSelectedSeq_eq_cons K hK hsub hx
  obtain ⟨tailTilde, hconsTilde⟩ : ∃ t, sTilde = jTilde :: t :=
    P.kStopSelectedSeq_eq_cons K hK hsub hx₁
  have hdistStar : P.graph.dist v₁ (iStar : V) + 1 = P.graph.dist x.loc (iStar : V) :=
    P.dist_kStopPolicy_add_one K hK hsub hx
  have hsStar_mem : sStar ∈ P.kStopEligible K x := P.kStopSelectedSeq_mem K hK hsub hx
  have hsTilde_mem : sTilde ∈ P.kStopEligible K x₁ := P.kStopSelectedSeq_mem K hK hsub hx₁
  have hcandStar₁ : sStar ∈ P.candidateSeqs K x₁ :=
    (P.candidateSeqs_eq_of_mem_intermediateStages K hx hx₁) ▸
      (mem_eligible_subset_cand hx hsStar_mem).1
  have hderivStar₁ : deriv (P.seqAvgReward x₁ sStar) 0 ≤ 0 :=
    (deriv_nonpos_invariant_interm P hsub hx hx₁ hqx₁
      (mem_eligible_subset_cand hx hsStar_mem).1).mpr (mem_eligible_subset_cand hx hsStar_mem).2
  have hpsi_step : P.seqAvgReward x sStar 0 ≤ P.seqAvgReward x₁ sStar 0 :=
    seqAvgReward_le_moveTo_of_dist_le P hsub hx hv₁ (mem_eligible_subset_cand hx hsStar_mem).1
      (mem_eligible_subset_cand hx hsStar_mem).2 hconsStar (by omega)
  have hpersist : (P.kStopSigma1 K x).Nonempty → sStar ∈ P.kStopSigma1 K x₁ := fun h1 ↦ by
    have hm := hsStar_mem; rw [kStopEligible_interm_eq hx, ite_eq_left h1] at hm
    exact mem_kStopSigma1_moveTo_of_dist_le P hsub hx hm hconsStar hv₁ (by omega)
  have htail_lex : sStar ∈ P.kStopEligible K x₁ →
      (toLex (P.seqAvgReward x sStar 0,
          toLex (OrderDual.toDual sStar, -(P.graph.dist x.loc (iStar : V) : ℤ))) :
        ℝ ×ₗ ((List P.DemandPoint)ᵒᵈ ×ₗ ℤ)) <
      toLex (P.seqAvgReward x₁ sTilde 0,
        toLex (OrderDual.toDual sTilde, -(P.graph.dist x₁.loc (jTilde : V) : ℤ))) :=
    fun hsStar_el₁ ↦ by
      have hle_sel : P.seqAvgReward x₁ sStar 0 ≤ P.seqAvgReward x₁ sTilde 0 :=
        P.seqAvgReward_le_selectBestSeq x₁ _ _ hsStar_el₁
      rcases lt_or_eq_of_le (hpsi_step.trans hle_sel) with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · rw [heq]; refine Prod.Lex.right _ ?_
        have heq₁ : P.seqAvgReward x₁ sStar 0 = P.seqAvgReward x₁ sTilde 0 := by linarith
        have hle_seq : sTilde ≤ sStar :=
          P.selectBestSeq_le_of_seqAvgReward_eq x₁ _ _ hsStar_el₁ heq₁
        rcases lt_or_eq_of_le hle_seq with hslt | hseq
        · exact Prod.Lex.left _ _ (OrderDual.toDual_lt_toDual.mpr hslt)
        · have hj_eq : jTilde = iStar := Option.some.inj <| by
            simpa [hconsTilde, hconsStar] using congr_arg List.head? hseq
          rw [hseq]; refine Prod.Lex.right _ ?_; rw [State.moveTo_loc P x v₁, hj_eq]; omega
  have hlyap : P.kStopLyapunovKey K hK hsub hx < P.kStopLyapunovKey K hK hsub hx₁ := by
    unfold SchedulingNetwork.kStopLyapunovKey
    by_cases h1_x : (P.kStopSigma1 K x).Nonempty
    · have h1_x₁ : (P.kStopSigma1 K x₁).Nonempty := ⟨sStar, hpersist h1_x⟩
      rw [ite_eq_left h1_x, ite_eq_left h1_x₁]
      exact Prod.Lex.right _
        (htail_lex (by rw [kStopEligible_interm_eq hx₁, ite_eq_left h1_x₁]; exact hpersist h1_x))
    · by_cases h1_x₁ : (P.kStopSigma1 K x₁).Nonempty
      · rw [ite_eq_right h1_x, ite_eq_left h1_x₁]; exact Prod.Lex.left _ _ Nat.zero_lt_one
      · rw [ite_eq_right h1_x, ite_eq_right h1_x₁]
        exact Prod.Lex.right _ (htail_lex ((kStopEligible_interm_eq hx₁).symm ▸
          (ite_eq_right h1_x₁).symm ▸ mem_kStopSigma2_of_empty h1_x₁ hcandStar₁ hderivStar₁))
  refine ⟨?_, hlyap⟩; rw [State.moveTo_loc P x v₁]
  have hbds := P.dist_bounds_of_adj (w := (jTilde : V)) hadj
  suffices hlt_d : P.graph.dist v₁ (jTilde : V) < P.graph.dist x.loc (jTilde : V) by omega
  by_contra hge_d; push Not at hge_d
  have hge_d' : P.graph.dist x.loc (jTilde : V) ≤ P.graph.dist x₁.loc (jTilde : V) := by
    rw [State.moveTo_loc P x v₁]; exact hge_d
  by_cases hdiff : sTilde ∈ P.kStopSigma1 K x₁ ∧ sTilde ∉ P.kStopSigma1 K x
  · have hmem := mem_kStopSigma1_moveTo_of_dist_le P hsub hx₁ hdiff.1 hconsTilde hx hge_d'
    have hx_eq : x₁.moveTo P x.loc = x := by simp [x₁]
    exact hdiff.2 (hx_eq ▸ hmem)
  · have hs_both : sTilde ∈ P.kStopEligible K x ∧ sStar ∈ P.kStopEligible K x₁ := by
      by_cases h1_x₁ : (P.kStopSigma1 K x₁).Nonempty
      · have hsT₁ : sTilde ∈ P.kStopSigma1 K x₁ := by
          have hm := hsTilde_mem; rwa [kStopEligible_interm_eq hx₁, ite_eq_left h1_x₁] at hm
        have hsT₀ : sTilde ∈ P.kStopSigma1 K x := by by_contra hnot; exact hdiff ⟨hsT₁, hnot⟩
        have h1_x : (P.kStopSigma1 K x).Nonempty := ⟨sTilde, hsT₀⟩
        exact ⟨by rw [kStopEligible_interm_eq hx, ite_eq_left h1_x]; exact hsT₀,
          by rw [kStopEligible_interm_eq hx₁, ite_eq_left h1_x₁]; exact hpersist h1_x⟩
      · have h1_x : ¬ (P.kStopSigma1 K x).Nonempty := fun h1 ↦ h1_x₁ ⟨sStar, hpersist h1⟩
        have hcandT₀ : sTilde ∈ P.candidateSeqs K x :=
          (P.candidateSeqs_eq_of_mem_intermediateStages K hx₁ hx) ▸
            (mem_eligible_subset_cand hx₁ hsTilde_mem).1
        have hderivT₀ : deriv (P.seqAvgReward x sTilde) 0 ≤ 0 :=
          (deriv_nonpos_invariant_interm P hsub hx₁ hx hqx₁.symm
            (mem_eligible_subset_cand hx₁ hsTilde_mem).1).mpr
              (mem_eligible_subset_cand hx₁ hsTilde_mem).2
        exact ⟨(kStopEligible_interm_eq hx).symm ▸ (ite_eq_right h1_x).symm ▸
            mem_kStopSigma2_of_empty h1_x hcandT₀ hderivT₀,
          (kStopEligible_interm_eq hx₁).symm ▸ (ite_eq_right h1_x₁).symm ▸
            mem_kStopSigma2_of_empty h1_x₁ hcandStar₁ hderivStar₁⟩
    by_cases hj_eq : jTilde = iStar
    · rw [hj_eq] at hge_d; omega
    · have hs_ne : sTilde ≠ sStar := fun h ↦ hj_eq (Option.some.inj <| by
        simpa [hconsTilde, hconsStar] using congr_arg List.head? h)
      have hle1 : P.seqAvgReward x sTilde 0 ≤ P.seqAvgReward x sStar 0 :=
        P.seqAvgReward_le_selectBestSeq x _ _ hs_both.1
      have hle3 : P.seqAvgReward x₁ sStar 0 ≤ P.seqAvgReward x₁ sTilde 0 :=
        P.seqAvgReward_le_selectBestSeq x₁ _ _ hs_both.2
      have hle_rev : P.seqAvgReward x₁ sTilde 0 ≤ P.seqAvgReward x sTilde 0 := by
        have h := seqAvgReward_le_moveTo_of_dist_le P hsub hx₁ hx
          (mem_eligible_subset_cand hx₁ hsTilde_mem).1 (mem_eligible_subset_cand hx₁ hsTilde_mem).2
          hconsTilde hge_d'
        have hx_eq : x₁.moveTo P x.loc = x := by simp [x₁]
        simpa [hx_eq] using h
      have heq₀ : P.seqAvgReward x sTilde 0 = P.seqAvgReward x sStar 0 := by linarith
      have heq₁ : P.seqAvgReward x₁ sStar 0 = P.seqAvgReward x₁ sTilde 0 := by linarith
      exact hs_ne (le_antisymm (P.selectBestSeq_le_of_seqAvgReward_eq x₁ _ _ hs_both.2 heq₁)
        (P.selectBestSeq_le_of_seqAvgReward_eq x _ _ hs_both.1 heq₀))

end OneStepConsistency

section PathwiseConsistencyAndBounds

variable {V : Type*} [Fintype V]

private lemma lyap_lt_along_interm [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) {a b : ℕ} (hab : a < b)
    (hint : ∀ k ≤ b, (P.arrivalFreeTraj K x k).loc ∈ P.intermediateStages) :
    P.kStopLyapunovKey K hK hsub (hint a hab.le) <
      P.kStopLyapunovKey K hK hsub (hint b le_rfl) := by
  induction b with
  | zero => omega
  | succ b' ih =>
    have hstep := (P.kStop_oneStep_consistency hK hsub (hint b' (Nat.le_succ b'))
      (by simpa [P.arrivalFreeTraj_succ] using hint (b' + 1) le_rfl)).2
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact hstep
    · exact (ih hlt fun k hk ↦ hint k (Nat.le_succ_of_le hk)).trans hstep

private lemma nodup_interm_prefix [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) {m : ℕ}
    (hint : ∀ k < m, (P.arrivalFreeTraj K x k).loc ∈ P.intermediateStages) :
    ((List.range m).map fun k ↦ (P.arrivalFreeTraj K x k).loc).Nodup ∧
      m ≤ P.numIntermediateStages := by
  have hne_lt : ∀ {a b : ℕ}, a < b → b < m →
      (P.arrivalFreeTraj K x a).loc ≠ (P.arrivalFreeTraj K x b).loc :=
    fun {a b} hab hbm hloc ↦ by
      have heq_st : P.arrivalFreeTraj K x a = P.arrivalFreeTraj K x b :=
        State.ext hloc ((P.arrivalFreeTraj_queue K x a).trans (P.arrivalFreeTraj_queue K x b).symm)
      have hlt_lyap := lyap_lt_along_interm P hK hsub x hab fun k hk ↦ hint k (by omega)
      exact lt_irrefl _ (by convert hlt_lyap using 2)
  have hnodup : ((List.range m).map fun k ↦ (P.arrivalFreeTraj K x k).loc).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hloc; rw [List.mem_range] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hloc (hne_lt hlt hb)
    · rfl
    · exact absurd hloc.symm (hne_lt hgt ha)
  refine ⟨hnodup, ?_⟩; classical
  have hcard := Finset.card_le_card (s := ((List.range m).map
      fun k ↦ (P.arrivalFreeTraj K x k).loc).toFinset) (t := P.intermediateStages) fun v hv ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨k, hk, rfl⟩
    exact hint k (List.mem_range.mp hk)
  simpa [List.toFinset_card_of_nodup hnodup, ← P.numIntermediateStages_def] using hcard

/-- Unconditional arrival-free hitting existence on all connected graphs. -/
lemma SchedulingNetwork.exists_arrivalFree_hit [LinearOrder V] (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) :
    ∃ m : ℕ, (P.arrivalFreeTraj K x m).loc ∈ P.demandPoints := by
  by_contra hnone; push Not at hnone
  have := (nodup_interm_prefix P hK hsub x (m := P.numIntermediateStages + 1)
    fun k _ ↦ P.mem_intermediateStages_iff.mpr (hnone k)).2
  omega

/-- Number of arrival-free switches until `arrivalFreeTraj K x` first enters `demandPoints`. -/
noncomputable def SchedulingNetwork.arrivalFreeHittingSteps [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) : ℕ := by
  classical exact Nat.find (P.exists_arrivalFree_hit hK hsub x)

/-- Demand point $j^* \in D$ first reached along the arrival-free trajectory from `x`. -/
noncomputable def SchedulingNetwork.arrivalFreeTarget [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) :
    P.DemandPoint := by
  classical exact ⟨(P.arrivalFreeTraj K x (P.arrivalFreeHittingSteps K hK hsub x)).loc,
    Nat.find_spec (P.exists_arrivalFree_hit hK hsub x)⟩

lemma SchedulingNetwork.arrivalFreeTraj_hitting_loc [LinearOrder V] (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) :
    (P.arrivalFreeTraj K x (P.arrivalFreeHittingSteps K hK hsub x)).loc =
      (P.arrivalFreeTarget K hK hsub x : V) := by rfl

lemma SchedulingNetwork.arrivalFreeTraj_mem_interm_of_lt [LinearOrder V] (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P)
    {k : ℕ} (hk : k < P.arrivalFreeHittingSteps K hK hsub x) :
    (P.arrivalFreeTraj K x k).loc ∈ P.intermediateStages := by
  classical
  exact P.mem_intermediateStages_iff.mpr (Nat.find_min (P.exists_arrivalFree_hit hK hsub x) hk)

/-- Unconditional arrival-free acyclicity and hitting within $|N|$ steps on **all** connected
graphs. -/
theorem SchedulingNetwork.arrivalFree_acyclic_hitting [LinearOrder V] (P : SchedulingNetwork V)
    {K : ℕ} (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    1 ≤ P.arrivalFreeHittingSteps K hK hsub x ∧
      P.arrivalFreeHittingSteps K hK hsub x ≤ P.numIntermediateStages ∧
      (P.arrivalFreeTraj K x (P.arrivalFreeHittingSteps K hK hsub x)).loc =
        (P.arrivalFreeTarget K hK hsub x : V) ∧
      (∀ k < P.arrivalFreeHittingSteps K hK hsub x,
        (P.arrivalFreeTraj K x k).loc ∈ P.intermediateStages ∧
        P.graph.Adj (P.arrivalFreeTraj K x k).loc (P.arrivalFreeTraj K x (k + 1)).loc) ∧
      ((List.range (P.arrivalFreeHittingSteps K hK hsub x + 1)).map
        fun k ↦ (P.arrivalFreeTraj K x k).loc).Nodup := by
  set m := P.arrivalFreeHittingSteps K hK hsub x
  have hm_hit : (P.arrivalFreeTraj K x m).loc = (P.arrivalFreeTarget K hK hsub x : V) :=
    P.arrivalFreeTraj_hitting_loc hK hsub x
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    have hloc0 : x.loc = (P.arrivalFreeTarget K hK hsub x : V) := by simpa [hm0] using hm_hit
    exact (P.mem_intermediateStages_iff.mp hx) (hloc0 ▸ (P.arrivalFreeTarget K hK hsub x).2)
  have hint := fun k (hk : k < m) ↦ P.arrivalFreeTraj_mem_interm_of_lt hK hsub x hk
  rcases nodup_interm_prefix P hK hsub x hint with ⟨hnodup_m, hm_le⟩
  refine ⟨hm1, hm_le, hm_hit, fun k hk ↦ ⟨hint k hk, ?_⟩, ?_⟩
  · rw [P.arrivalFreeTraj_succ, State.moveTo_loc]
    exact P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub (hint k hk)
  · rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnodup_m, List.nodup_singleton _, fun u hu w hw heq ↦ ?_⟩
    rcases List.mem_map.mp hu with ⟨k, hk, rfl⟩
    rw [List.mem_singleton.mp hw, hm_hit] at heq
    exact (P.mem_intermediateStages_iff.mp (hint k (List.mem_range.mp hk)))
      (heq ▸ (P.arrivalFreeTarget K hK hsub x).2)

private noncomputable def arrivalFreeWalk [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ}
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (y : State P) :
    (m : ℕ) → (∀ k < m, (P.arrivalFreeTraj K y k).loc ∈ P.intermediateStages) →
      P.graph.Walk y.loc (P.arrivalFreeTraj K y m).loc
  | 0, _ => Walk.nil
  | m + 1, hint =>
    (arrivalFreeWalk P hK hsub y m (fun k hk ↦ hint k (Nat.lt_succ_of_lt hk))).concat <| by
      rw [P.arrivalFreeTraj_succ, State.moveTo_loc]
      exact P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub (hint m (Nat.lt_succ_self m))
private lemma arrivalFreeWalk_length [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ}
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (y : State P) :
    ∀ (m : ℕ) (hint : ∀ k < m, (P.arrivalFreeTraj K y k).loc ∈ P.intermediateStages),
      (arrivalFreeWalk P hK hsub y m hint).length = m
  | 0, _ => rfl
  | m + 1, _ => by rw [arrivalFreeWalk, Walk.length_concat, arrivalFreeWalk_length P hK hsub y m]
private lemma arrivalFreeWalk_support [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ}
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (y : State P) :
    ∀ (m : ℕ) (hint : ∀ k < m, (P.arrivalFreeTraj K y k).loc ∈ P.intermediateStages),
      (arrivalFreeWalk P hK hsub y m hint).support =
        (List.range (m + 1)).map fun k ↦ (P.arrivalFreeTraj K y k).loc
  | 0, _ => rfl
  | m + 1, _ => by
    rw [arrivalFreeWalk, Walk.support_concat, arrivalFreeWalk_support P hK hsub y m,
      List.range_succ (n := m + 1), List.map_append, List.map_singleton]

private lemma arrivalFree_shift [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (y : State P) {u : ℕ}
    (hu : u ≤ P.arrivalFreeHittingSteps K hK hsub y) :
    P.arrivalFreeHittingSteps K hK hsub (P.arrivalFreeTraj K y u) =
      P.arrivalFreeHittingSteps K hK hsub y - u ∧
    P.arrivalFreeTarget K hK hsub (P.arrivalFreeTraj K y u) = P.arrivalFreeTarget K hK hsub y := by
  classical
  set m := P.arrivalFreeHittingSteps K hK hsub y; set yu := P.arrivalFreeTraj K y u
  have hhit_u : (P.arrivalFreeTraj K yu (m - u)).loc ∈ P.demandPoints := by
    have heq := P.arrivalFreeTraj_add K y u (m - u); rw [Nat.add_sub_of_le hu] at heq
    rw [← heq]; exact (P.arrivalFreeTraj_hitting_loc hK hsub y).symm ▸
      (P.arrivalFreeTarget K hK hsub y).2
  have hmin_u : ∀ k < m - u, (P.arrivalFreeTraj K yu k).loc ∉ P.demandPoints := fun k hk ↦ by
    rw [← P.arrivalFreeTraj_add K y u k]
    exact P.mem_intermediateStages_iff.mp (P.arrivalFreeTraj_mem_interm_of_lt hK hsub y (by omega))
  have hm_eq : P.arrivalFreeHittingSteps K hK hsub yu = m - u := by
    unfold SchedulingNetwork.arrivalFreeHittingSteps
    exact (Nat.find_eq_iff (P.exists_arrivalFree_hit hK hsub yu)).mpr ⟨hhit_u, hmin_u⟩
  refine ⟨hm_eq, Subtype.ext ?_⟩
  rw [← P.arrivalFreeTraj_hitting_loc hK hsub yu, hm_eq, ← P.arrivalFreeTraj_add K y u (m - u),
    Nat.add_sub_of_le hu, P.arrivalFreeTraj_hitting_loc hK hsub y]

private lemma kStopPolicy_eq_target_of_maxIntermDist_le_one [LinearOrder V]
    (P : SchedulingNetwork V) (hshort : P.maxIntermDist ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {y : State P}
    (hy : y.loc ∈ P.intermediateStages) :
    P.kStopPolicy K y = (P.kStopTargetDemand K hK hsub hy : V) := by
  have hd_le := (P.dist_le_maxIntermDist hy (P.kStopTargetDemand K hK hsub hy).2).trans hshort
  have hd_step := P.dist_kStopPolicy_add_one K hK hsub hy
  exact P.connected.dist_eq_zero_iff.mp (by omega)

private lemma hittingSteps_eq_dist_of_tree_or_short [LinearOrder V] (P : SchedulingNetwork V)
    (htree_or_short : P.graph.IsTree ∨ P.maxIntermDist ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {y : State P}
    (hy : y.loc ∈ P.intermediateStages) :
    P.arrivalFreeHittingSteps K hK hsub y =
      P.graph.dist y.loc (P.arrivalFreeTarget K hK hsub y : V) := by
  rcases P.arrivalFree_acyclic_hitting hK hsub hy with ⟨hm1, _, hm_loc, hall, hnodup⟩
  set m := P.arrivalFreeHittingSteps K hK hsub y; set jStar := P.arrivalFreeTarget K hK hsub y
  rcases htree_or_short with htree | hshort
  · let p := arrivalFreeWalk P hK hsub y m fun k hk ↦ (hall k hk).1
    have hp_path : p.IsPath := by rw [Walk.isPath_def, arrivalFreeWalk_support]; exact hnodup
    obtain ⟨q, hq_len⟩ := P.connected.exists_walk_length_eq_dist y.loc (jStar : V)
    let p' : P.graph.Walk y.loc (jStar : V) := hm_loc ▸ p
    have hp'_path : p'.IsPath := by cases hm_loc; exact hp_path
    have heq_path : (⟨p', hp'_path⟩ : P.graph.Path y.loc (jStar : V)) =
        ⟨q.bypass, q.bypass_isPath⟩ :=
      (htree.isAcyclic.subsingleton_path y.loc (jStar : V)).elim _ _
    have hlen_eq : p'.length = q.bypass.length := congr_arg (fun r ↦ r.1.length) heq_path
    have hdist_le := SimpleGraph.dist_le q.bypass; have hbypass_le := q.length_bypass_le_length
    have hp'_len : p'.length = m := by cases hm_loc; exact arrivalFreeWalk_length P hK hsub y m _
    omega
  · classical
    have hpol_eq := kStopPolicy_eq_target_of_maxIntermDist_le_one P hshort hK hsub hy
    have hhit1 : (P.arrivalFreeTraj K y 1).loc ∈ P.demandPoints := by
      rw [P.arrivalFreeTraj_succ, P.arrivalFreeTraj_zero, State.moveTo_loc, hpol_eq]
      exact (P.kStopTargetDemand K hK hsub hy).2
    have hm_le_one : m ≤ 1 := Nat.find_min' (P.exists_arrivalFree_hit hK hsub y) hhit1
    have hm_eq_one : m = 1 := by omega
    have hj_eq : (jStar : V) = P.kStopPolicy K y := by
      rw [← hm_loc, hm_eq_one, P.arrivalFreeTraj_succ, P.arrivalFreeTraj_zero, State.moveTo_loc]
    rw [hm_eq_one, hj_eq, SimpleGraph.dist_eq_one_iff_adj.mpr
      (P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub hy)]

/-- Theorem 3.3 (arrival-free formulation): on any tree network or when $M \le 1$, the arrival-free
$K$-stop trajectory steps strictly along a shortest path to $j^* \in D$. -/
theorem SchedulingNetwork.pathwise_thm_arrivalFree [LinearOrder V] (P : SchedulingNetwork V)
    (htree_or_short : P.graph.IsTree ∨ P.maxIntermDist ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    ∃ jStar : P.DemandPoint,
      P.arrivalFreeHittingSteps K hK hsub x = P.graph.dist x.loc (jStar : V) ∧
      P.graph.dist x.loc (jStar : V) ≤ P.maxIntermDist ∧
      (P.arrivalFreeTraj K x (P.graph.dist x.loc (jStar : V))).loc = (jStar : V) ∧
      ∀ k < P.graph.dist x.loc (jStar : V),
        (P.arrivalFreeTraj K x k).loc ∈ P.intermediateStages ∧
        P.graph.Adj (P.arrivalFreeTraj K x k).loc (P.arrivalFreeTraj K x (k + 1)).loc ∧
        P.graph.dist (P.arrivalFreeTraj K x (k + 1)).loc (jStar : V) + 1 =
          P.graph.dist (P.arrivalFreeTraj K x k).loc (jStar : V) := by
  have hm_eq := hittingSteps_eq_dist_of_tree_or_short P htree_or_short hK hsub hx
  rcases P.arrivalFree_acyclic_hitting hK hsub hx with ⟨_, _, hm_loc, hall, _⟩
  refine ⟨P.arrivalFreeTarget K hK hsub x, hm_eq,
    P.dist_le_maxIntermDist hx (P.arrivalFreeTarget K hK hsub x).2, hm_eq ▸ hm_loc, fun k hk ↦ ?_⟩
  have hk_m : k < P.arrivalFreeHittingSteps K hK hsub x := hm_eq.symm ▸ hk
  refine ⟨(hall k hk_m).1, (hall k hk_m).2, ?_⟩
  rcases arrivalFree_shift P hK hsub x hk_m.le with ⟨hs_m, hs_j⟩
  have hd_k : P.graph.dist (P.arrivalFreeTraj K x k).loc (P.arrivalFreeTarget K hK hsub x : V) =
      P.arrivalFreeHittingSteps K hK hsub x - k := by
    rw [← hs_j, ← hittingSteps_eq_dist_of_tree_or_short P htree_or_short hK hsub (hall k hk_m).1,
      hs_m]
  by_cases hk1 : k + 1 < P.arrivalFreeHittingSteps K hK hsub x
  · rcases arrivalFree_shift P hK hsub x hk1.le with ⟨hs1_m, hs1_j⟩
    have hd_k1 : P.graph.dist (P.arrivalFreeTraj K x (k + 1)).loc
        (P.arrivalFreeTarget K hK hsub x : V) =
          P.arrivalFreeHittingSteps K hK hsub x - (k + 1) := by
      rw [← hs1_j,
        ← hittingSteps_eq_dist_of_tree_or_short P htree_or_short hK hsub (hall (k + 1) hk1).1,
        hs1_m]
    omega
  · have hk_eq : k + 1 = P.arrivalFreeHittingSteps K hK hsub x := by omega
    rw [hk_eq, hm_loc, SimpleGraph.dist_self]; omega

private noncomputable def switchCount {P : SchedulingNetwork V} (ω : ℕ → State P) : ℕ → ℕ
  | 0 => 0
  | t + 1 => by classical exact switchCount ω t + if (ω (t + 1)).loc = (ω t).loc then 0 else 1

/-- Theorem 3.3: on any tree network or when $M \le 1$, for a.e.
trajectory under `kStopPolicy K` prior to hitting $D$ or the first job arrival, every server
switch steps strictly along a shortest path toward a fixed $j^* \in D$. -/
theorem SchedulingNetwork.pathwise_thm [LinearOrder V] (P : SchedulingNetwork V)
    (htree_or_short : P.graph.IsTree ∨ P.maxIntermDist ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    ∃ jStar : P.DemandPoint, P.graph.dist x.loc (jStar : V) ≤ P.maxIntermDist ∧
      ∀ᵐ ω ∂(P.policyTrajMeasure (P.kStopPolicy K).toAdmissible x), ω 0 = x ∧
        ∀ t : ℕ, (∀ s ≤ t, (ω s).loc ∈ P.intermediateStages) →
          (∀ s ≤ t, (ω (s + 1)).queue = (ω s).queue) →
          ((ω (t + 1)).loc = (ω t).loc ∨
            (ω (t + 1) = (ω t).moveTo P (P.kStopPolicy K (ω t)) ∧
              P.graph.Adj (ω t).loc (ω (t + 1)).loc ∧
              P.graph.dist (ω (t + 1)).loc (jStar : V) + 1 =
                P.graph.dist (ω t).loc (jStar : V))) := by
  obtain ⟨jStar, hm_eq, hdist_le, hhit_loc, hsteps⟩ :=
    P.pathwise_thm_arrivalFree htree_or_short hK hsub hx
  refine ⟨jStar, hdist_le, ?_⟩
  filter_upwards [P.ae_policyTrajMeasure_mem_stepSupport (P.kStopPolicy K) x] with ω ⟨h0, hsupp⟩
  refine ⟨h0, fun t hint hnoarr ↦ ?_⟩
  have hlt_of_eq : ∀ {s : ℕ}, s ≤ t → ω s = P.arrivalFreeTraj K x (switchCount ω s) →
      switchCount ω s ≤ P.graph.dist x.loc (jStar : V) →
      switchCount ω s < P.graph.dist x.loc (jStar : V) := fun {s} hs heq_s hle_s ↦ by
    rcases lt_or_eq_of_le hle_s with hlt | heq
    · exact hlt
    · have hloc_j : (ω s).loc = (jStar : V) := by rw [heq_s, heq, hhit_loc]
      exact absurd (hloc_j ▸ jStar.2) (P.mem_intermediateStages_iff.mp (hint s hs))
  have htrack : ∀ s ≤ t + 1, ω s = P.arrivalFreeTraj K x (switchCount ω s) ∧
      switchCount ω s ≤ P.graph.dist x.loc (jStar : V) := by
    intro s; induction s with
    | zero => intro _; exact ⟨h0, Nat.zero_le _⟩
    | succ s' ih =>
      intro hs'; rcases ih (Nat.le_of_succ_le hs') with ⟨ih_eq, ih_le⟩
      have hs'_t : s' ≤ t := Nat.lt_succ_iff.mp hs'
      have hlt_dist := hlt_of_eq hs'_t ih_eq ih_le
      rcases P.eq_or_moveTo_of_mem_stepSupport_eq_queue (hsupp s') (hnoarr s' hs'_t) with heq | hmv
      · classical
        have hsc : switchCount ω (s' + 1) = switchCount ω s' := by simp [switchCount, heq]
        rw [hsc, heq]; exact ⟨ih_eq, ih_le⟩
      · classical
        have hne_loc : (ω (s' + 1)).loc ≠ (ω s').loc := by
          rw [hmv, State.moveTo_loc]
          exact (P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub (hint s' hs'_t)).ne'
        have hsc : switchCount ω (s' + 1) = switchCount ω s' + 1 := by simp [switchCount, hne_loc]
        rw [hsc, P.arrivalFreeTraj_succ, ← ih_eq, ← hmv]; exact ⟨rfl, hlt_dist⟩
  rcases P.eq_or_moveTo_of_mem_stepSupport_eq_queue (hsupp t) (hnoarr t le_rfl) with heq | hmv
  · exact Or.inl (congr_arg State.loc heq)
  · refine Or.inr ⟨hmv, by rw [hmv, State.moveTo_loc]; exact
      P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub (hint t le_rfl), ?_⟩
    rcases htrack t (Nat.le_succ t) with ⟨ht_eq, ht_le⟩
    rw [hmv, ht_eq, ← P.arrivalFreeTraj_succ]
    exact (hsteps (switchCount ω t) (hlt_of_eq le_rfl ht_eq ht_le)).2.2

private noncomputable def arrivalFreeRank [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (y : State P) : ℕ := by
  classical exact if y.loc ∈ P.intermediateStages then P.arrivalFreeHittingSteps K hK hsub y else 0
private lemma arrivalFreeRank_step [LinearOrder V] (P : SchedulingNetwork V) {K : ℕ}
    (hK : 1 ≤ K) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (y : State P)
    (hy : y.loc ∈ P.intermediateStages) :
    1 ≤ arrivalFreeRank P K hK hsub y ∧ P.graph.Adj y.loc (P.kStopPolicy K y) ∧
      arrivalFreeRank P K hK hsub (y.moveTo P (P.kStopPolicy K y)) ≤
        arrivalFreeRank P K hK hsub y - 1 := by
  classical
  have hm1 := (P.arrivalFree_acyclic_hitting hK hsub hy).1
  have hr_y : arrivalFreeRank P K hK hsub y = P.arrivalFreeHittingSteps K hK hsub y := by
    unfold arrivalFreeRank; exact ite_eq_left hy
  refine ⟨hr_y ▸ hm1, P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub hy, ?_⟩
  unfold arrivalFreeRank; split_ifs with hy₁
  · exact ((arrivalFree_shift P hK hsub y hm1).1).le
  · exact Nat.zero_le _

/-- Unconditional finiteness and $|N|$-bound on expected switching time on all connected graphs. -/
theorem SchedulingNetwork.expectedSwitchTime_le_numIntermediateStages [LinearOrder V]
    (P : SchedulingNetwork V) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) :
    P.expectedSwitchTime K x ≤ ENNReal.ofReal ((P.numIntermediateStages : ℝ) / P.switchRate *
      ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^
        (2 * (P.numIntermediateStages - 1))) ∧ P.expectedSwitchTime K x < ⊤ := by
  classical
  have hr_le : ∀ y : State P, arrivalFreeRank P K hK hsub y ≤ P.numIntermediateStages := fun y ↦ by
    unfold arrivalFreeRank; split_ifs with hy
    · exact (P.arrivalFree_acyclic_hitting hK hsub hy).2.1
    · exact Nat.zero_le _
  have hle := P.expectedPolicySwitchTime_le_of_rank (P.kStopPolicy K) P.numIntermediateStages
    (arrivalFreeRank P K hK hsub) hr_le (arrivalFreeRank_step P hK hsub) x
  rw [← P.expectedSwitchTime_eq_expectedPolicySwitchTime, P.switchTimeUpperBound_def] at hle
  exact ⟨hle, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩

/-- Corollary 3.4: on any tree network or when $M \le 1$, for
$v(\mathbf{x}) \in N$, $\mathbb{E}[T_{\mathrm{switch}}] \le \frac{M}{\tau}
\left(\frac{\Lambda + \tau}{\tau}\right)^{2(M - 1)} < \infty$, with equality iff $M = 1$. -/
theorem SchedulingNetwork.pathwise_corollary [LinearOrder V] (P : SchedulingNetwork V)
    (htree_or_short : P.graph.IsTree ∨ P.maxIntermDist ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {x : State P}
    (hx : x.loc ∈ P.intermediateStages) :
    P.expectedSwitchTime K x < ⊤ ∧
    P.expectedSwitchTime K x ≤ ENNReal.ofReal ((P.maxIntermDist : ℝ) / P.switchRate *
      ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (P.maxIntermDist - 1))) ∧
    (P.expectedSwitchTime K x = ENNReal.ofReal ((P.maxIntermDist : ℝ) / P.switchRate *
      ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (P.maxIntermDist - 1))) ↔
      P.maxIntermDist = 1) := by
  classical
  have hr_le : ∀ y : State P, arrivalFreeRank P K hK hsub y ≤ P.maxIntermDist := fun y ↦ by
    unfold arrivalFreeRank; split_ifs with hy
    · rw [hittingSteps_eq_dist_of_tree_or_short P htree_or_short hK hsub hy]
      exact P.dist_le_maxIntermDist hy (P.arrivalFreeTarget K hK hsub y).2
    · exact Nat.zero_le _
  have hle := P.expectedPolicySwitchTime_le_of_rank (P.kStopPolicy K) P.maxIntermDist
    (arrivalFreeRank P K hK hsub) hr_le (arrivalFreeRank_step P hK hsub) x
  rw [← P.expectedSwitchTime_eq_expectedPolicySwitchTime, P.switchTimeUpperBound_def] at hle
  refine ⟨lt_of_le_of_lt hle ENNReal.ofReal_lt_top, hle, ⟨fun heq ↦ ?_, fun hM1 ↦ ?_⟩⟩
  · have hM_ge1 := P.one_le_maxIntermDist_of_mem_intermediateStages hx; by_contra hne1
    have hlt := P.expectedPolicySwitchTime_lt_of_rank_two_le (P.kStopPolicy K) (by omega)
      (arrivalFreeRank P K hK hsub) hr_le (arrivalFreeRank_step P hK hsub) x
    rw [← P.expectedSwitchTime_eq_expectedPolicySwitchTime, P.switchTimeUpperBound_def] at hlt
    exact hlt.ne heq
  · have hstep_D : ∀ y : State P, y.loc ∈ P.intermediateStages →
        P.graph.Adj y.loc (P.kStopPolicy K y) ∧ P.kStopPolicy K y ∈ P.demandPoints := fun y hy ↦
      ⟨P.adj_kStopPolicy_of_mem_intermediateStages K hK hsub hy, by
        rw [kStopPolicy_eq_target_of_maxIntermDist_le_one P hM1.le hK hsub hy]
        exact (P.kStopTargetDemand K hK hsub hy).2⟩
    rw [P.expectedSwitchTime_eq_expectedPolicySwitchTime,
      P.expectedPolicySwitchTime_eq_inv_switchRate (P.kStopPolicy K) hstep_D hx, hM1]; simp

end PathwiseConsistencyAndBounds

end Papers.arxiv_2509_06578
