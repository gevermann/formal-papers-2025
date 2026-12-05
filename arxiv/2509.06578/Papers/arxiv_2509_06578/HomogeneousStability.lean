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

public import Papers.arxiv_2509_06578.HomogeneousSwitchPot

/-!
# Stability and Infinite Visits of the $K$-Stop Policy on Homogeneous Networks

Proof of stability and almost-sure infinite demand-point visits for the $K$-stop heuristic policy
($K \ge 1$) on any connected scheduling network with homogeneous demand-point parameters and
traffic intensity $\rho < 1$ (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.homogeneous_kStop_ae_infinite_visits`: under
  $\rho < 1$ and $K \ge 1$, the $K$-stop policy visits every demand point $i \in D$ infinitely
  often almost surely from every initial state.
* `Papers.arxiv_2509_06578.SchedulingNetwork.homogeneous_kStop_isStable`: establishes
  `P.IsStablePolicy (P.kStopPolicy K)` on any connected homogeneous network with $\rho < 1$ and
  $K \ge 1$.

## Source correspondence

* Theorem 3.5 (`\label{homogeneous_thm}`, Part 1) and Appendix E (`\label{App_homsystem}`,
  L1270–1275).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2509_06578
open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal Topology

section FluidBlockDrift
variable {V : Type*} [Fintype V]
private noncomputable def reachBall (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    ℕ → State P → Finset (State P)
  | 0, x => {x}
  | t + 1, x => by
    classical
    exact (P.stepSupport x (θ x)).biUnion (reachBall P θ t)

private lemma mem_reachBall_queue_sub_le (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    ∀ {t : ℕ} {x z : State P}, z ∈ reachBall P θ t x →
      ∀ i : P.DemandPoint, |(z.queue i : ℝ) - (x.queue i : ℝ)| ≤ t
  | 0, x, z, hz, i => by rw [Finset.mem_singleton.mp hz]; simp
  | t + 1, x, z, hz, i => by
    classical
    rcases Finset.mem_biUnion.mp hz with ⟨y, hy, hyz⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact (abs_sub_le (z.queue i : ℝ) (y.queue i : ℝ) (x.queue i : ℝ)).trans
      (by linarith [mem_reachBall_queue_sub_le P θ hyz i,
        P.abs_queue_sub_le_one_of_mem_stepSupport hy i])

private lemma mem_reachBall_homWorkload_sub_le (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    ∀ {t : ℕ} {x z : State P}, z ∈ reachBall P θ t x →
      |P.homWorkload z - P.homWorkload x| ≤ (t : ℝ) / P.homMu
  | 0, x, z, hz => by rw [Finset.mem_singleton.mp hz]; simp
  | t + 1, x, z, hz => by
    classical
    rcases Finset.mem_biUnion.mp hz with ⟨y, hy, hyz⟩
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact (abs_sub_le (P.homWorkload z) (P.homWorkload y) (P.homWorkload x)).trans
      (by linarith [mem_reachBall_homWorkload_sub_le P θ hyz,
        P.abs_homWorkload_sub_le_of_mem_stepSupport hy])

private lemma policyOp_iterate_le_on_reachBall (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {g₁ g₂ : State P → ℝ} : ∀ {t : ℕ} {x : State P},
      (∀ z ∈ reachBall P θ t x, g₁ z ≤ g₂ z) →
      (P.policyOp θ)^[t] g₁ x ≤ (P.policyOp θ)^[t] g₂ x
  | 0, x, h => h x (Finset.mem_singleton_self x)
  | t + 1, x, h => by
    classical
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', P.policyOp_def, P.policyOp_def,
      P.stepExpect_def, P.stepExpect_def]
    exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
      (policyOp_iterate_le_on_reachBall P θ fun z hz ↦ h z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))
      (P.stepProb_nonneg x (θ x) y)

private lemma policyOp_iterate_drift_on_reachBall (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (L : State P → ℝ) (c : ℝ) : ∀ {t : ℕ} {x : State P},
      (∀ s < t, ∀ z ∈ reachBall P θ s x, P.policyOp θ L z ≤ L z - c) →
      (P.policyOp θ)^[t] L x ≤ L x - c * t
  | 0, x, _ => by simp
  | t + 1, x, h => by
    classical
    have hstep : (P.policyOp θ)^[t + 1] L x ≤ P.policyOp θ (fun y ↦ L y - c * t) x := by
      rw [Function.iterate_succ_apply', P.policyOp_def, P.policyOp_def, P.stepExpect_def,
        P.stepExpect_def]
      exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (policyOp_iterate_drift_on_reachBall P θ L c fun s hs z hz ↦
          h (s + 1) (Nat.succ_lt_succ hs) z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))
        (P.stepProb_nonneg x (θ x) y)
    have hlin : P.policyOp θ (fun y ↦ L y - c * t) x = P.policyOp θ L x - c * t := by
      simpa [sub_eq_add_neg] using congrFun (P.policyOp_iterate_add_const θ L (-c * t) 1) x
    have h0 := h 0 (Nat.zero_lt_succ t) x (Finset.mem_singleton_self x)
    rw [Nat.cast_add, Nat.cast_one]; linarith

private lemma policyOp_iterate_linear (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (a : ℝ) (g : State P → ℝ) (b : ℝ) (t : ℕ) (x : State P) :
    (P.policyOp θ)^[t] (fun z ↦ a * g z + b) x = a * (P.policyOp θ)^[t] g x + b := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', funext ih, P.policyOp_add, P.policyOp_smul, P.policyOp_const,
      Function.iterate_succ_apply']

private lemma homLinearPot_step_le [LinearOrder V] {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K)
    {x₀ : State P} {r : ℕ} (hr : r ≤ P.numDemandPoints) {D_big : Finset P.DemandPoint}
    (hmax : ∃ j ∈ D_big, (x₀.queue j : ℝ) = P.maxQueueReal x₀)
    (hbig_lo : ∀ j ∈ D_big, scEps P ^ r * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ))
    (hsmall_hi : ∀ j ∉ D_big, (x₀.queue j : ℝ) ≤ scEps P ^ (r + 1) * P.maxQueueReal x₀)
    (hX : qThr P ≤ P.maxQueueReal x₀) {y : State P}
    (hball : ∀ i, |(y.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ ptEta P * P.maxQueueReal x₀) :
    P.policyOp (P.kStopPolicy K)
        (fun z ↦ P.homWorkload z + 1 / (P.switchRate * potDr P) * swPot P K x₀ D_big z.loc) y ≤
      (P.homWorkload y + 1 / (P.switchRate * potDr P) * swPot P K x₀ D_big y.loc) -
        (1 - P.trafficIntensity) * P.uniformizationStep := by
  set θ := P.kStopPolicy K; set α := 1 / (P.switchRate * potDr P)
  set g_loc : State P → ℝ := fun z ↦ swPot P K x₀ D_big z.loc
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  have hτ := P.switchRate_pos; have hΔ := P.uniformizationStep_pos
  have hα_pos : 0 < α := div_pos zero_lt_one (mul_pos hτ (potDr_pos hlt))
  rw [show P.policyOp θ (fun z ↦ P.homWorkload z + α * g_loc z) y =
      P.policyOp θ P.homWorkload y + α * P.policyOp θ g_loc y by
    rw [P.policyOp_add, P.policyOp_smul]]
  by_cases hcase1 : ∃ hD : y.loc ∈ P.demandPoints, 1 ≤ y.queue ⟨y.loc, hD⟩
  · rcases hcase1 with ⟨hD, hq1⟩
    have hact := P.homogeneous_kStop_serves_nonempty hhom hsub K hD hq1
    have hW_step : P.policyOp θ P.homWorkload y =
        P.homWorkload y - (1 - P.trafficIntensity) * P.uniformizationStep := by
      rw [P.policyOp_def, hact, hhom.stepExpect_homWorkload_of_serve hD hq1]
    have hg_step : P.policyOp θ g_loc y = g_loc y := by
      rw [P.policyOp_def, hact, P.stepExpect_eq]
      simp [g_loc, P.serviceOutTerm_of_serve hD rfl (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1),
        P.switchOutTerm_of_not_adj (P.graph.loopless.irrefl y.loc)]
    rw [hW_step, hg_step]; linarith
  · have hcase2 : y.loc ∉ P.demandPoints ∨
        ∃ hD : y.loc ∈ P.demandPoints, y.queue ⟨y.loc, hD⟩ = 0 := by
      by_cases hD : y.loc ∈ P.demandPoints
      · exact Or.inr ⟨hD, Nat.eq_zero_of_not_pos fun hp ↦ hcase1 ⟨hD, hp⟩⟩
      · exact Or.inl hD
    rcases swPot_step_le hhom hρ hK hr hmax hbig_lo hsmall_hi hX hball hcase2 with ⟨hadj, hdrop⟩
    have hne : θ y ≠ y.loc := fun h ↦ P.graph.loopless.irrefl y.loc (h ▸ hadj)
    have hW_step : P.policyOp θ P.homWorkload y =
        P.homWorkload y + P.trafficIntensity * P.uniformizationStep := by
      rw [P.policyOp_def, hhom.stepExpect_homWorkload_of_adj hadj]
    have hg_step : P.policyOp θ g_loc y ≤
        g_loc y - P.uniformizationStep * (P.switchRate * potDr P) := by
      rw [P.policyOp_def, P.stepExpect_eq, P.serviceOutTerm_of_ne_loc hne,
        P.switchOutTerm_of_adj hadj]
      simp only [g_loc, State.incrQueue_loc, State.moveTo_loc, sub_self, mul_zero,
        Finset.sum_const_zero, zero_add]
      nlinarith [mul_pos hΔ hτ]
    have hαg := mul_le_mul_of_nonneg_left hg_step hα_pos.le
    rw [mul_sub, show α * (P.uniformizationStep * (P.switchRate * potDr P)) =
        P.uniformizationStep by
      dsimp [α]; field_simp [ne_of_gt hτ, ne_of_gt (potDr_pos hlt)]] at hαg
    rw [hW_step]; linarith

private lemma hom_kStop_multiStep_drift [LinearOrder V] (P : SchedulingNetwork V)
    (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K) :
    ∃ (BStar K_U : ℝ), 0 < BStar ∧ 0 < K_U ∧
      ∀ x₀ : State P, BStar ≤ P.homWorkload x₀ → ∃ T : ℕ, 1 ≤ T ∧
        (∑ t ∈ Finset.range T,
            (P.policyOp (P.kStopPolicy K))^[t] (fun y ↦ 1 + P.holdingCostFn y) x₀) +
          (P.policyOp (P.kStopPolicy K))^[T] (fun y ↦ K_U * P.homWorkload y ^ 2) x₀ ≤
          K_U * P.homWorkload x₀ ^ 2 := by
  classical
  set θ := P.kStopPolicy K
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  have h1ρ := sub_pos.mpr hρ; have hΔ := P.uniformizationStep_pos; have hμ := P.homMu_pos
  have hτ := P.switchRate_pos
  have hd : (0 : ℝ) < P.numDemandPoints := Nat.cast_pos.mpr P.numDemandPoints_pos
  set γ : ℝ := (1 - P.trafficIntensity) * P.uniformizationStep; have hγ : 0 < γ := mul_pos h1ρ hΔ
  set δ₀ : ℝ := min (min (ptEta P * P.homMu / P.numDemandPoints) (γ * P.homMu ^ 2 / 2)) P.homMu
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (div_pos (mul_pos (ptEta_pos hlt) hμ) hd)
    (div_pos (mul_pos hγ (sq_pos_of_pos hμ)) two_pos)) hμ
  set M_pot : ℝ := 8 * P.homComplexity / P.switchRate
  set BStar : ℝ := max (max 1 ((P.numDemandPoints : ℝ) / P.homMu * qThr P))
    ((max 1 (2 * M_pot / γ) + 1) / δ₀)
  set c_cost : ℝ := 1 + 2 * P.homCost * P.homMu
  have hc_cost : 0 < c_cost := by dsimp [c_cost]; positivity [P.homCost_pos]
  set K_U : ℝ := 2 * c_cost / γ
  refine ⟨BStar, K_U, lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _)),
    div_pos (mul_pos two_pos hc_cost) hγ, fun x₀ hx₀ ↦ ?_⟩
  set W₀ := P.homWorkload x₀; set X := P.maxQueueReal x₀
  have hW₀_ge1 : 1 ≤ W₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx₀
  have hX_ge : qThr P ≤ X := by
    have hb := mul_le_mul_of_nonneg_left (((le_max_right _ _).trans (le_max_left _ _)).trans hx₀)
      (div_nonneg hμ.le hd.le)
    rw [show P.homMu / (P.numDemandPoints : ℝ) *
        ((P.numDemandPoints : ℝ) / P.homMu * qThr P) = qThr P by
      field_simp [ne_of_gt hμ, ne_of_gt hd]] at hb
    exact hb.trans (P.maxQueueReal_bounds x₀).1
  have hXpos := (qThr_scaled hlt hρ hX_ge le_rfl).1
  set T : ℕ := Nat.floor (δ₀ * W₀)
  have hδW_ge : max 1 (2 * M_pot / γ) + 1 ≤ δ₀ * W₀ := by
    linarith [(div_le_iff₀ hδ₀).mp ((le_max_right _ _).trans hx₀)]
  have hT_gt : δ₀ * W₀ - 1 < (T : ℝ) := Nat.sub_one_lt_floor (δ₀ * W₀)
  have hT_le_δW : (T : ℝ) ≤ δ₀ * W₀ := Nat.floor_le (mul_nonneg hδ₀.le (by linarith))
  have hT1 : 1 ≤ T := by exact_mod_cast (by linarith [le_max_left 1 (2 * M_pot / γ)] : 1 ≤ (T : ℝ))
  have hT_Mpot : M_pot ≤ (γ / 2) * (T : ℝ) := by
    linarith [(div_le_iff₀ hγ).mp
      (by linarith [le_max_right 1 (2 * M_pot / γ)] : 2 * M_pot / γ ≤ (T : ℝ))]
  have hT_eta : (T : ℝ) ≤ ptEta P * X := by
    have h1 : δ₀ ≤ ptEta P * P.homMu / P.numDemandPoints :=
      (min_le_left _ _).trans (min_le_left _ _)
    calc (T : ℝ) ≤ (ptEta P * P.homMu / P.numDemandPoints) * W₀ :=
          hT_le_δW.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
      _ = ptEta P * (P.homMu / P.numDemandPoints * W₀) := by ring
      _ ≤ ptEta P * X := mul_le_mul_of_nonneg_left (P.maxQueueReal_bounds x₀).1 (ptEta_pos hlt).le
  have hε := scEps_pos_lt_one hlt
  obtain ⟨r, hr, hgap⟩ := P.exists_scale_gap x₀ hε.1 hε.2 hXpos
  set D_big : Finset P.DemandPoint := Finset.univ.filter fun j ↦ scEps P ^ r * X ≤ (x₀.queue j : ℝ)
  have hbig_lo : ∀ j ∈ D_big, scEps P ^ r * X ≤ (x₀.queue j : ℝ) :=
    fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hsmall_hi : ∀ j ∉ D_big, (x₀.queue j : ℝ) ≤ scEps P ^ (r + 1) * X := fun j hj ↦
    (hgap j).resolve_right fun hge ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
  have hmax : ∃ j ∈ D_big, (x₀.queue j : ℝ) = X := by
    obtain ⟨jm, hjm⟩ := P.exists_queue_eq_maxQueueReal x₀
    exact ⟨jm, Finset.mem_filter.mpr ⟨Finset.mem_univ jm,
      hjm ▸ mul_le_of_le_one_left hXpos.le (pow_le_one₀ hε.1.le hε.2.le)⟩, hjm⟩
  set α : ℝ := 1 / (P.switchRate * potDr P)
  have hα_pos : 0 < α := div_pos zero_lt_one (mul_pos hτ (potDr_pos hlt))
  set L : State P → ℝ := fun z ↦ P.homWorkload z + α * swPot P K x₀ D_big z.loc
  have hg_bds : ∀ z : State P, 0 ≤ α * swPot P K x₀ D_big z.loc ∧
      α * swPot P K x₀ D_big z.loc ≤ M_pot := fun z ↦ by
    rcases swPot_bounds hlt hK x₀ hmax hXpos z.loc with ⟨h0, hhi⟩
    refine ⟨mul_nonneg hα_pos.le h0, (mul_le_mul_of_nonneg_left hhi hα_pos.le).trans (le_of_eq ?_)⟩
    dsimp [α, M_pot]; rw [potDr_def]
    have hM := ne_of_gt (Nat.cast_pos.mpr P.one_le_maxNodeDist : (0 : ℝ) < P.maxNodeDist)
    field_simp [hM, ne_of_gt (sub_pos.mpr hlt), ne_of_gt hτ, ne_of_gt (P.homComplexity_pos hlt)]
  have hW_T : (P.policyOp θ)^[T] P.homWorkload x₀ ≤ W₀ - (γ / 2) * (T : ℝ) := by
    have hWL : (P.policyOp θ)^[T] P.homWorkload x₀ ≤ (P.policyOp θ)^[T] L x₀ :=
      policyOp_iterate_le_on_reachBall P θ fun z _ ↦ by dsimp [L]; linarith [(hg_bds z).1]
    have hL_T : (P.policyOp θ)^[T] L x₀ ≤ L x₀ - γ * (T : ℝ) :=
      policyOp_iterate_drift_on_reachBall P θ L γ fun s hs z hz ↦
        homLinearPot_step_le hhom hρ hK hr hmax hbig_lo hsmall_hi hX_ge fun i ↦
          (mem_reachBall_queue_sub_le P θ hz i).trans
            ((by exact_mod_cast hs.le : (s : ℝ) ≤ T).trans hT_eta)
    dsimp [L] at hL_T; linarith [(hg_bds x₀).2]
  have hsq_T : (P.policyOp θ)^[T] (fun y ↦ K_U * P.homWorkload y ^ 2) x₀ ≤
      K_U * W₀ ^ 2 - c_cost * (T : ℝ) * W₀ := by
    have hiter_sq := policyOp_iterate_le_on_reachBall P θ (t := T) (x := x₀)
      (g₁ := fun z ↦ P.homWorkload z ^ 2)
      (g₂ := fun z ↦ 2 * W₀ * P.homWorkload z + (-W₀ ^ 2 + ((T : ℝ) / P.homMu) ^ 2)) fun z hz ↦ by
        have hb := mem_reachBall_homWorkload_sub_le P θ hz
        have hsq : (P.homWorkload z - W₀) ^ 2 ≤ ((T : ℝ) / P.homMu) ^ 2 := by
          rw [← sq_abs (P.homWorkload z - W₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        nlinarith
    rw [policyOp_iterate_linear] at hiter_sq
    have hT2 : ((T : ℝ) / P.homMu) ^ 2 ≤ (γ / 2) * (T : ℝ) * W₀ := by
      have h1 : δ₀ ≤ γ * P.homMu ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : (T : ℝ) ≤ (γ * P.homMu ^ 2 / 2) * W₀ :=
        hT_le_δW.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
      have h3 : (T : ℝ) / P.homMu ^ 2 ≤ (γ / 2) * W₀ := by
        rw [div_le_iff₀ (sq_pos_of_pos hμ)]; linarith
      rw [div_pow]; calc (T : ℝ) ^ 2 / P.homMu ^ 2 = (T : ℝ) * ((T : ℝ) / P.homMu ^ 2) := by ring
        _ ≤ (T : ℝ) * ((γ / 2) * W₀) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg T)
        _ = (γ / 2) * (T : ℝ) * W₀ := by ring
    have hW2_le : (P.policyOp θ)^[T] (fun y ↦ P.homWorkload y ^ 2) x₀ ≤
        W₀ ^ 2 - (γ / 2) * (T : ℝ) * W₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hW_T (by linarith : 0 ≤ 2 * W₀)]
    have hK_eq := policyOp_iterate_linear P θ K_U (fun y ↦ P.homWorkload y ^ 2) 0 T x₀
    simp only [add_zero] at hK_eq; rw [hK_eq]
    have hmul := mul_le_mul_of_nonneg_left hW2_le (div_pos (mul_pos two_pos hc_cost) hγ).le
    have hcancel : K_U * ((γ / 2) * (T : ℝ) * W₀) = c_cost * (T : ℝ) * W₀ := by
      dsimp [K_U]; field_simp [ne_of_gt hγ]
    linarith
  have hsum_cost : ∑ t ∈ Finset.range T, (P.policyOp θ)^[t] (fun y ↦ 1 + P.holdingCostFn y) x₀ ≤
      c_cost * (T : ℝ) * W₀ := by
    have hT_W0 : (T : ℝ) / P.homMu ≤ W₀ := by
      have hδ_μ : δ₀ ≤ P.homMu := min_le_right _ _
      rw [div_le_iff₀ hμ]; linarith [mul_le_mul_of_nonneg_right hδ_μ (by linarith : 0 ≤ W₀)]
    have hterm : ∀ t ∈ Finset.range T,
        (P.policyOp θ)^[t] (fun y ↦ 1 + P.holdingCostFn y) x₀ ≤ c_cost * W₀ := fun t ht ↦ by
      have ht_lt : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
      refine (policyOp_iterate_le_on_reachBall P θ
        (g₂ := fun z ↦ 0 * (z.queue P.defaultDemandPoint : ℝ) + c_cost * W₀) fun z hz ↦ ?_).trans ?_
      · have hWz : P.homWorkload z ≤ 2 * W₀ := by
          linarith [(abs_le.mp (mem_reachBall_homWorkload_sub_le P θ hz)).2,
            div_le_div_of_nonneg_right ht_lt hμ.le]
        rw [hhom.holdingCostFn_eq_mul_homWorkload]; dsimp [c_cost]
        nlinarith [mul_pos P.homCost_pos hμ]
      · rw [policyOp_iterate_linear]; ring_nf; exact le_rfl
    calc ∑ t ∈ Finset.range T, (P.policyOp θ)^[t] (fun y ↦ 1 + P.holdingCostFn y) x₀
        ≤ (Finset.range T).card • (c_cost * W₀) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = c_cost * (T : ℝ) * W₀ := by rw [Finset.card_range, nsmul_eq_mul]; ring
  exact ⟨T, hT1, by linarith⟩

private lemma serviceOutTerm_nonneg_of_nonneg (P : SchedulingNetwork V) (x : State P) (a : V)
    {val : P.DemandPoint → ℝ} (hval : ∀ i, 0 ≤ val i) : 0 ≤ P.serviceOutTerm x a val := by
  by_cases ha : a = x.loc
  · by_cases hD : x.loc ∈ P.demandPoints
    · rcases Nat.eq_zero_or_pos (x.queue ⟨x.loc, hD⟩) with h0 | hq
      · simp [P.serviceOutTerm_of_queue_zero a hD h0]
      · rw [P.serviceOutTerm_of_serve hD ha hq]; exact mul_nonneg (P.mu_pos _).le (hval _)
    · simp [P.serviceOutTerm_of_notMem a hD]
  · simp [P.serviceOutTerm_of_ne_loc ha]

private lemma switchOutTerm_nonneg_of_nonneg (P : SchedulingNetwork V) (x : State P) (a : V)
    {v : ℝ} (hv : 0 ≤ v) : 0 ≤ P.switchOutTerm x a v := by
  by_cases hadj : P.graph.Adj x.loc a
  · rw [P.switchOutTerm_of_adj hadj]; exact mul_nonneg P.switchRate_pos.le hv
  · simp [P.switchOutTerm_of_not_adj hadj]

private lemma reaches_of_gen_pos (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {x y₀ : State P} (hne : x ≠ y₀)
    (hgen : (∃ j : P.DemandPoint, y₀ = x.incrQueue P j) ∨
      (∃ hD : x.loc ∈ P.demandPoints, θ x = x.loc ∧ 1 ≤ x.queue ⟨x.loc, hD⟩ ∧
        y₀ = x.decrQueue P ⟨x.loc, hD⟩) ∨
      (P.graph.Adj x.loc (θ x) ∧ y₀ = x.moveTo P (θ x))) :
    (P.policyKernel θ).Reaches x y₀ := by
  classical
  set g : State P → ℝ := fun y ↦ if y = y₀ then 1 else 0
  have hg0 : g x = 0 := ite_eq_right hne
  have hgnn : ∀ y, 0 ≤ g y := fun y ↦ by dsimp [g]; split_ifs <;> norm_num
  have harr_nn : 0 ≤ ∑ i : P.DemandPoint, P.lam i * g (x.incrQueue P i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.lam_pos i).le (hgnn _)
  have hserv_nn := serviceOutTerm_nonneg_of_nonneg P x (θ x) (fun i ↦ hgnn (x.decrQueue P i))
  have hsw_nn := switchOutTerm_nonneg_of_nonneg P x (θ x) (hgnn (x.moveTo P (θ x)))
  have hpos : 0 < P.stepExpect x (θ x) g := by
    rw [P.stepExpect_eq, hg0, zero_add]; simp only [sub_zero]
    refine mul_pos P.uniformizationStep_pos ?_
    rcases hgen with ⟨j, rfl⟩ | ⟨hD, hact, hq, rfl⟩ | ⟨hadj, rfl⟩
    · have h1 := Finset.single_le_sum (f := fun i : P.DemandPoint ↦ P.lam i * g (x.incrQueue P i))
        (fun i _ ↦ mul_nonneg (P.lam_pos i).le (hgnn _)) (Finset.mem_univ j)
      have hj : P.lam j ≤ ∑ i : P.DemandPoint, P.lam i * g (x.incrQueue P i) := by
        simpa [g] using h1
      linarith [P.lam_pos j]
    · rw [P.serviceOutTerm_of_serve hD hact hq]
      have h1 : P.mu ⟨x.loc, hD⟩ * g (x.decrQueue P ⟨x.loc, hD⟩) = P.mu ⟨x.loc, hD⟩ := by simp [g]
      linarith [P.mu_pos ⟨x.loc, hD⟩]
    · rw [P.switchOutTerm_of_adj hadj]
      have h1 : P.switchRate * g (x.moveTo P (θ x)) = P.switchRate := by simp [g]
      linarith [P.switchRate_pos]
  have hp : 0 < P.stepProb x (θ x) y₀ := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (P.stepProb_nonneg x (θ x) y₀)
    rw [P.stepExpect_def, Finset.sum_eq_zero fun y _ ↦ by
      by_cases hy : y = y₀ <;> simp [g, hy, h0]] at hpos
    exact lt_irrefl 0 hpos
  exact Kernel.reaches_of_pos
    (by rw [P.policyKernel_apply_singleton]; exact ENNReal.ofReal_pos.mpr hp)

private lemma reaches_incrQueue (P : SchedulingNetwork V) (θ : StationaryPolicy P) (x : State P)
    (j : P.DemandPoint) : (P.policyKernel θ).Reaches x (x.incrQueue P j) :=
  reaches_of_gen_pos P θ (fun h ↦ by
    have := congrFun (congrArg State.queue h) j; simp [State.incrQueue_queue_same] at this)
    (Or.inl ⟨j, rfl⟩)

private lemma reaches_decrQueue_of_serve (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {x : State P} (hD : x.loc ∈ P.demandPoints) (hact : θ x = x.loc)
    (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) :
    (P.policyKernel θ).Reaches x (x.decrQueue P ⟨x.loc, hD⟩) :=
  reaches_of_gen_pos P θ (fun h ↦ by
    have := congrFun (congrArg State.queue h) ⟨x.loc, hD⟩
    rw [State.decrQueue_queue_same] at this; omega) (Or.inr (Or.inl ⟨hD, hact, hq, rfl⟩))

private lemma reaches_moveTo_of_adj (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {x : State P} (hadj : P.graph.Adj x.loc (θ x)) :
    (P.policyKernel θ).Reaches x (x.moveTo P (θ x)) :=
  reaches_of_gen_pos P θ (fun h ↦ P.graph.loopless.irrefl x.loc
    (((congrArg State.loc h).trans (State.moveTo_loc P x (θ x))) ▸ hadj))
    (Or.inr (Or.inr ⟨hadj, rfl⟩))

private lemma reaches_drain_at_loc [LinearOrder V] {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (K : ℕ)
    (j₁ : P.DemandPoint) : ∀ (n : ℕ) (y : State P), y.loc = (j₁ : V) → y.queue j₁ = n →
      ∃ z : State P, (P.policyKernel (P.kStopPolicy K)).Reaches y z ∧ z.loc = (j₁ : V) ∧
        z.queue j₁ = 0 ∧ ∀ l ≠ j₁, z.queue l = y.queue l
  | 0, y, hloc, hq => ⟨y, Kernel.Reaches.refl y, hloc, hq, fun _ _ ↦ rfl⟩
  | n + 1, y, hloc, hq => by
    have hD : y.loc ∈ P.demandPoints := hloc ▸ j₁.2
    have hj_eq : (⟨y.loc, hD⟩ : P.DemandPoint) = j₁ := Subtype.ext hloc
    have hq1 : 1 ≤ y.queue ⟨y.loc, hD⟩ := by rw [hj_eq, hq]; omega
    have hr1 := reaches_decrQueue_of_serve P (P.kStopPolicy K) hD
      (P.homogeneous_kStop_serves_nonempty hhom hsub K hD hq1) hq1
    set y' := y.decrQueue P ⟨y.loc, hD⟩
    obtain ⟨z, hrz, hz_loc, hz0, hzl⟩ := reaches_drain_at_loc hhom hsub K j₁ n y'
      (by simp [y', hloc]) (by dsimp [y']; rw [hj_eq, State.decrQueue_queue_same, hq]; omega)
    exact ⟨z, hr1.trans hrz, hz_loc, hz0, fun l hl ↦
      (hzl l hl).trans (by dsimp [y']; rw [hj_eq]; exact State.decrQueue_queue_ne P y hl)⟩

private lemma reaches_drain_target [LinearOrder V] {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K)
    (x : State P) (j₁ : P.DemandPoint) :
    ∃ z : State P, (P.policyKernel (P.kStopPolicy K)).Reaches x z ∧ z.loc = (j₁ : V) ∧
      z.queue j₁ = 0 ∧ ∀ l ≠ j₁, z.queue l ≤ x.queue l := by
  classical
  set θ := P.kStopPolicy K
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  have hε := scEps_pos_lt_one hlt; have hη := ptEta_pos hlt
  set κ_sc := min (scEps P) (ptEta P); have hκ_pos : 0 < κ_sc := lt_min hε.1 hη
  let pump (m : ℕ) : State P := (fun s : State P ↦ s.incrQueue P j₁)^[m] x
  have hpump : ∀ m : ℕ, (P.policyKernel θ).Reaches x (pump m) ∧
      (pump m).queue j₁ = x.queue j₁ + m ∧ ∀ l ≠ j₁, (pump m).queue l = x.queue l := fun m ↦ by
    induction m with
    | zero => exact ⟨Kernel.Reaches.refl x, by simp [pump], fun _ _ ↦ rfl⟩
    | succ m ih =>
      rcases ih with ⟨hr, hqj, hql⟩; rw [show pump (m + 1) = (pump m).incrQueue P j₁ from
        Function.iterate_succ_apply' _ m x]
      exact ⟨hr.trans (reaches_incrQueue P θ (pump m) j₁),
        by rw [State.incrQueue_queue_same, hqj]; omega,
        fun l hl ↦ (State.incrQueue_queue_ne P (pump m) hl).trans (hql l hl)⟩
  set M : ℕ := Nat.ceil (max (qThr P) (P.maxQueueReal x / κ_sc)) + 1
  set x₀ := pump M; rcases hpump M with ⟨hr_x₀, hqj_x₀, hql_x₀⟩
  set Q₀ : ℝ := (x₀.queue j₁ : ℝ)
  have hceil_le : Nat.ceil (max (qThr P) (P.maxQueueReal x / κ_sc)) ≤ x₀.queue j₁ := by
    have hq_eq : x₀.queue j₁ = x.queue j₁ + M := hqj_x₀
    dsimp [M] at hq_eq; omega
  have hM_le_Q₀ : max (qThr P) (P.maxQueueReal x / κ_sc) ≤ Q₀ :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  have hX_thresh : qThr P ≤ Q₀ := (le_max_left _ _).trans hM_le_Q₀
  have hxmax_κ : P.maxQueueReal x ≤ κ_sc * Q₀ := by
    linarith [(div_le_iff₀ hκ_pos).mp ((le_max_right _ _).trans hM_le_Q₀)]
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le (qThr_pos hlt hρ) hX_thresh
  have hxmax_ε : P.maxQueueReal x ≤ scEps P * Q₀ :=
    hxmax_κ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ₀_pos.le)
  have hxmax_η : P.maxQueueReal x ≤ ptEta P * Q₀ :=
    hxmax_κ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ₀_pos.le)
  have hmax_x₀ : P.maxQueueReal x₀ = Q₀ := le_antisymm (by
    obtain ⟨i, hi⟩ := P.exists_queue_eq_maxQueueReal x₀; rw [← hi]
    by_cases hij : i = j₁
    · subst hij; exact le_rfl
    · exact ((hql_x₀ i hij ▸ P.queue_le_maxQueueReal x i).trans hxmax_ε).trans
        (mul_le_of_le_one_left hQ₀_pos.le hε.2.le)) (P.queue_le_maxQueueReal x₀ j₁)
  have hmax_w : ∃ j ∈ ({j₁} : Finset P.DemandPoint), (x₀.queue j : ℝ) = P.maxQueueReal x₀ :=
    ⟨j₁, Finset.mem_singleton_self j₁, hmax_x₀.symm⟩
  have hbig_lo : ∀ j ∈ ({j₁} : Finset P.DemandPoint),
      scEps P ^ 0 * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ) := fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj, pow_zero, one_mul, hmax_x₀]
  have hsmall_hi : ∀ j ∉ ({j₁} : Finset P.DemandPoint),
      (x₀.queue j : ℝ) ≤ scEps P ^ (0 + 1) * P.maxQueueReal x₀ := fun j hj ↦ by
    rw [zero_add, pow_one, hmax_x₀, hql_x₀ j fun h ↦ hj (Finset.mem_singleton.mpr h)]
    exact (P.queue_le_maxQueueReal x j).trans hxmax_ε
  let meas (y : State P) : ℕ :=
    Nat.ceil (swPot P K x₀ {j₁} y.loc / potDr P) + ∑ l ∈ Finset.univ.erase j₁, y.queue l
  have hwalk : ∀ (k : ℕ) (y : State P), meas y = k → y.queue j₁ = x₀.queue j₁ →
      (∀ l ≠ j₁, y.queue l ≤ x.queue l) →
      ∃ z : State P, (P.policyKernel θ).Reaches y z ∧ z.loc = (j₁ : V) ∧
        z.queue j₁ = 0 ∧ ∀ l ≠ j₁, z.queue l ≤ x.queue l := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      intro y hk hyj hyl
      by_cases hloc : y.loc = (j₁ : V)
      · obtain ⟨z, hrz, hzl, hz0, hzq⟩ :=
          reaches_drain_at_loc hhom hsub K j₁ (y.queue j₁) y hloc rfl
        exact ⟨z, hrz, hzl, hz0, fun l hl ↦ (hzq l hl).le.trans (hyl l hl)⟩
      · have hball : ∀ i, |(y.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ ptEta P * P.maxQueueReal x₀ :=
          fun i ↦ by
            rw [hmax_x₀]; by_cases hij : i = j₁
            · subst hij; rw [hyj, sub_self, abs_zero]; exact mul_nonneg hη.le hQ₀_pos.le
            · rw [hql_x₀ i hij, abs_le]
              have hle : (y.queue i : ℝ) ≤ (x.queue i : ℝ) := by exact_mod_cast hyl i hij
              have hx_le := (P.queue_le_maxQueueReal x i).trans hxmax_η
              have hy0 : (0 : ℝ) ≤ (y.queue i : ℝ) := Nat.cast_nonneg _
              exact ⟨by linarith, by linarith⟩
        by_cases hcase1 : ∃ hD : y.loc ∈ P.demandPoints, 1 ≤ y.queue ⟨y.loc, hD⟩
        · rcases hcase1 with ⟨hD, hq1⟩
          set i₀ : P.DemandPoint := ⟨y.loc, hD⟩
          have hi₀_ne : i₀ ≠ j₁ := fun h ↦ hloc (congrArg Subtype.val h)
          have hr1 := reaches_decrQueue_of_serve P θ hD
            (P.homogeneous_kStop_serves_nonempty hhom hsub K hD hq1) hq1
          set y' := y.decrQueue P i₀
          have hsum_lt : ∑ l ∈ Finset.univ.erase j₁, y'.queue l <
              ∑ l ∈ Finset.univ.erase j₁, y.queue l :=
            Finset.sum_lt_sum (fun l _ ↦ by
              dsimp [y']; by_cases hli : l = i₀
              · subst hli; rw [State.decrQueue_queue_same]; exact Nat.sub_le _ 1
              · rw [State.decrQueue_queue_ne P y hli])
              ⟨i₀, Finset.mem_erase.mpr ⟨hi₀_ne, Finset.mem_univ i₀⟩, by
                dsimp [y']; rw [State.decrQueue_queue_same]; omega⟩
          have hmeas_lt : meas y' < k := by
            rw [← hk]
            have hloc_eq : y'.loc = y.loc := State.decrQueue_loc P y i₀
            change Nat.ceil (swPot P K x₀ {j₁} y'.loc / potDr P) +
                ∑ l ∈ Finset.univ.erase j₁, y'.queue l <
              Nat.ceil (swPot P K x₀ {j₁} y.loc / potDr P) +
                ∑ l ∈ Finset.univ.erase j₁, y.queue l
            rw [hloc_eq]; exact Nat.add_lt_add_left hsum_lt _
          obtain ⟨z, hrz, hzl, hz0, hzq⟩ := ih (meas y') hmeas_lt y' rfl
            (by dsimp [y']; rw [State.decrQueue_queue_ne P y hi₀_ne.symm, hyj])
            (fun l hl ↦ (by
              dsimp [y']; by_cases hli : l = i₀
              · subst hli; rw [State.decrQueue_queue_same]; exact Nat.sub_le _ 1
              · rw [State.decrQueue_queue_ne P y hli] : y'.queue l ≤ y.queue l).trans (hyl l hl))
          exact ⟨z, hr1.trans hrz, hzl, hz0, hzq⟩
        · have hcase2 : y.loc ∉ P.demandPoints ∨
              ∃ hD : y.loc ∈ P.demandPoints, y.queue ⟨y.loc, hD⟩ = 0 := by
            by_cases hD : y.loc ∈ P.demandPoints
            · exact Or.inr ⟨hD, Nat.eq_zero_of_not_pos fun hp ↦ hcase1 ⟨hD, hp⟩⟩
            · exact Or.inl hD
          rcases swPot_step_le hhom hρ hK (Nat.zero_le _) hmax_w hbig_lo hsmall_hi
            (hmax_x₀.symm ▸ hX_thresh) hball hcase2 with ⟨hadj, hdrop⟩
          have hr1 := reaches_moveTo_of_adj P θ hadj
          set y' := y.moveTo P (θ y)
          have hceil_lt : Nat.ceil (swPot P K x₀ {j₁} y'.loc / potDr P) <
              Nat.ceil (swPot P K x₀ {j₁} y.loc / potDr P) := by
            have hd_pos := potDr_pos hlt
            have ha_nn : 0 ≤ swPot P K x₀ {j₁} (θ y) / potDr P := div_nonneg
              (swPot_bounds hlt hK x₀ hmax_w (hmax_x₀.symm ▸ hQ₀_pos) (θ y)).1 hd_pos.le
            have hab : swPot P K x₀ {j₁} (θ y) / potDr P + 1 ≤
                swPot P K x₀ {j₁} y.loc / potDr P := by
              rw [div_add_one (ne_of_gt hd_pos), div_le_div_iff_of_pos_right hd_pos]; linarith
            dsimp [y']; rw [State.moveTo_loc]
            exact Nat.cast_lt.mp ((Nat.ceil_lt_add_one ha_nn).trans_le (hab.trans (Nat.le_ceil _)))
          have hq_eq : ∑ l ∈ Finset.univ.erase j₁, y'.queue l =
              ∑ l ∈ Finset.univ.erase j₁, y.queue l :=
            Finset.sum_congr rfl fun l _ ↦ congrFun (State.moveTo_queue P y (θ y)) l
          have hmeas_lt : meas y' < k := by
            rw [← hk]; exact Nat.add_lt_add_of_lt_of_le hceil_lt hq_eq.le
          obtain ⟨z, hrz, hzl, hz0, hzq⟩ := ih (meas y') hmeas_lt y' rfl
            (by simp [y', hyj]) (fun l hl ↦ by simpa [y'] using hyl l hl)
          exact ⟨z, hr1.trans hrz, hzl, hz0, hzq⟩
  obtain ⟨z, hrz, hzl, hz0, hzq⟩ := hwalk (meas x₀) x₀ rfl rfl (fun l hl ↦ (hql_x₀ l hl).le)
  exact ⟨z, hr_x₀.trans hrz, hzl, hz0, hzq⟩

private lemma hom_kStop_reaches_empty [LinearOrder V] (P : SchedulingNetwork V)
    (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K)
    (x : State P) (iStar : P.DemandPoint) :
    (P.policyKernel (P.kStopPolicy K)).Reaches x ⟨(iStar : V), 0⟩ := by
  classical
  let cnt (y : State P) : ℕ := (Finset.univ.filter fun l ↦ l ≠ iStar ∧ 0 < y.queue l).card
  suffices ∀ (n : ℕ) (y : State P), cnt y = n →
      (P.policyKernel (P.kStopPolicy K)).Reaches y ⟨(iStar : V), 0⟩ from this (cnt x) x rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro y hn
    by_cases h0 : cnt y = 0
    · obtain ⟨z, hrz, hzl, hz0, hzq⟩ := reaches_drain_target hhom hρ hK y iStar
      have hzeq : z = ⟨(iStar : V), 0⟩ := by
        ext1; · exact hzl
        funext l; by_cases hli : l = iStar
        · subst hli; exact hz0
        · have hy0 : y.queue l = 0 := Nat.eq_zero_of_not_pos fun hp ↦
            Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp h0) l
              (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hp⟩)
          exact Nat.eq_zero_of_le_zero ((hzq l hli).trans hy0.le)
      exact hzeq ▸ hrz
    · obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rcases (Finset.mem_filter.mp hj₁).2 with ⟨_, _⟩
      obtain ⟨z, hrz, _, hz0, hzq⟩ := reaches_drain_target hhom hρ hK y j₁
      have hlt_cnt : cnt z < n := by
        rw [← hn]; exact Finset.card_lt_card ⟨fun l hl ↦ by
          rcases (Finset.mem_filter.mp hl).2 with ⟨hli, hzp⟩
          have hlj : l ≠ j₁ := fun h ↦ by rw [h, hz0] at hzp; exact lt_irrefl 0 hzp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, lt_of_lt_of_le hzp (hzq l hlj)⟩,
          fun hsub_f ↦ by
            have := (Finset.mem_filter.mp (hsub_f hj₁)).2.2
            rw [hz0] at this; exact lt_irrefl 0 this⟩
      exact hrz.trans (ih (cnt z) hlt_cnt z rfl)

/-- On any connected scheduling network with homogeneous demand-point parameters and traffic
intensity $\rho < 1$, the $K$-stop heuristic policy ($K \ge 1$) visits every demand point
infinitely often almost surely from every initial state. -/
theorem SchedulingNetwork.homogeneous_kStop_ae_infinite_visits [LinearOrder V]
    (P : SchedulingNetwork V) (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1)
    {K : ℕ} (hK : 1 ≤ K) (x : State P) (i : P.DemandPoint) :
    ∀ᵐ ω ∂P.policyTrajMeasure (P.kStopPolicy K).toAdmissible x,
      {t : ℕ | (ω t).loc = (i : V)}.Infinite :=
  (P.stable_and_infinite_visits_of_multiStep_drift hhom (P.kStopPolicy K)
    (hom_kStop_reaches_empty P hhom hρ hK) (hom_kStop_multiStep_drift P hhom hρ hK)).1 x i

/-- On any connected scheduling network with homogeneous demand-point parameters and traffic
intensity $\rho < 1$, the $K$-stop heuristic policy ($K \ge 1$) is stable (`IsStablePolicy`),
achieving a finite state-independent long-run average holding cost. -/
theorem SchedulingNetwork.homogeneous_kStop_isStable [LinearOrder V]
    (P : SchedulingNetwork V) (hhom : P.IsHomogeneous) (hρ : P.trafficIntensity < 1)
    {K : ℕ} (hK : 1 ≤ K) : P.IsStablePolicy (P.kStopPolicy K) :=
  (P.stable_and_infinite_visits_of_multiStep_drift hhom (P.kStopPolicy K)
    (hom_kStop_reaches_empty P hhom hρ hK) (hom_kStop_multiStep_drift P hhom hρ hK)).2

end FluidBlockDrift
end Papers.arxiv_2509_06578
