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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.CardEmbedding
public import Papers.arxiv_2509_06578.SwitchingBound

/-!
# Discounted Cost-Reward Equivalence, Fluid Index Monotonicity, and Heuristic Reductions

Discounted holding-cost / reward equivalence, undiscounted reward-rate limit, affine structure and
idle-time monotonicity of fluid sequence indices, finite-difference derivative test, single-stop
closed-form derivative, and specializations of the DVO, $K$-stop, and $(K \text{ from } L)$-stop
heuristics (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.discountedCost_add_discountedReward`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.discountedCost_le_iff_discountedReward_ge`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.tendsto_one_sub_mul_discountedRewardFn`.
* `Papers.arxiv_2509_06578.SchedulingNetwork.sec3_lem`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.seqWorkProp_monotoneOn_or_antitoneOn`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.deriv_seqAvgReward_zero_nonpos_iff`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.deriv_seqAvgReward_singleton`.
* `Papers.arxiv_2509_06578.SchedulingNetwork.kStopPolicy_eq_of_numDemandPoints_le`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.kFromLImpartialPolicy_numDemandPoints`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.kFromLStratifiedPolicy_numDemandPoints`.

## Source correspondence & errata

Section 3, Lemma `\label{sec3_lem}`, Section 3.3, Appendix C
`\label{psi_deriv}`. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2509_06578

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Topology

section DiscountedEquivalence

variable {V : Type*} [Fintype V]

/-- One-step generator identity for the linear holding cost $f(\mathbf{x})$. -/
theorem SchedulingNetwork.stepExpect_holdingCostFn (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.stepExpect x a P.holdingCostFn = P.holdingCostFn x +
      P.uniformizationStep * ((∑ i : P.DemandPoint, P.cost i * P.lam i) - P.rewardRate x a) := by
  rw [P.stepExpect_eq, P.rewardRate_eq_serviceOutTerm]
  have harr : ∑ i : P.DemandPoint, P.lam i * (P.holdingCostFn (x.incrQueue P i) -
      P.holdingCostFn x) = ∑ i : P.DemandPoint, P.cost i * P.lam i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [P.holdingCostFn_incrQueue]; ring
  have hserv : P.serviceOutTerm x a (fun i ↦ P.holdingCostFn (x.decrQueue P i) -
      P.holdingCostFn x) = -P.serviceOutTerm x a P.cost := by
    by_cases hD : x.loc ∈ P.demandPoints
    · by_cases ha : a = x.loc
      · by_cases hq : 0 < x.queue ⟨x.loc, hD⟩
        · rw [P.serviceOutTerm_of_serve hD ha hq, P.serviceOutTerm_of_serve hD ha hq,
            P.holdingCostFn_decrQueue x hq]; ring
        · have hq0 := Nat.eq_zero_of_not_pos hq
          rw [P.serviceOutTerm_of_queue_zero a hD hq0,
            P.serviceOutTerm_of_queue_zero a hD hq0, neg_zero]
      · rw [P.serviceOutTerm_of_ne_loc ha, P.serviceOutTerm_of_ne_loc ha, neg_zero]
    · rw [P.serviceOutTerm_of_notMem a hD, P.serviceOutTerm_of_notMem a hD, neg_zero]
  have hsw : P.switchOutTerm x a (P.holdingCostFn (x.moveTo P a) - P.holdingCostFn x) = 0 := by
    rw [P.holdingCostFn_moveTo, sub_self]
    by_cases hadj : P.graph.Adj x.loc a
    · rw [P.switchOutTerm_of_adj hadj, mul_zero]
    · rw [P.switchOutTerm_of_not_adj hadj]
  rw [harr, hserv, hsw]; ring

private lemma rewardRate_eq_zero_or_mem (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.rewardRate x a = 0 ∨ ∃ i : P.DemandPoint, P.rewardRate x a = P.cost i * P.mu i := by
  by_cases hD : x.loc ∈ P.demandPoints
  · by_cases ha : a = x.loc
    · by_cases hq : 0 < x.queue ⟨x.loc, hD⟩
      · exact Or.inr ⟨⟨x.loc, hD⟩, P.rewardRate_of_serve hD ha hq⟩
      · exact Or.inl (P.rewardRate_of_queue_zero a hD (Nat.eq_zero_of_not_pos hq))
    · exact Or.inl (P.rewardRate_of_ne_loc ha)
  · exact Or.inl (P.rewardRate_of_notMem a hD)

/-- Non-negativity of the undiscounted single-step reward rate $r(\mathbf{x}, a) \ge 0$. -/
lemma SchedulingNetwork.rewardRate_nonneg (P : SchedulingNetwork V) (x : State P) (a : V) :
    0 ≤ P.rewardRate x a := by
  rcases rewardRate_eq_zero_or_mem P x a with h0 | ⟨i, hi⟩
  · rw [h0]
  · rw [hi]; exact mul_nonneg (P.cost_pos i).le (P.mu_pos i).le

/-- Uniform upper bound $r(\mathbf{x}, a) \le \sum_{i \in D} c_i \mu_i$ on `rewardRate`. -/
lemma SchedulingNetwork.rewardRate_le_sum (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.rewardRate x a ≤ ∑ i : P.DemandPoint, P.cost i * P.mu i := by
  classical
  rcases rewardRate_eq_zero_or_mem P x a with h0 | ⟨i, hi⟩
  · rw [h0]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.cost_pos j).le (P.mu_pos j).le
  · rw [hi]; exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (P.cost_pos j).le (P.mu_pos j).le)
      (Finset.mem_univ i)

/-- One-step affine recurrence for expected holding cost along a stationary policy trajectory. -/
lemma SchedulingNetwork.integral_holdingCostFn_succ (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) (t : ℕ) :
    ∫ ω, P.holdingCostFn (ω (t + 1)) ∂(P.policyTrajMeasure θ.toAdmissible x) =
      (∫ ω, P.holdingCostFn (ω t) ∂(P.policyTrajMeasure θ.toAdmissible x)) +
        P.uniformizationStep * (∑ i : P.DemandPoint, P.cost i * P.lam i) - P.uniformizationStep *
          ∫ ω, P.rewardRate (ω t) (θ (ω t)) ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  let μ := P.policyTrajMeasure θ.toAdmissible x
  have hc := P.integrable_eval_stationary θ x t P.holdingCostFn
  have ha : Integrable (fun _ : ℕ → State P ↦
      P.uniformizationStep * ∑ i : P.DemandPoint, P.cost i * P.lam i) μ := integrable_const _
  have hca : Integrable (fun ω : ℕ → State P ↦ P.holdingCostFn (ω t) +
      P.uniformizationStep * ∑ i : P.DemandPoint, P.cost i * P.lam i) μ := hc.add ha
  have hr := (P.integrable_eval_stationary θ x t
    (fun y ↦ P.rewardRate y (θ y))).const_mul P.uniformizationStep
  rw [P.integral_eval_succ_stationary, show (fun ω : ℕ → State P ↦
      P.stepExpect (ω t) (θ (ω t)) P.holdingCostFn) = fun ω ↦ (P.holdingCostFn (ω t) +
        P.uniformizationStep * ∑ i : P.DemandPoint, P.cost i * P.lam i) -
      P.uniformizationStep * P.rewardRate (ω t) (θ (ω t)) from
    funext fun ω ↦ by rw [P.stepExpect_holdingCostFn]; ring,
    integral_sub hca hr, integral_add hc ha]
  simp only [integral_const, probReal_univ, one_smul]; rw [integral_const_mul]

/-- Linear growth upper bound on expected $t$-step holding cost under any stationary policy. -/
theorem SchedulingNetwork.integral_holdingCostFn_le (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) (t : ℕ) :
    ∫ ω, P.holdingCostFn (ω t) ∂(P.policyTrajMeasure θ.toAdmissible x) ≤ P.holdingCostFn x +
      (t : ℝ) * (P.uniformizationStep * ∑ i : P.DemandPoint, P.cost i * P.lam i) := by
  induction t with
  | zero => rw [P.integral_eval_zero_stationary, Nat.cast_zero, zero_mul, add_zero]
  | succ t ih =>
    rw [P.integral_holdingCostFn_succ, Nat.cast_add, Nat.cast_one]
    linarith [mul_nonneg P.uniformizationStep_pos.le
      (integral_nonneg (μ := P.policyTrajMeasure θ.toAdmissible x)
        fun ω ↦ P.rewardRate_nonneg (ω t) (θ (ω t)))]

/-- Summability of the $\alpha$-discounted holding cost series for $0 \le \alpha < 1$. -/
lemma SchedulingNetwork.summable_discountedCost_stationary (P : SchedulingNetwork V) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : StationaryPolicy P) (x : State P) :
    Summable fun t : ℕ ↦
      α ^ t * ∫ ω, P.holdingCostFn (ω t) ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  let C := P.uniformizationStep * ∑ i : P.DemandPoint, P.cost i * P.lam i
  have hnorm : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0]
  have hdom : Summable (fun t : ℕ ↦ α ^ t * (P.holdingCostFn x + (t : ℝ) * C)) :=
    (((summable_geometric_of_lt_one hα0 hα1).mul_left (P.holdingCostFn x)).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left C)).congr fun _ ↦ by ring
  exact Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hα0 t) (integral_nonneg fun ω ↦ P.holdingCostFn_nonneg (ω t)))
    (fun t ↦ mul_le_mul_of_nonneg_left (P.integral_holdingCostFn_le θ x t) (pow_nonneg hα0 t)) hdom

private lemma summable_discounted_rewardRate (P : SchedulingNetwork V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (θ : StationaryPolicy P) (x : State P) :
    Summable fun t : ℕ ↦
      α ^ t * ∫ ω, P.rewardRate (ω t) (θ (ω t)) ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  let B := ∑ i : P.DemandPoint, P.cost i * P.mu i
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hα0 t) (integral_nonneg fun _ ↦ P.rewardRate_nonneg _ _))
    (fun t ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 t))
    ((summable_geometric_of_lt_one hα0 hα1).mul_right B)
  exact (integral_mono (P.integrable_eval_stationary θ x t (fun y ↦ P.rewardRate y (θ y)))
    (integrable_const B) (fun _ ↦ P.rewardRate_le_sum _ _)).trans_eq (by simp)

/-- Summability of the $\alpha$-discounted reward series for $0 \le \alpha < 1$. -/
lemma SchedulingNetwork.summable_discountedReward (P : SchedulingNetwork V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (θ : StationaryPolicy P) (x : State P) :
    Summable fun t : ℕ ↦ α ^ t *
      ∫ ω, P.discountedRewardFn α (ω t) (θ (ω t)) ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  refine ((summable_discounted_rewardRate P hα0 hα1 θ x).mul_left (α / (1 - α))).congr fun t ↦ ?_
  rw [funext fun ω : ℕ → State P ↦ P.discountedRewardFn_eq_mul_rewardRate α (ω t) (θ (ω t)),
    integral_const_mul]; ring

/-- Exact affine identity relating total $\alpha$-discounted cost and reward ($0 < \alpha < 1$). -/
theorem SchedulingNetwork.discountedCost_add_discountedReward (P : SchedulingNetwork V) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (θ : StationaryPolicy P) (x : State P) :
    P.discountedCost α θ.toAdmissible x + P.uniformizationStep * P.discountedReward α θ x =
      P.holdingCostFn x / (1 - α) +
        α * P.uniformizationStep * (∑ i : P.DemandPoint, P.cost i * P.lam i) / (1 - α) ^ 2 := by
  let μ := P.policyTrajMeasure θ.toAdmissible x
  let A := ∑ i : P.DemandPoint, P.cost i * P.lam i; let Δ := P.uniformizationStep
  let c : ℕ → ℝ := fun t ↦ ∫ ω, P.holdingCostFn (ω t) ∂μ
  let r : ℕ → ℝ := fun t ↦ ∫ ω, P.rewardRate (ω t) (θ (ω t)) ∂μ
  have hsub_ne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsum_c := P.summable_discountedCost_stationary hα0.le hα1 θ x
  have hsum_geom := summable_geometric_of_lt_one hα0.le hα1
  have hsum_r := summable_discounted_rewardRate P hα0.le hα1 θ x
  have hV_split : P.discountedCost α θ.toAdmissible x =
      P.holdingCostFn x + ∑' t : ℕ, α ^ (t + 1) * c (t + 1) := by
    rw [P.discountedCost_def, hsum_c.tsum_eq_zero_add]; simp [c, μ, P.integral_eval_zero_stationary]
  have htail : (∑' t : ℕ, α ^ (t + 1) * c (t + 1)) =
      α * P.discountedCost α θ.toAdmissible x + α * Δ * A / (1 - α) -
        (1 - α) * Δ * P.discountedReward α θ x := by
    have hstep : (fun t : ℕ ↦ α ^ (t + 1) * c (t + 1)) =
        fun t : ℕ ↦ α * (α ^ t * c t) + (α * Δ * A) * α ^ t - (α * Δ) * (α ^ t * r t) := by
      funext t; rw [show c (t + 1) = c t + Δ * A - Δ * r t from
        P.integral_holdingCostFn_succ θ x t, pow_succ]; ring
    rw [hstep, (((hsum_c.mul_left α).add (hsum_geom.mul_left (α * Δ * A))).tsum_sub
        (hsum_r.mul_left (α * Δ))),
      (hsum_c.mul_left α).tsum_add (hsum_geom.mul_left (α * Δ * A)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hα0.le hα1, ← P.discountedCost_def]
    have hW_eq : P.discountedReward α θ x = (α / (1 - α)) * ∑' t : ℕ, α ^ t * r t := by
      rw [P.discountedReward_def, ← tsum_mul_left]; refine tsum_congr fun t ↦ ?_
      rw [funext fun ω : ℕ → State P ↦ P.discountedRewardFn_eq_mul_rewardRate α (ω t) (θ (ω t)),
        integral_const_mul]; ring
    dsimp only [r, μ] at hW_eq; rw [hW_eq]; field_simp [hsub_ne]
  have hlin : (1 - α) * (P.discountedCost α θ.toAdmissible x + Δ * P.discountedReward α θ x) =
      P.holdingCostFn x + α * Δ * A / (1 - α) := by linarith [hV_split, htail]
  rw [show P.discountedCost α θ.toAdmissible x + Δ * P.discountedReward α θ x =
    (P.holdingCostFn x + α * Δ * A / (1 - α)) / (1 - α) by
      rw [← hlin, mul_div_cancel_left₀ _ hsub_ne]]
  dsimp [Δ, A]; field_simp [hsub_ne]

/-- Minimizing $\alpha$-discounted cost is equivalent to maximizing $\alpha$-discounted reward. -/
theorem SchedulingNetwork.discountedCost_le_iff_discountedReward_ge (P : SchedulingNetwork V)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ₁ θ₂ : StationaryPolicy P) (x : State P) :
    P.discountedCost α θ₁.toAdmissible x ≤ P.discountedCost α θ₂.toAdmissible x ↔
      P.discountedReward α θ₂ x ≤ P.discountedReward α θ₁ x := by
  have heq := (P.discountedCost_add_discountedReward hα0 hα1 θ₁ x).trans
    (P.discountedCost_add_discountedReward hα0 hα1 θ₂ x).symm
  have hΔ := P.uniformizationStep_pos
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hΔ,
    fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hΔ.le]⟩

/-- Undiscounted reward-rate limit $\lim_{\alpha \to 1^-} (1 - \alpha) w(\mathbf{x}, a) =
r(\mathbf{x}, a)$. -/
theorem SchedulingNetwork.tendsto_one_sub_mul_discountedRewardFn (P : SchedulingNetwork V)
    (x : State P) (a : V) :
    Tendsto (fun α : ℝ ↦ (1 - α) * P.discountedRewardFn α x a)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (P.rewardRate x a)) := by
  have hcongr : (fun α : ℝ ↦ (1 - α) * P.discountedRewardFn α x a) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun α : ℝ ↦ α * P.rewardRate x a := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
    rw [P.discountedRewardFn_eq_mul_rewardRate]; field_simp [(sub_pos.mpr hα).ne']
  have hlim : Tendsto (fun α : ℝ ↦ α * P.rewardRate x a) (𝓝 1) (𝓝 (1 * P.rewardRate x a)) :=
    tendsto_id.mul_const (P.rewardRate x a)
  rw [one_mul] at hlim; exact (hlim.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

end DiscountedEquivalence

section FluidMonotonicity

variable {V : Type*} [Fintype V]

/-- Slope coefficient $b_j > 0$ of $T_{j+1}(\mathbf{x}, s, t) = a_j + b_j t$ ($j < |s|$). -/
noncomputable def SchedulingNetwork.fluidServiceSlope (P : SchedulingNetwork V)
    (s : List P.DemandPoint) : ℕ → ℝ
  | j => if hj : j < s.length then P.lam s[j] *
      (1 + (Finset.range j).attach.sum fun u ↦
        have : u.1 < j := Finset.mem_range.mp u.2
        P.fluidServiceSlope s u.1) / (P.mu s[j] - P.lam s[j]) else 0
termination_by j => j

lemma SchedulingNetwork.fluidServiceSlope_of_lt (P : SchedulingNetwork V) (s : List P.DemandPoint)
    {j : ℕ} (hj : j < s.length) : P.fluidServiceSlope s j = P.lam s[j] *
      (1 + ∑ k ∈ Finset.range j, P.fluidServiceSlope s k) / (P.mu s[j] - P.lam s[j]) := by
  rw [SchedulingNetwork.fluidServiceSlope, dite_eq_left hj]; congr 3
  exact Finset.sum_attach (Finset.range j) (P.fluidServiceSlope s)

lemma SchedulingNetwork.fluidServiceSlope_of_ge (P : SchedulingNetwork V) (s : List P.DemandPoint)
    {j : ℕ} (hj : s.length ≤ j) : P.fluidServiceSlope s j = 0 := by
  rw [SchedulingNetwork.fluidServiceSlope, dite_eq_right (not_lt.mpr hj)]

/-- Affine decomposition $T_{j+1}(\mathbf{x}, s, t) = T_{j+1}(\mathbf{x}, s, 0) + b_j t$. -/
lemma SchedulingNetwork.fluidServiceTime_eq_affine (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) (j : ℕ) :
    P.fluidServiceTime x s t j = P.fluidServiceTime x s 0 j + P.fluidServiceSlope s j * t := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < s.length
    · rw [P.fluidServiceTime_of_lt x s t hj, P.fluidServiceTime_of_lt x s 0 hj,
        P.fluidServiceSlope_of_lt s hj]
      have hsum : ∑ k ∈ Finset.range j, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k) =
          (∑ k ∈ Finset.range j, (P.stepSwitchTime x s k + P.fluidServiceTime x s 0 k)) +
            (∑ k ∈ Finset.range j, P.fluidServiceSlope s k) * t := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]; ring
      rw [hsum, zero_add]; ring
    · rw [P.fluidServiceTime_of_ge x s t (not_lt.mp hj),
        P.fluidServiceTime_of_ge x s 0 (not_lt.mp hj),
        P.fluidServiceSlope_of_ge s (not_lt.mp hj)]; ring

lemma SchedulingNetwork.fluidServiceSlope_pos (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (s : List P.DemandPoint) {j : ℕ}
    (hj : j < s.length) : 0 < P.fluidServiceSlope s j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [P.fluidServiceSlope_of_lt s hj]
    have hsum : 0 ≤ ∑ k ∈ Finset.range j, P.fluidServiceSlope s k := Finset.sum_nonneg fun k hk ↦
      (ih k (Finset.mem_range.mp hk) (lt_trans (Finset.mem_range.mp hk) hj)).le
    exact div_pos (mul_pos (P.lam_pos s[j]) (by linarith)) (sub_pos.mpr (hsub s[j]))

lemma SchedulingNetwork.fluidServiceTime_nonneg (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ P.fluidServiceTime x s t j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < s.length
    · rw [P.fluidServiceTime_of_lt x s t hj]
      have hsum : 0 ≤ ∑ k ∈ Finset.range j, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k) :=
        Finset.sum_nonneg fun k hk ↦
          add_nonneg (P.stepSwitchTime_nonneg x s k) (ih k (Finset.mem_range.mp hk))
      exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (P.lam_pos s[j]).le
        (add_nonneg (add_nonneg ht hsum) (P.stepSwitchTime_nonneg x s j))))
        (sub_pos.mpr (hsub s[j])).le
    · rw [P.fluidServiceTime_of_ge x s t (not_lt.mp hj)]

lemma SchedulingNetwork.fluidReward_nonneg (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ P.fluidReward x s t j := by
  by_cases hj : j < s.length
  · rw [P.fluidReward_of_lt x s t hj]
    exact mul_nonneg (mul_nonneg (P.cost_pos s[j]).le (P.mu_pos s[j]).le)
      (P.fluidServiceTime_nonneg hsub x s ht j)
  · rw [P.fluidReward_of_ge x s t (not_lt.mp hj)]

private lemma dist_pos_of_ne (P : SchedulingNetwork V) {u w : V} (hne : u ≠ w) :
    0 < P.graph.dist u w := by
  obtain ⟨p, hp⟩ := P.connected.exists_walk_length_eq_dist u w
  cases p with | nil => exact absurd rfl hne | cons _ _ => simp only [Walk.length_cons] at hp; omega

private lemma exists_fluidServiceTime_pos (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {t : ℝ} (ht : 0 ≤ t) : ∃ k₀ < s.length, 0 < P.fluidServiceTime x s t k₀ := by
  have hex : ∃ k₀, ∃ _ : k₀ < s.length, 0 < P.stepSwitchTime x s k₀ := by
    rcases hvalid with ⟨hs1, hhead⟩ | ⟨hs2, hnodup⟩
    · refine ⟨0, hs1, ?_⟩; rw [P.stepSwitchTime_of_lt x s hs1, seqPrevNode_zero]
      have hhead0 : s.head? = some s[0] := by cases s with | nil => simp at hs1 | cons _ _ => rfl
      exact div_pos (Nat.cast_pos.mpr (dist_pos_of_ne P (hhead s[0] hhead0).symm)) P.switchRate_pos
    · refine ⟨1, hs2, ?_⟩
      rw [P.stepSwitchTime_of_lt x s hs2, seqPrevNode_succ_of_lt P x s (by omega)]
      have hne : (s[0] : V) ≠ (s[1] : V) := fun h ↦
        absurd ((List.Nodup.getElem_inj_iff hnodup).mp (Subtype.ext h)) (by omega)
      exact div_pos (Nat.cast_pos.mpr (dist_pos_of_ne P hne)) P.switchRate_pos
  rcases hex with ⟨k₀, hk₀, hsw_pos⟩; refine ⟨k₀, hk₀, ?_⟩
  rw [P.fluidServiceTime_of_lt x s t hk₀]
  have hsum : 0 ≤ ∑ k ∈ Finset.range k₀, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k) :=
    Finset.sum_nonneg fun k _ ↦
      add_nonneg (P.stepSwitchTime_nonneg x s k) (P.fluidServiceTime_nonneg hsub x s ht k)
  have hq : 0 ≤ (x.queue s[k₀] : ℝ) := Nat.cast_nonneg _; have hlam := P.lam_pos s[k₀]
  exact div_pos (by nlinarith) (sub_pos.mpr (hsub s[k₀]))

/-- Strict positivity of cumulative fluid service time under `hvalid` for all $t \ge 0$. -/
theorem SchedulingNetwork.sum_fluidServiceTime_pos (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {t : ℝ} (ht : 0 ≤ t) : 0 < ∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k := by
  obtain ⟨k₀, hk₀, hpos⟩ := exists_fluidServiceTime_pos P hsub x s hvalid ht
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun k _ ↦ P.fluidServiceTime_nonneg hsub x s ht k) (Finset.mem_range.mpr hk₀))

/-- Strict positivity of cumulative fluid reward under `hvalid` for all $t \ge 0$. -/
theorem SchedulingNetwork.sum_fluidReward_pos (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {t : ℝ} (ht : 0 ≤ t) : 0 < ∑ k ∈ Finset.range s.length, P.fluidReward x s t k := by
  obtain ⟨k₀, hk₀, hpos⟩ := exists_fluidServiceTime_pos P hsub x s hvalid ht
  have hRk : 0 < P.fluidReward x s t k₀ := by
    rw [P.fluidReward_of_lt x s t hk₀]; exact mul_pos (mul_pos (P.cost_pos _) (P.mu_pos _)) hpos
  exact lt_of_lt_of_le hRk (Finset.single_le_sum (fun j _ ↦ P.fluidReward_nonneg hsub x s ht j)
    (Finset.mem_range.mpr hk₀))

/-- Strict positivity of `seqTotalTime` under `hvalid` for all $t \ge 0$. -/
theorem SchedulingNetwork.seqTotalTime_pos (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {t : ℝ} (ht : 0 ≤ t) : 0 < P.seqTotalTime x s t := by
  rw [P.seqTotalTime_def, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range s.length) ↦ P.stepSwitchTime_nonneg x s k,
    P.sum_fluidServiceTime_pos hsub x s hvalid ht]

/-- Slope coefficient $B_1$ of cumulative fluid reward $\sum_{k < |s|} R_k(\mathbf{x}, s, t)$. -/
noncomputable def SchedulingNetwork.seqRewardSlope (P : SchedulingNetwork V)
    (s : List P.DemandPoint) : ℝ :=
  (Finset.range s.length).attach.sum fun u ↦
    have : u.1 < s.length := Finset.mem_range.mp u.2
    P.cost s[u.1] * P.mu s[u.1] * P.fluidServiceSlope s u.1

/-- Slope coefficient $D_1 = \sum_{k < |s|} b_k$ of cumulative fluid service time. -/
noncomputable def SchedulingNetwork.seqServiceSlope (P : SchedulingNetwork V)
    (s : List P.DemandPoint) : ℝ := ∑ k ∈ Finset.range s.length, P.fluidServiceSlope s k

lemma SchedulingNetwork.sum_fluidReward_eq_affine (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ∑ k ∈ Finset.range s.length, P.fluidReward x s t k =
      (∑ k ∈ Finset.range s.length, P.fluidReward x s 0 k) + P.seqRewardSlope s * t := by
  unfold SchedulingNetwork.seqRewardSlope
  rw [Finset.sum_mul, ← Finset.sum_attach (Finset.range s.length) (P.fluidReward x s t),
    ← Finset.sum_attach (Finset.range s.length) (P.fluidReward x s 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; have hu := Finset.mem_range.mp u.2
  rw [P.fluidReward_of_lt x s t hu, P.fluidReward_of_lt x s 0 hu,
    P.fluidServiceTime_eq_affine x s t u.1]; ring

lemma SchedulingNetwork.sum_fluidServiceTime_eq_affine (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k =
      (∑ k ∈ Finset.range s.length, P.fluidServiceTime x s 0 k) + P.seqServiceSlope s * t := by
  unfold SchedulingNetwork.seqServiceSlope; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ P.fluidServiceTime_eq_affine x s t k

lemma SchedulingNetwork.seqTotalTime_eq_affine (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) :
    P.seqTotalTime x s t = P.seqTotalTime x s 0 + (1 + P.seqServiceSlope s) * t := by
  rw [P.seqTotalTime_def, P.seqTotalTime_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
    P.sum_fluidServiceTime_eq_affine]; ring

/-- Fractional-linear representation $\psi(\mathbf{x}, s, t) = (A_1 + B_1 t) / (A_2 + B_2 t)$. -/
theorem SchedulingNetwork.seqAvgReward_eq_fracLinear (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : P.seqAvgReward x s t =
      ((∑ k ∈ Finset.range s.length, P.fluidReward x s 0 k) + P.seqRewardSlope s * t) /
        (P.seqTotalTime x s 0 + (1 + P.seqServiceSlope s) * t) := by
  rw [P.seqAvgReward_def, ← P.seqTotalTime_def, P.sum_fluidReward_eq_affine,
    P.seqTotalTime_eq_affine]

/-- Fractional-linear representation $\xi(\mathbf{x}, s, t) = (C_1 + D_1 t) / (A_2 + B_2 t)$. -/
theorem SchedulingNetwork.seqWorkProp_eq_fracLinear (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : P.seqWorkProp x s t =
      ((∑ k ∈ Finset.range s.length, P.fluidServiceTime x s 0 k) + P.seqServiceSlope s * t) /
        (P.seqTotalTime x s 0 + (1 + P.seqServiceSlope s) * t) := by
  rw [P.seqWorkProp_def, ← P.seqTotalTime_def, P.sum_fluidServiceTime_eq_affine,
    P.seqTotalTime_eq_affine]

private lemma hasDerivAt_fracLinear (p q a b t : ℝ) (hd : a + b * t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (p + q * u) / (a + b * u)) ((q * a - p * b) / (a + b * t) ^ 2) t := by
  have hnum : HasDerivAt (fun u : ℝ ↦ p + q * u) q t := by
    simpa using HasDerivAt.const_add p (HasDerivAt.const_mul q (hasDerivAt_id' t))
  have hden : HasDerivAt (fun u : ℝ ↦ a + b * u) b t := by
    simpa using HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id' t))
  convert hnum.div hden hd using 1; ring

private lemma fracLinear_sub_fracLinear {p q a b t₁ t₂ : ℝ} (h₁ : a + b * t₁ ≠ 0)
    (h₂ : a + b * t₂ ≠ 0) : (p + q * t₂) / (a + b * t₂) - (p + q * t₁) / (a + b * t₁) =
      (q * a - p * b) * (t₂ - t₁) / ((a + b * t₁) * (a + b * t₂)) := by
  rw [div_sub_div _ _ h₂ h₁, div_eq_div_iff (mul_ne_zero h₂ h₁) (mul_ne_zero h₁ h₂)]; ring

private lemma monotoneOn_or_antitoneOn_fracLinear (p q a b : ℝ) {S : Set ℝ}
    (hpos : ∀ t ∈ S, 0 < a + b * t) : MonotoneOn (fun t ↦ (p + q * t) / (a + b * t)) S ∨
      AntitoneOn (fun t ↦ (p + q * t) / (a + b * t)) S := by
  rcases le_total 0 (q * a - p * b) with hge | hle
  · refine Or.inl fun t₁ ht₁ t₂ ht₂ hle_t ↦ ?_
    have hdiff := fracLinear_sub_fracLinear (p := p) (q := q) (hpos t₁ ht₁).ne' (hpos t₂ ht₂).ne'
    linarith [div_nonneg (mul_nonneg hge (sub_nonneg.mpr hle_t))
      (mul_nonneg (hpos t₁ ht₁).le (hpos t₂ ht₂).le)]
  · refine Or.inr fun t₁ ht₁ t₂ ht₂ hle_t ↦ ?_
    have hdiff := fracLinear_sub_fracLinear (p := p) (q := q) (hpos t₁ ht₁).ne' (hpos t₂ ht₂).ne'
    linarith [div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr hle_t))
      (mul_nonneg (hpos t₁ ht₁).le (hpos t₂ ht₂).le)]

/-- Exact `HasDerivAt` formula for $\psi(\mathbf{x}, s, \cdot)$ when `seqTotalTime x s t ≠ 0`. -/
theorem SchedulingNetwork.hasDerivAt_seqAvgReward (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) {t : ℝ} (hd : P.seqTotalTime x s t ≠ 0) :
    HasDerivAt (P.seqAvgReward x s) ((P.seqRewardSlope s * P.seqTotalTime x s 0 -
      (∑ k ∈ Finset.range s.length, P.fluidReward x s 0 k) * (1 + P.seqServiceSlope s)) /
        (P.seqTotalTime x s t) ^ 2) t := by
  have hd' : P.seqTotalTime x s 0 + (1 + P.seqServiceSlope s) * t ≠ 0 := by
    rwa [← P.seqTotalTime_eq_affine]
  rw [funext (P.seqAvgReward_eq_fracLinear x s), P.seqTotalTime_eq_affine x s t]
  exact hasDerivAt_fracLinear _ _ _ _ t hd'

/-- Exact derivative formula for $\psi(\mathbf{x}, s, t)$ whenever `seqTotalTime x s t ≠ 0`. -/
theorem SchedulingNetwork.deriv_seqAvgReward_eq (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) {t : ℝ} (hd : P.seqTotalTime x s t ≠ 0) :
    deriv (P.seqAvgReward x s) t = (P.seqRewardSlope s * P.seqTotalTime x s 0 -
      (∑ k ∈ Finset.range s.length, P.fluidReward x s 0 k) * (1 + P.seqServiceSlope s)) /
        (P.seqTotalTime x s t) ^ 2 := (P.hasDerivAt_seqAvgReward x s hd).deriv

lemma SchedulingNetwork.seqAvgReward_sub_seqAvgReward (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) {t₁ t₂ : ℝ} (h₁ : P.seqTotalTime x s t₁ ≠ 0)
    (h₂ : P.seqTotalTime x s t₂ ≠ 0) :
    P.seqAvgReward x s t₂ - P.seqAvgReward x s t₁ =
      (P.seqRewardSlope s * P.seqTotalTime x s 0 -
        (∑ k ∈ Finset.range s.length, P.fluidReward x s 0 k) * (1 + P.seqServiceSlope s)) *
          (t₂ - t₁) / (P.seqTotalTime x s t₁ * P.seqTotalTime x s t₂) := by
  rw [P.seqAvgReward_eq_fracLinear x s t₂, P.seqAvgReward_eq_fracLinear x s t₁,
    P.seqTotalTime_eq_affine x s t₁, P.seqTotalTime_eq_affine x s t₂]
  exact fracLinear_sub_fracLinear (by rwa [← P.seqTotalTime_eq_affine])
    (by rwa [← P.seqTotalTime_eq_affine])

/-- Idle-time monotonicity of $\psi(\mathbf{x}, s, t)$ on $[0, \infty)$ under `hvalid`. -/
theorem SchedulingNetwork.sec3_lem (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup)) :
    MonotoneOn (P.seqAvgReward x s) (Set.Ici 0) ∨ AntitoneOn (P.seqAvgReward x s) (Set.Ici 0) := by
  rw [funext (P.seqAvgReward_eq_fracLinear x s)]
  exact monotoneOn_or_antitoneOn_fracLinear _ _ _ _ fun t ht ↦ by
    rw [← P.seqTotalTime_eq_affine]; exact P.seqTotalTime_pos hsub x s hvalid ht

/-- Idle-time monotonicity of $\xi(\mathbf{x}, s, t)$ on $[0, \infty)$ under `hvalid`. -/
theorem SchedulingNetwork.seqWorkProp_monotoneOn_or_antitoneOn (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup)) :
    MonotoneOn (P.seqWorkProp x s) (Set.Ici 0) ∨ AntitoneOn (P.seqWorkProp x s) (Set.Ici 0) := by
  rw [funext (P.seqWorkProp_eq_fracLinear x s)]
  exact monotoneOn_or_antitoneOn_fracLinear _ _ _ _ fun t ht ↦ by
    rw [← P.seqTotalTime_eq_affine]; exact P.seqTotalTime_pos hsub x s hvalid ht

private lemma deriv_seqAvgReward_zero_eq_mul_diff (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {ε : ℝ} (hε : 0 < ε) : deriv (P.seqAvgReward x s) 0 =
      (P.seqAvgReward x s ε - P.seqAvgReward x s 0) *
        (P.seqTotalTime x s ε / (ε * P.seqTotalTime x s 0)) := by
  have h0 := (P.seqTotalTime_pos hsub x s hvalid le_rfl).ne'
  have hε_ne := (P.seqTotalTime_pos hsub x s hvalid hε.le).ne'
  rw [P.deriv_seqAvgReward_eq x s h0, P.seqAvgReward_sub_seqAvgReward x s h0 hε_ne]
  field_simp [h0, hε_ne, hε.ne']; ring

/-- Constant sign of $\partial_t \psi(\mathbf{x}, s, t)$ across all $t \ge 0$ under `hvalid`. -/
theorem SchedulingNetwork.deriv_seqAvgReward_nonpos_iff_zero (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {t : ℝ} (ht : 0 ≤ t) : deriv (P.seqAvgReward x s) t ≤ 0 ↔ deriv (P.seqAvgReward x s) 0 ≤ 0 := by
  have h0 := P.seqTotalTime_pos hsub x s hvalid le_rfl
  have ht_pos := P.seqTotalTime_pos hsub x s hvalid ht
  have hrel : deriv (P.seqAvgReward x s) t =
      deriv (P.seqAvgReward x s) 0 * (P.seqTotalTime x s 0 / P.seqTotalTime x s t) ^ 2 := by
    rw [P.deriv_seqAvgReward_eq x s ht_pos.ne', P.deriv_seqAvgReward_eq x s h0.ne']
    field_simp [h0.ne', ht_pos.ne']
  have hfac := sq_pos_of_pos (div_pos h0 ht_pos); rw [hrel, mul_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1), fun h ↦ Or.inr ⟨h, hfac.le⟩⟩

/-- Finite-difference derivative test ($\le 0$) for $\psi(\mathbf{x}, s, \cdot)$ at $t = 0$. -/
theorem SchedulingNetwork.deriv_seqAvgReward_zero_nonpos_iff (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {ε : ℝ} (hε : 0 < ε) :
    deriv (P.seqAvgReward x s) 0 ≤ 0 ↔ P.seqAvgReward x s ε ≤ P.seqAvgReward x s 0 := by
  rw [deriv_seqAvgReward_zero_eq_mul_diff P hsub x s hvalid hε, mul_nonpos_iff, sub_nonpos]
  have hfac := div_pos (P.seqTotalTime_pos hsub x s hvalid hε.le)
    (mul_pos hε (P.seqTotalTime_pos hsub x s hvalid le_rfl))
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1), fun h ↦ Or.inr ⟨h, hfac.le⟩⟩

/-- Strict finite-difference derivative test ($< 0$) for $\psi(\mathbf{x}, s, \cdot)$ at $0$. -/
theorem SchedulingNetwork.deriv_seqAvgReward_zero_neg_iff (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {ε : ℝ} (hε : 0 < ε) :
    deriv (P.seqAvgReward x s) 0 < 0 ↔ P.seqAvgReward x s ε < P.seqAvgReward x s 0 := by
  rw [deriv_seqAvgReward_zero_eq_mul_diff P hsub x s hvalid hε, mul_neg_iff, sub_neg]
  have hfac := div_pos (P.seqTotalTime_pos hsub x s hvalid hε.le)
    (mul_pos hε (P.seqTotalTime_pos hsub x s hvalid le_rfl))
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1), fun h ↦ Or.inr ⟨h, hfac⟩⟩

/-- Equality finite-difference derivative test ($= 0$) for $\psi(\mathbf{x}, s, \cdot)$ at $0$. -/
theorem SchedulingNetwork.deriv_seqAvgReward_zero_eq_zero_iff (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hvalid : (1 ≤ s.length ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc) ∨ (2 ≤ s.length ∧ s.Nodup))
    {ε : ℝ} (hε : 0 < ε) :
    deriv (P.seqAvgReward x s) 0 = 0 ↔ P.seqAvgReward x s ε = P.seqAvgReward x s 0 := by
  rw [deriv_seqAvgReward_zero_eq_mul_diff P hsub x s hvalid hε, mul_eq_zero,
    or_iff_left (div_pos (P.seqTotalTime_pos hsub x s hvalid hε.le)
      (mul_pos hε (P.seqTotalTime_pos hsub x s hvalid le_rfl))).ne', sub_eq_zero]

/-- Closed-form single-stop work proportion $\xi(\mathbf{x}, (j), t)$. -/
theorem SchedulingNetwork.seqWorkProp_singleton_eq (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (j : P.DemandPoint) (t : ℝ) :
    P.seqWorkProp x [j] t =
      ((x.queue j : ℝ) + P.lam j * (t + (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate)) /
        ((x.queue j : ℝ) + P.mu j * (t + (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate)) := by
  have h0 : 0 < ([j] : List P.DemandPoint).length := by simp
  have hsub_ne : P.mu j - P.lam j ≠ 0 := (sub_pos.mpr (hsub j)).ne'
  rw [P.seqWorkProp_def]; simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton]
  rw [P.fluidServiceTime_of_lt x [j] t h0, P.stepSwitchTime_of_lt x [j] h0, seqPrevNode_zero]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, List.getElem_singleton]
  let d := (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate
  have hden : t + (d + ((x.queue j : ℝ) + P.lam j * (t + d)) / (P.mu j - P.lam j)) =
      ((x.queue j : ℝ) + P.mu j * (t + d)) / (P.mu j - P.lam j) := by field_simp [hsub_ne]; ring
  change (((x.queue j : ℝ) + P.lam j * (t + d)) / (P.mu j - P.lam j)) /
      (t + (d + ((x.queue j : ℝ) + P.lam j * (t + d)) / (P.mu j - P.lam j))) = _
  rw [hden, div_div_div_cancel_right₀ hsub_ne]

/-- Closed-form single-stop average reward index $\psi(\mathbf{x}, (j), t)$. -/
theorem SchedulingNetwork.seqAvgReward_singleton_eq (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (j : P.DemandPoint) (t : ℝ) :
    P.seqAvgReward x [j] t = P.cost j * P.mu j *
      (((x.queue j : ℝ) + P.lam j * (t + (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate)) /
        ((x.queue j : ℝ) + P.mu j * (t + (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate))) := by
  have h0 : 0 < ([j] : List P.DemandPoint).length := by simp
  rw [P.seqAvgReward_def, ← P.seqWorkProp_singleton_eq hsub x j t, P.seqWorkProp_def]
  simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton]
  rw [P.fluidReward_of_lt x [j] t h0]; simp only [List.getElem_singleton, mul_div_assoc]

/-- Closed-form derivative $\partial_t \psi(\mathbf{x}, (j), t)$ for $j \neq v(\mathbf{x})$. -/
theorem SchedulingNetwork.deriv_seqAvgReward_singleton (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) {j : P.DemandPoint}
    (hne : (j : V) ≠ x.loc) {t : ℝ} (ht : 0 ≤ t) :
    deriv (P.seqAvgReward x [j]) t = -P.cost j * P.mu j * ((x.queue j : ℝ) * (P.mu j - P.lam j) /
      ((x.queue j : ℝ) + P.mu j * (t + (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate)) ^ 2) := by
  let d := (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate
  have hd_pos : 0 < d := div_pos (Nat.cast_pos.mpr (dist_pos_of_ne P hne.symm)) P.switchRate_pos
  have hden_pos : 0 < (x.queue j : ℝ) + P.mu j * (t + d) :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (P.mu_pos j) (by linarith))
  have hfun : P.seqAvgReward x [j] = fun u ↦
      (P.cost j * P.mu j * ((x.queue j : ℝ) + P.lam j * d) + (P.cost j * P.mu j * P.lam j) * u) /
        (((x.queue j : ℝ) + P.mu j * d) + P.mu j * u) := by
    funext u; rw [P.seqAvgReward_singleton_eq hsub x j u]; dsimp [d]; ring
  have hd_eq : ((x.queue j : ℝ) + P.mu j * d) + P.mu j * t =
      (x.queue j : ℝ) + P.mu j * (t + d) := by ring
  rw [hfun, (hasDerivAt_fracLinear _ _ _ _ t (hd_eq ▸ hden_pos.ne')).deriv, hd_eq]; dsimp [d]; ring

/-- Non-positivity $\partial_t \psi(\mathbf{x}, (j), t) \le 0$ for $j \neq v(\mathbf{x})$. -/
theorem SchedulingNetwork.deriv_seqAvgReward_singleton_nonpos (P : SchedulingNetwork V)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) {j : P.DemandPoint}
    (hne : (j : V) ≠ x.loc) {t : ℝ} (ht : 0 ≤ t) :
    deriv (P.seqAvgReward x [j]) t ≤ 0 := by
  rw [P.deriv_seqAvgReward_singleton hsub x hne ht]
  have hcm : 0 ≤ P.cost j * P.mu j := mul_nonneg (P.cost_pos j).le (P.mu_pos j).le
  have hfrac : 0 ≤ (x.queue j : ℝ) * (P.mu j - P.lam j) /
      ((x.queue j : ℝ) + P.mu j * (t + (P.graph.dist x.loc (j : V) : ℝ) / P.switchRate)) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (hsub j)).le) (sq_nonneg _)
  linarith [mul_nonneg hcm hfrac]

end FluidMonotonicity

section HeuristicSpecializations

variable {V : Type*} [Fintype V]

/-- At $K = 1$, $\phi_1(\mathbf{x}, (j), 0)$ at $v = i \in D$ equals `dvoReturnIndex x i j`. -/
theorem SchedulingNetwork.prefixAvgReward_singleton_eq_dvoReturnIndex
    (P : SchedulingNetwork V) (hsub : ∀ k : P.DemandPoint, P.lam k < P.mu k) (x : State P)
    {i j : P.DemandPoint} (hloc : x.loc = (i : V)) :
    P.prefixAvgReward x [j] 0 0 = P.dvoReturnIndex x i j := by
  have h0 : 0 < ([j] : List P.DemandPoint).length := by simp
  have hsub_ne : P.mu j - P.lam j ≠ 0 := (sub_pos.mpr (hsub j)).ne'
  rw [P.prefixAvgReward_of_lt x [j] 0 h0, P.dvoReturnIndex_def]
  simp only [Finset.range_one, Finset.sum_singleton, zero_add]
  rw [P.fluidReward_of_lt x [j] 0 h0, P.fluidServiceTime_of_lt x [j] 0 h0,
    P.stepSwitchTime_of_lt x [j] h0, seqPrevNode_zero]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, List.getElem_singleton, hloc]
  let d₁ := (P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate
  let d₂ := (P.graph.dist (j : V) (i : V) : ℝ) / P.switchRate
  have hden : d₁ + ((x.queue j : ℝ) + P.lam j * d₁) / (P.mu j - P.lam j) + d₂ =
      ((x.queue j : ℝ) + P.mu j * d₁ + (P.mu j - P.lam j) * d₂) / (P.mu j - P.lam j) := by
    field_simp [hsub_ne]; ring
  change P.cost j * P.mu j * (((x.queue j : ℝ) + P.lam j * d₁) / (P.mu j - P.lam j)) /
      (d₁ + ((x.queue j : ℝ) + P.lam j * d₁) / (P.mu j - P.lam j) + d₂) = _
  rw [hden, mul_div_assoc, div_div_div_cancel_right₀ hsub_ne]

/-- At $K = 1$, $\psi(\mathbf{x}, (j), 0)$ at $v = i \in D$ equals `dvoOneWayIndex x i j`. -/
theorem SchedulingNetwork.seqAvgReward_singleton_zero_eq_dvoOneWayIndex
    (P : SchedulingNetwork V) (hsub : ∀ k : P.DemandPoint, P.lam k < P.mu k) (x : State P)
    {i j : P.DemandPoint} (hloc : x.loc = (i : V)) :
    P.seqAvgReward x [j] 0 = P.dvoOneWayIndex x i j := by
  rw [P.seqAvgReward_singleton_eq hsub x j 0, P.dvoOneWayIndex_def, hloc, zero_add]

private lemma fluidServiceTime_singleton_pos (P : SchedulingNetwork V)
    (hsub : ∀ k : P.DemandPoint, P.lam k < P.mu k) (x : State P) {j : P.DemandPoint}
    (hne : (j : V) ≠ x.loc) : 0 < P.fluidServiceTime x [j] 0 0 := by
  simpa using P.sum_fluidServiceTime_pos hsub x [j]
    (Or.inl ⟨by simp, fun u hu ↦ by injection hu with hu'; exact hu' ▸ hne⟩) le_rfl

/-- Single-stop eligibility threshold $\beta_1(\mathbf{x}, (j), 0)$ for $j \neq i$ at $v = i$. -/
theorem SchedulingNetwork.betaThreshold_singleton_zero (P : SchedulingNetwork V)
    (hsub : ∀ k : P.DemandPoint, P.lam k < P.mu k) (x : State P)
    {i j : P.DemandPoint} (hloc : x.loc = (i : V)) (hne : j ≠ i) :
    P.betaThreshold x (hloc ▸ i.2) [j] 0 0 =
      P.cost j * P.mu j * P.trafficIntensity + P.cost i * P.mu i * (1 - P.trafficIntensity) := by
  have h0 : 0 < ([j] : List P.DemandPoint).length := by simp
  have hneV : (j : V) ≠ x.loc := by rw [hloc]; exact fun h ↦ hne (Subtype.ext h)
  rw [P.betaThreshold_of_notMem x (hloc ▸ i.2) [j] 0 h0
    (fun _ hu ↦ (List.mem_singleton.mp hu) ▸ hneV)]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton]
  rw [P.fluidReward_of_lt x [j] 0 h0]; simp only [List.getElem_singleton]
  rw [mul_div_cancel_right₀ _ (fluidServiceTime_singleton_pos P hsub x hneV).ne',
    show (⟨x.loc, hloc ▸ i.2⟩ : P.DemandPoint) = i from Subtype.ext hloc]

private lemma card_demandPoint (P : SchedulingNetwork V) :
    Fintype.card P.DemandPoint = P.numDemandPoints := by
  rw [P.numDemandPoints_def, Fintype.card_coe]

/-- Stabilization of candidate sequence pools when $K \ge d = |D|$. -/
theorem SchedulingNetwork.candidateSeqs_eq_of_numDemandPoints_le (P : SchedulingNetwork V)
    {K : ℕ} (hK : P.numDemandPoints ≤ K) (x : State P) :
    P.candidateSeqs K x = P.candidateSeqs P.numDemandPoints x := by
  ext s; rw [P.mem_candidateSeqs_iff, P.mem_candidateSeqs_iff]
  exact ⟨fun ⟨h1, _, hnd, hh⟩ ↦ ⟨h1, card_demandPoint P ▸ hnd.length_le_card, hnd, hh⟩,
    fun ⟨h1, hd, hnd, hh⟩ ↦ ⟨h1, le_trans hd hK, hnd, hh⟩⟩

/-- Stabilization of the $K$-stop policy for all $K \ge d$. -/
theorem SchedulingNetwork.kStopPolicy_eq_of_numDemandPoints_le [LinearOrder V]
    (P : SchedulingNetwork V) {K : ℕ} (hK : P.numDemandPoints ≤ K) :
    P.kStopPolicy K = P.kStopPolicy P.numDemandPoints := by
  ext x; rw [P.kStopPolicy_apply, P.kStopPolicy_apply, P.candidateSeqs_eq_of_numDemandPoints_le hK]

/-- Set of non-empty distinct-element sequences of length at most $K$ over $\mathcal{L}$. -/
noncomputable def nodupSeqsOfFinset {α : Type*} [DecidableEq α] (K : ℕ) (ℒ : Finset α) :
    Finset (List α) :=
  (Finset.Icc 1 K).biUnion fun m ↦
    (Finset.univ : Finset (Fin m ↪ ℒ)).image fun e ↦ List.ofFn fun k ↦ (e k).1

@[simp]
lemma mem_nodupSeqsOfFinset_iff {α : Type*} [DecidableEq α] {K : ℕ} {ℒ : Finset α} {s : List α} :
    s ∈ nodupSeqsOfFinset K ℒ ↔ 1 ≤ s.length ∧ s.length ≤ K ∧ s.Nodup ∧ ∀ a ∈ s, a ∈ ℒ := by
  unfold nodupSeqsOfFinset
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨hs1, hsK, hnodup, hmem⟩ ↦ ⟨s.length, ⟨hs1, hsK⟩,
    ⟨fun k ↦ ⟨s[k.1], hmem _ (List.getElem_mem _)⟩, fun i j h ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (congr_arg Subtype.val h))⟩,
    List.ofFn_getElem⟩⟩
  rintro ⟨m, ⟨hm1, hmK⟩, e, rfl⟩
  refine ⟨by simpa using hm1, by simpa using hmK,
    List.nodup_ofFn.mpr fun _ _ h ↦ e.injective (Subtype.ext h), fun a ha ↦ ?_⟩
  rcases List.mem_ofFn.mp ha with ⟨k, rfl⟩; exact (e k).2

/-- Combinatorial count of non-empty distinct-element sequences of length $\le K$ in
$\mathcal{L}$. -/
theorem card_nodupSeqsOfFinset {α : Type*} [DecidableEq α] (K : ℕ) (ℒ : Finset α) :
    (nodupSeqsOfFinset K ℒ).card = ∑ m ∈ Finset.Icc 1 K, ℒ.card.descFactorial m := by
  unfold nodupSeqsOfFinset; rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinj : Function.Injective (fun e : Fin m ↪ ℒ ↦ List.ofFn fun k ↦ (e k).1) :=
      fun e₁ e₂ h ↦ by ext k; exact congr_fun (List.ofFn_inj.mp h) k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_coe]
  · intro m₁ _ m₂ _ hne; refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rcases Finset.mem_image.mp hs₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨_, _, heq⟩
    exact hne (by simpa only [List.length_ofFn] using (congr_arg List.length heq).symm)

/-- Factorial quotient form $\sum_{m=1}^K L! / (L - m)!$ when $K \le |\mathcal{L}|$. -/
theorem card_nodupSeqsOfFinset_eq_div_factorial {α : Type*} [DecidableEq α] {K : ℕ}
    {ℒ : Finset α} (hK : K ≤ ℒ.card) :
    (nodupSeqsOfFinset K ℒ).card =
      ∑ m ∈ Finset.Icc 1 K, ℒ.card.factorial / (ℒ.card - m).factorial := by
  rw [card_nodupSeqsOfFinset]
  exact Finset.sum_congr rfl fun m hm ↦
    Nat.descFactorial_eq_div (le_trans (Finset.mem_Icc.mp hm).2 hK)

/-- Filtered $(K \text{ from } L)$-stop candidate pool count at an intermediate stage. -/
theorem SchedulingNetwork.card_candidateSeqs_filter_of_mem_intermediateStages [DecidableEq V]
    (P : SchedulingNetwork V) (K : ℕ) {x : State P} (hx : x.loc ∈ P.intermediateStages)
    (ℒ : Finset P.DemandPoint) :
    ((P.candidateSeqs K x).filter fun s ↦ ∀ j ∈ s, j ∈ ℒ).card =
      ∑ m ∈ Finset.Icc 1 K, ℒ.card.descFactorial m := by
  have heq : ((P.candidateSeqs K x).filter fun s ↦ ∀ j ∈ s, j ∈ ℒ) = nodupSeqsOfFinset K ℒ := by
    ext s; rw [Finset.mem_filter, P.mem_candidateSeqs_iff, mem_nodupSeqsOfFinset_iff]
    have hxD := P.mem_intermediateStages_iff.mp hx
    exact ⟨fun ⟨⟨h1, hK, hnd, _⟩, hL⟩ ↦ ⟨h1, hK, hnd, hL⟩,
      fun ⟨h1, hK, hnd, hL⟩ ↦ ⟨⟨h1, hK, hnd, fun i _ heq ↦ hxD (heq ▸ i.2)⟩, hL⟩⟩
  rw [heq, card_nodupSeqsOfFinset]

/-- At $L = d = |D|$, the impartial subset $\mathcal{L}$ contains all demand points. -/
theorem SchedulingNetwork.impartialTopL_numDemandPoints [LinearOrder V]
    (P : SchedulingNetwork V) (x : State P) :
    P.impartialTopL P.numDemandPoints x = Finset.univ := by
  rw [P.impartialTopL_def]
  have hcard_univ : (Finset.univ : Finset P.DemandPoint).card = P.numDemandPoints := by
    rw [Finset.card_univ, card_demandPoint]
  have hcard : (P.selectTopFromCluster x Finset.univ P.numDemandPoints).card =
      (Finset.univ : Finset P.DemandPoint).card := by
    rw [hcard_univ]; exact P.card_selectTopFromCluster x Finset.univ (hcard_univ ▸ le_rfl)
  exact Finset.eq_of_subset_of_card_le (P.selectTopFromCluster_subset x Finset.univ _) hcard.ge

/-- At $L = d = |D|$, the stratified subset $\mathcal{L}$ contains all demand points. -/
theorem SchedulingNetwork.stratifiedTopL_numDemandPoints [LinearOrder V]
    (P : SchedulingNetwork V) (C : DemandClustering P P.numDemandPoints) (x : State P) :
    P.stratifiedTopL C x = Finset.univ := by
  have hunion : (Finset.univ : Finset (Fin C.numClusters)).biUnion C.cluster = Finset.univ := by
    ext j; simp [C.cover_univ j]
  have hdisj :
      ((Finset.univ : Finset (Fin C.numClusters)) : Set (Fin C.numClusters)).PairwiseDisjoint
        C.cluster := fun _ _ _ _ hne ↦ C.pairwiseDisjoint hne
  have hsum_card : ∑ c : Fin C.numClusters, (C.cluster c).card = P.numDemandPoints := by
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, card_demandPoint]
  have hquota_eq : ∀ c : Fin C.numClusters, C.quota c = (C.cluster c).card :=
    fun c ↦ (Finset.sum_eq_sum_iff_of_le fun c' _ ↦ C.quota_le_card c').mp
      (C.sum_quota.trans hsum_card.symm) c (Finset.mem_univ c)
  rw [P.stratifiedTopL_def, ← hunion]; refine Finset.biUnion_congr rfl fun c _ ↦ ?_
  have hcard : (P.selectTopFromCluster x (C.cluster c) (C.quota c)).card = (C.cluster c).card := by
    rw [P.card_selectTopFromCluster x (C.cluster c) (C.quota_le_card c), hquota_eq c]
  exact Finset.eq_of_subset_of_card_le (P.selectTopFromCluster_subset x (C.cluster c) _) hcard.ge

/-- At $L = d$, the impartial $(K \text{ from } L)$-stop policy equals the $K$-stop policy. -/
theorem SchedulingNetwork.kFromLImpartialPolicy_numDemandPoints [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) :
    P.kFromLImpartialPolicy K P.numDemandPoints = P.kStopPolicy K := by
  ext x
  rw [P.kFromLImpartialPolicy_apply, P.kStopPolicy_apply, P.impartialTopL_numDemandPoints]; simp

/-- At $L = d$, the stratified $(K \text{ from } L)$-stop policy equals the $K$-stop policy. -/
theorem SchedulingNetwork.kFromLStratifiedPolicy_numDemandPoints [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) (C : DemandClustering P P.numDemandPoints) :
    P.kFromLStratifiedPolicy K C = P.kStopPolicy K := by
  ext x
  rw [P.kFromLStratifiedPolicy_apply, P.kStopPolicy_apply, P.stratifiedTopL_numDemandPoints]; simp

end HeuristicSpecializations

end Papers.arxiv_2509_06578
