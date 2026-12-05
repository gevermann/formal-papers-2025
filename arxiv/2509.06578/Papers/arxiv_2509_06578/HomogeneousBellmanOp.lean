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

public import Papers.arxiv_2509_06578.HomogeneousStability

/-!
# Finite-Horizon Bellman Operator and Structural Invariant Foundations

Finite-horizon optimal expected holding cost `optVal`, Bellman lower bound and attainment over
all admissible policies `AdmissiblePolicy`, and the base structural lemmas for the complete
homogeneous network induction (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.optVal`: $k$-stage optimal expected holding cost
  $v^{(k)}(\mathbf{x})$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.finiteHorizonCost_ge_optVal`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.finiteHorizonCost_eq_optVal_of_stepExpect`:
  finite-horizon Bellman lower bound over all `AdmissiblePolicy` and attainment by greedy
  stationary policies.

## Source correspondence

* Theorem 3.5 (`\label{homogeneous_thm}`, Part 2) and Appendix E (`\label{App_homsystem}`,
  L1286–1314) of `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2509_06578
open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section FiniteHorizonBellman
variable {V : Type*} [Fintype V]

/-- Finite-horizon optimal $k$-stage expected holding cost $v^{(k)}(\mathbf{x})$ over all
admissible policies. -/
noncomputable def SchedulingNetwork.optVal (P : SchedulingNetwork V) : ℕ → State P → ℝ
  | 0, _ => 0
  | k + 1, x => P.holdingCostFn x +
      (P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a (P.optVal k)

@[simp] lemma SchedulingNetwork.optVal_zero (P : SchedulingNetwork V) (x : State P) :
    P.optVal 0 x = 0 := by rfl

lemma SchedulingNetwork.optVal_succ (P : SchedulingNetwork V) (k : ℕ) (x : State P) :
    P.optVal (k + 1) x = P.holdingCostFn x +
      (P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a (P.optVal k) := by
  rfl

lemma SchedulingNetwork.optVal_nonneg (P : SchedulingNetwork V) :
    ∀ (k : ℕ) (x : State P), 0 ≤ P.optVal k x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [P.optVal_succ]
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty x)
      fun a ↦ P.stepExpect x a (P.optVal k)
    refine add_nonneg (P.holdingCostFn_nonneg x) ?_
    rw [ha, ← P.stepExpect_const x a 0]
    exact P.stepExpect_mono x a fun y ↦ P.optVal_nonneg k y

private lemma lintegral_admissible_stepExpect_ge (P : SchedulingNetwork V) (π : AdmissiblePolicy P)
    (t : ℕ) (h : Finset.Iic t → State P) {g : State P → ℝ} (hg : ∀ y, 0 ≤ g y) :
    let x := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
    ENNReal.ofReal ((P.actionSet x).inf' (P.actionSet_nonempty x) fun a ↦ P.stepExpect x a g) ≤
      ∫⁻ y, ENNReal.ofReal (g y) ∂(π.stepKernel t h) := by
  classical
  intro x
  let p := π.rule t h
  have hkern : ∫⁻ z, ENNReal.ofReal (g z) ∂(π.stepKernel t h) =
      ∑ a : {a : V // a ∈ P.actionSet x}, p a * ENNReal.ofReal (P.stepExpect x a.1 g) := by
    rw [π.stepKernel_def, Kernel.ofPMF_apply, lintegral_countable']
    have h1 (z : State P) :
        ENNReal.ofReal (g z) * (p.bind fun a ↦ P.stepPMF x a.1).toMeasure {z} =
        ∑ a : {a : V // a ∈ P.actionSet x},
          p a * (ENNReal.ofReal (g z) * (P.stepPMF x a.1) z) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply,
        tsum_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [tsum_congr h1, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.tsum_mul_left, P.stepExpect_def, ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        mul_nonneg (P.stepProb_nonneg x a.1 z) (hg z), tsum_eq_sum (s := P.stepSupport x a.1)]
    · congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [P.stepPMF_apply, mul_comm (P.stepProb x a.1 z) (g z),
        ENNReal.ofReal_mul (hg z)]
    · intro z hz
      rw [P.stepPMF_apply, P.stepProb_eq_zero_of_notMem_stepSupport hz, ENNReal.ofReal_zero,
        mul_zero]
  have hp1 : ∑ a : {a : V // a ∈ P.actionSet x}, p a = 1 := by
    have hs := p.tsum_coe; rwa [tsum_fintype] at hs
  rw [hkern, ← mul_one (ENNReal.ofReal ((P.actionSet x).inf' (P.actionSet_nonempty x)
    fun a ↦ P.stepExpect x a g)), ← hp1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [mul_comm _ (p a)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ a.2)) zero_le

/-- Finite-horizon Bellman lower bound: for every admissible policy $\pi$ and horizon
$T \in \mathbb{N}$, `P.optVal T x ≤ P.finiteHorizonCost π T x`. -/
theorem SchedulingNetwork.finiteHorizonCost_ge_optVal (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (T : ℕ) (x : State P) :
    ENNReal.ofReal (P.optVal T x) ≤ P.finiteHorizonCost π T x := by
  classical
  let μ := P.policyTrajMeasure π x
  let R (t : ℕ) : ℝ≥0∞ := (∫⁻ ω, ∑ s ∈ Finset.range t, ENNReal.ofReal (P.holdingCostFn (ω s)) ∂μ) +
    ∫⁻ ω, ENNReal.ofReal (P.optVal (T - t) (ω t)) ∂μ
  have hstep (t : ℕ) (ht : t < T) : R t ≤ R (t + 1) := by
    let k := T - (t + 1)
    dsimp [R]
    simp_rw [Finset.sum_range_succ, show T - t = k + 1 by omega]
    have hm_sum : Measurable fun ω : ℕ → State P ↦
        ∑ s ∈ Finset.range t, ENNReal.ofReal (P.holdingCostFn (ω s)) :=
      Finset.measurable_sum _ fun s _ ↦ (measurable_of_countable fun z : State P ↦
        ENNReal.ofReal (P.holdingCostFn z)).comp (measurable_pi_apply s)
    rw [lintegral_add_left hm_sum, add_assoc]
    refine add_le_add_right ?_ _
    have hbind (h : Finset.Iic t → State P) :
        ENNReal.ofReal (P.optVal (k + 1) (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) ≤
          ENNReal.ofReal (P.holdingCostFn (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) +
            ∫⁻ z, ENNReal.ofReal (P.optVal k z) ∂(π.stepKernel t h) := by
      let y := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
      rw [P.optVal_succ, ENNReal.ofReal_add (P.holdingCostFn_nonneg y) (by
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty y)
          fun a ↦ P.stepExpect y a (P.optVal k)
        rw [ha, ← P.stepExpect_const y a 0]
        exact P.stepExpect_mono y a (P.optVal_nonneg k))]
      exact add_le_add le_rfl (lintegral_admissible_stepExpect_ge P π t h (P.optVal_nonneg k))
    have hjoint : ∫⁻ ω, ENNReal.ofReal (P.optVal k (ω (t + 1))) ∂μ =
        ∫⁻ h, ∫⁻ z, ENNReal.ofReal (P.optVal k z) ∂(π.stepKernel t h)
          ∂(μ.map (Preorder.frestrictLe t)) := by
      have hmap := lintegral_map (μ := μ)
        (f := fun q : (Finset.Iic t → State P) × State P ↦ ENNReal.ofReal (P.optVal k q.2))
        (measurable_of_countable _)
        ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
      rw [← hmap]; dsimp [μ]; rw [P.policyTrajMeasure_def,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.lintegral_compProd (measurable_of_countable _)]
    have heval (F : State P → ℝ≥0∞) : ∫⁻ ω, F (ω t) ∂μ =
        ∫⁻ h, F (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(μ.map (Preorder.frestrictLe t)) := by
      rw [lintegral_map (measurable_of_countable _) (Preorder.measurable_frestrictLe t)]; rfl
    rw [heval (fun y ↦ ENNReal.ofReal (P.optVal (k + 1) y)),
      heval (fun y ↦ ENNReal.ofReal (P.holdingCostFn y)), hjoint,
      ← lintegral_add_left (measurable_of_countable _)]
    exact lintegral_mono hbind
  have h0T : R 0 ≤ R T := by
    suffices ∀ n ≤ T, R 0 ≤ R n from this T le_rfl
    intro n hn; induction n with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hstep n (by omega))
  have hR0 : R 0 = ENNReal.ofReal (P.optVal T x) := by
    have hmap := (lintegral_map (f := fun z : State P ↦ ENNReal.ofReal (P.optVal T z))
      (measurable_of_countable _) (measurable_pi_apply 0) (μ := μ)).symm
    rw [P.policyTrajMeasure_map_eval_zero, lintegral_dirac] at hmap
    simpa [R] using hmap
  rw [← hR0, ← (by simp [R, μ, P.optVal_zero, P.finiteHorizonCost_def] :
    R T = P.finiteHorizonCost π T x)]
  exact h0T

/-- Exact finite-horizon attainment for any stationary policy whose one-step operator achieves
the Bellman minimum `optVal` at every stage $k$ and state `x`. -/
theorem SchedulingNetwork.finiteHorizonCost_eq_optVal_of_stepExpect (P : SchedulingNetwork V)
    (θ : StationaryPolicy P)
    (hopt : ∀ (k : ℕ) (z : State P), P.stepExpect z (θ z) (P.optVal k) =
      (P.actionSet z).inf' (P.actionSet_nonempty z) fun a ↦ P.stepExpect z a (P.optVal k))
    (T : ℕ) (x : State P) :
    P.finiteHorizonCost θ.toAdmissible T x = ENNReal.ofReal (P.optVal T x) := by
  have hsum : ∀ (k : ℕ) (z : State P),
      ∑ t ∈ Finset.range k, (P.policyOp θ)^[t] P.holdingCostFn z = P.optVal k z := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Finset.sum_range_succ', Function.iterate_zero_apply, P.optVal_succ, ← hopt k z,
        ← P.policyOp_def θ (P.optVal k) z,
        show P.optVal k = fun w ↦ ∑ t ∈ Finset.range k, (P.policyOp θ)^[t] P.holdingCostFn w from
          funext fun w ↦ (ih w).symm, add_comm (P.holdingCostFn z)]
      congr 1
      have hcomm : ∀ (m : ℕ) (w : State P),
          P.policyOp θ (fun u ↦ ∑ t ∈ Finset.range m, (P.policyOp θ)^[t] P.holdingCostFn u) w =
            ∑ t ∈ Finset.range m, (P.policyOp θ)^[t + 1] P.holdingCostFn w := fun m ↦ by
        induction m with
        | zero => intro w; simp [P.policyOp_def, P.stepExpect_def]
        | succ m ihm =>
          intro w
          have hfun : (fun u ↦ ∑ t ∈ Finset.range (m + 1),
                (P.policyOp θ)^[t] P.holdingCostFn u) =
              fun u ↦ (∑ t ∈ Finset.range m, (P.policyOp θ)^[t] P.holdingCostFn u) +
                (P.policyOp θ)^[m] P.holdingCostFn u :=
            funext fun u ↦ Finset.sum_range_succ _ m
          rw [hfun, P.policyOp_add]
          dsimp only
          rw [ihm w, ← Function.iterate_succ_apply' (P.policyOp θ) m,
            ← Finset.sum_range_succ (fun t ↦ (P.policyOp θ)^[t + 1] P.holdingCostFn w) m]
      simpa only [Function.iterate_succ_apply'] using (hcomm k z).symm
  rw [P.finiteHorizonCost_stationary_eq, ← ENNReal.ofReal_sum_of_nonneg fun t _ ↦
    P.policyOp_iterate_nonneg θ P.holdingCostFn_nonneg t x, hsum]

end FiniteHorizonBellman

section CompleteBellmanBase
variable {V : Type*} [Fintype V]

/-- Non-negativity of self-transition weight $1 - \Lambda \Delta$ under uniformization. -/
lemma self_bd_arr (P : SchedulingNetwork V) :
    0 ≤ 1 - P.totalArrivalRate * P.uniformizationStep := by
  have hle := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right P.maxServiceSwitchRate_pos.le :
      P.totalArrivalRate ≤ P.totalArrivalRate + P.maxServiceSwitchRate)
    P.uniformizationStep_pos.le
  rw [P.rate_sum_mul_uniformizationStep] at hle; linarith

/-- Non-negativity of self-transition weight $1 - (\Lambda + r)\Delta$ whenever $r \le
\max(\max_i \mu_i, \tau)$. -/
lemma self_bd_of_le (P : SchedulingNetwork V) {r : ℝ} (hr : r ≤ P.maxServiceSwitchRate) :
    0 ≤ 1 - (P.totalArrivalRate + r) * P.uniformizationStep := by
  have hle := mul_le_mul_of_nonneg_right
    (add_le_add_right hr P.totalArrivalRate) P.uniformizationStep_pos.le
  rw [P.rate_sum_mul_uniformizationStep] at hle; linarith

lemma stepExpect_complete_serve (P : SchedulingNetwork V) {x : State P}
    (hD : x.loc ∈ P.demandPoints) (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) (g : State P → ℝ) :
    P.stepExpect x x.loc g = g x + P.uniformizationStep * (
      (∑ l : P.DemandPoint, P.lam l * (g (x.incrQueue P l) - g x)) +
      P.mu ⟨x.loc, hD⟩ * (g (x.decrQueue P ⟨x.loc, hD⟩) - g x)) := by
  rw [P.stepExpect_eq, P.serviceOutTerm_of_serve hD rfl hq,
    P.switchOutTerm_of_not_adj (P.graph.loopless.irrefl x.loc), add_zero]

lemma stepExpect_complete_idle (P : SchedulingNetwork V) {x : State P}
    (h : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0)
    (g : State P → ℝ) :
    P.stepExpect x x.loc g = g x + P.uniformizationStep *
      (∑ l : P.DemandPoint, P.lam l * (g (x.incrQueue P l) - g x)) := by
  have hs : P.serviceOutTerm x x.loc (fun i ↦ g (x.decrQueue P i) - g x) = 0 := by
    rcases h with hnot | ⟨hD, hq0⟩
    · exact P.serviceOutTerm_of_notMem x.loc hnot _
    · exact P.serviceOutTerm_of_queue_zero x.loc hD hq0 _
  rw [P.stepExpect_eq, hs, P.switchOutTerm_of_not_adj (P.graph.loopless.irrefl x.loc),
    add_zero, add_zero]

lemma stepExpect_complete_switch (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    {x : State P} {a : V} (hne : a ≠ x.loc) (g : State P → ℝ) :
    P.stepExpect x a g = g x + P.uniformizationStep * (
      (∑ l : P.DemandPoint, P.lam l * (g (x.incrQueue P l) - g x)) +
      P.switchRate * (g (x.moveTo P a) - g x)) := by
  have hadj : P.graph.Adj x.loc a := by rw [hG, SimpleGraph.top_adj]; exact hne.symm
  rw [P.stepExpect_eq, P.serviceOutTerm_of_ne_loc hne, P.switchOutTerm_of_adj hadj, add_zero]

/-- Unit vector $e_i : D \to \mathbb{N}$ supported at demand point `i`. -/
noncomputable def basisVec (P : SchedulingNetwork V) (i : P.DemandPoint) :
    P.DemandPoint → ℕ := by
  classical
  exact fun l ↦ if l = i then 1 else 0

lemma basisVec_self (P : SchedulingNetwork V) (i : P.DemandPoint) :
    basisVec P i i = 1 := by classical simp [basisVec]

lemma basisVec_ne (P : SchedulingNetwork V) {i l : P.DemandPoint} (hne : l ≠ i) :
    basisVec P i l = 0 := by classical simp [basisVec, hne]

lemma incrQueue_eq_add_basis (P : SchedulingNetwork V) (v : V)
    (q : P.DemandPoint → ℕ) (i : P.DemandPoint) :
    (⟨v, q⟩ : State P).incrQueue P i = ⟨v, q + basisVec P i⟩ := by
  classical
  ext1
  · exact State.incrQueue_loc P _ i
  · funext l; by_cases h : l = i
    · subst h; rw [State.incrQueue_queue_same]; simp [basisVec_self]
    · rw [State.incrQueue_queue_ne P _ h]; simp [basisVec_ne P h]

lemma decrQueue_add_basis (P : SchedulingNetwork V) (v : V)
    (q : P.DemandPoint → ℕ) (i : P.DemandPoint) :
    (⟨v, q + basisVec P i⟩ : State P).decrQueue P i = ⟨v, q⟩ := by
  classical
  ext1
  · exact State.decrQueue_loc P _ i
  · funext l; by_cases h : l = i
    · subst h; rw [State.decrQueue_queue_same]; simp [basisVec_self]
    · rw [State.decrQueue_queue_ne P _ h]; simp [basisVec_ne P h]

/-- Node permutation lifting a permutation `σ` of `P.DemandPoint` trivially onto intermediate
stages. -/
noncomputable def permNode (P : SchedulingNetwork V) (σ : Equiv.Perm P.DemandPoint)
    (v : V) : V := by
  classical
  exact if hv : v ∈ P.demandPoints then (σ ⟨v, hv⟩ : V) else v

lemma permNode_demand (P : SchedulingNetwork V) (σ : Equiv.Perm P.DemandPoint)
    (i : P.DemandPoint) : permNode P σ (i : V) = (σ i : V) := by
  classical
  simp [permNode, i.2]

lemma permNode_notMem (P : SchedulingNetwork V) (σ : Equiv.Perm P.DemandPoint)
    {u : V} (hu : u ∉ P.demandPoints) : permNode P σ u = u := by
  classical
  simp [permNode, hu]

lemma permNode_bij (P : SchedulingNetwork V) (σ : Equiv.Perm P.DemandPoint) :
    Function.Bijective (permNode P σ) := by
  refine ⟨fun u w heq ↦ ?_, fun w ↦ ?_⟩
  · by_cases hu : u ∈ P.demandPoints <;> by_cases hw : w ∈ P.demandPoints
    · rw [permNode_demand P σ ⟨u, hu⟩, permNode_demand P σ ⟨w, hw⟩] at heq
      exact congrArg Subtype.val (σ.injective (Subtype.ext heq))
    · rw [permNode_demand P σ ⟨u, hu⟩, permNode_notMem P σ hw] at heq
      exact absurd (heq ▸ (σ ⟨u, hu⟩).2) hw
    · rw [permNode_notMem P σ hu, permNode_demand P σ ⟨w, hw⟩] at heq
      exact absurd (heq.symm ▸ (σ ⟨w, hw⟩).2) hu
    · rwa [permNode_notMem P σ hu, permNode_notMem P σ hw] at heq
  · by_cases hw : w ∈ P.demandPoints
    · exact ⟨(σ.symm ⟨w, hw⟩ : V), by rw [permNode_demand, Equiv.apply_symm_apply]⟩
    · exact ⟨w, permNode_notMem P σ hw⟩

lemma permNode_eq_iff (P : SchedulingNetwork V) (σ : Equiv.Perm P.DemandPoint) (u w : V) :
    permNode P σ u = permNode P σ w ↔ u = w := (permNode_bij P σ).1.eq_iff

/-- Simultaneous structural invariants `(I1)`–`(I4)`, `(J1)`–`(J2)` for $k$-stage optimal
expected holding cost `P.optVal k` on a complete homogeneous network. -/
@[expose] def completeInvariants (P : SchedulingNetwork V) (k : ℕ) : Prop :=
  (∀ (σ : Equiv.Perm P.DemandPoint) (v : V) (q : P.DemandPoint → ℕ),
    P.optVal k ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩ = P.optVal k ⟨v, q⟩) ∧
  (∀ (u₁ u₂ : V), u₁ ∉ P.demandPoints → u₂ ∉ P.demandPoints → ∀ q,
    P.optVal k ⟨u₁, q⟩ = P.optVal k ⟨u₂, q⟩) ∧
  (∀ (v : V) (q : P.DemandPoint → ℕ) (l : P.DemandPoint),
    P.optVal k ⟨v, q⟩ ≤ P.optVal k ⟨v, q + basisVec P l⟩) ∧
  (∀ (i j : P.DemandPoint) (q : P.DemandPoint → ℕ),
    q j ≤ q i → P.optVal k ⟨(i : V), q⟩ ≤ P.optVal k ⟨(j : V), q⟩) ∧
  (∀ (i : P.DemandPoint) (u : V), u ∉ P.demandPoints → ∀ q,
    P.optVal k ⟨(i : V), q⟩ ≤ P.optVal k ⟨u, q⟩) ∧
  (∀ (i j : P.DemandPoint) (z : P.DemandPoint → ℕ),
    P.optVal k ⟨(j : V), z + basisVec P j⟩ ≤ P.optVal k ⟨(j : V), z + basisVec P i⟩) ∧
  (∀ (u : V) (a b : P.DemandPoint) (z : P.DemandPoint → ℕ),
    u ≠ (a : V) → u ≠ (b : V) → z b ≤ z a →
    P.optVal k ⟨u, z + basisVec P a⟩ ≤ P.optVal k ⟨u, z + basisVec P b⟩) ∧
  (∀ (i j : P.DemandPoint) (z : P.DemandPoint → ℕ), i ≠ j →
    P.switchRate * (P.optVal k ⟨(i : V), z + basisVec P i⟩ -
      P.optVal k ⟨(j : V), z + basisVec P j⟩) ≤
    P.homMu * (P.optVal k ⟨(i : V), z + basisVec P i⟩ - P.optVal k ⟨(i : V), z⟩))

lemma completeInvariants_def (P : SchedulingNetwork V) (k : ℕ) :
    completeInvariants P k ↔
      (∀ (σ : Equiv.Perm P.DemandPoint) (v : V) (q : P.DemandPoint → ℕ),
        P.optVal k ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩ = P.optVal k ⟨v, q⟩) ∧
      (∀ (u₁ u₂ : V), u₁ ∉ P.demandPoints → u₂ ∉ P.demandPoints → ∀ q,
        P.optVal k ⟨u₁, q⟩ = P.optVal k ⟨u₂, q⟩) ∧
      (∀ (v : V) (q : P.DemandPoint → ℕ) (l : P.DemandPoint),
        P.optVal k ⟨v, q⟩ ≤ P.optVal k ⟨v, q + basisVec P l⟩) ∧
      (∀ (i j : P.DemandPoint) (q : P.DemandPoint → ℕ),
        q j ≤ q i → P.optVal k ⟨(i : V), q⟩ ≤ P.optVal k ⟨(j : V), q⟩) ∧
      (∀ (i : P.DemandPoint) (u : V), u ∉ P.demandPoints → ∀ q,
        P.optVal k ⟨(i : V), q⟩ ≤ P.optVal k ⟨u, q⟩) ∧
      (∀ (i j : P.DemandPoint) (z : P.DemandPoint → ℕ),
        P.optVal k ⟨(j : V), z + basisVec P j⟩ ≤ P.optVal k ⟨(j : V), z + basisVec P i⟩) ∧
      (∀ (u : V) (a b : P.DemandPoint) (z : P.DemandPoint → ℕ),
        u ≠ (a : V) → u ≠ (b : V) → z b ≤ z a →
        P.optVal k ⟨u, z + basisVec P a⟩ ≤ P.optVal k ⟨u, z + basisVec P b⟩) ∧
      (∀ (i j : P.DemandPoint) (z : P.DemandPoint → ℕ), i ≠ j →
        P.switchRate * (P.optVal k ⟨(i : V), z + basisVec P i⟩ -
          P.optVal k ⟨(j : V), z + basisVec P j⟩) ≤
        P.homMu * (P.optVal k ⟨(i : V), z + basisVec P i⟩ - P.optVal k ⟨(i : V), z⟩)) :=
  Iff.rfl

lemma inf'_perm_eq (P : SchedulingNetwork V) (hG : P.graph = ⊤) (k : ℕ)
    (hI1 : ∀ (σ : Equiv.Perm P.DemandPoint) (v : V) (q : P.DemandPoint → ℕ),
      P.optVal k ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩ = P.optVal k ⟨v, q⟩)
    (hhom : P.IsHomogeneous) (σ : Equiv.Perm P.DemandPoint) (v : V) (q : P.DemandPoint → ℕ) :
    let x' : State P := ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩
    (P.actionSet x').inf' (P.actionSet_nonempty x') (fun a ↦ P.stepExpect x' a (P.optVal k)) =
      (P.actionSet ⟨v, q⟩).inf' (P.actionSet_nonempty ⟨v, q⟩)
        (fun a ↦ P.stepExpect ⟨v, q⟩ a (P.optVal k)) := by
  classical
  intro x'
  have hstep : ∀ a : V, P.stepExpect x' (permNode P σ a) (P.optVal k) =
      P.stepExpect ⟨v, q⟩ a (P.optVal k) := fun a ↦ by
    have harr : (∑ l : P.DemandPoint, P.lam l * (P.optVal k (x'.incrQueue P l) - P.optVal k x')) =
        ∑ l : P.DemandPoint, P.lam l *
          (P.optVal k ((⟨v, q⟩ : State P).incrQueue P l) - P.optVal k ⟨v, q⟩) := by
      refine (Fintype.sum_equiv σ _ _ fun l ↦ ?_).symm
      dsimp only [x']
      rw [hhom.lam_eq l, hhom.lam_eq (σ l), incrQueue_eq_add_basis, incrQueue_eq_add_basis]
      have hq : (fun m ↦ q (σ.symm m)) + basisVec P (σ l) =
          fun m ↦ (q + basisVec P l) (σ.symm m) := by
        funext m; by_cases hm : m = σ l
        · subst hm; simp [basisVec_self]
        · have hm' : σ.symm m ≠ l := fun h ↦ hm (by simpa using congrArg σ h)
          simp [basisVec_ne P hm, basisVec_ne P hm']
      rw [hq, hI1 σ v (q + basisVec P l), hI1 σ v q]
    by_cases ha : a = v
    · rw [ha]
      by_cases hv : v ∈ P.demandPoints
      · set i : P.DemandPoint := ⟨v, hv⟩
        have hloc' : x'.loc ∈ P.demandPoints := by
          change permNode P σ v ∈ P.demandPoints; rw [permNode_demand P σ i]; exact (σ i).2
        have hloc_eq : (⟨x'.loc, hloc'⟩ : P.DemandPoint) = σ i :=
          Subtype.ext (by change permNode P σ v = (σ i : V); exact permNode_demand P σ i)
        rcases Nat.eq_zero_or_pos (q i) with h0 | hpos
        · have h0' : x'.queue ⟨x'.loc, hloc'⟩ = 0 := by dsimp [x']; rw [hloc_eq]; simp [h0]
          rw [show permNode P σ v = x'.loc from rfl,
            stepExpect_complete_idle P (Or.inr ⟨hloc', h0'⟩),
            stepExpect_complete_idle P (Or.inr ⟨hv, h0⟩), harr, hI1 σ v q]
        · have hpos' : 1 ≤ x'.queue ⟨x'.loc, hloc'⟩ := by dsimp [x']; rw [hloc_eq]; simp; omega
          have hs' := stepExpect_complete_serve P (x := x') hloc' hpos' (P.optVal k)
          have hs := stepExpect_complete_serve P (x := ⟨v, q⟩) hv hpos (P.optVal k)
          have hdq : x'.decrQueue P (σ i) =
              ⟨permNode P σ v, fun m ↦ ((⟨v, q⟩ : State P).decrQueue P i).queue (σ.symm m)⟩ := by
            ext1
            · exact State.decrQueue_loc P _ (σ i)
            · funext m; by_cases hm : m = σ i
              · subst hm; rw [State.decrQueue_queue_same]; simp [x', State.decrQueue_queue_same]
              · have hm' : σ.symm m ≠ i := fun h ↦ hm (by simpa using congrArg σ h)
                rw [State.decrQueue_queue_ne P _ hm]; simp [x', State.decrQueue_queue_ne P _ hm']
          have hdec_st : (⟨v, ((⟨v, q⟩ : State P).decrQueue P i).queue⟩ : State P) =
              (⟨v, q⟩ : State P).decrQueue P i :=
            State.ext (State.decrQueue_loc P ⟨v, q⟩ i).symm rfl
          rw [show permNode P σ v = x'.loc from rfl, hs', hs, harr,
            hhom.mu_eq, hhom.mu_eq, hI1 σ v q, hloc_eq, hdq, hI1 σ v _, hdec_st]
      · have hnot' : x'.loc ∉ P.demandPoints := by
          change permNode P σ v ∉ P.demandPoints; rw [permNode_notMem P σ hv]; exact hv
        rw [show permNode P σ v = x'.loc from rfl,
          stepExpect_complete_idle P (Or.inl hnot'), stepExpect_complete_idle P (Or.inl hv),
          harr, hI1 σ v q]
    · have hne' : permNode P σ a ≠ x'.loc := by
        change permNode P σ a ≠ permNode P σ v; rwa [ne_eq, permNode_eq_iff]
      rw [stepExpect_complete_switch P hG hne', stepExpect_complete_switch P hG ha, harr, hI1 σ v q]
      have hmv : x'.moveTo P (permNode P σ a) = ⟨permNode P σ a, fun m ↦ q (σ.symm m)⟩ :=
        State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
      have hmv2 : (⟨v, q⟩ : State P).moveTo P a = ⟨a, q⟩ :=
        State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
      rw [hmv, hmv2, hI1 σ a q]
  have him : P.actionSet x' = (P.actionSet ⟨v, q⟩).image (permNode P σ) := by
    ext b; simp only [SchedulingNetwork.mem_actionSet_iff, Finset.mem_image]
    constructor
    · rintro (rfl | hadj)
      · exact ⟨v, Or.inl rfl, rfl⟩
      · obtain ⟨a, rfl⟩ := (permNode_bij P σ).2 b
        refine ⟨a, Or.inr ?_, rfl⟩
        rw [hG] at hadj ⊢; rw [SimpleGraph.top_adj] at hadj ⊢
        exact fun heq ↦ hadj (by dsimp [x']; rw [heq])
    · rintro ⟨a, ha | hadj, rfl⟩
      · left; subst ha; rfl
      · right; rw [hG] at hadj ⊢; rw [SimpleGraph.top_adj] at hadj ⊢
        exact fun heq ↦ hadj ((permNode_eq_iff P σ v a).mp heq)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun a ha ↦ ?_
    rw [← hstep a]; exact Finset.inf'_le _ (by rw [him]; exact Finset.mem_image_of_mem _ ha)
  · refine Finset.le_inf' _ _ fun b hb ↦ ?_
    rw [him] at hb; rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rw [hstep a]; exact Finset.inf'_le _ ha

lemma inf'_interm_eq (P : SchedulingNetwork V) (hG : P.graph = ⊤) (k : ℕ)
    (hI1u : ∀ (u₁ u₂ : V), u₁ ∉ P.demandPoints → u₂ ∉ P.demandPoints → ∀ q,
      P.optVal k ⟨u₁, q⟩ = P.optVal k ⟨u₂, q⟩)
    {u₁ u₂ : V} (hu₁ : u₁ ∉ P.demandPoints) (hu₂ : u₂ ∉ P.demandPoints) (q : P.DemandPoint → ℕ) :
    (P.actionSet ⟨u₁, q⟩).inf' (P.actionSet_nonempty ⟨u₁, q⟩)
        (fun a ↦ P.stepExpect ⟨u₁, q⟩ a (P.optVal k)) =
      (P.actionSet ⟨u₂, q⟩).inf' (P.actionSet_nonempty ⟨u₂, q⟩)
        (fun a ↦ P.stepExpect ⟨u₂, q⟩ a (P.optVal k)) := by
  classical
  have harr : (∑ l : P.DemandPoint, P.lam l *
        (P.optVal k ((⟨u₁, q⟩ : State P).incrQueue P l) - P.optVal k ⟨u₁, q⟩)) =
      ∑ l : P.DemandPoint, P.lam l *
        (P.optVal k ((⟨u₂, q⟩ : State P).incrQueue P l) - P.optVal k ⟨u₂, q⟩) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [incrQueue_eq_add_basis, incrQueue_eq_add_basis, hI1u u₁ u₂ hu₁ hu₂ (q + basisVec P l),
      hI1u u₁ u₂ hu₁ hu₂ q]
  let φ : V → V := fun a ↦ if a = u₁ then u₂ else if a = u₂ then u₁ else a
  have hstep : ∀ a : V, P.stepExpect ⟨u₁, q⟩ a (P.optVal k) =
      P.stepExpect ⟨u₂, q⟩ (φ a) (P.optVal k) := fun a ↦ by
    by_cases ha1 : a = u₁
    · rw [ha1]; simp only [φ, ↓reduceIte]
      rw [stepExpect_complete_idle P (Or.inl hu₁), stepExpect_complete_idle P (Or.inl hu₂), harr,
        hI1u u₁ u₂ hu₁ hu₂ q]
    · by_cases ha2 : a = u₂
      · have hu12 : u₁ ≠ u₂ := fun h ↦ ha1 (ha2.trans h.symm)
        have hφ2 : φ u₂ = u₁ := by dsimp [φ]; split_ifs <;> simp_all
        rw [ha2, hφ2]
        have hm1 : (⟨u₁, q⟩ : State P).moveTo P u₂ = ⟨u₂, q⟩ :=
          State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
        have hm2 : (⟨u₂, q⟩ : State P).moveTo P u₁ = ⟨u₁, q⟩ :=
          State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
        rw [stepExpect_complete_switch P hG hu12.symm, stepExpect_complete_switch P hG hu12,
          harr, hI1u u₁ u₂ hu₁ hu₂ q, hm1, hm2, hI1u u₂ u₁ hu₂ hu₁ q]
      · have hφ : φ a = a := by simp [φ, ha1, ha2]
        have hm1 : (⟨u₁, q⟩ : State P).moveTo P a = ⟨a, q⟩ :=
          State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
        have hm2 : (⟨u₂, q⟩ : State P).moveTo P a = ⟨a, q⟩ :=
          State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
        rw [hφ, stepExpect_complete_switch P hG ha1, stepExpect_complete_switch P hG ha2, harr,
          hI1u u₁ u₂ hu₁ hu₂ q, hm1, hm2]
  have him : ∀ a : V, a ∈ P.actionSet ⟨u₁, q⟩ → φ a ∈ P.actionSet ⟨u₂, q⟩ := fun a _ ↦ by
    rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; dsimp only
    exact (eq_or_ne u₂ (φ a)).imp Eq.symm id
  have him2 : ∀ b : V, b ∈ P.actionSet ⟨u₂, q⟩ → ∃ a ∈ P.actionSet ⟨u₁, q⟩, φ a = b := fun b _ ↦
    ⟨φ b, (by
      rw [P.mem_actionSet_iff, hG, SimpleGraph.top_adj]; dsimp only
      exact (eq_or_ne u₁ (φ b)).imp Eq.symm id), by dsimp [φ]; split_ifs <;> simp_all⟩
  refine le_antisymm (Finset.le_inf' _ _ fun b hb ↦ ?_) (Finset.le_inf' _ _ fun a ha ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := him2 b hb; rw [← hstep a]; exact Finset.inf'_le _ ha
  · rw [hstep a]; exact Finset.inf'_le _ (him a ha)

lemma stepExpect_mono_basis (P : SchedulingNetwork V) (hG : P.graph = ⊤) (k : ℕ)
    (hI2 : ∀ (v : V) (q : P.DemandPoint → ℕ) (l : P.DemandPoint),
      P.optVal k ⟨v, q⟩ ≤ P.optVal k ⟨v, q + basisVec P l⟩)
    (v : V) (q : P.DemandPoint → ℕ) (l : P.DemandPoint) (a : V) :
    P.stepExpect ⟨v, q⟩ a (P.optVal k) ≤ P.stepExpect ⟨v, q + basisVec P l⟩ a (P.optVal k) := by
  classical
  set x₁ : State P := ⟨v, q⟩; set x₂ : State P := ⟨v, q + basisVec P l⟩
  have harr_le : ∀ m : P.DemandPoint,
      P.optVal k (x₁.incrQueue P m) ≤ P.optVal k (x₂.incrQueue P m) := fun m ↦ by
    rw [incrQueue_eq_add_basis, incrQueue_eq_add_basis, show (q + basisVec P l) + basisVec P m =
      (q + basisVec P m) + basisVec P l by funext r; dsimp [Pi.add_def]; omega]
    exact hI2 v (q + basisVec P m) l
  by_cases ha : a = v
  · rw [ha]
    by_cases hv : v ∈ P.demandPoints
    · set i : P.DemandPoint := ⟨v, hv⟩
      have hself_bd := self_bd_of_le P (P.mu_le_maxServiceSwitchRate i)
      rcases Nat.eq_zero_or_pos (q i) with h0 | hpos
      · by_cases hli : l = i
        · have hpos2 : 1 ≤ x₂.queue ⟨x₂.loc, hv⟩ := by
            change 1 ≤ q i + basisVec P l i; rw [hli, basisVec_self]; omega
          have hdec_le : P.optVal k x₁ ≤ P.optVal k (x₂.decrQueue P i) := by
            dsimp only [x₂]; rw [hli, decrQueue_add_basis]
          have hdiff : P.stepExpect x₂ v (P.optVal k) - P.stepExpect x₁ v (P.optVal k) =
              (1 - (P.totalArrivalRate + P.mu i) * P.uniformizationStep) *
                (P.optVal k x₂ - P.optVal k x₁) +
              P.uniformizationStep * P.mu i * (P.optVal k (x₂.decrQueue P i) - P.optVal k x₁) +
              P.uniformizationStep * ∑ m : P.DemandPoint, P.lam m *
                (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) := by
            have hs1 := stepExpect_complete_idle P (x := x₁) (Or.inr ⟨hv, h0⟩) (P.optVal k)
            have hs2 := stepExpect_complete_serve P (x := x₂) hv hpos2 (P.optVal k)
            dsimp only [x₁, x₂] at hs1 hs2
            rw [hs2, hs1, P.totalArrivalRate_def]
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
          have harr_nn : 0 ≤ ∑ m ∈ (Finset.univ : Finset P.DemandPoint),
              P.lam m * (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) :=
            Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.lam_pos m).le (sub_nonneg.mpr (harr_le m))
          linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI2 v q l)),
            mul_nonneg (mul_nonneg P.uniformizationStep_pos.le (P.mu_pos i).le)
              (sub_nonneg.mpr hdec_le),
            mul_nonneg P.uniformizationStep_pos.le harr_nn]
        · have h02 : x₂.queue ⟨x₂.loc, hv⟩ = 0 := by
            change q i + basisVec P l i = 0; simp [h0, basisVec_ne P (Ne.symm hli)]
          have hself_bd0 := self_bd_arr P
          have hdiff : P.stepExpect x₂ v (P.optVal k) - P.stepExpect x₁ v (P.optVal k) =
              (1 - P.totalArrivalRate * P.uniformizationStep) * (P.optVal k x₂ - P.optVal k x₁) +
              P.uniformizationStep * ∑ m : P.DemandPoint, P.lam m *
                (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) := by
            have hs1 := stepExpect_complete_idle P (x := x₁) (Or.inr ⟨hv, h0⟩) (P.optVal k)
            have hs2 := stepExpect_complete_idle P (x := x₂) (Or.inr ⟨hv, h02⟩) (P.optVal k)
            dsimp only [x₁, x₂] at hs1 hs2
            rw [hs2, hs1, P.totalArrivalRate_def]
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
          have harr_nn : 0 ≤ ∑ m ∈ (Finset.univ : Finset P.DemandPoint),
              P.lam m * (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) :=
            Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.lam_pos m).le (sub_nonneg.mpr (harr_le m))
          linarith [mul_nonneg hself_bd0 (sub_nonneg.mpr (hI2 v q l)),
            mul_nonneg P.uniformizationStep_pos.le harr_nn]
      · have hpos2 : 1 ≤ x₂.queue ⟨x₂.loc, hv⟩ := by
          change 1 ≤ q i + basisVec P l i; omega
        have hpos1 : 1 ≤ x₁.queue ⟨x₁.loc, hv⟩ := hpos
        have hdec_le : P.optVal k (x₁.decrQueue P i) ≤ P.optVal k (x₂.decrQueue P i) := by
          by_cases hli : l = i
          · have heq1 : x₂.decrQueue P i = x₁ := by dsimp only [x₂]; rw [hli, decrQueue_add_basis]
            have hq_eq : q = Function.update q i (q i - 1) + basisVec P i := by
              funext m; by_cases hm : m = i
              · subst hm; simp [basisVec_self]; omega
              · simp [hm, basisVec_ne P hm]
            have heq2 : x₁.decrQueue P i = ⟨v, Function.update q i (q i - 1)⟩ := by
              ext1
              · exact State.decrQueue_loc P _ _
              · funext m; dsimp only [x₁]; by_cases hm : m = i
                · subst hm; rw [State.decrQueue_queue_same]; simp
                · rw [State.decrQueue_queue_ne P _ hm]; simp [hm]
            rw [heq1, heq2]
            conv_rhs => rw [show x₁ = ⟨v, Function.update q i (q i - 1) + basisVec P i⟩ from by
              dsimp only [x₁]; congr 1]
            exact hI2 v _ i
          · have heq : Function.update (q + basisVec P l) i ((q + basisVec P l) i - 1) =
                Function.update q i (q i - 1) + basisVec P l := by
              funext m; by_cases hm : m = i
              · subst hm; simp [basisVec_ne P (Ne.symm hli)]
              · simp [hm]
            have hd1 : x₁.decrQueue P i = ⟨v, Function.update q i (q i - 1)⟩ := by
              ext1
              · exact State.decrQueue_loc P _ _
              · funext m; dsimp only [x₁]; by_cases hm : m = i
                · subst hm; rw [State.decrQueue_queue_same]; simp
                · rw [State.decrQueue_queue_ne P _ hm]; simp [hm]
            have hd2 : x₂.decrQueue P i =
                ⟨v, Function.update (q + basisVec P l) i ((q + basisVec P l) i - 1)⟩ := by
              ext1
              · exact State.decrQueue_loc P _ _
              · funext m; dsimp only [x₂]; by_cases hm : m = i
                · subst hm; rw [State.decrQueue_queue_same]; simp
                · rw [State.decrQueue_queue_ne P _ hm]; simp [hm]
            rw [hd1, hd2, heq]; exact hI2 v _ l
        have hdiff : P.stepExpect x₂ v (P.optVal k) - P.stepExpect x₁ v (P.optVal k) =
            (1 - (P.totalArrivalRate + P.mu i) * P.uniformizationStep) *
              (P.optVal k x₂ - P.optVal k x₁) +
            P.uniformizationStep * P.mu i *
              (P.optVal k (x₂.decrQueue P i) - P.optVal k (x₁.decrQueue P i)) +
            P.uniformizationStep * ∑ m : P.DemandPoint, P.lam m *
              (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) := by
          have hs1 := stepExpect_complete_serve P (x := x₁) hv hpos1 (P.optVal k)
          have hs2 := stepExpect_complete_serve P (x := x₂) hv hpos2 (P.optVal k)
          dsimp only [x₁, x₂] at hs1 hs2
          rw [hs2, hs1, P.totalArrivalRate_def]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
        have harr_nn : 0 ≤ ∑ m ∈ (Finset.univ : Finset P.DemandPoint),
            P.lam m * (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) :=
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.lam_pos m).le (sub_nonneg.mpr (harr_le m))
        linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI2 v q l)),
          mul_nonneg (mul_nonneg P.uniformizationStep_pos.le (P.mu_pos i).le)
            (sub_nonneg.mpr hdec_le),
          mul_nonneg P.uniformizationStep_pos.le harr_nn]
    · have hself_bd := self_bd_arr P
      have hdiff : P.stepExpect x₂ v (P.optVal k) - P.stepExpect x₁ v (P.optVal k) =
          (1 - P.totalArrivalRate * P.uniformizationStep) * (P.optVal k x₂ - P.optVal k x₁) +
          P.uniformizationStep * ∑ m : P.DemandPoint, P.lam m *
            (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) := by
        have hs1 := stepExpect_complete_idle P (x := x₁) (Or.inl hv) (P.optVal k)
        have hs2 := stepExpect_complete_idle P (x := x₂) (Or.inl hv) (P.optVal k)
        dsimp only [x₁, x₂] at hs1 hs2
        rw [hs2, hs1, P.totalArrivalRate_def]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      have harr_nn : 0 ≤ ∑ m ∈ (Finset.univ : Finset P.DemandPoint),
          P.lam m * (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.lam_pos m).le (sub_nonneg.mpr (harr_le m))
      linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI2 v q l)),
        mul_nonneg P.uniformizationStep_pos.le harr_nn]
  · have hself_bd := self_bd_of_le P P.switchRate_le_maxServiceSwitchRate
    have hm1 : x₁.moveTo P a = ⟨a, q⟩ :=
      State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
    have hm2 : x₂.moveTo P a = ⟨a, q + basisVec P l⟩ :=
      State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
    have hdiff : P.stepExpect x₂ a (P.optVal k) - P.stepExpect x₁ a (P.optVal k) =
        (1 - (P.totalArrivalRate + P.switchRate) * P.uniformizationStep) *
          (P.optVal k x₂ - P.optVal k x₁) +
        P.uniformizationStep * P.switchRate *
          (P.optVal k ⟨a, q + basisVec P l⟩ - P.optVal k ⟨a, q⟩) +
        P.uniformizationStep * ∑ m : P.DemandPoint, P.lam m *
          (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) := by
      rw [stepExpect_complete_switch P hG ha, stepExpect_complete_switch P hG ha,
        hm1, hm2, P.totalArrivalRate_def]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have harr_nn : 0 ≤ ∑ m ∈ (Finset.univ : Finset P.DemandPoint),
        P.lam m * (P.optVal k (x₂.incrQueue P m) - P.optVal k (x₁.incrQueue P m)) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.lam_pos m).le (sub_nonneg.mpr (harr_le m))
    linarith [mul_nonneg hself_bd (sub_nonneg.mpr (hI2 v q l)),
      mul_nonneg (mul_nonneg P.uniformizationStep_pos.le P.switchRate_pos.le)
        (sub_nonneg.mpr (hI2 a q l)),
      mul_nonneg P.uniformizationStep_pos.le harr_nn]

lemma complete_bellman_serve_optimal (P : SchedulingNetwork V) (hG : P.graph = ⊤)
    (hhom : P.IsHomogeneous) {k : ℕ} (hk : completeInvariants P k)
    {i : P.DemandPoint} {q : P.DemandPoint → ℕ} (hq : 1 ≤ q i) (a : V) :
    P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) ≤
      P.stepExpect ⟨(i : V), q⟩ a (P.optVal k) := by
  classical
  by_cases ha : a = (i : V)
  · subst ha; exact le_rfl
  · rcases hk with ⟨_, _, hI2, _, hI3b, hJ1, _, hI4⟩
    set w : P.DemandPoint → ℕ := Function.update q i (q i - 1)
    have hq_eq : q = w + basisVec P i := by
      funext m; by_cases hm : m = i
      · subst hm; simp [w, basisVec_self]; omega
      · simp [w, hm, basisVec_ne P hm]
    have hcore : P.switchRate * (P.optVal k ⟨(i : V), q⟩ - P.optVal k ⟨a, q⟩) ≤
        P.homMu * (P.optVal k ⟨(i : V), q⟩ - P.optVal k ⟨(i : V), w⟩) := by
      by_cases haD : a ∈ P.demandPoints
      · set j : P.DemandPoint := ⟨a, haD⟩
        have hij : i ≠ j := fun h ↦ ha (congrArg Subtype.val h.symm)
        have h1 := hI4 i j w hij
        have h2 := hJ1 i j w
        rw [← hq_eq] at h1
        have h2s : P.switchRate * P.optVal k ⟨(j : V), w + basisVec P j⟩ ≤
            P.switchRate * P.optVal k ⟨(j : V), w + basisVec P i⟩ :=
          mul_le_mul_of_nonneg_left h2 P.switchRate_pos.le
        rw [← hq_eq] at h2s
        linarith
      · have h_iu : P.optVal k ⟨(i : V), q⟩ ≤ P.optVal k ⟨a, q⟩ := hI3b i a haD q
        have h_iw : P.optVal k ⟨(i : V), w⟩ ≤ P.optVal k ⟨(i : V), q⟩ := by
          rw [hq_eq]; exact hI2 (i : V) w i
        linarith [mul_nonpos_of_nonneg_of_nonpos P.switchRate_pos.le (sub_nonpos.mpr h_iu),
          mul_nonneg P.homMu_pos.le (sub_nonneg.mpr h_iw)]
    have hdec : (⟨(i : V), q⟩ : State P).decrQueue P i = ⟨(i : V), w⟩ := by
      ext1
      · exact State.decrQueue_loc P _ i
      · funext m; by_cases hm : m = i
        · subst hm; rw [State.decrQueue_queue_same]; simp [w]
        · rw [State.decrQueue_queue_ne P _ hm]; simp [w, hm]
    have hmove : (⟨(i : V), q⟩ : State P).moveTo P a = ⟨a, q⟩ :=
      State.ext (State.moveTo_loc P _ _) (State.moveTo_queue P _ _)
    have hdiff : P.stepExpect ⟨(i : V), q⟩ a (P.optVal k) -
        P.stepExpect ⟨(i : V), q⟩ (i : V) (P.optVal k) =
        P.uniformizationStep * (P.homMu * (P.optVal k ⟨(i : V), q⟩ - P.optVal k ⟨(i : V), w⟩) -
          P.switchRate * (P.optVal k ⟨(i : V), q⟩ - P.optVal k ⟨a, q⟩)) := by
      rw [stepExpect_complete_switch P hG ha,
        show (i : V) = (⟨(i : V), q⟩ : State P).loc from rfl,
        stepExpect_complete_serve P i.2 hq, hhom.mu_eq i, hdec, hmove]; ring
    linarith [mul_nonneg P.uniformizationStep_pos.le (sub_nonneg.mpr hcore)]

lemma optVal_move_units_le (P : SchedulingNetwork V) {k : ℕ}
    (hJ1 : ∀ (i j : P.DemandPoint) (z : P.DemandPoint → ℕ),
      P.optVal k ⟨(j : V), z + basisVec P j⟩ ≤ P.optVal k ⟨(j : V), z + basisVec P i⟩)
    (i j : P.DemandPoint) : ∀ (m : ℕ) (y : P.DemandPoint → ℕ),
      P.optVal k ⟨(i : V), y + m • basisVec P i⟩ ≤ P.optVal k ⟨(i : V), y + m • basisVec P j⟩
  | 0, y => by simp
  | m + 1, y => by
    have h1 := hJ1 j i (y + m • basisVec P i)
    have h2 := optVal_move_units_le P hJ1 i j m (y + basisVec P j)
    have heq1 : y + (m + 1) • basisVec P i = (y + m • basisVec P i) + basisVec P i := by
      funext l; dsimp [Pi.add_def, Pi.smul_apply]; ring
    have heq2 : (y + m • basisVec P i) + basisVec P j = (y + basisVec P j) + m • basisVec P i := by
      funext l; dsimp [Pi.add_def]; ring
    have heq3 : (y + basisVec P j) + m • basisVec P j = y + (m + 1) • basisVec P j := by
      funext l; dsimp [Pi.add_def, Pi.smul_apply]; ring
    rw [heq1]; exact h1.trans (by rw [heq2]; exact h2.trans (by rw [heq3]))

lemma optVal_swap_ge_le (P : SchedulingNetwork V) {k : ℕ}
    (hI1 : ∀ (σ : Equiv.Perm P.DemandPoint) (v : V) (q : P.DemandPoint → ℕ),
      P.optVal k ⟨permNode P σ v, fun l ↦ q (σ.symm l)⟩ = P.optVal k ⟨v, q⟩)
    (hJ1 : ∀ (i j : P.DemandPoint) (z : P.DemandPoint → ℕ),
      P.optVal k ⟨(j : V), z + basisVec P j⟩ ≤ P.optVal k ⟨(j : V), z + basisVec P i⟩)
    {i j : P.DemandPoint} (z : P.DemandPoint → ℕ) (hz : z j ≤ z i) :
    P.optVal k ⟨(i : V), z + basisVec P j⟩ ≤ P.optVal k ⟨(j : V), z + basisVec P i⟩ := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  · set σ := Equiv.swap i j
    have hloc : permNode P σ (j : V) = (i : V) := by rw [permNode_demand]; simp [σ]
    have hsym := hI1 σ (j : V) (z + basisVec P i)
    rw [hloc] at hsym; rw [← hsym]
    set m : ℕ := z i - z j
    set y : P.DemandPoint → ℕ := Function.update (Function.update z i (z j)) j (z j + 1)
    have h_lhs : z + basisVec P j = y + m • basisVec P i := by
      funext l; by_cases hli : l = i
      · rw [hli]; dsimp only [Pi.add_def, Pi.smul_apply, y, m]
        rw [Function.update_of_ne hij, Function.update_self, basisVec_self, basisVec_ne P hij]
        simp; omega
      · by_cases hlj : l = j
        · rw [hlj]; dsimp only [Pi.add_def, Pi.smul_apply, y]
          rw [Function.update_self, basisVec_self, basisVec_ne P hij.symm]; simp
        · dsimp only [Pi.add_def, Pi.smul_apply, y]
          rw [Function.update_of_ne hlj, Function.update_of_ne hli, basisVec_ne P hli,
            basisVec_ne P hlj]; simp
    have h_rhs : (fun l ↦ (z + basisVec P i) (σ.symm l)) = y + m • basisVec P j := by
      funext l; by_cases hli : l = i
      · rw [hli]; dsimp only [Pi.add_def, Pi.smul_apply, σ, y]
        rw [Equiv.symm_swap, Equiv.swap_apply_left, Function.update_of_ne hij,
          Function.update_self, basisVec_ne P hij.symm, basisVec_ne P hij]; simp
      · by_cases hlj : l = j
        · rw [hlj]; dsimp only [Pi.add_def, Pi.smul_apply, σ, y, m]
          rw [Equiv.symm_swap, Equiv.swap_apply_right, Function.update_self]
          simp only [basisVec_self]; simp; omega
        · dsimp only [Pi.add_def, Pi.smul_apply, σ, y]
          rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hli hlj,
            Function.update_of_ne hlj, Function.update_of_ne hli,
            basisVec_ne P hli, basisVec_ne P hlj]; simp
    rw [h_lhs, h_rhs]; exact optVal_move_units_le P hJ1 i j m y

end CompleteBellmanBase

end Papers.arxiv_2509_06578
