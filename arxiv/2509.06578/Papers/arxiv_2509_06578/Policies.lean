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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import Papers.arxiv_2509_06578.Defs

/-!
# Admissible Policies, Trajectory Measures, Cost Criteria, and Phase-Type Extension

Policies, canonical path measures, long-run average and discounted cost/reward criteria, and the
phase-type service and edge-dependent switching extension (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.StationaryPolicy`, `Papers.arxiv_2509_06578.AdmissiblePolicy`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.policyTrajMeasure`: deterministic stationary and
  general history-dependent randomized admissible policies and their canonical Ionescu-Tulcea
  trajectory measures on $\mathbb{N} \to S$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.policyTrajMeasure_toAdmissible_eq_markovChainLaw`:
  identification of the trajectory law of $\theta.\mathrm{toAdmissible}$ with
  `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2509_06578.SchedulingNetwork.avgCost`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.IsStablePolicy`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.IsOptimalPolicy`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.IsOptimalStationaryPolicy`: long-run expected
  average holding cost, stability, and optimality criteria.
* `Papers.arxiv_2509_06578.SchedulingNetwork.discountedCost`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.discountedRewardFn`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.rewardRate`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.discountedReward`: expected total $\alpha$-discounted
  holding cost, single-step discounted reward, undiscounted reward rate, and total discounted
  reward.
* `Papers.arxiv_2509_06578.PhaseTypeNetwork`: phase-type service and edge-dependent switching
  generalization.

## Source correspondence

* Section 2, Equation `\label{avg_cost}`, and Remark
  `\label{remark1}` of `Tian_Shone_2025.tex`.
* Section 3, Equations `\label{disc_cost}`, and the phase-type reward remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section Policies

variable {V : Type*} [Fintype V]

/-- Probability mass function $p_{\mathbf{x},\cdot}(a)$ on `State P` induced by action `a` at
state `x`. -/
noncomputable def SchedulingNetwork.stepPMF (P : SchedulingNetwork V) (x : State P)
    (a : V) : PMF (State P) :=
  PMF.ofFinset (fun y ↦ ENNReal.ofReal (P.stepProb x a y)) (P.stepSupport x a)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ P.stepProb_nonneg x a y),
        P.sum_stepProb_stepSupport, ENNReal.ofReal_one])
    (fun y hy ↦ by rw [P.stepProb_eq_zero_of_notMem_stepSupport hy, ENNReal.ofReal_zero])

@[simp]
lemma SchedulingNetwork.stepPMF_apply (P : SchedulingNetwork V) (x : State P) (a : V)
    (y : State P) : P.stepPMF x a y = ENNReal.ofReal (P.stepProb x a y) := by
  simp [SchedulingNetwork.stepPMF]

lemma SchedulingNetwork.toReal_stepPMF_apply (P : SchedulingNetwork V) (x : State P) (a : V)
    (y : State P) : (P.stepPMF x a y).toReal = P.stepProb x a y := by
  rw [P.stepPMF_apply, ENNReal.toReal_ofReal (P.stepProb_nonneg x a y)]

/-- Expected value of `g : State P → ℝ` after one step from `x` under action `a`. -/
noncomputable def SchedulingNetwork.stepExpect (P : SchedulingNetwork V) (x : State P)
    (a : V) (g : State P → ℝ) : ℝ :=
  ∑ y ∈ P.stepSupport x a, P.stepProb x a y * g y

lemma SchedulingNetwork.stepExpect_def (P : SchedulingNetwork V) (x : State P) (a : V)
    (g : State P → ℝ) :
    P.stepExpect x a g = ∑ y ∈ P.stepSupport x a, P.stepProb x a y * g y := by
  rfl

@[simp]
lemma SchedulingNetwork.stepExpect_const (P : SchedulingNetwork V) (x : State P) (a : V)
    (c : ℝ) : P.stepExpect x a (fun _ ↦ c) = c := by
  simp [SchedulingNetwork.stepExpect, ← Finset.sum_mul, P.sum_stepProb_stepSupport]

lemma SchedulingNetwork.stepExpect_mono (P : SchedulingNetwork V) (x : State P) (a : V)
    {g₁ g₂ : State P → ℝ} (hle : ∀ y, g₁ y ≤ g₂ y) :
    P.stepExpect x a g₁ ≤ P.stepExpect x a g₂ :=
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hle y) (P.stepProb_nonneg x a y)

lemma SchedulingNetwork.stepExpect_add (P : SchedulingNetwork V) (x : State P) (a : V)
    (g₁ g₂ : State P → ℝ) :
    P.stepExpect x a (fun y ↦ g₁ y + g₂ y) = P.stepExpect x a g₁ + P.stepExpect x a g₂ := by
  simp [SchedulingNetwork.stepExpect, mul_add, Finset.sum_add_distrib]

lemma SchedulingNetwork.stepExpect_smul (P : SchedulingNetwork V) (x : State P) (a : V)
    (c : ℝ) (g : State P → ℝ) :
    P.stepExpect x a (fun y ↦ c * g y) = c * P.stepExpect x a g := by
  simp only [SchedulingNetwork.stepExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Explicit generator decomposition of the one-step expectation `stepExpect`:
$\sum_y p_{x,y}(a) g(y) = g(x) + \Delta \sum_y q_{x,y}(a) (g(y) - g(x))$. -/
lemma SchedulingNetwork.stepExpect_eq (P : SchedulingNetwork V) (x : State P) (a : V)
    (g : State P → ℝ) :
    P.stepExpect x a g = g x + P.uniformizationStep * (
      (∑ i : P.DemandPoint, P.lam i * (g (x.incrQueue P i) - g x)) +
      P.serviceOutTerm x a (fun i ↦ g (x.decrQueue P i) - g x) +
      P.switchOutTerm x a (g (x.moveTo P a) - g x)) := by
  classical
  unfold SchedulingNetwork.stepExpect
  rw [← Finset.sum_erase_add _ _ (P.mem_stepSupport_self x a), P.stepProb_self]
  have herase : ∑ y ∈ (P.stepSupport x a).erase x, P.stepProb x a y * g y =
      P.uniformizationStep * (∑ y ∈ P.stepSupport x a, P.offDiagRate x a y * g y) := by
    rw [← Finset.sum_erase_add (P.stepSupport x a) (fun y ↦ P.offDiagRate x a y * g y)
      (P.mem_stepSupport_self x a), P.offDiagRate_self, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [P.stepProb_of_ne a (Finset.ne_of_mem_erase hy)]
    ring
  rw [herase, P.sum_offDiagRate_mul_stepSupport, P.totalOutRate_def, P.totalArrivalRate_def]
  have harr : ∑ i : P.DemandPoint, P.lam i * (g (x.incrQueue P i) - g x) =
      (∑ i : P.DemandPoint, P.lam i * g (x.incrQueue P i)) -
      (∑ i : P.DemandPoint, P.lam i) * g x := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hserv : P.serviceOutTerm x a (fun i ↦ g (x.decrQueue P i) - g x) =
      P.serviceOutTerm x a (fun i ↦ g (x.decrQueue P i)) -
      P.serviceOutTerm x a (fun _ ↦ 1) * g x := by
    by_cases hD : x.loc ∈ P.demandPoints
    · by_cases hcond : a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩
      · rw [P.serviceOutTerm_of_serve hD hcond.1 hcond.2,
          P.serviceOutTerm_of_serve hD hcond.1 hcond.2,
          P.serviceOutTerm_of_serve hD hcond.1 hcond.2]
        ring
      · by_cases ha : a = x.loc
        · have hq0 : x.queue ⟨x.loc, hD⟩ = 0 :=
            Nat.eq_zero_of_not_pos fun hpos ↦ hcond ⟨ha, hpos⟩
          rw [P.serviceOutTerm_of_queue_zero a hD hq0,
            P.serviceOutTerm_of_queue_zero a hD hq0,
            P.serviceOutTerm_of_queue_zero a hD hq0]
          ring
        · rw [P.serviceOutTerm_of_ne_loc ha, P.serviceOutTerm_of_ne_loc ha,
            P.serviceOutTerm_of_ne_loc ha]
          ring
    · rw [P.serviceOutTerm_of_notMem a hD, P.serviceOutTerm_of_notMem a hD,
        P.serviceOutTerm_of_notMem a hD]
      ring
  have hsw : P.switchOutTerm x a (g (x.moveTo P a) - g x) =
      P.switchOutTerm x a (g (x.moveTo P a)) - P.switchOutTerm x a 1 * g x := by
    by_cases hadj : P.graph.Adj x.loc a
    · rw [P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj]
      ring
    · rw [P.switchOutTerm_of_not_adj hadj, P.switchOutTerm_of_not_adj hadj,
        P.switchOutTerm_of_not_adj hadj]
      ring
  rw [harr, hserv, hsw]
  ring

/-- Deterministic stationary policy $\theta$ choosing $\theta(\mathbf{x}) \in A_{\mathbf{x}}$ at
every state $\mathbf{x} \in S$. -/
@[ext]
structure StationaryPolicy (P : SchedulingNetwork V) where
  /-- Action $\theta(\mathbf{x}) \in V$ chosen at state $\mathbf{x}$. -/
  act : State P → V
  /-- Feasibility constraint $\theta(\mathbf{x}) \in A_{\mathbf{x}}$ for all $\mathbf{x} \in S$. -/
  act_mem : ∀ x : State P, act x ∈ P.actionSet x

/-- Function coercion evaluating a stationary policy on a state. -/
instance instCoeFunStationaryPolicy (P : SchedulingNetwork V) :
    CoeFun (StationaryPolicy P) (fun _ ↦ State P → V) :=
  ⟨StationaryPolicy.act⟩

/-- General history-dependent, possibly randomized admissible policy $\pi \in \Theta$: at each
time step $t \in \mathbb{N}$ and state history $h : \mathrm{Iic}\,t \to S$, $\pi$ selects a
probability distribution over the feasible action set $A_{h(t)}$. -/
@[ext]
structure AdmissiblePolicy (P : SchedulingNetwork V) where
  /-- Randomized action rule $\pi_t(h) \in \mathrm{PMF}(A_{h(t)})$ at time $t$ and history $h$. -/
  rule : (t : ℕ) → (h : Finset.Iic t → State P) →
    PMF {a : V // a ∈ P.actionSet (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)}

/-- Canonical embedding of a deterministic stationary policy $\theta$ into $\Theta$. -/
noncomputable def StationaryPolicy.toAdmissible {P : SchedulingNetwork V}
    (θ : StationaryPolicy P) : AdmissiblePolicy P where
  rule t h :=
    let x := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
    PMF.pure ⟨θ x, θ.act_mem x⟩

@[simp]
lemma StationaryPolicy.toAdmissible_rule {P : SchedulingNetwork V} (θ : StationaryPolicy P)
    (t : ℕ) (h : Finset.Iic t → State P) :
    θ.toAdmissible.rule t h =
      PMF.pure ⟨θ (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩),
        θ.act_mem (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)⟩ := by
  rfl

/-- Single-step Markov transition kernel on `State P` induced by a stationary policy $\theta$. -/
noncomputable def SchedulingNetwork.policyKernel (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) : Kernel (State P) (State P) :=
  Kernel.ofPMF (fun x ↦ P.stepPMF x (θ x))

lemma SchedulingNetwork.policyKernel_def (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    P.policyKernel θ = Kernel.ofPMF (fun x ↦ P.stepPMF x (θ x)) := by
  rfl

/-- Markov kernel instance for `policyKernel`. -/
instance instIsMarkovKernelPolicyKernel (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    IsMarkovKernel (P.policyKernel θ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

@[simp]
lemma SchedulingNetwork.policyKernel_apply_singleton (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x y : State P) :
    P.policyKernel θ x {y} = ENNReal.ofReal (P.stepProb x (θ x) y) := by
  rw [SchedulingNetwork.policyKernel, Kernel.ofPMF_apply_singleton, P.stepPMF_apply]

/-- History-dependent transition kernel at step $t$ induced by an admissible policy $\pi$. -/
noncomputable def AdmissiblePolicy.stepKernel {P : SchedulingNetwork V}
    (π : AdmissiblePolicy P) (t : ℕ) :
    Kernel (Finset.Iic t → State P) (State P) :=
  Kernel.ofPMF (fun h ↦
    let x := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
    (π.rule t h).bind (fun a ↦ P.stepPMF x a.1))

lemma AdmissiblePolicy.stepKernel_def {P : SchedulingNetwork V} (π : AdmissiblePolicy P)
    (t : ℕ) :
    π.stepKernel t = Kernel.ofPMF (fun h ↦
      let x := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
      (π.rule t h).bind (fun a ↦ P.stepPMF x a.1)) := by
  rfl

/-- Markov kernel instance for `AdmissiblePolicy.stepKernel`. -/
instance instIsMarkovKernelAdmissibleStep {P : SchedulingNetwork V}
    (π : AdmissiblePolicy P) (t : ℕ) : IsMarkovKernel (π.stepKernel t) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Canonical trajectory probability measure $\mathbb{P}_{\pi,\mathbf{x}}$ on $\mathbb{N} \to S$
started at $\mathbf{x}(0) = \mathbf{x}$ under an admissible policy $\pi \in \Theta$. -/
noncomputable def SchedulingNetwork.policyTrajMeasure (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (x : State P) : Measure (ℕ → State P) :=
  Kernel.trajMeasure (X := fun _ ↦ State P) (Measure.dirac x) π.stepKernel

lemma SchedulingNetwork.policyTrajMeasure_def (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (x : State P) :
    P.policyTrajMeasure π x =
      Kernel.trajMeasure (X := fun _ ↦ State P) (Measure.dirac x) π.stepKernel := by
  rfl

/-- Probability measure instance for `policyTrajMeasure`. -/
instance instIsProbabilityMeasurePolicyTraj (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (x : State P) :
    IsProbabilityMeasure (P.policyTrajMeasure π x) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

@[simp]
lemma SchedulingNetwork.policyTrajMeasure_map_eval_zero (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (x : State P) :
    (P.policyTrajMeasure π x).map (fun ω ↦ ω 0) = Measure.dirac x := by
  have h0 : (P.policyTrajMeasure π x).map (Preorder.frestrictLe 0) =
      (Measure.dirac x).map
        (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ State P).symm := by
    rw [SchedulingNetwork.policyTrajMeasure, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have hcomp : (fun ω : ℕ → State P ↦ ω 0) =
      (fun u : (Finset.Iic (0 : ℕ) → State P) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  have hid : (fun u : (Finset.Iic (0 : ℕ) → State P) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ State P).symm = id := by
    funext y
    simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc (P.policyTrajMeasure π x).map (fun ω ↦ ω 0)
      = ((P.policyTrajMeasure π x).map (Preorder.frestrictLe 0)).map
          (fun u : (Finset.Iic (0 : ℕ) → State P) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) := by
        rw [Measure.map_map (μ := P.policyTrajMeasure π x) (f := Preorder.frestrictLe 0)
          (g := fun u : (Finset.Iic (0 : ℕ) → State P) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (by fun_prop) (Preorder.measurable_frestrictLe 0), hcomp]
    _ = Measure.dirac x := by
        rw [h0, Measure.map_map (μ := Measure.dirac x)
          (f := ⇑(MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ State P).symm)
          (g := fun u : (Finset.Iic (0 : ℕ) → State P) ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

private def iicEquivFinState (P : SchedulingNetwork V) (n : ℕ) :
    (Finset.Iic n → State P) ≃ᵐ (Fin (n + 1) → State P) where
  toFun u i := u ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
  invFun w j := w ⟨j.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp j.2)⟩
  left_inv u := by funext j; rfl
  right_inv w := by funext i; rfl
  measurable_toFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Equivalence of the trajectory measure of $\theta.\mathrm{toAdmissible}$ with the homogeneous
Markov chain path law `TauCeti.Probability.markovChainLaw`. -/
theorem SchedulingNetwork.policyTrajMeasure_toAdmissible_eq_markovChainLaw
    (P : SchedulingNetwork V) (θ : StationaryPolicy P) (x : State P) :
    P.policyTrajMeasure θ.toAdmissible x =
      TauCeti.Probability.markovChainLaw (Measure.dirac x) (P.policyKernel θ) := by
  apply Measure.eq_markovChainLaw (Measure.dirac x) (P.policyKernel θ)
    (P.policyTrajMeasure_map_eval_zero θ.toAdmissible x)
  intro n
  let e := iicEquivFinState P n
  have he : Measurable e := e.measurable
  have hmap : Measurable (Prod.map e (id : State P → State P)) := he.prodMap measurable_id
  have hstep : θ.toAdmissible.stepKernel n =
      ((P.policyKernel θ).comap (fun w : Fin (n + 1) → State P ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).comap e he := by
    ext u s _
    simp [AdmissiblePolicy.stepKernel, StationaryPolicy.toAdmissible,
      SchedulingNetwork.policyKernel, Kernel.ofPMF_apply, PMF.pure_bind,
      Kernel.comap_apply, e, iicEquivFinState]
  calc (P.policyTrajMeasure θ.toAdmissible x).map
        (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))
      = ((P.policyTrajMeasure θ.toAdmissible x).map
          (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).map (Prod.map e id) := by
        rw [Measure.map_map hmap (by fun_prop)]
        rfl
    _ = (((P.policyTrajMeasure θ.toAdmissible x).map (Preorder.frestrictLe n)) ⊗ₘ
          θ.toAdmissible.stepKernel n).map (Prod.map e id) := by
        rw [SchedulingNetwork.policyTrajMeasure,
          ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    _ = ((P.policyTrajMeasure θ.toAdmissible x).map (Preorder.frestrictLe n)).map e ⊗ₘ
          (P.policyKernel θ).comap (fun w : Fin (n + 1) → State P ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
        rw [hstep]
        exact Measure.map_prodMap_compProd_comap _ _ he
    _ = _ := by
        rw [Measure.map_map he (Preorder.measurable_frestrictLe n)]
        rfl

/-- Expected $T$-stage cumulative holding cost $\mathbb{E}_\pi[\sum_{t=0}^{T-1} f(\mathbf{x}(t))
\mid \mathbf{x}(0) = \mathbf{x}]$, valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def SchedulingNetwork.finiteHorizonCost (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (T : ℕ) (x : State P) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (P.holdingCostFn (ω t)) ∂(P.policyTrajMeasure π x)

lemma SchedulingNetwork.finiteHorizonCost_def (P : SchedulingNetwork V) (π : AdmissiblePolicy P)
    (T : ℕ) (x : State P) :
    P.finiteHorizonCost π T x =
      ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (P.holdingCostFn (ω t))
        ∂(P.policyTrajMeasure π x) := by
  rfl

@[simp]
lemma SchedulingNetwork.finiteHorizonCost_zero (P : SchedulingNetwork V) (π : AdmissiblePolicy P)
    (x : State P) : P.finiteHorizonCost π 0 x = 0 := by
  simp [SchedulingNetwork.finiteHorizonCost]

/-- Long-run expected average holding cost $g_\pi(\mathbf{x}) = \liminf_{T \to \infty} T^{-1}
\mathbb{E}_\pi[\sum_{t=0}^{T-1} f(\mathbf{x}(t)) \mid \mathbf{x}(0) = \mathbf{x}]$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def SchedulingNetwork.avgCost (P : SchedulingNetwork V)
    (π : AdmissiblePolicy P) (x : State P) : ℝ≥0∞ :=
  Filter.liminf (fun T : ℕ ↦ P.finiteHorizonCost π T x / (T : ℝ≥0∞)) Filter.atTop

lemma SchedulingNetwork.avgCost_def (P : SchedulingNetwork V) (π : AdmissiblePolicy P)
    (x : State P) :
    P.avgCost π x =
      Filter.liminf (fun T : ℕ ↦ P.finiteHorizonCost π T x / (T : ℝ≥0∞)) Filter.atTop := by
  rfl

/-- Average holding cost $g_\theta(\mathbf{x})$ of a deterministic stationary policy $\theta$. -/
noncomputable def SchedulingNetwork.stationaryAvgCost (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) : ℝ≥0∞ :=
  P.avgCost θ.toAdmissible x

lemma SchedulingNetwork.stationaryAvgCost_def (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (x : State P) : P.stationaryAvgCost θ x = P.avgCost θ.toAdmissible x := by
  rfl

/-- Stability of the scheduling system under a deterministic stationary policy $\theta$: there
exists a finite state-independent constant $g_\theta \in \mathbb{R}_{\ge 0}$ such that
$g_\theta(\mathbf{x}) = g_\theta < \infty$ for all $\mathbf{x} \in S$. -/
def SchedulingNetwork.IsStablePolicy (P : SchedulingNetwork V) (θ : StationaryPolicy P) : Prop :=
  ∃ g : ℝ, 0 ≤ g ∧ ∀ x : State P, P.stationaryAvgCost θ x = ENNReal.ofReal g

@[simp]
lemma SchedulingNetwork.isStablePolicy_iff (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    P.IsStablePolicy θ ↔
      ∃ g : ℝ, 0 ≤ g ∧ ∀ x : State P, P.stationaryAvgCost θ x = ENNReal.ofReal g := by
  rfl

lemma SchedulingNetwork.IsStablePolicy.stationaryAvgCost_lt_top {P : SchedulingNetwork V}
    {θ : StationaryPolicy P} (h : P.IsStablePolicy θ) (x : State P) :
    P.stationaryAvgCost θ x < ⊤ := by
  rcases h with ⟨g, _, hg⟩
  rw [hg x]
  exact ENNReal.ofReal_lt_top

/-- Long-run average cost optimality of an admissible policy $\pi^* \in \Theta$:
$g_{\pi^*}(\mathbf{x}) \le g_\pi(\mathbf{x})$ for all admissible policies $\pi \in \Theta$ and all
initial states $\mathbf{x} \in S$. -/
def SchedulingNetwork.IsOptimalPolicy (P : SchedulingNetwork V) (πStar : AdmissiblePolicy P) :
    Prop :=
  ∀ (π : AdmissiblePolicy P) (x : State P), P.avgCost πStar x ≤ P.avgCost π x

@[simp]
lemma SchedulingNetwork.isOptimalPolicy_iff (P : SchedulingNetwork V)
    (πStar : AdmissiblePolicy P) :
    P.IsOptimalPolicy πStar ↔
      ∀ (π : AdmissiblePolicy P) (x : State P), P.avgCost πStar x ≤ P.avgCost π x := by
  rfl

/-- Long-run average cost optimality of a deterministic stationary policy $\theta^*$ among all
admissible policies $\Theta$. -/
def SchedulingNetwork.IsOptimalStationaryPolicy (P : SchedulingNetwork V)
    (θStar : StationaryPolicy P) : Prop :=
  P.IsOptimalPolicy θStar.toAdmissible

@[simp]
lemma SchedulingNetwork.isOptimalStationaryPolicy_iff (P : SchedulingNetwork V)
    (θStar : StationaryPolicy P) :
    P.IsOptimalStationaryPolicy θStar ↔
      ∀ (π : AdmissiblePolicy P) (x : State P),
        P.stationaryAvgCost θStar x ≤ P.avgCost π x := by
  simp [SchedulingNetwork.IsOptimalStationaryPolicy, SchedulingNetwork.stationaryAvgCost_def]

/-- Expected total $\alpha$-discounted holding cost $V_\pi(\mathbf{x}) = \mathbb{E}_\pi[
\sum_{t=0}^\infty \alpha^t f(\mathbf{x}(t)) \mid \mathbf{x}(0) = \mathbf{x}]$ in $\mathbb{R}$. -/
noncomputable def SchedulingNetwork.discountedCost (P : SchedulingNetwork V) (α : ℝ)
    (π : AdmissiblePolicy P) (x : State P) : ℝ :=
  ∑' t : ℕ, α ^ t * ∫ ω, P.holdingCostFn (ω t) ∂(P.policyTrajMeasure π x)

lemma SchedulingNetwork.discountedCost_def (P : SchedulingNetwork V) (α : ℝ)
    (π : AdmissiblePolicy P) (x : State P) :
    P.discountedCost α π x =
      ∑' t : ℕ, α ^ t * ∫ ω, P.holdingCostFn (ω t) ∂(P.policyTrajMeasure π x) := by
  rfl

/-- Single-step discounted reward $w(\mathbf{x}, a) = \frac{\alpha c_i \mu_i}{1 - \alpha}$ when
$v(\mathbf{x}) = i \in D$, $x_i \ge 1$, and $a = v(\mathbf{x})$, and $0$ otherwise. -/
noncomputable def SchedulingNetwork.discountedRewardFn (P : SchedulingNetwork V) (α : ℝ)
    (x : State P) (a : V) : ℝ := by
  classical
  exact if hD : x.loc ∈ P.demandPoints then
    if 1 ≤ x.queue ⟨x.loc, hD⟩ ∧ a = x.loc then
      α * P.cost ⟨x.loc, hD⟩ * P.mu ⟨x.loc, hD⟩ / (1 - α)
    else 0
  else 0

/-- Undiscounted single-step reward rate $r(\mathbf{x}, a) = c_i \mu_i$ when $v(\mathbf{x}) = i
\in D$, $x_i \ge 1$, and $a = v(\mathbf{x})$, and $0$ otherwise. -/
noncomputable def SchedulingNetwork.rewardRate (P : SchedulingNetwork V) (x : State P)
    (a : V) : ℝ := by
  classical
  exact if hD : x.loc ∈ P.demandPoints then
    if 1 ≤ x.queue ⟨x.loc, hD⟩ ∧ a = x.loc then P.cost ⟨x.loc, hD⟩ * P.mu ⟨x.loc, hD⟩ else 0
  else 0

lemma SchedulingNetwork.rewardRate_of_serve (P : SchedulingNetwork V) {x : State P} {a : V}
    (hD : x.loc ∈ P.demandPoints) (ha : a = x.loc) (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) :
    P.rewardRate x a = P.cost ⟨x.loc, hD⟩ * P.mu ⟨x.loc, hD⟩ := by
  classical
  unfold SchedulingNetwork.rewardRate
  rw [dite_eq_left hD, ite_eq_left ⟨hq, ha⟩]

lemma SchedulingNetwork.rewardRate_of_queue_zero (P : SchedulingNetwork V) {x : State P} (a : V)
    (hD : x.loc ∈ P.demandPoints) (hq : x.queue ⟨x.loc, hD⟩ = 0) :
    P.rewardRate x a = 0 := by
  classical
  unfold SchedulingNetwork.rewardRate
  rw [dite_eq_left hD, ite_eq_right]
  rintro ⟨h1, _⟩
  omega

lemma SchedulingNetwork.rewardRate_of_ne_loc (P : SchedulingNetwork V) {x : State P} {a : V}
    (ha : a ≠ x.loc) : P.rewardRate x a = 0 := by
  classical
  unfold SchedulingNetwork.rewardRate
  by_cases hD : x.loc ∈ P.demandPoints
  · rw [dite_eq_left hD, ite_eq_right]
    rintro ⟨_, hloc⟩
    exact ha hloc
  · rw [dite_eq_right hD]

lemma SchedulingNetwork.rewardRate_of_notMem (P : SchedulingNetwork V) {x : State P} (a : V)
    (hD : x.loc ∉ P.demandPoints) : P.rewardRate x a = 0 := by
  classical
  unfold SchedulingNetwork.rewardRate
  rw [dite_eq_right hD]

lemma SchedulingNetwork.rewardRate_eq_serviceOutTerm (P : SchedulingNetwork V) (x : State P)
    (a : V) : P.rewardRate x a = P.serviceOutTerm x a P.cost := by
  by_cases hD : x.loc ∈ P.demandPoints
  · by_cases ha : a = x.loc
    · by_cases hq : 0 < x.queue ⟨x.loc, hD⟩
      · rw [P.rewardRate_of_serve hD ha hq, P.serviceOutTerm_of_serve hD ha hq, mul_comm]
      · have hq0 : x.queue ⟨x.loc, hD⟩ = 0 := Nat.eq_zero_of_not_pos hq
        rw [P.rewardRate_of_queue_zero a hD hq0, P.serviceOutTerm_of_queue_zero a hD hq0]
    · rw [P.rewardRate_of_ne_loc ha, P.serviceOutTerm_of_ne_loc ha]
  · rw [P.rewardRate_of_notMem a hD, P.serviceOutTerm_of_notMem a hD]

lemma SchedulingNetwork.discountedRewardFn_eq_mul_rewardRate (P : SchedulingNetwork V) (α : ℝ)
    (x : State P) (a : V) :
    P.discountedRewardFn α x a = (α / (1 - α)) * P.rewardRate x a := by
  classical
  unfold SchedulingNetwork.discountedRewardFn SchedulingNetwork.rewardRate
  by_cases hD : x.loc ∈ P.demandPoints
  · rw [dite_eq_left hD, dite_eq_left hD]
    split_ifs <;> ring
  · rw [dite_eq_right hD, dite_eq_right hD, mul_zero]

/-- Expected total $\alpha$-discounted reward $W_\theta(\mathbf{x}) = \mathbb{E}_\theta[
\sum_{t=0}^\infty \alpha^t w(\mathbf{x}(t), \theta(\mathbf{x}(t))) \mid \mathbf{x}(0) = \mathbf{x}]$
under a deterministic stationary policy $\theta$. -/
noncomputable def SchedulingNetwork.discountedReward (P : SchedulingNetwork V) (α : ℝ)
    (θ : StationaryPolicy P) (x : State P) : ℝ :=
  ∑' t : ℕ, α ^ t * ∫ ω, P.discountedRewardFn α (ω t) (θ (ω t))
    ∂(P.policyTrajMeasure θ.toAdmissible x)

lemma SchedulingNetwork.discountedReward_def (P : SchedulingNetwork V) (α : ℝ)
    (θ : StationaryPolicy P) (x : State P) :
    P.discountedReward α θ x =
      ∑' t : ℕ, α ^ t * ∫ ω, P.discountedRewardFn α (ω t) (θ (ω t))
        ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  rfl

end Policies

section PhaseType

/-- Phase-type service and edge/direction-dependent switching extension of the network scheduling
MDP: jobs at demand point $i \in D$ consist of $k_i \ge 1$ exponential service phases with phase
rates $\mu_i^{(r)} > 0$, remaining job count $y_i = \lceil x_i / k_i \rceil$, and directed edge
switching rates $\tau_{u,w} > 0$. -/
structure PhaseTypeNetwork (V : Type*) [Fintype V] where
  /-- Underlying undirected network graph $G = (V, E)$. -/
  graph : SimpleGraph V
  /-- Connectedness of the network graph $G$. -/
  connected : graph.Connected
  /-- Demand points $D \subseteq V$. -/
  demandPoints : Finset V
  /-- Non-emptiness of $D$. -/
  demandPoints_nonempty : demandPoints.Nonempty
  /-- Number of exponential service phases $k_i \ge 1$ per job at node $i$. -/
  numPhases : V → ℕ
  /-- Positivity of phase counts $k_i \ge 1$ at demand points. -/
  numPhases_pos : ∀ i ∈ demandPoints, 1 ≤ numPhases i
  /-- Arrival rate $\lambda_i > 0$ of new jobs (each adding $k_i$ phases) at node $i$. -/
  arrivalRate : V → ℝ
  /-- Phase-dependent service completion rate $\mu_i^{(r)} > 0$ for phase $r$. -/
  phaseServiceRate : (i : V) → Fin (numPhases i) → ℝ
  /-- Holding cost rate $c_i > 0$ per remaining job $y_i = \lceil x_i / k_i \rceil$. -/
  holdingCost : V → ℝ
  /-- Edge- and direction-dependent switching rate $\tau(u, w) > 0$ along edges of $G$. -/
  edgeSwitchRate : V → V → ℝ
  /-- Positivity of arrival rates at demand points. -/
  arrivalRate_pos : ∀ i ∈ demandPoints, 0 < arrivalRate i
  /-- Positivity of all service phase rates at demand points. -/
  phaseServiceRate_pos : ∀ i ∈ demandPoints, ∀ r : Fin (numPhases i), 0 < phaseServiceRate i r
  /-- Positivity of holding cost rates at demand points. -/
  holdingCost_pos : ∀ i ∈ demandPoints, 0 < holdingCost i
  /-- Positivity of directed edge switching rates on adjacent node pairs. -/
  edgeSwitchRate_pos : ∀ u w : V, graph.Adj u w → 0 < edgeSwitchRate u w

variable {V : Type*} [Fintype V]

/-- Remaining job count $y_i = \lceil x_i / k_i \rceil$ corresponding to $x_i$ remaining service
phases at a node with $k_i$ phases per job. -/
def phaseJobCount (phases numPhases : ℕ) : ℕ :=
  (phases + numPhases - 1) / numPhases

@[simp]
lemma phaseJobCount_zero (k : ℕ) : phaseJobCount 0 k = 0 := by
  cases k with
  | zero => simp [phaseJobCount]
  | succ m =>
    simp only [phaseJobCount, zero_add, Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self m)

@[simp]
lemma phaseJobCount_one (x : ℕ) : phaseJobCount x 1 = x := by
  simp [phaseJobCount]

/-- Single-step job-based holding cost $\sum_{i \in D} c_i \lceil x_i / k_i \rceil$ for a
phase-count state $(v, x)$ of a phase-type scheduling network. -/
noncomputable def PhaseTypeNetwork.holdingCostFn (Q : PhaseTypeNetwork V)
    (x : {v : V // v ∈ Q.demandPoints} → ℕ) : ℝ :=
  ∑ i : {v : V // v ∈ Q.demandPoints},
    Q.holdingCost i.1 * (phaseJobCount (x i) (Q.numPhases i.1) : ℝ)

/-- Phase-type undiscounted reward rate: a job completion (earning $c_i \mu_i^{(k_i)}$) is
possible in a single step if and only if the front job has exactly one phase remaining, i.e.,
$x_i \ge 1$ and $x_i \equiv 1 \pmod{k_i}$ (which for $k_i = 1$ reduces to $x_i \ge 1$). -/
noncomputable def PhaseTypeNetwork.rewardRate (Q : PhaseTypeNetwork V)
    (v : V) (x : {u : V // u ∈ Q.demandPoints} → ℕ) (a : V) : ℝ := by
  classical
  exact if hD : v ∈ Q.demandPoints then
    let i : {u : V // u ∈ Q.demandPoints} := ⟨v, hD⟩
    let k := Q.numPhases v
    have hk : 0 < k := Q.numPhases_pos v hD
    if 1 ≤ x i ∧ x i % k = 1 % k ∧ a = v then
      Q.holdingCost v * Q.phaseServiceRate v ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    else 0
  else 0

/-- Canonical embedding of an exponential `SchedulingNetwork` into `PhaseTypeNetwork` with
$k_i = 1$ phase per job and constant edge switching rate $\tau$. -/
@[expose]
def SchedulingNetwork.toPhaseType (P : SchedulingNetwork V) : PhaseTypeNetwork V where
  graph := P.graph
  connected := P.connected
  demandPoints := P.demandPoints
  demandPoints_nonempty := P.demandPoints_nonempty
  numPhases _ := 1
  numPhases_pos _ _ := le_rfl
  arrivalRate := P.arrivalRate
  phaseServiceRate i _ := P.serviceRate i
  holdingCost := P.holdingCost
  edgeSwitchRate _ _ := P.switchRate
  arrivalRate_pos := P.arrivalRate_pos
  phaseServiceRate_pos i hi _ := P.serviceRate_pos i hi
  holdingCost_pos := P.holdingCost_pos
  edgeSwitchRate_pos _ _ _ := P.switchRate_pos

@[simp]
lemma SchedulingNetwork.toPhaseType_holdingCostFn (P : SchedulingNetwork V) (x : State P) :
    P.toPhaseType.holdingCostFn x.queue = P.holdingCostFn x := by
  unfold PhaseTypeNetwork.holdingCostFn SchedulingNetwork.toPhaseType
  rw [P.holdingCostFn_def]
  simp [SchedulingNetwork.cost_def]

@[simp]
lemma SchedulingNetwork.toPhaseType_rewardRate (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.toPhaseType.rewardRate x.loc x.queue a = P.rewardRate x a := by
  classical
  unfold PhaseTypeNetwork.rewardRate SchedulingNetwork.rewardRate SchedulingNetwork.toPhaseType
  simp [Nat.mod_one, SchedulingNetwork.cost_mk, SchedulingNetwork.mu_mk]

end PhaseType

end Papers.arxiv_2509_06578
