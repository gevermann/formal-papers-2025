module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.LowerModel

import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Instance-Dependent Binary Regret Lower Bound (`arxiv-2506.15926v2`, §5 and Appendix D)

This module formalizes the adaptive KL chain rule and Theorems D.1 and 5.1 of Soumya Basu,
*"Competing Bandits in Matching Markets via Super Stability"* (`arXiv:2506.15926v2`) under
standard Lean axioms:

1. **Trajectories, policies, and trajectory measures**: `Traj`, `Policy`, `trajPMF`, `trajMeasure`,
   `expectedPulls`, `expectedBinaryRegretPolicy`, and `IsUniformlyGood`.
2. **Exact adaptive KL chain rule**: `klDiv_trajMeasure_eq` on `Traj N K T`.
3. **Centralized regret lower bounds**: Theorem D.1 (`thm_centralized_lower_combes`) and
   Theorem 5.1 (`thm_centralized_lower`), proved directly via the adaptive KL chain rule, binary
   event data-processing, Markov's inequality, and Bolzano–Weierstrass compactness, plus the
   strictly positive `Fin 1 × Fin 2` witness `exists_pos_primalLowerVal`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter GameTheory InformationTheory MeasureTheory Optimization.CrossEntropy ProbabilityTheory

namespace Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

@[instance_reducible]
private noncomputable def fintypePEquiv (N K : ℕ) : Fintype (Fin N ≃. Fin K) :=
  let _ := finite_pequiv (Fin N) (Fin K); Fintype.ofFinite _

section TrajectoryAndPolicy

/-- Finite-horizon trajectory space `Traj N K T` recording the chosen matching `M(t)` and observed
Bernoulli reward vectors `(Y(t), \tilde{Y}(t))` for rounds `t < T`. -/
@[ext]
structure Traj (N K T : ℕ) where
  /-- Round-by-round matching and reward realizations `(M(t), Y(t), \tilde{Y}(t))`. -/
  step : Fin T → (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)

/-- Function coercion viewing a trajectory `ω : Traj N K T` as its step map on `Fin T`. -/
scoped instance instCoeFunTraj (N K T : ℕ) :
    CoeFun (Traj N K T) (fun _ ↦ Fin T → (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) where
  coe := Traj.step

/-- Finite-type instance on the trajectory space `Traj N K T`. -/
noncomputable scoped instance instFintypeTraj (N K T : ℕ) : Fintype (Traj N K T) :=
  let _ : Finite (Fin N ≃. Fin K) :=
    Finite.of_injective (fun M : Fin N ≃. Fin K ↦ (M : Fin N → Option (Fin K)))
      fun _ _ h ↦ PEquiv.ext (congrFun h)
  let _ : Finite (Traj N K T) := Finite.of_injective Traj.step fun _ _ h ↦ Traj.ext h
  Fintype.ofFinite (Traj N K T)

/-- Discrete `⊤` measurable space on finite trajectory space `Traj N K T`. -/
scoped instance instMeasurableSpaceTraj (N K T : ℕ) : MeasurableSpace (Traj N K T) := ⊤

scoped instance instMeasurableSingletonClassTraj (N K T : ℕ) :
    MeasurableSingletonClass (Traj N K T) := ⟨fun _ ↦ trivial⟩

/-- Prefix trajectory of length `t.1` extracted from a `T`-round trajectory `ω`. -/
def trajPrefix {N K T : ℕ} (ω : Traj N K T) (t : Fin T) : Traj N K t.1 :=
  ⟨fun k ↦ ω.step ⟨k.1, k.2.trans t.2⟩⟩

@[simp]
theorem trajPrefix_step {N K T : ℕ} (ω : Traj N K T) (t : Fin T) (k : Fin t.1) :
    (trajPrefix ω t).step k = ω.step ⟨k.1, k.2.trans t.2⟩ := by rfl

/-- Prefix of length `T` of a `(T + 1)`-round trajectory. -/
def trajInit {N K T : ℕ} (ω : Traj N K (T + 1)) : Traj N K T := ⟨Fin.init ω.step⟩

@[simp]
theorem trajInit_step {N K T : ℕ} (ω : Traj N K (T + 1)) (k : Fin T) :
    (trajInit ω).step k = ω.step k.castSucc := by rfl

/-- Appends one round outcome `(M, y, z)` to a `T`-round history. -/
def trajSnoc {N K T : ℕ} (h : Traj N K T)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) : Traj N K (T + 1) :=
  ⟨Fin.snoc h.step x⟩

@[simp]
theorem trajSnoc_step_castSucc {N K T : ℕ} (h : Traj N K T)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) (k : Fin T) :
    (trajSnoc h x).step k.castSucc = h.step k :=
  Fin.snoc_castSucc (α := fun _ ↦ (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) x h.step k

@[simp]
theorem trajSnoc_step_last {N K T : ℕ} (h : Traj N K T)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) :
    (trajSnoc h x).step (Fin.last T) = x :=
  Fin.snoc_last (α := fun _ ↦ (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) x h.step

/-- Equivalence decomposing `Traj N K (T + 1)` into prefix history `Traj N K T` and last round. -/
def trajSnocEquiv (N K T : ℕ) :
    Traj N K T × ((Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) ≃ Traj N K (T + 1) where
  toFun p := trajSnoc p.1 p.2
  invFun ω := (trajInit ω, ω.step (Fin.last T))
  left_inv p := Prod.ext (Traj.ext <| funext fun t ↦ by simp [trajInit, trajSnoc])
    (by simp [trajSnoc])
  right_inv ω := Traj.ext <| funext fun t ↦
    Fin.lastCases (by simp [trajSnoc]) (fun k ↦ by simp [trajSnoc, trajInit, Fin.init_def]) t

@[simp]
theorem trajSnocEquiv_apply {N K T : ℕ}
    (p : Traj N K T × ((Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool))) :
    trajSnocEquiv N K T p = trajSnoc p.1 p.2 := by rfl

@[simp]
theorem trajSnocEquiv_symm_apply {N K T : ℕ} (ω : Traj N K (T + 1)) :
    (trajSnocEquiv N K T).symm ω = (trajInit ω, ω.step (Fin.last T)) := by rfl

@[simp]
theorem trajPrefix_trajSnoc_castSucc {N K T : ℕ} (h : Traj N K T)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) (t : Fin T) :
    trajPrefix (trajSnoc h x) t.castSucc = trajPrefix h t := by
  apply Traj.ext; funext k; dsimp only [trajPrefix, trajSnoc]
  exact Fin.snoc_castSucc (α := fun _ ↦ (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool))
    x h.step ⟨k.1, k.2.trans t.2⟩

@[simp]
theorem trajPrefix_trajSnoc_last {N K T : ℕ} (h : Traj N K T)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) :
    trajPrefix (trajSnoc h x) (Fin.last T) = h := by
  apply Traj.ext; funext k; dsimp only [trajPrefix, trajSnoc]
  exact Fin.snoc_castSucc (α := fun _ ↦ (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool))
    x h.step k

/-- A centralized adaptive randomized policy selecting a matching distribution at each round `t`
given the history of length `t`. -/
abbrev Policy (N K : ℕ) : Type := ∀ t : ℕ, Traj N K t → PMF (Fin N ≃. Fin K)

/-- Bernoulli mean observed by user `i` under matching `M` (`0` if unmatched). -/
def userObsMean {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K)
    (i : Fin N) : unitInterval := match M i with | none => 0 | some j => θ.μ i j

/-- Bernoulli mean observed by arm `j` under matching `M` (`0` if unmatched). -/
def armObsMean {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K)
    (j : Fin K) : unitInterval := match M.symm j with | none => 0 | some i => θ.γ j i

@[simp] theorem userObsMean_none {N K : ℕ} (θ : BanditParams N K) {M : Fin N ≃. Fin K} {i : Fin N}
    (h : M i = none) : userObsMean θ M i = 0 := by simp [userObsMean, h]
@[simp] theorem userObsMean_some {N K : ℕ} (θ : BanditParams N K) {M : Fin N ≃. Fin K} {i : Fin N}
    {j : Fin K} (h : M i = some j) : userObsMean θ M i = θ.μ i j := by simp [userObsMean, h]
@[simp] theorem armObsMean_none {N K : ℕ} (θ : BanditParams N K) {M : Fin N ≃. Fin K} {j : Fin K}
    (h : M.symm j = none) : armObsMean θ M j = 0 := by simp [armObsMean, h]
@[simp] theorem armObsMean_some {N K : ℕ} (θ : BanditParams N K) {M : Fin N ≃. Fin K} {j : Fin K}
    {i : Fin N} (h : M.symm j = some i) : armObsMean θ M j = θ.γ j i := by simp [armObsMean, h]

/-- Bernoulli outcome weight in `ℝ≥0∞` for parameter `p ∈ [0, 1]` and realization `b : Bool`. -/
noncomputable def bernoulliWeight (p : unitInterval) (b : Bool) : ℝ≥0∞ :=
  if b then (unitInterval.toNNReal p : ℝ≥0∞)
  else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)

@[simp] theorem bernoulliWeight_true (p : unitInterval) :
    bernoulliWeight p true = (unitInterval.toNNReal p : ℝ≥0∞) := by rfl
@[simp] theorem bernoulliWeight_false (p : unitInterval) :
    bernoulliWeight p false = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by rfl

theorem sum_bernoulliWeight (p : unitInterval) : ∑ b : Bool, bernoulliWeight p b = 1 := by
  rw [Fintype.sum_bool, bernoulliWeight_true, bernoulliWeight_false, ← ENNReal.coe_add]
  norm_cast; ext; simp

private lemma sum_prod_bernoulliWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → unitInterval) : ∑ x : ι → Bool, ∏ i : ι, bernoulliWeight (v i) (x i) = 1 := by
  rw [← Fintype.prod_sum fun i b ↦ bernoulliWeight (v i) b]
  simp_rw [sum_bernoulliWeight]; simp

/-- Product Bernoulli observation weight for a single round given matching `M`. -/
noncomputable def obsWeight {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K)
    (y : Fin N → Bool) (z : Fin K → Bool) : ℝ≥0∞ :=
  (∏ i : Fin N, bernoulliWeight (userObsMean θ M i) (y i)) *
    (∏ j : Fin K, bernoulliWeight (armObsMean θ M j) (z j))

theorem obsWeight_apply {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K)
    (y : Fin N → Bool) (z : Fin K → Bool) :
    obsWeight θ M y z =
      (∏ i : Fin N, bernoulliWeight (userObsMean θ M i) (y i)) *
        (∏ j : Fin K, bernoulliWeight (armObsMean θ M j) (z j)) := by rfl

theorem sum_obsWeight {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K) :
    ∑ y : Fin N → Bool, ∑ z : Fin K → Bool, obsWeight θ M y z = 1 := by
  simp only [obsWeight, ← Finset.mul_sum, sum_prod_bernoulliWeight, mul_one]

/-- Single-round trajectory probability weight for decision distribution `p` and bandit `θ`. -/
noncomputable def stepWeight {N K : ℕ} (p : PMF (Fin N ≃. Fin K)) (θ : BanditParams N K)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) : ℝ≥0∞ :=
  p x.1 * obsWeight θ x.1 x.2.1 x.2.2

theorem stepWeight_apply {N K : ℕ} (p : PMF (Fin N ≃. Fin K)) (θ : BanditParams N K)
    (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) :
    stepWeight p θ x = p x.1 * obsWeight θ x.1 x.2.1 x.2.2 := by rfl

theorem sum_stepWeight {N K : ℕ} (p : PMF (Fin N ≃. Fin K)) (θ : BanditParams N K) :
    ∑' x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool), stepWeight p θ x = 1 := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  rw [(hasSum_fintype _).tsum_eq, Fintype.sum_prod_type]
  simp_rw [stepWeight, Fintype.sum_prod_type, ← Finset.mul_sum, sum_obsWeight, mul_one]
  exact (hasSum_fintype _).tsum_eq.symm.trans p.tsum_coe

/-- Trajectory probability weight over `T` rounds as the product of step weights. -/
noncomputable def trajWeight {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (ω : Traj N K T) : ℝ≥0∞ :=
  ∏ t : Fin T, stepWeight (π t.1 (trajPrefix ω t)) θ (ω.step t)

theorem trajWeight_apply {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (ω : Traj N K T) :
    trajWeight π θ T ω = ∏ t : Fin T, stepWeight (π t.1 (trajPrefix ω t)) θ (ω.step t) := by rfl

theorem trajWeight_trajSnoc {N K T : ℕ} (π : Policy N K) (θ : BanditParams N K)
    (h : Traj N K T) (x : (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) :
    trajWeight π θ (T + 1) (trajSnoc h x) = trajWeight π θ T h * stepWeight (π T h) θ x := by
  unfold trajWeight; rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, trajPrefix_trajSnoc_castSucc, Fin.val_last,
    trajPrefix_trajSnoc_last]
  congr 1; · exact Finset.prod_congr rfl fun t _ ↦ by simp [trajSnoc]
  · simp [trajSnoc]

theorem sum_trajWeight {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ) :
    ∑ ω : Traj N K T, trajWeight π θ T ω = 1 := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  induction T with
  | zero =>
    have : Unique (Traj N K 0) := ⟨⟨⟨Fin.elim0⟩⟩, fun ω ↦ Traj.ext <| funext fun t ↦ t.elim0⟩
    rw [Fintype.sum_unique]; simp [trajWeight]
  | succ T ih =>
    rw [← (trajSnocEquiv N K T).sum_comp, Fintype.sum_prod_type]
    simp_rw [trajSnocEquiv, Equiv.coe_fn_mk, trajWeight_trajSnoc, ← Finset.mul_sum]
    simp_rw [← (hasSum_fintype (stepWeight _ θ)).tsum_eq, sum_stepWeight, mul_one]; exact ih

/-- Canonical probability mass function over `T`-round trajectories under `(π, θ)`. -/
noncomputable def trajPMF {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ) :
    PMF (Traj N K T) := PMF.ofFintype (trajWeight π θ T) (sum_trajWeight π θ T)

@[simp] theorem trajPMF_apply {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (ω : Traj N K T) : trajPMF π θ T ω = trajWeight π θ T ω := by simp [trajPMF]

/-- Probability measure induced on `Traj N K T` by policy `π` and bandit `θ`. -/
noncomputable def trajMeasure {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ) :
    Measure (Traj N K T) := (trajPMF π θ T).toMeasure

scoped instance instIsProbabilityMeasureTrajMeasure {N K : ℕ} (π : Policy N K)
    (θ : BanditParams N K) (T : ℕ) : IsProbabilityMeasure (trajMeasure π θ T) := by
  unfold trajMeasure; infer_instance

theorem trajMeasure_singleton {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (ω : Traj N K T) : trajMeasure π θ T {ω} = trajWeight π θ T ω := by
  rw [trajMeasure, PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), trajPMF_apply]

theorem trajMeasure_map_trajInit {N K T : ℕ} (π : Policy N K) (θ : BanditParams N K) :
    (trajMeasure π θ (T + 1)).map trajInit = trajMeasure π θ T := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  refine Measure.ext_of_singleton fun h ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton h),
    ← Set.Finite.coe_toFinset (Set.toFinite (trajInit ⁻¹' {h})), ← sum_measure_singleton,
    trajMeasure_singleton]
  have hpre : (Set.toFinite (trajInit (N := N) (K := K) (T := T) ⁻¹' {h})).toFinset =
      Finset.univ.image (trajSnoc h) := by
    ext ω; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hω ↦ ⟨ω.step (Fin.last T), hω ▸ (trajSnocEquiv N K T).right_inv ω⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ Traj.ext (funext fun t ↦ by simp [trajInit, trajSnoc])⟩
  rw [hpre, Finset.sum_image]
  · simp_rw [trajMeasure_singleton, trajWeight_trajSnoc, ← Finset.mul_sum,
      ← (hasSum_fintype (stepWeight (π T h) θ)).tsum_eq, sum_stepWeight, mul_one]
  · intro x _ y _ hxy
    simpa [trajSnoc] using congrArg (fun ω : Traj N K (T + 1) ↦ ω.step (Fin.last T)) hxy

/-- Expected number of pulls `E_{π,θ}[N_T(M)]` in `ℝ≥0∞` of matching `M` over `T` rounds. -/
noncomputable def expectedPullsENN {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) : ℝ≥0∞ := ∑ t : Fin T, trajMeasure π θ T {ω | (ω t).1 = M}

/-- Expected number of pulls `E_{π,θ}[N_T(M)]` in `ℝ` of matching `M` over `T` rounds. -/
noncomputable def expectedPulls {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) : ℝ := ∑ t : Fin T, (trajMeasure π θ T).real {ω | (ω t).1 = M}

theorem expectedPulls_nonneg {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) : 0 ≤ expectedPulls π θ T M :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

theorem expectedPullsENN_eq_ofReal {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) : expectedPullsENN π θ T M = ENNReal.ofReal (expectedPulls π θ T M) := by
  unfold expectedPullsENN expectedPulls
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem expectedPullsENN_ne_top {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) : expectedPullsENN π θ T M ≠ ⊤ :=
  expectedPullsENN_eq_ofReal π θ T M ▸ ENNReal.ofReal_ne_top

theorem toReal_expectedPullsENN {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) : (expectedPullsENN π θ T M).toReal = expectedPulls π θ T M := by
  rw [expectedPullsENN_eq_ofReal, ENNReal.toReal_ofReal (expectedPulls_nonneg π θ T M)]

theorem expectedPullsENN_succ {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (T : ℕ)
    (M : Fin N ≃. Fin K) :
    expectedPullsENN π θ (T + 1) M =
      expectedPullsENN π θ T M + trajMeasure π θ (T + 1) {ω | (ω (Fin.last T)).1 = M} := by
  unfold expectedPullsENN; rw [Fin.sum_univ_castSucc]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [show {ω : Traj N K (T + 1) | (ω t.castSucc).1 = M} =
        trajInit ⁻¹' {h : Traj N K T | (h t).1 = M} by ext ω; simp [trajInit, Fin.init_def],
      ← Measure.map_apply Measurable.of_discrete (Set.Finite.measurableSet (Set.toFinite _)),
      trajMeasure_map_trajInit]

/-- Expected binary stable regret `E[R_{0/1}^π(T; θ)]` (`lower.tex:33`, `problem.tex:30`). -/
noncomputable def expectedBinaryRegretPolicy {N K : ℕ} (π : Policy N K) (θ : BanditParams N K)
    (T : ℕ) : ℝ := ∑ t : Fin T, (trajMeasure π θ T).real {ω | (ω t).1 ∉ θ.stableMatchings}

theorem expectedBinaryRegretPolicy_def {N K : ℕ} (π : Policy N K) (θ : BanditParams N K)
    (T : ℕ) :
    expectedBinaryRegretPolicy π θ T =
      ∑ t : Fin T, (trajMeasure π θ T).real {ω | (ω t).1 ∉ θ.stableMatchings} := by rfl

theorem expectedBinaryRegretPolicy_nonneg {N K : ℕ} (π : Policy N K) (θ : BanditParams N K)
    (T : ℕ) : 0 ≤ expectedBinaryRegretPolicy π θ T :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

theorem expectedBinaryRegretPolicy_eq_tsum_nonStable_expectedPulls {N K : ℕ} (π : Policy N K)
    (θ : BanditParams N K) (T : ℕ) :
    expectedBinaryRegretPolicy π θ T =
      ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator (expectedPulls π θ T) M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  rw [(hasSum_fintype _).tsum_eq, expectedBinaryRegretPolicy_def]; unfold expectedPulls
  have hround (t : Fin T) :
      (trajMeasure π θ T).real {ω | (ω t).1 ∉ θ.stableMatchings} =
        ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator
          (fun M ↦ (trajMeasure π θ T).real {ω | (ω t).1 = M}) M := by
    simp_rw [Set.indicator_apply, ← Finset.sum_filter]
    rw [← measureReal_biUnion_finset (s := Finset.univ.filter (· ∈ θ.stableMatchingsᶜ))
      (f := fun M : Fin N ≃. Fin K ↦ {ω : Traj N K T | (ω t).1 = M})
      (fun M₁ _ M₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
      (fun _ _ ↦ Set.Finite.measurableSet (Set.toFinite _))]
    congr 1; ext ω; simp
  simp_rw [hround]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun M _ ↦ by by_cases hM : M ∈ θ.stableMatchingsᶜ <;> simp [hM]

/-- Uniformly good policy predicate (`lower.tex:30`, `appendix_lower_v2.tex:13`): for every
interior bandit parameter `θ : BanditParams N K` (`θ.isInterior`, i.e. `Θ = (0, 1)^{2NK}`) and
every `α > 0`, `E[R_{0/1}^π(T; θ)] = O(T^α)`. -/
def IsUniformlyGood {N K : ℕ} (π : Policy N K) : Prop :=
  ∀ (θ : BanditParams N K), θ.isInterior → ∀ (α : ℝ), 0 < α →
    (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun T : ℕ ↦ (T : ℝ) ^ α

theorem isUniformlyGood_iff {N K : ℕ} {π : Policy N K} :
    IsUniformlyGood π ↔ ∀ (θ : BanditParams N K), θ.isInterior → ∀ (α : ℝ), 0 < α →
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun T : ℕ ↦ (T : ℝ) ^ α := by rfl

end TrajectoryAndPolicy


section AdaptiveKLChainRule

private structure MatchWrap (N K : ℕ) where val : Fin N ≃. Fin K
private instance (N K : ℕ) : MeasurableSpace (MatchWrap N K) := ⊤
private instance (N K : ℕ) : MeasurableSingletonClass (MatchWrap N K) := ⟨fun _ ↦ trivial⟩
private instance (N K : ℕ) : Finite (MatchWrap N K) :=
  have := finite_pequiv (Fin N) (Fin K)
  Finite.of_injective MatchWrap.val fun a b h ↦ by cases a; cases b; congr
private instance (N K : ℕ) : Countable (MatchWrap N K) := Finite.to_countable
private noncomputable instance (N K : ℕ) : Fintype (MatchWrap N K) := Fintype.ofFinite _

private noncomputable def obsMeasure {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K) :
    Measure ((Fin N → Bool) × (Fin K → Bool)) :=
  (bernoulliProdMeasure (userObsMean θ M)).prod (bernoulliProdMeasure (armObsMean θ M))

private instance {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K) :
    IsProbabilityMeasure (obsMeasure θ M) := by unfold obsMeasure; infer_instance

private lemma bernoulliProdMeasure_singleton {ι : Type*} [Fintype ι]
    (v : ι → unitInterval) (x : ι → Bool) :
    bernoulliProdMeasure v {x} = ∏ i : ι, bernoulliWeight (v i) (x i) := by
  classical
  rw [bernoulliProdMeasure_def, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ by cases x i <;> simp [bernoulliWeight]

private lemma obsMeasure_singleton {N K : ℕ} (θ : BanditParams N K) (M : Fin N ≃. Fin K)
    (y : Fin N → Bool) (z : Fin K → Bool) : obsMeasure θ M {(y, z)} = obsWeight θ M y z := by
  rw [obsMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod, obsWeight,
    bernoulliProdMeasure_singleton, bernoulliProdMeasure_singleton]

private lemma klDiv_obsMeasure_eq {N K : ℕ} (θ lam : BanditParams N K) (M : Fin N ≃. Fin K) :
    klDiv (obsMeasure θ M) (obsMeasure lam M) = matchKL θ lam M := by
  rw [obsMeasure, obsMeasure, TauCeti.klDiv_prod_prod, klDiv_bernoulliProdMeasure,
    klDiv_bernoulliProdMeasure, matchKL_def]
  have harm : ∑ j : Fin K, binaryKL (armObsMean θ M j) (armObsMean lam M j) =
      ∑ i : Fin N, match M i with | none => 0 | some j => binaryKL (θ.γ j i) (lam.γ j i) := by
    have h1 (j : Fin K) : binaryKL (armObsMean θ M j) (armObsMean lam M j) =
        ∑ i : Fin N, if M i = some j then binaryKL (θ.γ j i) (lam.γ j i) else 0 := by
      cases hMj : M.symm j with
      | none =>
        rw [armObsMean_none θ hMj, armObsMean_none lam hMj, binaryKL_self]; symm
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hi ↦ ?_
        have := M.eq_some_iff.mpr hi; simp [hMj] at this
      | some i₀ =>
        have hi₀ : M i₀ = some j := M.eq_some_iff.mp hMj
        rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ ite_eq_right_iff.mpr fun hi ↦
          absurd (Option.some.inj ((M.eq_some_iff.mpr hi).symm.trans hMj)) hne)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        simp [hMj, hi₀]
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by cases M i <;> simp
  rw [harm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases hMi : M i <;> simp [hMi, pairKL_def]

private noncomputable def obsKernel {N K : ℕ} (θ : BanditParams N K) :
    Kernel (MatchWrap N K) ((Fin N → Bool) × (Fin K → Bool)) :=
  ProbabilityTheory.Kernel.mk (fun m : MatchWrap N K ↦ obsMeasure θ m.val)
    (measurable_of_countable _)
private instance {N K : ℕ} (θ : BanditParams N K) : IsMarkovKernel (obsKernel θ) :=
  ⟨fun _ ↦ by unfold obsKernel; dsimp; infer_instance⟩

private noncomputable def stepKernel {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (t : ℕ) :
    Kernel (Traj N K t) (MatchWrap N K × (Fin N → Bool) × (Fin K → Bool)) :=
  ProbabilityTheory.Kernel.mk
    (fun h ↦ ((π t h).map MatchWrap.mk).toMeasure ⊗ₘ obsKernel θ) (measurable_of_countable _)
private instance {N K : ℕ} (π : Policy N K) (θ : BanditParams N K) (t : ℕ) :
    IsMarkovKernel (stepKernel π θ t) :=
  ⟨fun _ ↦ by unfold stepKernel; dsimp; infer_instance⟩

private def trajWrapEquiv (N K T : ℕ) :
    Traj N K T × (MatchWrap N K × (Fin N → Bool) × (Fin K → Bool)) ≃ Traj N K (T + 1) where
  toFun p := trajSnoc p.1 (p.2.1.val, p.2.2)
  invFun ω := (trajInit ω, ⟨(ω.step (Fin.last T)).1⟩, (ω.step (Fin.last T)).2)
  left_inv p := Prod.ext (Traj.ext <| funext fun t ↦ by simp [trajInit, trajSnoc])
    (by simp [trajSnoc])
  right_inv ω := Traj.ext <| funext fun t ↦ Fin.lastCases (by simp [trajSnoc])
    (fun k ↦ by simp [trajSnoc, trajInit, Fin.init_def]) t

private lemma trajMeasure_succ_eq_map {N K T : ℕ} (π : Policy N K) (θ : BanditParams N K) :
    ((trajMeasure π θ T) ⊗ₘ (stepKernel π θ T)).map (trajWrapEquiv N K T) =
      trajMeasure π θ (T + 1) := by
  classical
  have : Countable (Traj N K T) := Finite.to_countable
  refine Measure.ext_of_singleton fun ω ↦ ?_
  obtain ⟨⟨h, ⟨M⟩, y, z⟩, rfl⟩ := (trajWrapEquiv N K T).surjective ω
  let m : MatchWrap N K := ⟨M⟩
  have hpre0 : trajWrapEquiv N K T ⁻¹' {trajWrapEquiv N K T (h, m, y, z)} = {(h, m, y, z)} := by
    ext p; simp [(trajWrapEquiv N K T).injective.eq_iff]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre0,
    Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype,
    Finset.sum_eq_single h (fun h' _ hne ↦ by
      rw [show Prod.mk h' ⁻¹' {(h, m, y, z)} = ∅ by ext q; simp [hne], measure_empty, zero_mul])
      (fun hn ↦ absurd (Finset.mem_univ h) hn),
    show Prod.mk h ⁻¹' {(h, m, y, z)} = {(m, y, z)} by ext q; simp,
    trajMeasure_singleton, stepKernel]
  dsimp only [ProbabilityTheory.Kernel.coe_mk]
  rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype,
    Finset.sum_eq_single m (fun m' _ hne ↦ by
      rw [show Prod.mk m' ⁻¹' {(m, y, z)} = ∅ by ext q; simp [hne], measure_empty, zero_mul])
      (fun hn ↦ absurd (Finset.mem_univ _) hn),
    show Prod.mk m ⁻¹' {(m, y, z)} = {(y, z)} by ext q; simp]
  have hpmf : ((π T h).map MatchWrap.mk).toMeasure {m} = π T h M := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
      tsum_eq_single M fun M' hne ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (congrArg MatchWrap.val heq).symm hne]
    simp
  rw [hpmf, obsKernel]; dsimp only [ProbabilityTheory.Kernel.coe_mk]
  rw [obsMeasure_singleton, trajMeasure_singleton]
  change (obsWeight θ M y z * π T h M) * trajWeight π θ T h =
    trajWeight π θ (T + 1) (trajSnoc h (M, y, z))
  rw [trajWeight_trajSnoc, stepWeight]; ring

/-- **Exact Adaptive KL Chain Rule** (`appendix_lower_v2.tex`): for every policy `π`, instances
`θ, lam`, and horizon `T`, `klDiv (trajMeasure π θ T) (trajMeasure π lam T) =
∑' M, expectedPullsENN π θ T M * matchKL θ lam M`. -/
theorem klDiv_trajMeasure_eq {N K : ℕ} (π : Policy N K) (θ lam : BanditParams N K) (T : ℕ) :
    klDiv (trajMeasure π θ T) (trajMeasure π lam T) =
      ∑' M : Fin N ≃. Fin K, expectedPullsENN π θ T M * matchKL θ lam M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  induction T with
  | zero =>
    have : Unique (Traj N K 0) := ⟨⟨⟨Fin.elim0⟩⟩, fun ω ↦ Traj.ext <| funext fun t ↦ t.elim0⟩
    have heq : trajMeasure π θ 0 = trajMeasure π lam 0 := Measure.ext_of_singleton fun ω ↦ by
      rw [show ({ω} : Set (Traj N K 0)) = Set.univ from by ext x; simp [Subsingleton.elim x ω],
        measure_univ, measure_univ]
    rw [heq, klDiv_self]; simp [expectedPullsENN]
  | succ T ih =>
    have : Countable (Traj N K T) := Finite.to_countable
    have : Countable (Traj N K (T + 1)) := Finite.to_countable
    let e := trajWrapEquiv N K T
    have hmap_θ := trajMeasure_succ_eq_map π θ (T := T)
    have hmap_lam := trajMeasure_succ_eq_map π lam (T := T)
    have hkl_eq : klDiv (trajMeasure π θ (T + 1)) (trajMeasure π lam (T + 1)) =
        klDiv ((trajMeasure π θ T) ⊗ₘ (stepKernel π θ T))
          ((trajMeasure π lam T) ⊗ₘ (stepKernel π lam T)) := by
      refine le_antisymm ?_ ?_
      · rw [← hmap_θ, ← hmap_lam]; exact klDiv_map_le _ _ (measurable_of_countable _)
      · have hsym (ν : Measure _) : (ν.map e).map e.symm = ν := by
          rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
            show (e.symm ∘ e) = id from funext e.left_inv, Measure.map_id]
        calc klDiv ((trajMeasure π θ T) ⊗ₘ (stepKernel π θ T))
                ((trajMeasure π lam T) ⊗ₘ (stepKernel π lam T))
            = klDiv ((trajMeasure π θ (T + 1)).map e.symm)
                ((trajMeasure π lam (T + 1)).map e.symm) := by
              rw [← hmap_θ, ← hmap_lam, hsym, hsym]
          _ ≤ klDiv (trajMeasure π θ (T + 1)) (trajMeasure π lam (T + 1)) :=
              klDiv_map_le _ _ (measurable_of_countable _)
    have hstep (h : Traj N K T) :
        klDiv (stepKernel π θ T h) (stepKernel π lam T h) =
          ∑ M : Fin N ≃. Fin K, (π T h M) * matchKL θ lam M := by
      rw [stepKernel, stepKernel]; dsimp only [ProbabilityTheory.Kernel.coe_mk]
      rw [TauCeti.klDiv_compProd_eq_add_lintegral, klDiv_self, zero_add, lintegral_fintype]
      let eqv : (Fin N ≃. Fin K) ≃ MatchWrap N K :=
        ⟨MatchWrap.mk, MatchWrap.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
      rw [← eqv.sum_comp]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      have hpmf : ((π T h).map MatchWrap.mk).toMeasure {⟨M⟩} = π T h M := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
          tsum_eq_single M fun M' hne ↦ ite_eq_right_iff.mpr fun heq ↦
            absurd (congrArg MatchWrap.val heq).symm hne]
        simp
      rw [show eqv M = ⟨M⟩ from rfl, hpmf, obsKernel, obsKernel]
      dsimp only [ProbabilityTheory.Kernel.coe_mk]; rw [klDiv_obsMeasure_eq, mul_comm]
    have hlast (M : Fin N ≃. Fin K) :
        ∑ h : Traj N K T, trajMeasure π θ T {h} * (π T h M) =
          trajMeasure π θ (T + 1) {ω | (ω (Fin.last T)).1 = M} := by
      have hset : {ω : Traj N K (T + 1) | (ω (Fin.last T)).1 = M} =
          ↑(Finset.univ.filter fun ω : Traj N K (T + 1) ↦ (ω (Fin.last T)).1 = M) := by
        ext ω; simp
      rw [hset, ← sum_measure_singleton, Finset.sum_filter]; symm
      rw [Finset.sum_congr rfl (fun ω _ ↦ by rw [trajMeasure_singleton]),
        ← (trajSnocEquiv N K T).sum_comp]
      have hterm (p : Traj N K T × (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)) :
          (if ((trajSnocEquiv N K T p) (Fin.last T)).1 = M then
              trajWeight π θ (T + 1) (trajSnocEquiv N K T p) else 0) =
            if p.2.1 = M then trajWeight π θ T p.1 * stepWeight (π T p.1) θ p.2 else 0 := by
        have hstep_last : ((trajSnocEquiv N K T p).step (Fin.last T)) = p.2 :=
          Fin.snoc_last (α := fun _ ↦ (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool))
            p.2 p.1.step
        change (if (((trajSnocEquiv N K T p).step (Fin.last T)).1 = M) then
            trajWeight π θ (T + 1) (trajSnoc p.1 p.2) else 0) = _
        rw [hstep_last, trajWeight_trajSnoc]
      simp_rw [hterm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_eq_single M
        (fun M' _ hne ↦ by simp [hne]) (fun hm ↦ absurd (Finset.mem_univ M) hm)]
      simp only [↓reduceIte, stepWeight, ← mul_assoc, ← Finset.mul_sum,
        sum_obsWeight, mul_one, trajMeasure_singleton]
    rw [hkl_eq, TauCeti.klDiv_compProd_eq_add_lintegral, ih]
    have hint : ∫⁻ h : Traj N K T, klDiv (stepKernel π θ T h) (stepKernel π lam T h)
          ∂trajMeasure π θ T =
        ∑ M : Fin N ≃. Fin K,
          trajMeasure π θ (T + 1) {ω | (ω (Fin.last T)).1 = M} * matchKL θ lam M := by
      rw [lintegral_fintype]; simp_rw [hstep, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← hlast M, Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hint, (hasSum_fintype _).tsum_eq, (hasSum_fintype _).tsum_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [expectedPullsENN_succ, add_mul]

theorem klDiv_trajMeasure_ne_top {N K : ℕ} (π : Policy N K) {θ lam : BanditParams N K}
    (hac : ∀ i j, pairKL θ lam i j ≠ ⊤) (T : ℕ) :
    klDiv (trajMeasure π θ T) (trajMeasure π lam T) ≠ ⊤ := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  rw [klDiv_trajMeasure_eq, (hasSum_fintype _).tsum_eq, ENNReal.sum_ne_top]
  exact fun M _ ↦ ENNReal.mul_ne_top (expectedPullsENN_ne_top π θ T M)
    (matchKL_ne_top_of_forall hac M)

theorem toReal_klDiv_trajMeasure_eq {N K : ℕ} (π : Policy N K) {θ lam : BanditParams N K}
    (hac : ∀ i j, pairKL θ lam i j ≠ ⊤) (T : ℕ) :
    (klDiv (trajMeasure π θ T) (trajMeasure π lam T)).toReal =
      ∑' M : Fin N ≃. Fin K, expectedPulls π θ T M * matchKLReal θ lam M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  rw [klDiv_trajMeasure_eq, (hasSum_fintype _).tsum_eq, (hasSum_fintype _).tsum_eq,
    ENNReal.toReal_sum fun M _ ↦ ENNReal.mul_ne_top (expectedPullsENN_ne_top π θ T M)
      (matchKL_ne_top_of_forall hac M)]
  exact Finset.sum_congr rfl fun M _ ↦ by
    rw [ENNReal.toReal_mul, toReal_expectedPullsENN,
      toReal_matchKL_eq (matchKL_ne_top_of_forall hac M)]

end AdaptiveKLChainRule

section LowerBoundTheorems

private lemma binaryKLDiv_ge_neg_one_sub_mul_log {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) : -1 - p * Real.log q ≤ binaryKLDiv p q := by
  have hxlog (x : ℝ) (hx0 : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
    rcases hx0.eq_or_lt with rfl | hx
    · simp
    · have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at this
  have h1 := hxlog p hp.1; have h2 := hxlog (1 - p) (sub_nonneg.mpr hp.2)
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hlog_1q : (1 - p) * Real.log (1 - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hp.2) (Real.log_nonpos hq1_pos.le (by linarith [hq.1]))
  have hm1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    rcases hp.1.eq_or_lt with rfl | hp_pos
    · simp
    · rw [Real.log_div hp_pos.ne' hq.1.ne']; ring
  have hm2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    rcases (sub_nonneg.mpr hp.2).eq_or_lt with h1p | h1p_pos
    · rw [← h1p]; simp
    · rw [Real.log_div h1p_pos.ne' hq1_pos.ne']; ring
  rw [binaryKLDiv_def, hm1, hm2]; linarith

private noncomputable def goodEvent {N K : ℕ} (θ : BanditParams N K) (T : ℕ) :
    Set (Traj N K T) :=
  {ω | (T : ℝ) / 2 ≤ ∑ t : Fin T, θ.stableMatchings.indicator (fun _ ↦ (1 : ℝ)) (ω t).1}

private lemma markov_sum_count {N K : ℕ} (π : Policy N K) (η : BanditParams N K) (T : ℕ)
    (hT : 1 ≤ T) (S : Set (Fin N ≃. Fin K)) {E : Set (Traj N K T)}
    (hE : ∀ ω ∈ E, (T : ℝ) / 2 ≤ ∑ t : Fin T, S.indicator (fun _ ↦ (1 : ℝ)) (ω t).1) :
    (trajMeasure π η T).real E ≤
      2 * (∑ t : Fin T, (trajMeasure π η T).real {ω | (ω t).1 ∈ S}) / (T : ℝ) := by
  classical
  have hsum_set (A : Set (Traj N K T)) :
      (trajMeasure π η T).real A =
        ∑ ω ∈ Finset.univ.filter (· ∈ A), (trajMeasure π η T).real {ω} := by
    nth_rw 1 [show A = ⋃ ω ∈ Finset.univ.filter (· ∈ A), {ω} by ext ω; simp]
    exact measureReal_biUnion_finset (μ := trajMeasure π η T)
      (s := Finset.univ.filter (· ∈ A)) (f := fun ω : Traj N K T ↦ ({ω} : Set (Traj N K T)))
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) fun _ _ ↦ measurableSet_singleton _
  have hbound : ((T : ℝ) / 2) * (trajMeasure π η T).real E ≤
      ∑ t : Fin T, (trajMeasure π η T).real {ω | (ω t).1 ∈ S} :=
    calc ((T : ℝ) / 2) * (trajMeasure π η T).real E
        = ∑ ω ∈ Finset.univ.filter (· ∈ E), ((T : ℝ) / 2) * (trajMeasure π η T).real {ω} := by
            rw [hsum_set E, Finset.mul_sum]
      _ ≤ ∑ ω ∈ Finset.univ.filter (· ∈ E),
            (∑ t : Fin T, S.indicator (fun _ ↦ (1 : ℝ)) (ω t).1) * (trajMeasure π η T).real {ω} :=
          Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_right
            (hE ω (Finset.mem_filter.mp hω).2) measureReal_nonneg
      _ ≤ ∑ ω : Traj N K T,
            (∑ t : Fin T, S.indicator (fun _ ↦ (1 : ℝ)) (ω t).1) * (trajMeasure π η T).real {ω} :=
          Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg
            (Finset.sum_nonneg fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            measureReal_nonneg
      _ = ∑ t : Fin T, ∑ ω : Traj N K T,
            S.indicator (fun _ ↦ (1 : ℝ)) (ω t).1 * (trajMeasure π η T).real {ω} := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ t : Fin T, (trajMeasure π η T).real {ω | (ω t).1 ∈ S} :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [hsum_set {ω | (ω t).1 ∈ S}, Finset.sum_filter]
            exact Finset.sum_congr rfl fun ω _ ↦ by
              by_cases h : (ω t).1 ∈ S <;> simp [Set.indicator, h]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hT)).mpr (by linarith)

private lemma uniformlyGood_markov_le {N K : ℕ} {π : Policy N K} (hgood : IsUniformlyGood π)
    (η : BanditParams N K) (hη : η.isInterior) {α : ℝ} (hα : 0 < α)
    (E : ∀ T : ℕ, Set (Traj N K T))
    (hE : ∀ T ≥ 1, ∀ ω ∈ E T, (T : ℝ) / 2 ≤
      ∑ t : Fin T, (η.stableMatchingsᶜ).indicator (fun _ ↦ (1 : ℝ)) (ω t).1) :
    ∃ C > 0, ∀ᶠ T : ℕ in atTop, (trajMeasure π η T).real (E T) ≤ 2 * C * (T : ℝ) ^ (α - 1) := by
  obtain ⟨C₀, hC₀⟩ := (hgood η hη α hα).bound
  refine ⟨max |C₀| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop 1] with T hT hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hmk := markov_sum_count π η T hT1 η.stableMatchingsᶜ (hE T hT1)
  simp only [Set.mem_compl_iff] at hmk; rw [← expectedBinaryRegretPolicy_def] at hmk
  have hreg : expectedBinaryRegretPolicy π η T ≤ max |C₀| 1 * (T : ℝ) ^ α := by
    rw [Real.norm_eq_abs, abs_of_nonneg (expectedBinaryRegretPolicy_nonneg _ _ _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hT_pos.le _)] at hT
    exact hT.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _))
      (Real.rpow_nonneg hT_pos.le _))
  have hpow : (T : ℝ) ^ α / (T : ℝ) = (T : ℝ) ^ (α - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos, sub_eq_add_neg]
  calc (trajMeasure π η T).real (E T)
      ≤ 2 * expectedBinaryRegretPolicy π η T / (T : ℝ) := hmk
    _ ≤ 2 * (max |C₀| 1 * (T : ℝ) ^ α) / (T : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg (by norm_num)) hT_pos.le
    _ = 2 * max |C₀| 1 * (T : ℝ) ^ (α - 1) := by rw [← hpow]; ring

private lemma eventually_sub_le_sum_expectedPulls_div_log {N K : ℕ} {π : Policy N K}
    (hgood : IsUniformlyGood π) {θ lam : BanditParams N K} (hθ : θ.isInterior)
    (hlam : lam ∈ badParamsAC θ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop,
      1 - δ ≤ ∑' M : Fin N ≃. Fin K,
        (θ.stableMatchingsᶜ).indicator (fun M ↦ expectedPulls π θ T M / Real.log T) M *
          matchKLReal θ lam M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  let α : ℝ := min (1 / 2) (δ / 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (half_pos hδ)
  have hα_lt : α < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨Cθ, _, hp_compl⟩ := uniformlyGood_markov_le hgood θ hθ (α := 1 / 2) (by norm_num)
    (fun T ↦ (goodEvent θ T)ᶜ) fun T _ ω hω ↦ by
      simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have htot : (∑ t : Fin T, θ.stableMatchings.indicator (fun _ ↦ (1 : ℝ)) (ω t).1) +
          (∑ t : Fin T, (θ.stableMatchingsᶜ).indicator (fun _ ↦ (1 : ℝ)) (ω t).1) = (T : ℝ) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ t : Fin T, (θ.stableMatchings.indicator (fun _ ↦ (1 : ℝ)) (ω t).1 +
              (θ.stableMatchingsᶜ).indicator (fun _ ↦ (1 : ℝ)) (ω t).1)
            = ∑ _t : Fin T, (1 : ℝ) := Finset.sum_congr rfl fun t _ ↦ by
                by_cases h : (ω t).1 ∈ θ.stableMatchings <;> simp [Set.indicator, h]
          _ = (T : ℝ) := by simp
      linarith
  have hp_ev : ∀ᶠ T : ℕ in atTop, 1 - 2 * Cθ * (T : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (trajMeasure π θ T).real (goodEvent θ T) := by
    filter_upwards [hp_compl] with T hT
    have hsum := measureReal_add_measureReal_compl (s := goodEvent θ T) (μ := trajMeasure π θ T)
      (Set.Finite.measurableSet (Set.toFinite _))
    rw [probReal_univ] at hsum; norm_num at hT; linarith
  have hp_tend : Tendsto (fun T : ℕ ↦ (trajMeasure π θ T).real (goodEvent θ T)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun T : ℕ ↦ 1 - 2 * Cθ * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds hp_ev
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  obtain ⟨C, hC_pos, hq_ev⟩ := uniformlyGood_markov_le hgood lam
    (isInterior_of_forall_pairKL_ne_top hθ (mem_badParamsAC_iff.mp hlam).2) hα_pos (goodEvent θ)
    fun T _ ω hω ↦ hω.trans (Finset.sum_le_sum fun t _ ↦ by
      by_cases ht : (ω t).1 ∈ θ.stableMatchings
      · simp [Set.indicator, ht,
          Set.disjoint_right.mp (mem_badParams_iff.mp (mem_badParamsAC_iff.mp hlam).1).2 ht]
      · simp [Set.indicator, ht]; split_ifs <;> norm_num)
  have h1α : 0 < 1 - α := by dsimp [α]; linarith [min_le_left (1 / 2) (δ / 2)]
  have hq_tend :
      Tendsto (fun T : ℕ ↦ (trajMeasure π lam T).real (goodEvent θ T)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T : ℕ ↦ 2 * C * (T : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop h1α).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hq_ev] with T hT; simpa [neg_sub] using hT
  have hlim_lhs : Tendsto (fun T : ℕ ↦
      (trajMeasure π θ T).real (goodEvent θ T) * (1 - α) -
        ((trajMeasure π θ T).real (goodEvent θ T) * Real.log (2 * C) + 1) / Real.log T)
      atTop (𝓝 (1 - α)) := by
    simpa using (hp_tend.mul_const (1 - α)).sub (((hp_tend.mul_const _).add
      tendsto_const_nhds).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hp_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hq_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hq_ev,
    eventually_ge_atTop 2, hlim_lhs.eventually (Ici_mem_nhds (by linarith : 1 - δ < 1 - α))]
    with T hp_pos hq_lt1 hq_bd hT2 hlim
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hq_pos : 0 < (trajMeasure π lam T).real (goodEvent θ T) := by
    by_contra hq0
    have hlam0 : trajMeasure π lam T (goodEvent θ T) = 0 := by
      have hqz : (trajMeasure π lam T).real (goodEvent θ T) = 0 :=
        le_antisymm (not_lt.mp hq0) measureReal_nonneg
      rw [measureReal_def] at hqz
      exact ((ENNReal.toReal_eq_zero_iff _).mp hqz).resolve_right (measure_ne_top _ _)
    have hθ_pos : trajMeasure π θ T (goodEvent θ T) ≠ 0 := fun hθ0 ↦ by
      simp [measureReal_def, hθ0] at hp_pos; norm_num at hp_pos
    exact klDiv_trajMeasure_ne_top π (mem_badParamsAC_iff.mp hlam).2 T
      (klDiv_of_not_ac fun hac ↦ hθ_pos (hac hlam0))
  have hdpi := binaryKLDiv_measureReal_le_toReal_klDiv
    (Set.Finite.measurableSet (Set.toFinite (goodEvent θ T)))
    ⟨hq_pos, lt_trans hq_lt1 (by norm_num)⟩
    (klDiv_trajMeasure_ne_top π (mem_badParamsAC_iff.mp hlam).2 T)
  have hp_Icc : (trajMeasure π θ T).real (goodEvent θ T) ∈ Set.Icc 0 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hlb := binaryKLDiv_ge_neg_one_sub_mul_log hp_Icc ⟨hq_pos, lt_trans hq_lt1 (by norm_num)⟩
  have hlog_q : Real.log ((trajMeasure π lam T).real (goodEvent θ T)) ≤
      Real.log (2 * C) + (α - 1) * Real.log (T : ℝ) := by
    have h1 := Real.log_le_log hq_pos hq_bd
    rwa [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hT_pos _).ne',
      Real.log_rpow hT_pos] at h1
  have hmul_log : -(trajMeasure π θ T).real (goodEvent θ T) *
      Real.log ((trajMeasure π lam T).real (goodEvent θ T)) ≥
      (trajMeasure π θ T).real (goodEvent θ T) *
        ((1 - α) * Real.log (T : ℝ) - Real.log (2 * C)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_q hp_Icc.1; linarith
  have hkl_ge : (trajMeasure π θ T).real (goodEvent θ T) *
      ((1 - α) * Real.log (T : ℝ) - Real.log (2 * C)) - 1 ≤
      (klDiv (trajMeasure π θ T) (trajMeasure π lam T)).toReal := by linarith
  have hdiv : (trajMeasure π θ T).real (goodEvent θ T) * (1 - α) -
      ((trajMeasure π θ T).real (goodEvent θ T) * Real.log (2 * C) + 1) / Real.log (T : ℝ) ≤
      (klDiv (trajMeasure π θ T) (trajMeasure π lam T)).toReal / Real.log (T : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; calc
      ((trajMeasure π θ T).real (goodEvent θ T) * (1 - α) -
          ((trajMeasure π θ T).real (goodEvent θ T) * Real.log (2 * C) + 1) / Real.log (T : ℝ)) *
          Real.log (T : ℝ)
        = (trajMeasure π θ T).real (goodEvent θ T) *
            ((1 - α) * Real.log (T : ℝ) - Real.log (2 * C)) - 1 := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ (klDiv (trajMeasure π θ T) (trajMeasure π lam T)).toReal := hkl_ge
  have hrewrite : (klDiv (trajMeasure π θ T) (trajMeasure π lam T)).toReal / Real.log (T : ℝ) =
      ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator
        (fun M ↦ expectedPulls π θ T M / Real.log (T : ℝ)) M * matchKLReal θ lam M := by
    rw [toReal_klDiv_trajMeasure_eq π (mem_badParamsAC_iff.mp hlam).2 T, (hasSum_fintype _).tsum_eq,
      (hasSum_fintype _).tsum_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hM : M ∈ θ.stableMatchings
    · have hm0 : matchKLReal θ lam M = 0 := by
        rw [← toReal_matchKL_eq (matchKL_ne_top_of_forall (mem_badParamsAC_iff.mp hlam).2 M),
          (mem_badParams_iff.mp (mem_badParamsAC_iff.mp hlam).1).1 M hM, ENNReal.toReal_zero]
      simp [Set.indicator, hM, hm0]
    · simp only [Set.indicator, Set.mem_compl_iff, hM, not_false_eq_true, ↓reduceIte]; ring
  rw [← hrewrite]; exact hlim.trans hdiv

/-- **Theorem D.1 (`\label{thm:centralized_lower_combes}`, asymptotic form)**: for every interior
bandit instance `θ` (`θ.isInterior`), uniformly good policy `π`, and `ε > 0`, eventually
`primalLowerVal θ - ε ≤ expectedBinaryRegretPolicy π θ T / Real.log T`. -/
theorem thm_centralized_lower_combes_eventually {N K : ℕ} (θ : BanditParams N K)
    (hθ : θ.isInterior) {π : Policy N K} (hgood : IsUniformlyGood π) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      primalLowerVal θ - ε ≤ expectedBinaryRegretPolicy π θ T / Real.log T := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hnot
  let B : ℝ := max 0 (primalLowerVal θ)
  let ηSeq : ℕ → (Fin N ≃. Fin K) → ℝ := fun n M ↦
    if M ∈ θ.stableMatchings then 0 else expectedPulls π θ (φ n) M / Real.log (φ n)
  have hmem_box : ∀ᶠ n : ℕ in atTop, ηSeq n ∈ Set.pi Set.univ fun _ : Fin N ≃. Fin K ↦
      Set.Icc (0 : ℝ) B := by
    filter_upwards [(hφ_mono.tendsto_atTop).eventually (eventually_ge_atTop 2)] with n hn2 M _
    have hlog_pos : 0 < Real.log (φ n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < φ n))
    dsimp [ηSeq]; split_ifs with hM
    · exact ⟨le_rfl, le_max_left _ _⟩
    · have hle_sum : expectedPulls π θ (φ n) M ≤ expectedBinaryRegretPolicy π θ (φ n) := by
        rw [expectedBinaryRegretPolicy_eq_tsum_nonStable_expectedPulls,
          (hasSum_fintype _).tsum_eq]
        have h1 := Finset.single_le_sum (fun m _ ↦ Set.indicator_nonneg (s := θ.stableMatchingsᶜ)
          (fun m _ ↦ expectedPulls_nonneg π θ (φ n) m) m) (Finset.mem_univ M)
        rwa [Set.indicator_of_mem hM] at h1
      have hle_B : expectedPulls π θ (φ n) M / Real.log (φ n) ≤ primalLowerVal θ :=
        ((div_le_div_of_nonneg_right hle_sum hlog_pos.le).trans (not_le.mp (hφ n)).le).trans
          (by linarith)
      exact ⟨div_nonneg (expectedPulls_nonneg _ _ _ _) hlog_pos.le,
        hle_B.trans (le_max_right _ _)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmem_box
  obtain ⟨ηstar, hηstar_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq
      (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left _ _))
  have htend_idx : Tendsto (fun k ↦ φ (ψ k + N₀)) atTop atTop :=
    (hφ_mono.comp (hψ_mono.add_const N₀)).tendsto_atTop
  have hlim_ind (M : Fin N ≃. Fin K) :
      Tendsto (fun k ↦ (θ.stableMatchingsᶜ).indicator (ηSeq (ψ k + N₀)) M) atTop
        (𝓝 ((θ.stableMatchingsᶜ).indicator ηstar M)) := by
    by_cases hM : M ∈ θ.stableMatchings
    · simp [hM, ηSeq]
    · simpa only [Set.indicator_apply, Set.mem_compl_iff, hM, not_false_eq_true, ↓reduceIte,
        Function.comp_def] using (continuous_apply M).continuousAt.tendsto.comp hψ_lim
  have hEq (k : ℕ) (M : Fin N ≃. Fin K) : (θ.stableMatchingsᶜ).indicator (ηSeq (ψ k + N₀)) M =
      (θ.stableMatchingsᶜ).indicator
        (fun M ↦ expectedPulls π θ (φ (ψ k + N₀)) M / Real.log (φ (ψ k + N₀))) M := by
    by_cases hM : M ∈ θ.stableMatchings
    · simp only [Set.indicator_apply, Set.mem_compl_iff, hM, not_true_eq_false, ↓reduceIte]
    · simp only [Set.indicator_apply, Set.mem_compl_iff, hM, not_false_eq_true, ↓reduceIte, ηSeq]
  have hfeas : IsFeasibleLower θ ηstar := by
    rw [isFeasibleLower_iff_matchKL]
    refine ⟨fun M ↦ (hηstar_mem M (Set.mem_univ M)).1,
      fun lam hlam ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
    have hev_k : ∀ᶠ k : ℕ in atTop, 1 - δ ≤ ∑ M : Fin N ≃. Fin K,
        (θ.stableMatchingsᶜ).indicator (ηSeq (ψ k + N₀)) M * matchKLReal θ lam M := by
      filter_upwards
        [htend_idx.eventually (eventually_sub_le_sum_expectedPulls_div_log hgood hθ hlam hδ)]
        with k hk
      rw [(hasSum_fintype _).tsum_eq] at hk
      exact hk.trans_eq (Finset.sum_congr rfl fun M _ ↦ by rw [hEq k M])
    have hle := ge_of_tendsto (tendsto_finsetSum Finset.univ fun M _ ↦
      (hlim_ind M).mul_const (matchKLReal θ lam M)) hev_k
    rw [(hasSum_fintype _).tsum_eq]; linarith
  have hsum_le : ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator ηstar M ≤
      primalLowerVal θ - ε := by
    have hev_sum : ∀ᶠ k : ℕ in atTop,
        ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator (ηSeq (ψ k + N₀)) M ≤
          primalLowerVal θ - ε := by
      filter_upwards [htend_idx.eventually (eventually_ge_atTop 2)] with k _
      have heq_reg : ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator (ηSeq (ψ k + N₀)) M =
          expectedBinaryRegretPolicy π θ (φ (ψ k + N₀)) / Real.log (φ (ψ k + N₀)) := by
        rw [expectedBinaryRegretPolicy_eq_tsum_nonStable_expectedPulls,
          (hasSum_fintype _).tsum_eq, Finset.sum_div]
        exact Finset.sum_congr rfl fun M _ ↦ by
          rw [hEq k M]; by_cases hM : M ∈ θ.stableMatchings <;> simp [Set.indicator, hM]
      exact heq_reg ▸ (not_le.mp (hφ (ψ k + N₀))).le
    rw [(hasSum_fintype _).tsum_eq]
    exact le_of_tendsto (tendsto_finsetSum Finset.univ fun M _ ↦ hlim_ind M) hev_sum
  have hcsInf : primalLowerVal θ ≤
      ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator ηstar M :=
    primalLowerVal_le_of_isFeasibleLower hfeas
  linarith

/-- **Theorem D.1 (`\label{thm:centralized_lower_combes}`, `EReal` form)**: unconditionally, for
every interior `θ : BanditParams N K` (`θ.isInterior`) and uniformly good `π`,
`(primalLowerVal θ : EReal) ≤
Filter.liminf (fun T ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal)) atTop`. -/
theorem thm_centralized_lower_combes_ereal {N K : ℕ} (θ : BanditParams N K)
    (hθ : θ.isInterior) {π : Policy N K} (hgood : IsUniformlyGood π) :
    (primalLowerVal θ : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal))
        atTop := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
  have h1 : (r : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal))
        atTop := by
    refine Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) ?_
    filter_upwards [thm_centralized_lower_combes_eventually θ hθ hgood
      (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr2))] with T hT
    exact EReal.coe_le_coe_iff.mpr (le_trans (by linarith) hT)
  exact not_lt_of_ge h1 hr1

/-- **Theorem D.1 (`\label{thm:centralized_lower_combes}`, `ℝ` `Filter.liminf` form)**: when
`θ.isInterior` and `expectedBinaryRegretPolicy π θ T / Real.log T` is cobounded under `≥`,
`primalLowerVal θ ≤ liminf (fun T ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop`. -/
theorem thm_centralized_lower_combes {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    {π : Policy N K} (hgood : IsUniformlyGood π)
    (hcob : Filter.IsCoboundedUnder (fun x₁ x₂ ↦ x₂ ≤ x₁) atTop
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T)) :
    primalLowerVal θ ≤
      Filter.liminf (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := Filter.le_liminf_of_le hcob (thm_centralized_lower_combes_eventually θ hθ hgood hε)
  linarith

/-- **Theorem 5.1 (`\label{thm:centralized_lower}`, asymptotic form)**: for interior `θ`, via
`primalLowerValEq5 θ`, `∀ ε > 0, ∀ᶠ T in atTop, primalLowerValEq5 θ - ε ≤
E[R_{0/1}^π(T; θ)] / log T`. -/
theorem thm_centralized_lower_eventually {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    {π : Policy N K} (hgood : IsUniformlyGood π) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      primalLowerValEq5 θ - ε ≤ expectedBinaryRegretPolicy π θ T / Real.log T :=
  primalLowerVal_eq_primalLowerValEq5 θ ▸ thm_centralized_lower_combes_eventually θ hθ hgood hε

/-- **Theorem 5.1 (`\label{thm:centralized_lower}`, `EReal` form)**: for interior `θ`,
`(primalLowerValEq5 θ : EReal) ≤
Filter.liminf (fun T ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal)) atTop`. -/
theorem thm_centralized_lower_ereal {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    {π : Policy N K} (hgood : IsUniformlyGood π) :
    (primalLowerValEq5 θ : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal))
        atTop :=
  primalLowerVal_eq_primalLowerValEq5 θ ▸ thm_centralized_lower_combes_ereal θ hθ hgood

/-- **Theorem 5.1 (`\label{thm:centralized_lower}`, `ℝ` `Filter.liminf` form)**: for interior `θ`,
`primalLowerValEq5 θ ≤ liminf (fun T ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop`. -/
theorem thm_centralized_lower {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    {π : Policy N K} (hgood : IsUniformlyGood π)
    (hcob : Filter.IsCoboundedUnder (fun x₁ x₂ ↦ x₂ ≤ x₁) atTop
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T)) :
    primalLowerValEq5 θ ≤
      Filter.liminf (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop :=
  primalLowerVal_eq_primalLowerValEq5 θ ▸ thm_centralized_lower_combes θ hθ hgood hcob

/-- Non-vacuity witness on `Fin 1 × Fin 2`: there exists a genuine interior bandit instance with
`badParamsAC θ` nonempty and strictly positive lower bound `0 < primalLowerVal θ`. -/
theorem exists_pos_primalLowerVal :
    ∃ θ : BanditParams 1 2, θ.isInterior ∧ (badParamsAC θ).Nonempty ∧ 0 < primalLowerVal θ := by
  let p15 : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let p45 : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
  let p12 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p910 : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  let θ : BanditParams 1 2 :=
    { μ := fun _ j ↦ if j = 0 then p45 else p15, γ := fun _ _ ↦ p12
      noTies := (hasNoTies_iff).mpr ⟨fun _ a b h ↦ by fin_cases a <;> fin_cases b <;>
        simp_all [p45, p15] <;> norm_num at h, fun _ a b _ ↦ Subsingleton.elim a b⟩ }
  let lam : BanditParams 1 2 :=
    { μ := fun _ j ↦ if j = 0 then p45 else p910, γ := fun _ _ ↦ p12
      noTies := (hasNoTies_iff).mpr ⟨fun _ a b h ↦ by fin_cases a <;> fin_cases b <;>
        simp_all [p45, p910] <;> norm_num at h, fun _ a b _ ↦ Subsingleton.elim a b⟩ }
  let M0 : Fin 1 ≃. Fin 2 := PEquiv.single 0 0
  let M1 : Fin 1 ≃. Fin 2 := PEquiv.single 0 1
  have hM0_mem : M0 ∈ θ.stableMatchings := by
    simp only [BanditParams.mem_stableMatchings_iff, isStableMatching_iff, isBlockingPair_iff,
      userStrictlyPrefers_iff, armStrictlyPrefers_iff, BanditParams.userRank_lt_iff]
    intro i j ⟨hu, _⟩; fin_cases i; fin_cases j
    · exact lt_irrefl _ (hu 0 (by simp [M0]))
    · have := hu 0 (by simp [M0]); norm_num [θ, p45, p15] at this
  have hθ_st : θ.stableMatchings = {M0} := by
    ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ (Set.mem_singleton_iff.mp hM) ▸ hM0_mem⟩
    have hM' := θ.mem_stableMatchings_iff.mp hM
    rcases Option.isSome_iff_exists.mp (by rw [isSome_eq_of_isStableMatching hM'
        (θ.mem_stableMatchings_iff.mp hM0_mem) 0]; simp [M0]) with ⟨j, hj⟩
    rw [Set.mem_singleton_iff]; fin_cases j
    · ext i; fin_cases i; simp [M0, hj]
    · exfalso; refine isStableMatching_iff.mp hM' 0 0 (isBlockingPair_iff.mpr
        ⟨userStrictlyPrefers_iff.mpr fun a ha ↦ by
          obtain rfl : a = 1 := Option.some.inj (ha.symm.trans hj)
          rw [BanditParams.userRank_lt_iff]; norm_num [θ, p45, p15],
         armStrictlyPrefers_iff.mpr fun a ha ↦ by
          have hs0 : M.symm 0 = none := by
            cases hs : M.symm 0 with
            | none => rfl
            | some i0 =>
              obtain rfl : i0 = 0 := Subsingleton.elim _ _
              exact absurd ((M.eq_some_iff.mp hs).symm.trans hj) (by decide)
          simp [hs0] at ha⟩)
  have hM0_not_lam : M0 ∉ lam.stableMatchings := fun h ↦
    isStableMatching_iff.mp (lam.mem_stableMatchings_iff.mp h) 0 1 (isBlockingPair_iff.mpr
      ⟨userStrictlyPrefers_iff.mpr fun a ha ↦ by
        obtain rfl : a = 0 := Option.some.inj (ha.symm.trans (by simp [M0]))
        rw [BanditParams.userRank_lt_iff]; norm_num [lam, p45, p910],
       armStrictlyPrefers_iff.mpr fun a ha ↦ by
        have hs0 : M0.symm 1 = none := by
          cases hs : M0.symm 1 with
          | none => rfl
          | some i0 =>
            obtain rfl : i0 = 0 := Subsingleton.elim _ _
            have := M0.eq_some_iff.mp hs; simp [M0] at this
        simp [hs0] at ha⟩)
  have hlam_bad : lam ∈ badParamsAC θ := by
    rw [mem_badParamsAC_iff]
    refine ⟨(mem_badParams_iff).mpr ⟨forall_stable_matchKL_eq_zero_iff_lockedPairs.mpr
      fun ⟨i, j⟩ hp ↦ ?_, Set.disjoint_right.mpr fun M hM ↦ ?_⟩, fun i j ↦ ?_⟩
    · obtain ⟨M, hM, hMij⟩ := mem_lockedPairs_iff.mp hp
      rw [hθ_st, Set.mem_singleton_iff] at hM; subst hM; fin_cases i; fin_cases j
      · exact ⟨by simp [lam, θ], by simp [lam, θ]⟩
      · simp [M0] at hMij
    · rw [hθ_st, Set.mem_singleton_iff] at hM; subst hM; exact hM0_not_lam
    · rw [pairKL_def, ENNReal.add_ne_top]
      exact ⟨binaryKL_ne_top_of_pos_of_lt_one _ (by fin_cases i; fin_cases j <;>
        norm_num [lam, p45, p910]) (by fin_cases i; fin_cases j <;> norm_num [lam, p45, p910]),
        binaryKL_ne_top_of_pos_of_lt_one _ (by norm_num [lam, p12]) (by norm_num [lam, p12])⟩
  have hkl_pos : 0 < pairKLReal θ lam 0 1 := by
    have hf := ENNReal.add_ne_top.mp
      (pairKL_def θ lam 0 1 ▸ (mem_badParamsAC_iff.mp hlam_bad).2 0 1)
    have h1 : 0 < binaryKLDiv (θ.μ 0 1 : ℝ) (lam.μ 0 1 : ℝ) :=
      (binaryKLDiv_pos_iff (θ.μ 0 1).2 ⟨by norm_num [lam, p910], by norm_num [lam, p910]⟩).mpr
        (by norm_num [θ, lam, p15, p910])
    have h2 : 0 ≤ binaryKLDiv (θ.γ 1 0 : ℝ) (lam.γ 1 0 : ℝ) :=
      toReal_binaryKL_eq_binaryKLDiv hf.2 ▸ ENNReal.toReal_nonneg
    rw [pairKLReal_def]; linarith
  have h_pos_val : 1 / pairKLReal θ lam 0 1 ≤ primalLowerVal θ := by
    let := Classical.decEq (Fin 1 ≃. Fin 2)
    refine le_primalLowerVal_of_forall fun η hη ↦ ?_
    have hfeas := (isFeasibleLower_iff_matchKL.mp hη).2 lam hlam_bad
    have : Fintype (Fin 1 ≃. Fin 2) := fintypePEquiv 1 2
    rw [(hasSum_fintype _).tsum_eq] at hfeas ⊢
    have hterm (M : Fin 1 ≃. Fin 2) :
        (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M =
          if M = M1 then (θ.stableMatchingsᶜ).indicator η M1 * pairKLReal θ lam 0 1 else 0 := by
      cases hM0 : M 0 with
      | none =>
        have hm0 : matchKLReal θ lam M = 0 := by
          rw [matchKLReal_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          obtain rfl : i = 0 := Subsingleton.elim _ _; simp [hM0]
        rw [hm0, mul_zero]; symm; refine ite_eq_right_iff.mpr fun heq ↦ ?_
        have : M1 0 = none := heq ▸ hM0; simp [M1] at this
      | some j =>
        fin_cases j
        · have hM0' : M = M0 := by ext i; fin_cases i; simp [M0, hM0]
          have hne1 : M ≠ M1 := fun h ↦ by subst h; simp [M1] at hM0
          rw [hM0', ite_eq_right_iff.mpr fun h ↦ absurd h (hM0' ▸ hne1)]; simp [hM0_mem]
        · have hM1' : M = M1 := by ext i; fin_cases i; simp [M1, hM0]
          subst hM1'
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), matchKLReal_def, Fin.sum_univ_one, hM0]
          rfl
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hfeas
    exact ((div_le_iff₀ hkl_pos).mpr hfeas).trans (Finset.single_le_sum (fun M _ ↦
      Set.indicator_nonneg (fun M _ ↦ (isFeasibleLower_iff_matchKL.mp hη).1 M) M)
      (Finset.mem_univ M1))
  refine ⟨θ, (BanditParams.isInterior_iff θ).mpr fun i j ↦ ⟨?_, ?_⟩, ⟨lam, hlam_bad⟩,
    lt_of_lt_of_le (div_pos one_pos hkl_pos) h_pos_val⟩
  · fin_cases i; fin_cases j <;> norm_num [θ, p45, p15]
  · norm_num [θ, p12]

end LowerBoundTheorems

end Papers.arxiv_2506_15926
