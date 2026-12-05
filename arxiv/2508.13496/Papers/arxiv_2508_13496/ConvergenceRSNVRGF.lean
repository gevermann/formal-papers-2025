module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.Estimators
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normalized Variance-Reduced Gradient-Free Method (`RS-NVRGF`): Definitions & Measurability

Formalizes the repaired `RS-NVRGF` recursion (`rsnvrgfState`, `rsnvrgfIter`, `rsnvrgfEst`),
batch/step-size schedules, sublevel-stopped batch counter (`rsnvrgfStoppedRunBatches`),
step-factor properties, and adapted filtration measurability of Xia, Lin, and Deng
(`arXiv:2508.13496`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

section E2Helpers

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Norm of a standard basis vector scaled by `a` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_single_E2 (i : Fin 2) (a : ℝ) : ‖(EuclideanSpace.single i a : E2)‖ = |a| := by
  have he : ‖(EuclideanSpace.single i (1 : ℝ) : E2)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i
  have hsm : (EuclideanSpace.single i a : E2) = a • EuclideanSpace.single i (1 : ℝ) := by
    ext j; fin_cases i <;> fin_cases j <;> simp
  rw [hsm, norm_smul, Real.norm_eq_abs, he, mul_one]

/-- Subgradient growth witness for `z ↦ (1 / 2) * ‖z‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasSubgradGrowth_halfNormSqE2 :
    HasSubgradGrowth (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (fun z : E2 ↦ ‖z‖) (fun _ r ↦ r) := by
  let f : E2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hg (x : E2) : HasGradientAt f x x := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [ball_mem_nhds (0 : E2) (mul_pos two_pos hc)] with h hh
    have hlt : ‖h‖ < 2 * c := by simpa [dist_zero_right] using hh
    rw [show f (x + h) - f x - ⟪x, h⟫ = (1 / 2 : ℝ) * ‖h‖ ^ 2 by
      dsimp [f]; rw [norm_add_sq_real]; ring, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  exact (by simpa using hasSubgradGrowth_of_lipschitzWith_gradient hg LipschitzWith.id :
    HasSubgradGrowth f (fun z : E2 ↦ ‖z‖) (fun _ r ↦ r))

end E2Helpers

/-! ### 1. Repaired Zeroth-Order `RS-NVRGF` Recursion, Parameters, and Measurability -/

section AlgorithmAndMeasurability

/-- Coupled iterate-estimator sequence `(x_k, m_k)` of repaired `RS-NVRGF`. -/
def rsnvrgfState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) :
    ℕ → SphereStreamSpace E → E × E
  | 0, ω => (x₀, batchTwoPointEstimator f δ x₀ (fun j : Fin (B x₀) ↦ ω 0 j.1))
  | k + 1, ω =>
    let xm := rsnvrgfState f δ q b B η x₀ k ω
    let x' := xm.1 - η xm.1 • NormedSpace.normalize xm.2
    let m' :=
      if (k + 1) % q = 0 then
        batchTwoPointEstimator f δ x' (fun j : Fin (B x') ↦ ω (k + 1) j.1)
      else
        xm.2 + batchTwoPointEstimator f δ x' (fun j : Fin b ↦ ω (k + 1) j.1) -
          batchTwoPointEstimator f δ xm.1 (fun j : Fin b ↦ ω (k + 1) j.1)
    (x', m')

/-- Iterate sequence `x_k` of repaired `RS-NVRGF`. -/
def rsnvrgfIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (k : ℕ) (ω : SphereStreamSpace E) : E :=
  (rsnvrgfState f δ q b B η x₀ k ω).1

/-- Variance-reduced gradient estimator sequence `m_k` of repaired `RS-NVRGF`. -/
def rsnvrgfEst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (k : ℕ) (ω : SphereStreamSpace E) : E :=
  (rsnvrgfState f δ q b B η x₀ k ω).2

@[simp]
theorem rsnvrgfIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) (ω : SphereStreamSpace E) :
    rsnvrgfIter f δ q b B η x₀ 0 ω = x₀ := by rfl

@[simp]
theorem rsnvrgfEst_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) (ω : SphereStreamSpace E) :
    rsnvrgfEst f δ q b B η x₀ 0 ω =
      batchTwoPointEstimator f δ x₀ (fun j : Fin (B x₀) ↦ ω 0 j.1) := by rfl

@[simp]
theorem rsnvrgfIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (k : ℕ) (ω : SphereStreamSpace E) :
    rsnvrgfIter f δ q b B η x₀ (k + 1) ω =
      rsnvrgfIter f δ q b B η x₀ k ω -
        η (rsnvrgfIter f δ q b B η x₀ k ω) •
          NormedSpace.normalize (rsnvrgfEst f δ q b B η x₀ k ω) := by rfl

/-- Checkpoint refresh formula for `rsnvrgfEst` when `(k + 1) % q = 0`. -/
theorem rsnvrgfEst_succ_of_mod_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) {q : ℕ} (b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    {k : ℕ} (hk : (k + 1) % q = 0) (ω : SphereStreamSpace E) :
    rsnvrgfEst f δ q b B η x₀ (k + 1) ω =
      batchTwoPointEstimator f δ (rsnvrgfIter f δ q b B η x₀ (k + 1) ω)
        (fun j : Fin (B (rsnvrgfIter f δ q b B η x₀ (k + 1) ω)) ↦ ω (k + 1) j.1) := by
  simp [rsnvrgfEst, rsnvrgfIter, rsnvrgfState, hk]

/-- Coupled two-point mini-batch difference formula for `rsnvrgfEst` when `(k + 1) % q ≠ 0`. -/
theorem rsnvrgfEst_succ_of_mod_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) {q : ℕ} (b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    {k : ℕ} (hk : (k + 1) % q ≠ 0) (ω : SphereStreamSpace E) :
    rsnvrgfEst f δ q b B η x₀ (k + 1) ω =
      rsnvrgfEst f δ q b B η x₀ k ω +
        batchTwoPointEstimator f δ (rsnvrgfIter f δ q b B η x₀ (k + 1) ω)
          (fun j : Fin b ↦ ω (k + 1) j.1) -
        batchTwoPointEstimator f δ (rsnvrgfIter f δ q b B η x₀ k ω)
          (fun j : Fin b ↦ ω (k + 1) j.1) := by
  simp [rsnvrgfEst, rsnvrgfIter, rsnvrgfState, hk]

/-- State-dependent checkpoint batch size `⌈72 σ^2(x) T δ / √d⌉` for `RS-NVRGF`. -/
def rsnvrgfCheckpointBatch {E : Type*} (d : ℕ) (δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ)
    (x : E) : ℕ :=
  Nat.ceil (72 * estimatorSigmaSq d δ α β x * T * δ / Real.sqrt d)

/-- Definitional formula for `rsnvrgfCheckpointBatch`. -/
theorem rsnvrgfCheckpointBatch_def {E : Type*} (d : ℕ) (δ : ℝ) (T : ℕ) (α : E → ℝ)
    (β : E → ℝ → ℝ) :
    rsnvrgfCheckpointBatch d δ T α β =
      fun x ↦ Nat.ceil (72 * estimatorSigmaSq d δ α β x * T * δ / Real.sqrt d) := by rfl

@[simp]
theorem rsnvrgfCheckpointBatch_apply {E : Type*} (d : ℕ) (δ : ℝ) (T : ℕ) (α : E → ℝ)
    (β : E → ℝ → ℝ) (x : E) :
    rsnvrgfCheckpointBatch d δ T α β x =
      Nat.ceil (72 * estimatorSigmaSq d δ α β x * T * δ / Real.sqrt d) := by rfl

/-- Constant inner-loop mini-batch size `72 q d` for `RS-NVRGF`. -/
def rsnvrgfMiniBatch (q d : ℕ) : ℕ := 72 * q * d

/-- Definitional formula for `rsnvrgfMiniBatch`. -/
theorem rsnvrgfMiniBatch_def (q d : ℕ) : rsnvrgfMiniBatch q d = 72 * q * d := by rfl

@[simp]
theorem rsnvrgfMiniBatch_eq_ceil (q d : ℕ) :
    (rsnvrgfMiniBatch q d : ℝ) = ↑(Nat.ceil (72 * (q : ℝ) * (d : ℝ))) := by
  rw [show (72 * (q : ℝ) * (d : ℝ)) = ((72 * q * d : ℕ) : ℝ) by push_cast; ring,
    Nat.ceil_natCast, rsnvrgfMiniBatch]

/-- Repaired homogeneous state-dependent step factor `C(x)` for `RS-NVRGF`. -/
def rsnvrgfStepFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  let d := (Module.finrank ℝ E : ℝ)
  let c1 := α x + β x δ
  let r := Δ / ((c1 + 1) * Real.sqrt T)
  let ℓ := localSmoothness c δ α β x r
  min (Δ * Real.sqrt δ / d ^ (1 / 4 : ℝ))
    (min (Δ / (24 * (c1 + 1)))
      (min (Real.sqrt δ / (d ^ (1 / 4 : ℝ) * (α x + β x (δ + r))))
        (Real.sqrt (2 * Δ / (3 * ℓ)))))

/-- Definitional formula for `rsnvrgfStepFactor`. -/
theorem rsnvrgfStepFactor_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsnvrgfStepFactor c δ Δ T α β x =
      let d := (Module.finrank ℝ E : ℝ)
      let c1 := α x + β x δ
      let r := Δ / ((c1 + 1) * Real.sqrt T)
      let ℓ := localSmoothness c δ α β x r
      min (Δ * Real.sqrt δ / d ^ (1 / 4 : ℝ))
        (min (Δ / (24 * (c1 + 1)))
          (min (Real.sqrt δ / (d ^ (1 / 4 : ℝ) * (α x + β x (δ + r))))
            (Real.sqrt (2 * Δ / (3 * ℓ))))) := by rfl

/-- Scaled state-dependent step size `η(x) = C(x) / (K_scale * √T)` for `RS-NVRGF`. -/
def rsnvrgfStepSize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (K_scale : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  rsnvrgfStepFactor c δ Δ T α β x / (K_scale * Real.sqrt T)

@[simp]
theorem rsnvrgfStepSize_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (K_scale : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsnvrgfStepSize c δ Δ T K_scale α β x =
      rsnvrgfStepFactor c δ Δ T α β x / (K_scale * Real.sqrt T) := by rfl

/-- Number of spherical directions drawn at iteration `k` at state `x`. -/
def rsnvrgfStepBatch {E : Type*} (q b : ℕ) (B : E → ℕ) (k : ℕ) (x : E) : ℕ :=
  if k % q = 0 then B x else b

@[simp]
theorem rsnvrgfStepBatch_apply {E : Type*} (q b : ℕ) (B : E → ℕ) (k : ℕ) (x : E) :
    rsnvrgfStepBatch q b B k x = if k % q = 0 then B x else b := by rfl

/-- Total spherical directions drawn across the first `T` iterations of a single `RS-NVRGF` run. -/
def rsnvrgfRunBatches {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (T : ℕ) (ω : SphereStreamSpace E) : ℕ :=
  ∑ k ∈ Finset.range T, rsnvrgfStepBatch q b B k (rsnvrgfIter f δ q b B η x₀ k ω)

@[simp]
theorem rsnvrgfRunBatches_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (T : ℕ) (ω : SphereStreamSpace E) :
    rsnvrgfRunBatches f δ q b B η x₀ T ω =
      ∑ k ∈ Finset.range T, rsnvrgfStepBatch q b B k (rsnvrgfIter f δ q b B η x₀ k ω) := by rfl

/-- Spherical directions drawn across the first `T` iterations of an `RS-NVRGF` trajectory
while all iterates up to step `k` remain in `{z | ballSmoothedFun δ f z - f_star ≤ 2 * Δ}`
(halting batch counting upon exit from the `2 * Δ`-sublevel set). -/
def rsnvrgfStoppedRunBatches {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (δ f_star Δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (T : ℕ) (ω : SphereStreamSpace E) : ℕ :=
  ∑ k ∈ Finset.range T,
    {j : ℕ | ∀ i ≤ j,
      ballSmoothedFun δ f (rsnvrgfIter f δ q b B η x₀ i ω) - f_star ≤ 2 * Δ}.indicator
      (fun j ↦ rsnvrgfStepBatch q b B j (rsnvrgfIter f δ q b B η x₀ j ω)) k

/-- Evaluation formula for `rsnvrgfStoppedRunBatches`. -/
@[simp]
theorem rsnvrgfStoppedRunBatches_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (δ f_star Δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (T : ℕ) (ω : SphereStreamSpace E) :
    rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T ω =
      ∑ k ∈ Finset.range T,
        {j : ℕ | ∀ i ≤ j,
          ballSmoothedFun δ f (rsnvrgfIter f δ q b B η x₀ i ω) - f_star ≤ 2 * Δ}.indicator
          (fun j ↦ rsnvrgfStepBatch q b B j (rsnvrgfIter f δ q b B η x₀ j ω)) k := by rfl

/-- The sublevel-stopped batch counter never exceeds `rsnvrgfRunBatches`. -/
theorem rsnvrgfStoppedRunBatches_le_runBatches {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (δ f_star Δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (T : ℕ) (ω : SphereStreamSpace E) :
    rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T ω ≤
      rsnvrgfRunBatches f δ q b B η x₀ T ω := by
  classical
  rw [rsnvrgfStoppedRunBatches_apply, rsnvrgfRunBatches_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hsub : ∀ i ≤ k, ballSmoothedFun δ f (rsnvrgfIter f δ q b B η x₀ i ω) - f_star ≤ 2 * Δ
  · rw [Set.indicator_of_mem hsub]
  · rw [Set.indicator_of_notMem hsub]; exact Nat.zero_le _

/-- When all iterates `n ≤ T` remain in the `2 * Δ`-sublevel set, `rsnvrgfStoppedRunBatches`
equals `rsnvrgfRunBatches`. -/
theorem rsnvrgfStoppedRunBatches_eq_of_sublevel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {δ f_star Δ : ℝ} {q b : ℕ} {B : E → ℕ} {η : E → ℝ} {x₀ : E} {T : ℕ}
    {ω : SphereStreamSpace E}
    (hsub : ∀ n ≤ T, ballSmoothedFun δ f (rsnvrgfIter f δ q b B η x₀ n ω) - f_star ≤ 2 * Δ) :
    rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T ω =
      rsnvrgfRunBatches f δ q b B η x₀ T ω := by
  rw [rsnvrgfStoppedRunBatches_apply, rsnvrgfRunBatches_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < T := Finset.mem_range.1 hk
  rw [Set.indicator_of_mem fun i hi ↦ hsub i (hi.trans hlt.le)]

private lemma card_filter_mod_eq_zero_le {T q : ℕ} :
    (Finset.filter (fun k ↦ k % q = 0) (Finset.range T)).card ≤ T / q + 1 := by
  have hinj : Set.InjOn (fun k : ℕ ↦ k / q)
      (Finset.filter (fun k ↦ k % q = 0) (Finset.range T) : Set ℕ) := by
    intro a ha b hb hab; dsimp only at hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha' := Nat.div_add_mod a q; have hb' := Nat.div_add_mod b q
    rw [ha.2, add_zero, hab] at ha'; rw [hb.2, add_zero] at hb'; omega
  have hmap : ∀ k ∈ Finset.filter (fun k ↦ k % q = 0) (Finset.range T),
      k / q ∈ Finset.range (T / q + 1) := by
    intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.le)
  exact (Finset.card_le_card_of_injOn (fun k ↦ k / q) hmap hinj).trans (by simp)

/-- Uniform worst-case batch bound for `rsnvrgfStoppedRunBatches` across all trajectories `ω`
given a sublevel bound `B z ≤ B_max` on `{z | ballSmoothedFun δ f z ≤ f_star + 2 * Δ}`. -/
theorem rsnvrgfStoppedRunBatches_le_of_sublevel_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {δ f_star Δ : ℝ} (q b : ℕ) {B : E → ℕ} {B_max : ℕ} (η : E → ℝ) (x₀ : E)
    (T : ℕ) (hB : ∀ z, ballSmoothedFun δ f z ≤ f_star + 2 * Δ → B z ≤ B_max)
    (ω : SphereStreamSpace E) :
    rsnvrgfStoppedRunBatches f δ f_star Δ q b B η x₀ T ω ≤ (T / q + 1) * B_max + T * b := by
  classical
  rw [rsnvrgfStoppedRunBatches_apply]
  calc ∑ k ∈ Finset.range T,
        {j : ℕ | ∀ i ≤ j,
          ballSmoothedFun δ f (rsnvrgfIter f δ q b B η x₀ i ω) - f_star ≤ 2 * Δ}.indicator
          (fun j ↦ rsnvrgfStepBatch q b B j (rsnvrgfIter f δ q b B η x₀ j ω)) k
      ≤ ∑ k ∈ Finset.range T, ((if k % q = 0 then B_max else 0) + b) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hsub : ∀ i ≤ k,
            ballSmoothedFun δ f (rsnvrgfIter f δ q b B η x₀ i ω) - f_star ≤ 2 * Δ
        · rw [Set.indicator_of_mem hsub, rsnvrgfStepBatch_apply]
          split_ifs
          · exact Nat.le_add_right_of_le (hB _ (by linarith [hsub k le_rfl]))
          · exact Nat.le_add_left b 0
        · rw [Set.indicator_of_notMem hsub]; exact Nat.zero_le _
    _ = (∑ k ∈ Finset.range T, if k % q = 0 then B_max else 0) +
          ∑ _k ∈ Finset.range T, b := Finset.sum_add_distrib
    _ = (Finset.filter (fun k ↦ k % q = 0) (Finset.range T)).card * B_max + T * b := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
    _ ≤ (T / q + 1) * B_max + T * b :=
        Nat.add_le_add_right (Nat.mul_le_mul_right B_max card_filter_mod_eq_zero_le) _

section StepFactorProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict positivity of `rsnvrgfStepFactor`. -/
theorem rsnvrgfStepFactor_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ : ℝ} {T : ℕ}
    (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hT : 1 ≤ T)
    (hmod_pos : ∀ z, 0 < α z + β z δ) (x : E) :
    0 < rsnvrgfStepFactor c δ Δ T α β x := by
  dsimp only [rsnvrgfStepFactor]
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hd4_pos : 0 < (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hc1_pos : 0 < α x + β x δ := hmod_pos x
  set r : ℝ := Δ / ((α x + β x δ + 1) * Real.sqrt T)
  have hr_pos : 0 < r := by positivity
  have hβ_le := hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity))
    (by linarith : δ ≤ δ + r)
  have hmod_r_pos : 0 < α x + β x (δ + r) := by linarith
  have hℓ_pos : 0 < localSmoothness c δ α β x r := by
    rw [localSmoothness_def]
    have : 0 < 2 * α x + β x δ + β x (r + δ) := by
      linarith [hf.alpha_nonneg x, hf.beta_nonneg x (by positivity : 0 ≤ r + δ)]
    positivity
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Uniform upper bound `rsnvrgfStepFactor c δ Δ T α β x ≤ Δ / 24`. -/
theorem rsnvrgfStepFactor_le_div_24 {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (c : ℝ) {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (T : ℕ) (x : E) :
    rsnvrgfStepFactor c δ Δ T α β x ≤ Δ / 24 := by
  dsimp only [rsnvrgfStepFactor]
  have hc1 : 0 ≤ α x + β x δ := add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le)
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans
    (div_le_div_of_nonneg_left hΔ (by norm_num) (by linarith))

/-- Monotonicity of `rsnvrgfStepFactor` in the horizon `T ≥ 1`. -/
theorem rsnvrgfStepFactor_one_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hT : 1 ≤ T) (hmod_pos : ∀ z, 0 < α z + β z δ) (x : E) :
    rsnvrgfStepFactor c δ Δ 1 α β x ≤ rsnvrgfStepFactor c δ Δ T α β x := by
  by_cases h0 : Module.finrank ℝ E = 0
  · simp [rsnvrgfStepFactor, localSmoothness_def, h0]
  have h1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.2 h0
  dsimp only [rsnvrgfStepFactor]; rw [Nat.cast_one, Real.sqrt_one, mul_one]
  have hd4_pos : 0 < (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hsqrtT_ge : 1 ≤ Real.sqrt T := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg T), one_pow]; exact_mod_cast hT
  have hc1_pos : 0 < α x + β x δ := hmod_pos x
  set rT : ℝ := Δ / ((α x + β x δ + 1) * Real.sqrt T); set r1 : ℝ := Δ / (α x + β x δ + 1)
  have hrT_pos : 0 < rT := by positivity
  have hr_le : rT ≤ r1 := div_le_div_of_nonneg_left hΔ.le (by positivity) (by nlinarith)
  have hβ_le := hf.monotoneOn_beta x (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
    (by linarith : δ + rT ≤ δ + r1)
  have hmod_rT_pos : 0 < α x + β x (δ + rT) := by
    have := hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity))
      (by linarith : δ ≤ δ + rT)
    linarith
  have hb3 : Real.sqrt δ / ((Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) * (α x + β x (δ + r1))) ≤
      Real.sqrt δ / ((Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) * (α x + β x (δ + rT))) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg δ) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) hd4_pos.le)
  have hℓT_pos : 0 < localSmoothness c δ α β x rT := by
    rw [localSmoothness_def]
    have : 0 < 2 * α x + β x δ + β x (rT + δ) := by
      linarith [hf.alpha_nonneg x, hf.beta_nonneg x (by positivity : 0 ≤ rT + δ)]
    positivity
  have hℓ_le := monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ x (mem_Ici.2 hrT_pos.le)
    (mem_Ici.2 (hrT_pos.le.trans hr_le)) hr_le
  have hb4 : Real.sqrt (2 * Δ / (3 * localSmoothness c δ α β x r1)) ≤
      Real.sqrt (2 * Δ / (3 * localSmoothness c δ α β x rT)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  exact min_le_min_left _ (min_le_min_left _ (min_le_min hb3 hb4))

/-- Continuity of `rsnvrgfStepFactor`. -/
theorem continuous_rsnvrgfStepFactor {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ : ℝ} {T : ℕ}
    (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hmod_pos : ∀ z, 0 < α z + β z δ) :
    Continuous (rsnvrgfStepFactor c δ Δ T α β) := by
  have hc1 : Continuous (fun x : E ↦ α x + β x δ) :=
    hf.continuous_alpha.add (hf.continuousOn_beta.comp_continuous
      (continuous_id.prodMk (continuous_const (y := δ))) fun _ ↦ ⟨trivial, hδ.le⟩)
  have hc1_ne (x : E) : α x + β x δ + 1 ≠ 0 := by linarith [hmod_pos x]
  set r_fn : E → ℝ := fun x ↦ Δ / ((α x + β x δ + 1) * Real.sqrt T)
  have hr_cont : Continuous r_fn := by
    by_cases hT0 : T = 0
    · suffices r_fn = fun _ ↦ 0 by rw [this]; exact continuous_const
      ext x; simp [r_fn, hT0]
    · have hsqrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne'
      exact continuous_const.div ((hc1.add continuous_const).mul continuous_const)
        fun x ↦ mul_ne_zero (hc1_ne x) hsqrt_ne
  have hr_nn (x : E) : 0 ≤ r_fn x := by dsimp [r_fn]; have := hmod_pos x; positivity
  have hβ_dr : Continuous (fun x : E ↦ β x (δ + r_fn x)) :=
    hf.continuousOn_beta.comp_continuous (continuous_id.prodMk (continuous_const.add hr_cont))
      fun x ↦ ⟨trivial, add_nonneg hδ.le (hr_nn x)⟩
  have hβ_rd : Continuous (fun x : E ↦ β x (r_fn x + δ)) :=
    hf.continuousOn_beta.comp_continuous (continuous_id.prodMk (hr_cont.add continuous_const))
      fun x ↦ ⟨trivial, add_nonneg (hr_nn x) hδ.le⟩
  have hd4_pos : 0 < (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hmod_dr_ne (x : E) :
      (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) * (α x + β x (δ + r_fn x)) ≠ 0 := by
    have := hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (add_nonneg hδ.le (hr_nn x)))
      (by linarith [hr_nn x])
    have : 0 < α x + β x (δ + r_fn x) := by linarith [hmod_pos x]
    positivity
  have hℓ_cont : Continuous (fun x : E ↦ localSmoothness c δ α β x (r_fn x)) := by
    simp_rw [localSmoothness_def]
    exact (continuous_const.mul (((continuous_const.mul hf.continuous_alpha).add
      (hf.continuousOn_beta.comp_continuous (continuous_id.prodMk (continuous_const (y := δ)))
        fun _ ↦ ⟨trivial, hδ.le⟩)).add hβ_rd)).div_const (2 * δ)
  have hℓ_ne (x : E) : 3 * localSmoothness c δ α β x (r_fn x) ≠ 0 := by
    rw [localSmoothness_def]
    have : 0 < 2 * α x + β x δ + β x (r_fn x + δ) := by
      linarith [hmod_pos x, hf.alpha_nonneg x, hf.beta_nonneg x (add_nonneg (hr_nn x) hδ.le)]
    positivity
  unfold rsnvrgfStepFactor
  exact continuous_const.min
    ((continuous_const.div (continuous_const.mul (hc1.add continuous_const))
      fun x ↦ mul_ne_zero (by norm_num) (hc1_ne x)).min
      ((continuous_const.div (continuous_const.mul (hf.continuous_alpha.add hβ_dr)) hmod_dr_ne).min
        (Real.continuous_sqrt.comp (continuous_const.div (continuous_const.mul hℓ_cont) hℓ_ne))))

end StepFactorProps

/-- Measurability of a `ℕ`-indexed family evaluated at a measurable random index `N`. -/
theorem measurable_dep_nat {α γ : Type*} {m : MeasurableSpace α} [MeasurableSpace γ]
    {N : α → ℕ} (hN : Measurable[m] N) {F : ℕ → α → γ} (hF : ∀ n, Measurable[m] (F n)) :
    Measurable[m] (fun a ↦ F (N a) a) := by
  intro S hS
  rw [show (fun a ↦ F (N a) a) ⁻¹' S = ⋃ n : ℕ, (N ⁻¹' {n}) ∩ (F n ⁻¹' S) by ext a; simp]
  exact MeasurableSet.iUnion fun n ↦ (hN (measurableSet_singleton n)).inter (hF n hS)

/-- Measurability of `batchTwoPointEstimator` with a fixed batch size `B₀` along a measurable
iterate `X` and spherical sample row `R`. -/
theorem measurable_batchTwoPointEstimator_fixed {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : Continuous f)
    (δ : ℝ) (B₀ : ℕ) {X : Ω → E} (hX : Measurable[m] X) {R : Ω → SphereRow E}
    (hR : Measurable[m] R) :
    Measurable[m] (fun ω ↦ batchTwoPointEstimator f δ (X ω) (fun j : Fin B₀ ↦ R ω j.1)) := by
  let _ := hm; simp_rw [batchTwoPointEstimator_def]
  have hpt : Continuous (fun p : E × sphere (0 : E) 1 ↦ twoPointEstimator f δ p.1 (p.2 : E)) := by
    simp only [twoPointEstimator_def]; fun_prop
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    hpt.measurable.comp (hX.prodMk ((measurable_pi_apply j.1).comp hR))).const_smul (B₀ : ℝ)⁻¹

/-- Adapted Borel measurability of `rsnvrgfIter` and `rsnvrgfEst` along `sphereStreamFiltration`. -/
theorem measurable_rsnvrgfState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : Continuous f)
    (δ : ℝ) (q b : ℕ) {B : E → ℕ} (hB : Measurable B) {η : E → ℝ} (hη : Measurable η)
    (x₀ : E) (k : ℕ) :
    Measurable[sphereStreamFiltration E k] (rsnvrgfIter f δ q b B η x₀ k) ∧
      Measurable[sphereStreamFiltration E (k + 1)] (rsnvrgfEst f δ q b B η x₀ k) := by
  have hnorm_meas : Measurable (NormedSpace.normalize : E → E) :=
    continuous_norm.measurable.inv.smul measurable_id
  induction k with
  | zero =>
    exact ⟨measurable_const, measurable_dep_nat (hB.comp measurable_const) fun n ↦
      measurable_batchTwoPointEstimator_fixed ((sphereStreamFiltration E).le 1) hf δ n
        measurable_const (measurable_sphereStream_row 0)⟩
  | succ m ih =>
    obtain ⟨hxm, hmm⟩ := ih
    have hxm1 := hxm.mono ((sphereStreamFiltration E).mono (Nat.le_succ m)) le_rfl
    have hx_succ : Measurable[sphereStreamFiltration E (m + 1)]
        (rsnvrgfIter f δ q b B η x₀ (m + 1)) :=
      hxm1.sub ((hη.comp hxm1).smul (hnorm_meas.comp hmm))
    refine ⟨hx_succ, ?_⟩
    have hle2 := (sphereStreamFiltration E).mono (Nat.le_succ (m + 1))
    have hx_succ2 := hx_succ.mono hle2 le_rfl
    have hrow := measurable_sphereStream_row (E := E) (m + 1)
    by_cases hmod : (m + 1) % q = 0
    · rw [show rsnvrgfEst f δ q b B η x₀ (m + 1) = fun ω ↦
          batchTwoPointEstimator f δ (rsnvrgfIter f δ q b B η x₀ (m + 1) ω)
            (fun j : Fin (B (rsnvrgfIter f δ q b B η x₀ (m + 1) ω)) ↦ ω (m + 1) j.1) from
          funext fun ω ↦ rsnvrgfEst_succ_of_mod_eq_zero f δ b B η x₀ hmod ω]
      exact measurable_dep_nat (hB.comp hx_succ2) fun n ↦
        measurable_batchTwoPointEstimator_fixed ((sphereStreamFiltration E).le (m + 2)) hf δ n
          hx_succ2 hrow
    · rw [show rsnvrgfEst f δ q b B η x₀ (m + 1) = fun ω ↦
          rsnvrgfEst f δ q b B η x₀ m ω +
            batchTwoPointEstimator f δ (rsnvrgfIter f δ q b B η x₀ (m + 1) ω)
              (fun j : Fin b ↦ ω (m + 1) j.1) -
            batchTwoPointEstimator f δ (rsnvrgfIter f δ q b B η x₀ m ω)
              (fun j : Fin b ↦ ω (m + 1) j.1) from
          funext fun ω ↦ rsnvrgfEst_succ_of_mod_ne_zero f δ b B η x₀ hmod ω]
      exact ((hmm.mono hle2 le_rfl).add
        (measurable_batchTwoPointEstimator_fixed ((sphereStreamFiltration E).le (m + 2)) hf δ b
          hx_succ2 hrow)).sub
        (measurable_batchTwoPointEstimator_fixed ((sphereStreamFiltration E).le (m + 2)) hf δ b
          (hxm1.mono hle2 le_rfl) hrow)

end AlgorithmAndMeasurability

end Papers.arxiv_2508_13496

end
