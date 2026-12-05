module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02965.EstimatingSequences

/-!
# Backtracking Accelerated Composite Gradient Method with Memory

This module formalizes the backtracking line-search strategy and the proposed accelerated
composite gradient method with memory (`\eqref{L_bound}` and Algorithm 1, `\label{FGM}`,
lines 385–422) of Dosti, Vorobyov, and Charalambous (`arXiv:2510.02965v1`) in Lean with standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.02965».trialLip`, `AcceptsStep`, `exists_acceptsStep_trialLip`:
  multiplicative trial Lipschitz schedule `η_u^i (η_d L_prev)`, quadratic-composite model
  acceptance predicate, and finite termination of inner backtracking line search.
* `Papers.«arxiv-2510.02965».isMinOn_of_compositeGradMap_eq_self`,
  `mu_le_of_acceptsStep_of_ne`: exact global optimality at fixed points `T_L(y) = y` and
  automatic lower bound `μ_fHat ≤ L` at every non-stationary accepted step.
* `Papers.«arxiv-2510.02965».AlgorithmConfig`, `SfgmPrefix`, `sfgmX`, `sfgmV`, `sfgmGamma`,
  `sfgmLip`, `sfgmAcceptedLip`, `sfgmAlpha`, `sfgmY`: input configuration and coupled outer-loop
  trajectory sequences with `Nat.find` backtracking selection.
* `Papers.«arxiv-2510.02965».sfgmAcceptedLip_pos`, `acceptsStep_sfgm`, `sfgmAcceptedLip_le_max`,
  `muFHat_le_sfgmAcceptedLip_or_isMinOn`, `muFHat_le_sfgmAcceptedLip_of_etaD_one`,
  `sfgmGamma_eq_scheduleGamma`, `sfgmAlpha_eq_scheduleAlpha`, `algorithmConfig_benchmark_fin2`:
  positivity, step acceptance, uniform `L_{\max}` bound, curvature lower-bound dichotomy,
  identification with `scheduleGamma`/`scheduleAlpha`, and concrete `Fin 2` instantiation.

## Source correspondence

* `\eqref{L_bound}` (lines 385–389): `trialLip`, `AcceptsStep`, `exists_acceptsStep_trialLip`,
  `sfgmAcceptedLip_le_max`.
* Algorithm 1 (`\label{FGM}`, lines 393–420): `AlgorithmConfig`, `sfgmX`, `sfgmV`, `sfgmGamma`,
  `sfgmLip`, `sfgmAcceptedLip`, `sfgmAlpha`, `sfgmY`, `acceptsStep_sfgm`,
  `sfgmGamma_eq_scheduleGamma`, `sfgmAlpha_eq_scheduleAlpha`, `algorithmConfig_benchmark_fin2`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_02965

/-! ### 1. Backtracking Line Search and Fixed-Point Optimality -/

/-- Trial Lipschitz estimate `η_u^i * (η_d * L_prev)` during backtracking line search. -/
def trialLip (etaU etaD L_prev : ℝ) (i : ℕ) : ℝ := etaU ^ i * (etaD * L_prev)

/-- Definitional formula for `trialLip`. -/
theorem trialLip_def (etaU etaD L_prev : ℝ) (i : ℕ) :
    trialLip etaU etaD L_prev i = etaU ^ i * (etaD * L_prev) := rfl

@[simp, grind =] theorem trialLip_zero (etaU etaD L_prev : ℝ) :
    trialLip etaU etaD L_prev 0 = etaD * L_prev := by simp [trialLip_def]

/-- Successor trial Lipschitz estimate `trialLip etaU etaD L_prev (i + 1)`. -/
theorem trialLip_succ (etaU etaD L_prev : ℝ) (i : ℕ) :
    trialLip etaU etaD L_prev (i + 1) = etaU * trialLip etaU etaD L_prev i := by
  simp only [trialLip_def, pow_succ']; ring

/-- Strict positivity of `trialLip` whenever `0 < etaU`, `0 < etaD`, and `0 < L_prev`. -/
theorem trialLip_pos {etaU etaD L_prev : ℝ} (hηu : 0 < etaU) (hηd : 0 < etaD) (hL : 0 < L_prev)
    (i : ℕ) : 0 < trialLip etaU etaD L_prev i := by rw [trialLip_def]; positivity

/-- Lower bound `L_prev ≤ trialLip etaU 1 L_prev i` when `1 ≤ etaU` and `0 ≤ L_prev`. -/
theorem le_trialLip_of_etaD_one {etaU L_prev : ℝ} (hηu : 1 ≤ etaU) (hL : 0 ≤ L_prev) (i : ℕ) :
    L_prev ≤ trialLip etaU 1 L_prev i := by
  rw [trialLip_def, one_mul]
  exact le_mul_of_one_le_left hL (one_le_pow₀ hηu)

/-- Line-search acceptance condition `F(T_L(y)) ≤ m_L(y; T_L(y))`. -/
def AcceptsStep {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ L : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L y) ≤
    compositeModel fHat gHat gradFHat τ L y (compositeGradMap gradFHat gHat τ L y)

/-- Definitional formula for `AcceptsStep`. -/
theorem acceptsStep_def {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ L : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    AcceptsStep fHat gHat gradFHat τ L y =
      (compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L y) ≤
        compositeModel fHat gHat gradFHat τ L y (compositeGradMap gradFHat gHat τ L y)) := rfl

@[simp, grind =] theorem acceptsStep_iff {n : ℕ} {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ L : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    AcceptsStep fHat gHat gradFHat τ L y ↔
      compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L y) ≤
        compositeModel fHat gHat gradFHat τ L y (compositeGradMap gradFHat gHat τ L y) := Iff.rfl

/-- Finite termination of the inner backtracking line search for any trial coupling rule
`yTrial : ℕ → EuclideanSpace ℝ (Fin n)` when `fHat` is `L_fHat`-smooth, `1 < etaU`, `0 < etaD`,
and `0 < L_prev`. -/
theorem exists_acceptsStep_trialLip {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_fHat τ etaU etaD L_prev : ℝ} (hf : TauCeti.HasLipschitzGrad L_fHat fHat gradFHat)
    (hηu : 1 < etaU) (hηd : 0 < etaD) (hL : 0 < L_prev)
    (yTrial : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ i : ℕ, AcceptsStep fHat gHat gradFHat τ (trialLip etaU etaD L_prev i) (yTrial i) := by
  have ht_pow := tendsto_pow_atTop_atTop_of_one_lt hηu
  have ht_lip : Filter.Tendsto (trialLip etaU etaD L_prev) Filter.atTop Filter.atTop := by
    change Filter.Tendsto (fun i : ℕ ↦ etaU ^ i * (etaD * L_prev)) Filter.atTop Filter.atTop
    exact ht_pow.atTop_mul_const (mul_pos hηd hL)
  obtain ⟨i, hi⟩ := (Filter.tendsto_atTop.mp ht_lip L_fHat).exists
  exact ⟨i, (acceptsStep_iff).2 (compositeObjective_le_compositeModel hf hi _ _)⟩

/-- A fixed point `compositeGradMap gradFHat gHat τ L y = y` with `0 < L` is a global minimizer of
`compositeObjective fHat gHat τ` whenever `fHat` is `μ_fHat`-strongly convex with `0 ≤ μ_fHat`. -/
theorem isMinOn_of_compositeGradMap_eq_self {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ_fHat τ L : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (gradFHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hμ : 0 ≤ μ_fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    {y : EuclideanSpace ℝ (Fin n)}
    (hfix : compositeGradMap gradFHat gHat τ L y = y) :
    IsMinOn (compositeObjective fHat gHat τ) Set.univ y := by
  rw [isMinOn_univ_iff]
  intro x
  have hAcc : compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L y) ≤
      compositeModel fHat gHat gradFHat τ L y (compositeGradMap gradFHat gHat τ L y) := by
    rw [hfix, compositeObjective_def, compositeModel_def]
    simp
  have hlow := compositeObjective_ge_of_model_le hf_deriv hf_strong hg hτ hL hAcc x
  have hr0 : reducedCompositeGrad gradFHat gHat τ L y = 0 := by
    rw [reducedCompositeGrad_def, hfix, sub_self, smul_zero]
  rw [hfix, hr0, inner_zero_left, norm_zero] at hlow
  have hnn : 0 ≤ μ_fHat / 2 * ‖x - y‖ ^ 2 := by positivity
  have hsq0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hsq0, mul_zero, add_zero] at hlow
  linarith

/-- Any non-stationary step `compositeGradMap gradFHat gHat τ L y ≠ y` satisfying `AcceptsStep`
automatically obeys `μ_fHat ≤ L` when `fHat` is `μ_fHat`-strongly convex. -/
theorem mu_le_of_acceptsStep_of_ne {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ_fHat τ L : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (gradFHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    {y : EuclideanSpace ℝ (Fin n)}
    (hAccept : AcceptsStep fHat gHat gradFHat τ L y)
    (hne : compositeGradMap gradFHat gHat τ L y ≠ y) :
    μ_fHat ≤ L := by
  set T := compositeGradMap gradFHat gHat τ L y
  have hAcc := (acceptsStep_iff).1 hAccept
  rw [compositeObjective_def, compositeModel_def] at hAcc
  have hf_up : fHat T ≤ fHat y + ⟪gradFHat y, T - y⟫ + L / 2 * ‖T - y‖ ^ 2 := by linarith
  have hf_low : fHat y + ⟪gradFHat y, T - y⟫ + μ_fHat / 2 * ‖T - y‖ ^ 2 ≤ fHat T :=
    hf_strong.add_inner_add_half_le_of_hasFDerivAt (hf_deriv y) T
  have hpos : 0 < ‖T - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hmul : μ_fHat * ‖T - y‖ ^ 2 ≤ L * ‖T - y‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul hpos

/-! ### 2. Accelerated Composite Gradient Trajectory with Memory -/

/-- Input configuration for the backtracking accelerated composite gradient method with memory. -/
@[ext] structure AlgorithmConfig (n : ℕ) where
  /-- Smooth component `f̂` of the composite objective. -/
  fHat : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonsmooth convex regularizer `ĝ` of the composite objective. -/
  gHat : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Gradient map `∇f̂` of the smooth component `fHat`. -/
  gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Regularization weight `τ ≥ 0` scaling `gHat`. -/
  τ : ℝ
  /-- Initial primal and center iterate `x₀ = v₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Initial smoothness estimate `L₀ > 0`. -/
  L₀ : ℝ
  /-- Strong convexity parameter `μ_fHat` of `fHat`. -/
  muFHat : ℝ
  /-- Initial curvature parameter `γ₀`. -/
  γ₀ : ℝ
  /-- Line-search expansion factor `η_u > 1`. -/
  etaU : ℝ
  /-- Line-search contraction factor `η_d ∈ (0, 1]`. -/
  etaD : ℝ
  /-- Memory weight table `β j k` for `1 ≤ j < k`. -/
  β : ℕ → ℕ → ℝ

/-- Prefix trajectory state storing iterates `x`, `v`, `γ`, and `L` up to outer step `k`. -/
@[ext] structure SfgmPrefix (n : ℕ) where
  /-- Primal iterate sequence `x`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Center iterate sequence `v`. -/
  v : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Curvature sequence `γ`. -/
  γ : ℕ → ℝ
  /-- Outer Lipschitz estimate sequence `L`. -/
  L : ℕ → ℝ

/-- Trial coupling iterate rule evaluated at backtracking trial index `i`. -/
def sfgmTrialY {n : ℕ} (cfg : AlgorithmConfig n)
    (x_prev v_prev : EuclideanSpace ℝ (Fin n)) (γ_prev L_prev memSum : ℝ)
    (memVec : EuclideanSpace ℝ (Fin n)) (i : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let σ : ℝ := cfg.muFHat + memSum
  let L_i := trialLip cfg.etaU cfg.etaD L_prev i
  let α_i := stepAlpha L_i γ_prev σ
  couplingY α_i γ_prev (stepGamma α_i γ_prev σ) memSum x_prev v_prev memVec

/-- Minimal backtracking trial index satisfying `AcceptsStep` from a given outer-step state. -/
def sfgmBacktrackIdx {n : ℕ} (cfg : AlgorithmConfig n)
    (x_prev v_prev : EuclideanSpace ℝ (Fin n)) (γ_prev L_prev memSum : ℝ)
    (memVec : EuclideanSpace ℝ (Fin n)) : ℕ :=
  @dite ℕ (∃ i, AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
      (trialLip cfg.etaU cfg.etaD L_prev i)
      (sfgmTrialY cfg x_prev v_prev γ_prev L_prev memSum memVec i))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Recursive prefix trajectory builder for the backtracking accelerated composite method. -/
def sfgmPrefix {n : ℕ} (cfg : AlgorithmConfig n) : ℕ → SfgmPrefix n
  | 0 => ⟨fun _ ↦ cfg.x₀, fun _ ↦ cfg.x₀, fun _ ↦ cfg.γ₀, fun _ ↦ cfg.L₀⟩
  | k + 1 =>
    let st := sfgmPrefix cfg k
    let memSum := memoryWeightSum cfg.β st.γ k
    let memVec := memoryVec cfg.β st.γ st.v k
    let L_acc := trialLip cfg.etaU cfg.etaD (st.L k)
      (sfgmBacktrackIdx cfg (st.x k) (st.v k) (st.γ k) (st.L k) memSum memVec)
    let σ := cfg.muFHat + memSum
    let α_k := stepAlpha L_acc (st.γ k) σ
    let γ_next := stepGamma α_k (st.γ k) σ
    let y_k := couplingY α_k (st.γ k) γ_next memSum (st.x k) (st.v k) memVec
    ⟨Function.update st.x (k + 1) (compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_acc y_k),
      Function.update st.v (k + 1) (stepCenter cfg.muFHat α_k (st.γ k) γ_next y_k (st.v k)
        (reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ L_acc y_k) memVec),
      Function.update st.γ (k + 1) γ_next, Function.update st.L (k + 1) L_acc⟩

private theorem sfgmPrefix_stabilize {n : ℕ} (cfg : AlgorithmConfig n) :
    ∀ {k m : ℕ}, k ≤ m →
      (sfgmPrefix cfg m).x k = (sfgmPrefix cfg k).x k ∧
      (sfgmPrefix cfg m).v k = (sfgmPrefix cfg k).v k ∧
      (sfgmPrefix cfg m).γ k = (sfgmPrefix cfg k).γ k ∧
      (sfgmPrefix cfg m).L k = (sfgmPrefix cfg k).L k := by
  intro k m hkm
  induction m with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have him := ih (Nat.lt_succ_iff.mp hlt)
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        change Function.update _ (m + 1) _ k = _ <;>
        rw [Function.update_of_ne (ne_of_lt hlt)] <;> tauto

/-- Primal iterate `x_k` generated from configuration `cfg`. -/
def sfgmX {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (sfgmPrefix cfg k).x k

/-- Center iterate `v_k` generated from configuration `cfg`. -/
def sfgmV {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (sfgmPrefix cfg k).v k

/-- Curvature parameter `γ_k` generated from configuration `cfg`. -/
def sfgmGamma {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : ℝ := (sfgmPrefix cfg k).γ k

/-- Outer Lipschitz estimate `L_k` (`L_0 = cfg.L₀`, `L_{k+1} = sfgmAcceptedLip cfg k`)
generated from configuration `cfg`. -/
def sfgmLip {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : ℝ := (sfgmPrefix cfg k).L k

/-- Accepted line-search Lipschitz estimate `L_{k+1}` computed at outer step `k`. -/
def sfgmAcceptedLip {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : ℝ :=
  trialLip cfg.etaU cfg.etaD (sfgmLip cfg k)
    (sfgmBacktrackIdx cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
      (memoryWeightSum cfg.β (sfgmGamma cfg) k) (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k))

/-- Step-size weight `α_k` computed at outer step `k`. -/
def sfgmAlpha {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : ℝ :=
  stepAlpha (sfgmAcceptedLip cfg k) (sfgmGamma cfg k)
    (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k)

/-- Coupling iterate `y_k` computed at outer step `k`. -/
def sfgmY {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let α_k := sfgmAlpha cfg k
  let γ_next := stepGamma α_k (sfgmGamma cfg k) (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k)
  couplingY α_k (sfgmGamma cfg k) γ_next (memoryWeightSum cfg.β (sfgmGamma cfg) k)
    (sfgmX cfg k) (sfgmV cfg k) (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k)

/-- Definitional formula for `sfgmTrialY`. -/
theorem sfgmTrialY_def {n : ℕ} (cfg : AlgorithmConfig n)
    (x_prev v_prev : EuclideanSpace ℝ (Fin n)) (γ_prev L_prev memSum : ℝ)
    (memVec : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    sfgmTrialY cfg x_prev v_prev γ_prev L_prev memSum memVec i =
      let σ : ℝ := cfg.muFHat + memSum
      let L_i := trialLip cfg.etaU cfg.etaD L_prev i
      let α_i := stepAlpha L_i γ_prev σ
      couplingY α_i γ_prev (stepGamma α_i γ_prev σ) memSum x_prev v_prev memVec := rfl

/-- Definitional formula for `sfgmBacktrackIdx`. -/
theorem sfgmBacktrackIdx_def {n : ℕ} (cfg : AlgorithmConfig n)
    (x_prev v_prev : EuclideanSpace ℝ (Fin n)) (γ_prev L_prev memSum : ℝ)
    (memVec : EuclideanSpace ℝ (Fin n)) :
    sfgmBacktrackIdx cfg x_prev v_prev γ_prev L_prev memSum memVec =
      @dite ℕ (∃ i, AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
          (trialLip cfg.etaU cfg.etaD L_prev i)
          (sfgmTrialY cfg x_prev v_prev γ_prev L_prev memSum memVec i))
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := rfl

/-- Definitional formula for `sfgmAcceptedLip`. -/
theorem sfgmAcceptedLip_def {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmAcceptedLip cfg k =
      trialLip cfg.etaU cfg.etaD (sfgmLip cfg k)
        (sfgmBacktrackIdx cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
          (memoryWeightSum cfg.β (sfgmGamma cfg) k)
          (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k)) := rfl

@[simp, grind =] theorem sfgmX_zero {n : ℕ} (cfg : AlgorithmConfig n) :
    sfgmX cfg 0 = cfg.x₀ := rfl

@[simp, grind =] theorem sfgmV_zero {n : ℕ} (cfg : AlgorithmConfig n) :
    sfgmV cfg 0 = cfg.x₀ := rfl

@[simp, grind =] theorem sfgmGamma_zero {n : ℕ} (cfg : AlgorithmConfig n) :
    sfgmGamma cfg 0 = cfg.γ₀ := rfl

@[simp, grind =] theorem sfgmLip_zero {n : ℕ} (cfg : AlgorithmConfig n) :
    sfgmLip cfg 0 = cfg.L₀ := rfl

private theorem sfgm_memory_prefix_eq {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    memoryWeightSum cfg.β (sfgmPrefix cfg k).γ k = memoryWeightSum cfg.β (sfgmGamma cfg) k ∧
      memoryVec cfg.β (sfgmPrefix cfg k).γ (sfgmPrefix cfg k).v k =
        memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k := by
  refine ⟨?_, ?_⟩
  · rw [memoryWeightSum_def, memoryWeightSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(sfgmPrefix_stabilize cfg (le_of_lt (Finset.mem_Ico.mp hj).2)).2.2.1]; rfl
  · rw [memoryVec_def, memoryVec_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hst := sfgmPrefix_stabilize cfg (le_of_lt (Finset.mem_Ico.mp hj).2)
    rw [hst.2.2.1, hst.2.1]; rfl

/-- Step equation `sfgmLip cfg (k + 1) = sfgmAcceptedLip cfg k`. -/
theorem sfgmLip_succ {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmLip cfg (k + 1) = sfgmAcceptedLip cfg k := by
  have hmem := sfgm_memory_prefix_eq cfg k
  change Function.update (sfgmPrefix cfg k).L (k + 1) _ (k + 1) = _
  rw [Function.update_self, hmem.1, hmem.2]; rfl

/-- Strict positivity of the outer Lipschitz sequence `sfgmLip cfg k`. -/
theorem sfgmLip_pos {n : ℕ} {cfg : AlgorithmConfig n}
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) :
    ∀ k, 0 < sfgmLip cfg k := fun k ↦ by
  induction k with
  | zero => simpa using hL₀
  | succ k ih =>
    rw [sfgmLip_succ, sfgmAcceptedLip]; exact trialLip_pos (zero_lt_one.trans hηu) hηd ih _

/-- Strict positivity of the accepted step Lipschitz estimate `sfgmAcceptedLip cfg k`. -/
theorem sfgmAcceptedLip_pos {n : ℕ} {cfg : AlgorithmConfig n}
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (k : ℕ) :
    0 < sfgmAcceptedLip cfg k := by
  rw [sfgmAcceptedLip]; exact trialLip_pos (zero_lt_one.trans hηu) hηd (sfgmLip_pos hL₀ hηu hηd k) _

/-- Definitional step equation `sfgmAlpha cfg k = stepAlpha ...`. -/
theorem sfgmAlpha_eq_stepAlpha {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmAlpha cfg k =
      stepAlpha (sfgmAcceptedLip cfg k) (sfgmGamma cfg k)
        (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k) := rfl

/-- Step equation `sfgmGamma cfg (k + 1) = stepGamma (sfgmAlpha cfg k) ...`. -/
theorem sfgmGamma_succ_eq_stepGamma {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmGamma cfg (k + 1) =
      stepGamma (sfgmAlpha cfg k) (sfgmGamma cfg k)
        (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k) := by
  have hmem := sfgm_memory_prefix_eq cfg k
  change Function.update (sfgmPrefix cfg k).γ (k + 1) _ (k + 1) = _
  rw [Function.update_self, hmem.1, hmem.2, ← sigmaCurv_eq_add_memoryWeightSum]; rfl

/-- Step equation `sfgmY cfg k = couplingY ...`. -/
theorem sfgmY_eq_couplingY {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmY cfg k =
      couplingY (sfgmAlpha cfg k) (sfgmGamma cfg k) (sfgmGamma cfg (k + 1))
        (memoryWeightSum cfg.β (sfgmGamma cfg) k) (sfgmX cfg k) (sfgmV cfg k)
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k) := by
  rw [sfgmY, sfgmGamma_succ_eq_stepGamma]

/-- Step equation `sfgmX cfg (k + 1) = compositeGradMap ...`. -/
theorem sfgmX_succ_eq_compositeGradMap {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmX cfg (k + 1) =
      compositeGradMap cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg k) (sfgmY cfg k) := by
  have hmem := sfgm_memory_prefix_eq cfg k
  change Function.update (sfgmPrefix cfg k).x (k + 1) _ (k + 1) = _
  rw [Function.update_self, hmem.1, hmem.2]; rfl

/-- Step equation `sfgmV cfg (k + 1) = stepCenter ...`. -/
theorem sfgmV_succ_eq_stepCenter {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmV cfg (k + 1) =
      stepCenter cfg.muFHat (sfgmAlpha cfg k) (sfgmGamma cfg k) (sfgmGamma cfg (k + 1))
        (sfgmY cfg k) (sfgmV cfg k)
        (reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg k) (sfgmY cfg k))
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k) := by
  have hmem := sfgm_memory_prefix_eq cfg k
  change Function.update (sfgmPrefix cfg k).v (k + 1) _ (k + 1) = _
  rw [Function.update_self, hmem.1, hmem.2, ← sigmaCurv_eq_add_memoryWeightSum]
  change stepCenter cfg.muFHat (sfgmAlpha cfg k) (sfgmGamma cfg k)
      (stepGamma (sfgmAlpha cfg k) (sfgmGamma cfg k)
        (sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k))
      (sfgmY cfg k) (sfgmV cfg k)
      (reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (sfgmAcceptedLip cfg k) (sfgmY cfg k))
      (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k) = _
  rw [← sfgmGamma_succ_eq_stepGamma]

private lemma sfgmBacktrackIdx_eq_find {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (k : ℕ) :
    ∃ hex : ∃ i, AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
        (trialLip cfg.etaU cfg.etaD (sfgmLip cfg k) i)
        (sfgmTrialY cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
          (memoryWeightSum cfg.β (sfgmGamma cfg) k)
          (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k) i),
      sfgmBacktrackIdx cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
        (memoryWeightSum cfg.β (sfgmGamma cfg) k)
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k) =
        @Nat.find _ (Classical.decPred _) hex := by
  classical
  have hex := exists_acceptsStep_trialLip (gHat := cfg.gHat) (τ := cfg.τ)
    hf hηu hηd (sfgmLip_pos hL₀ hηu hηd k)
    (sfgmTrialY cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
      (memoryWeightSum cfg.β (sfgmGamma cfg) k) (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k))
  exact ⟨hex, by rw [sfgmBacktrackIdx]; exact dite_eq_left hex⟩

/-- Exact characterization of `sfgmAcceptedLip cfg k` when trial `0` already satisfies
`AcceptsStep`. -/
theorem sfgmAcceptedLip_eq_of_acceptsStep_zero {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) {k : ℕ}
    (h0 : AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ (cfg.etaD * sfgmLip cfg k)
      (sfgmTrialY cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
        (memoryWeightSum cfg.β (sfgmGamma cfg) k)
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k) 0)) :
    sfgmAcceptedLip cfg k = cfg.etaD * sfgmLip cfg k := by
  classical
  obtain ⟨hex, hidx⟩ := sfgmBacktrackIdx_eq_find hf hL₀ hηu hηd k
  have hfind0 : @Nat.find _ (Classical.decPred _) hex = 0 := by
    rw [Nat.find_eq_zero]
    simpa only [trialLip_zero] using h0
  rw [sfgmAcceptedLip, hidx, hfind0, trialLip_zero]

/-- Every outer step satisfies the line-search model-acceptance condition when `cfg.fHat` is
`L_fHat`-smooth, `0 < cfg.L₀`, `1 < cfg.etaU`, and `0 < cfg.etaD`. -/
theorem acceptsStep_sfgm {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (k : ℕ) :
    AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ (sfgmAcceptedLip cfg k) (sfgmY cfg k) := by
  classical
  obtain ⟨hex, hidx⟩ := sfgmBacktrackIdx_eq_find hf hL₀ hηu hηd k
  have hy_eq : sfgmY cfg k = sfgmTrialY cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k)
      (sfgmLip cfg k) (memoryWeightSum cfg.β (sfgmGamma cfg) k)
      (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k)
      (sfgmBacktrackIdx cfg (sfgmX cfg k) (sfgmV cfg k) (sfgmGamma cfg k) (sfgmLip cfg k)
        (memoryWeightSum cfg.β (sfgmGamma cfg) k)
        (memoryVec cfg.β (sfgmGamma cfg) (sfgmV cfg) k)) := by
    rw [sfgmY, sfgmAlpha, sfgmAcceptedLip, sigmaCurv_eq_add_memoryWeightSum]; rfl
  rw [sfgmAcceptedLip, hy_eq, hidx]; exact @Nat.find_spec _ (Classical.decPred _) hex

/-- At every outer step `k`, either `cfg.muFHat ≤ sfgmAcceptedLip cfg k` or `sfgmX cfg (k + 1)`
equals `sfgmY cfg k` and is already an exact global minimizer of the composite objective. -/
theorem muFHat_le_sfgmAcceptedLip_or_isMinOn {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (k : ℕ) :
    cfg.muFHat ≤ sfgmAcceptedLip cfg k ∨
      (sfgmX cfg (k + 1) = sfgmY cfg k ∧
        IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ (sfgmX cfg (k + 1))) := by
  rcases eq_or_ne (sfgmX cfg (k + 1)) (sfgmY cfg k) with heq | hne
  · right
    refine ⟨heq, ?_⟩
    rw [heq]
    exact isMinOn_of_compositeGradMap_eq_self hf.hasFDerivAt hf_strong hμ hg hτ
      (sfgmAcceptedLip_pos hL₀ hηu hηd k) ((sfgmX_succ_eq_compositeGradMap cfg k).symm.trans heq)
  · left
    refine mu_le_of_acceptsStep_of_ne hf.hasFDerivAt hf_strong (acceptsStep_sfgm hf hL₀ hηu hηd k)
      ?_
    rwa [← sfgmX_succ_eq_compositeGradMap cfg k]

/-- Under monotone backtracking (`cfg.etaD = 1`), `cfg.muFHat ≤ cfg.L₀` implies
`cfg.muFHat ≤ sfgmAcceptedLip cfg k` at every outer step `k`. -/
theorem muFHat_le_sfgmAcceptedLip_of_etaD_one {n : ℕ} {cfg : AlgorithmConfig n}
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : cfg.etaD = 1) (hμL₀ : cfg.muFHat ≤ cfg.L₀) :
    ∀ k, cfg.muFHat ≤ sfgmAcceptedLip cfg k := by
  have hLip_ge : ∀ k, cfg.L₀ ≤ sfgmLip cfg k := by
    intro k
    induction k with
    | zero => rw [sfgmLip_zero]
    | succ k ih =>
      rw [sfgmLip_succ, sfgmAcceptedLip, hηd]
      exact ih.trans (le_trialLip_of_etaD_one hηu.le (hL₀.le.trans ih) _)
  intro k
  rw [sfgmAcceptedLip, hηd]
  exact hμL₀.trans ((hLip_ge k).trans (le_trialLip_of_etaD_one hηu.le (hL₀.le.trans (hLip_ge k)) _))

private lemma trialLip_succ_le_of_find {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat) (hηu : 1 < cfg.etaU)
    {L_prev : ℝ} {yTrial : ℕ → EuclideanSpace ℝ (Fin n)}
    {hex : ∃ i, AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
      (trialLip cfg.etaU cfg.etaD L_prev i) (yTrial i)}
    {j : ℕ} (hj : @Nat.find _ (Classical.decPred _) hex = j + 1) :
    trialLip cfg.etaU cfg.etaD L_prev (j + 1) ≤ cfg.etaU * L_fHat := by
  classical
  have hj_not := @Nat.find_min _ (Classical.decPred _) hex j (hj ▸ Nat.lt_succ_self j)
  have hj_lt : trialLip cfg.etaU cfg.etaD L_prev j < L_fHat := by
    by_contra hle; push Not at hle
    exact hj_not ((acceptsStep_iff).2 (compositeObjective_le_compositeModel hf hle _ _))
  rw [trialLip_succ]; exact (mul_lt_mul_of_pos_left hj_lt (zero_lt_one.trans hηu)).le

/-- Uniform upper bound on accepted Lipschitz estimates: under `L_fHat`-smoothness of `cfg.fHat`,
`0 < cfg.L₀`, `1 < cfg.etaU`, `0 < cfg.etaD`, and `cfg.etaD ≤ 1`, every outer step satisfies
`sfgmAcceptedLip cfg k ≤ max (cfg.etaD * cfg.L₀) (cfg.etaU * L_fHat)`. -/
theorem sfgmAcceptedLip_le_max {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) :
    ∀ k, sfgmAcceptedLip cfg k ≤ max (cfg.etaD * cfg.L₀) (cfg.etaU * L_fHat) := by
  classical
  intro k; induction k with
  | zero =>
    obtain ⟨hex, hidx⟩ := sfgmBacktrackIdx_eq_find hf hL₀ hηu hηd 0
    rw [sfgmAcceptedLip, hidx]
    cases hcase : @Nat.find _ (Classical.decPred _) hex with
    | zero => rw [trialLip_zero, sfgmLip_zero]; exact le_max_left _ _
    | succ j => exact (trialLip_succ_le_of_find hf hηu hcase).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨hex, hidx⟩ := sfgmBacktrackIdx_eq_find hf hL₀ hηu hηd (k + 1)
    rw [sfgmAcceptedLip, hidx]
    cases hcase : @Nat.find _ (Classical.decPred _) hex with
    | zero =>
      rw [trialLip_zero, sfgmLip_succ]
      have hmax_nn : 0 ≤ max (cfg.etaD * cfg.L₀) (cfg.etaU * L_fHat) :=
        le_max_of_le_left (mul_nonneg hηd.le hL₀.le)
      exact (mul_le_mul_of_nonneg_left ih hηd.le).trans (by nlinarith)
    | succ j => exact (trialLip_succ_le_of_find hf hηu hcase).trans (le_max_right _ _)

/-- Identification of the outer curvature sequence `sfgmGamma` with the coupled scalar rollout
`scheduleGamma` driven by `sfgmAcceptedLip cfg`. -/
theorem sfgmGamma_eq_scheduleGamma {n : ℕ} (cfg : AlgorithmConfig n) :
    ∀ k, sfgmGamma cfg k = scheduleGamma cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [sfgmGamma_zero, scheduleGamma_zero]
    | succ k =>
      have hk_eq := ih k (Nat.lt_succ_self k)
      have hσ_eq : sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k =
          sigmaCurv cfg.muFHat cfg.β
            (scheduleGamma cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β) k := by
        rw [sigmaCurv_def, sigmaCurv_def]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [ih j ((Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self k))]
      rw [sfgmGamma_succ_eq_stepGamma, sfgmAlpha_eq_stepAlpha, scheduleGamma_succ, hk_eq, hσ_eq]

/-- Identification of the outer step-size sequence `sfgmAlpha` with `scheduleAlpha` driven by
`sfgmAcceptedLip cfg`. -/
theorem sfgmAlpha_eq_scheduleAlpha {n : ℕ} (cfg : AlgorithmConfig n) (k : ℕ) :
    sfgmAlpha cfg k = scheduleAlpha cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β k := by
  have hσ_eq : sigmaCurv cfg.muFHat cfg.β (sfgmGamma cfg) k =
      sigmaCurv cfg.muFHat cfg.β
        (scheduleGamma cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β) k := by
    rw [sigmaCurv_def, sigmaCurv_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sfgmGamma_eq_scheduleGamma cfg j]
  rw [sfgmAlpha_eq_stepAlpha, scheduleAlpha_def, sfgmGamma_eq_scheduleGamma cfg k, hσ_eq]

/-- Concrete nontrivial instantiation of `AlgorithmConfig` on `EuclideanSpace ℝ (Fin 2)` with an
`l₁`-regularized quadratic objective and backtracking parameters `etaU = 2`, `etaD = 9 / 10`. -/
theorem algorithmConfig_benchmark_fin2 :
    let fHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let gradFHat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let gHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
    let cfg : AlgorithmConfig 2 :=
      { fHat := fHat, gHat := gHat, gradFHat := gradFHat, τ := 1,
        x₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ), L₀ := 2, muFHat := 1, γ₀ := 0,
        etaU := 2, etaD := 9 / 10, β := 0 }
    TauCeti.HasLipschitzGrad 1 cfg.fHat cfg.gradFHat ∧
      StrongConvexOn Set.univ cfg.muFHat cfg.fHat ∧ ConvexOn ℝ Set.univ cfg.gHat ∧
      (∀ k, 0 < sfgmAcceptedLip cfg k) ∧
      (∀ k, AcceptsStep cfg.fHat cfg.gHat cfg.gradFHat cfg.τ
        (sfgmAcceptedLip cfg k) (sfgmY cfg k)) ∧
      (∀ k, sfgmAcceptedLip cfg k ≤ 2) := by
  dsimp only
  set fHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  set gradFHat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  set gHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
  set cfg : AlgorithmConfig 2 :=
    { fHat := fHat, gHat := gHat, gradFHat := gradFHat, τ := 1,
      x₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ), L₀ := 2, muFHat := 1, γ₀ := 0,
      etaU := 2, etaD := 9 / 10, β := 0 }
  have hsmooth : TauCeti.HasLipschitzGrad 1 cfg.fHat cfg.gradFHat :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  have hstrong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat := by
    have hq := strongConvexOn_canonicalPhi (n := 2) 0 (fun _ ↦ 1) 0 0 0
    have heq : canonicalPhi (n := 2) 0 (fun _ ↦ 1) 0 0 0 = cfg.fHat := by
      ext x; simp [cfg, fHat]; ring
    have hc : (1 : ℝ) - memoryWeightSum 0 (fun _ ↦ 1) 0 = cfg.muFHat := by simp [cfg]
    rwa [heq, hc] at hq
  have hg_conv : ConvexOn ℝ Set.univ cfg.gHat := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [cfg, gHat, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hcoord : ∀ i : Fin 2, |a * x i + b * y i| ≤ a * |x i| + b * |y i| := fun i ↦
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [hcoord 0, hcoord 1]
  have hL₀ : 0 < cfg.L₀ := by norm_num [cfg]
  have hηu : 1 < cfg.etaU := by norm_num [cfg]
  have hηd : 0 < cfg.etaD := by norm_num [cfg]
  have hηd_le : cfg.etaD ≤ 1 := by norm_num [cfg]
  refine ⟨hsmooth, hstrong, hg_conv, fun k ↦ sfgmAcceptedLip_pos hL₀ hηu hηd k,
    fun k ↦ acceptsStep_sfgm hsmooth hL₀ hηu hηd k,
    fun k ↦ (sfgmAcceptedLip_le_max hsmooth hL₀ hηu hηd hηd_le k).trans_eq (by norm_num [cfg])⟩

end Papers.arxiv_2510_02965

end
