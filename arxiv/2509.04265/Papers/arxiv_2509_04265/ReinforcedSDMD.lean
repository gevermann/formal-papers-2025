module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Jing Liu, Weiping Ding,
   Zhongwei Shen, Isao Ishikawa, "Reinforcement-Learning-Guided Data-Driven Estimation of
   Spectral Properties of Stochastic Koopman Semigroups", arXiv:2509.04265,
   https://arxiv.org/abs/2509.04265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reinforced SDMD: State, Spectral-Consistency Reward, and RL Objectives

This module formalizes the methodology and reinforcement-learning components of
Reinforced Stochastic Dynamic Mode Decomposition (SDMD):

1. Grid cell action encoding `gridCellEquiv` and sliding-window state updates `slideWindow`.
2. Empirical spectral-consistency residual `spectralConsistencyResidual` and its
   nonnegativity and zero-characterization.
3. Complex observable bias-variance decomposition `complex_sq_error_eq_bias_sq_add_variance`.
4. Kernel-density exploration bonus `kdeEstimate` and Reinforced SDMD reward
   `reinforcedSDMDReward` with upper bound and monotonicity lemmas.
5. Incremental sample-average value updates for Bandit-SDMD (`banditSampleAvgUpdate` and
   `banditSampleAvgIter_eq_mean`).
6. DQN-SDMD temporal-difference target, soft target-network update, and Huber loss
   (`huberLoss`) with nonnegativity, symmetry, quadratic majorization, and Lipschitzness.
7. PPO-SDMD temporal-difference residual, generalized advantage estimation (`gaeAdvantage`),
   telescoping at unit trace decay, and the clipped surrogate objective (`ppoSurrogateTerm`)
   with one-sided clipping bounds.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04265

open MeasureTheory
open scoped ComplexConjugate

/-! ## Action Encoding and Sliding-Window State Representation -/

/-- Bijective encoding between two-dimensional grid cell coordinates `(i, j) : Fin k × Fin k`
and flattened discrete action indices in `Fin (k * k)`. -/
@[expose]
def gridCellEquiv (k : ℕ) : Fin k × Fin k ≃ Fin (k * k) :=
  finProdFinEquiv

/-- Definitional unfolding of `gridCellEquiv`. -/
theorem gridCellEquiv_def (k : ℕ) : gridCellEquiv k = finProdFinEquiv :=
  rfl

@[simp]
theorem gridCellEquiv_apply (k : ℕ) (p : Fin k × Fin k) :
    gridCellEquiv k p = finProdFinEquiv p :=
  rfl

@[simp]
theorem gridCellEquiv_symm_apply (k : ℕ) (a : Fin (k * k)) :
    (gridCellEquiv k).symm a = finProdFinEquiv.symm a :=
  rfl

/-- Sliding-window state storing the `l` most recent trajectory initialization points in `M`. -/
abbrev SlidingWindowState (M : Type*) (l : ℕ) : Type _ :=
  Fin l → M

/-- Shift a sliding window of length `l + 1` one step to the left, discarding the oldest
entry and appending `x_new` at `Fin.last l`. -/
@[expose]
def slideWindow {M : Type*} {l : ℕ} (s : Fin (l + 1) → M) (x_new : M) : Fin (l + 1) → M :=
  Fin.lastCases x_new (fun i : Fin l ↦ s i.succ)

@[simp]
theorem slideWindow_castSucc {M : Type*} {l : ℕ} (s : Fin (l + 1) → M) (x_new : M)
    (i : Fin l) :
    slideWindow s x_new i.castSucc = s i.succ := by
  simp [slideWindow]

@[simp]
theorem slideWindow_last {M : Type*} {l : ℕ} (s : Fin (l + 1) → M) (x_new : M) :
    slideWindow s x_new (Fin.last l) = x_new := by
  simp [slideWindow]

/-! ## Empirical Spectral-Consistency Residual -/

/-- Empirical spectral-consistency residual across `N_e` approximate Koopman eigenpairs
`(μ i, φ i)` evaluated on `m` paired lagged snapshots `(x j, y j)`. -/
@[expose]
def spectralConsistencyResidual {M : Type*} {N_e m : ℕ}
    (μ : Fin N_e → ℂ) (φ : Fin N_e → M → ℂ) (x y : Fin m → M) : ℝ :=
  ∑ i : Fin N_e, (1 / (m : ℝ)) * ∑ j : Fin m, ‖φ i (y j) - μ i * φ i (x j)‖ ^ 2

/-- Definitional unfolding of `spectralConsistencyResidual`. -/
theorem spectralConsistencyResidual_def {M : Type*} {N_e m : ℕ}
    (μ : Fin N_e → ℂ) (φ : Fin N_e → M → ℂ) (x y : Fin m → M) :
    spectralConsistencyResidual μ φ x y =
      ∑ i : Fin N_e, (1 / (m : ℝ)) * ∑ j : Fin m, ‖φ i (y j) - μ i * φ i (x j)‖ ^ 2 :=
  rfl

/-- The empirical spectral-consistency residual is always nonnegative. -/
theorem spectralConsistencyResidual_nonneg {M : Type*} {N_e m : ℕ}
    (μ : Fin N_e → ℂ) (φ : Fin N_e → M → ℂ) (x y : Fin m → M) :
    0 ≤ spectralConsistencyResidual μ φ x y := by
  rw [spectralConsistencyResidual_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m)) ?_
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- For a nonempty snapshot sample (`0 < m`), the empirical spectral-consistency residual
vanishes if and only if every eigenpair satisfies `φ i (y j) = μ i * φ i (x j)` pointwise
across all snapshots. -/
theorem spectralConsistencyResidual_eq_zero_iff {M : Type*} {N_e m : ℕ} (hm : 0 < m)
    (μ : Fin N_e → ℂ) (φ : Fin N_e → M → ℂ) (x y : Fin m → M) :
    spectralConsistencyResidual μ φ x y = 0 ↔
      ∀ (i : Fin N_e) (j : Fin m), φ i (y j) = μ i * φ i (x j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_inv_ne : (1 / (m : ℝ)) ≠ 0 := one_div_ne_zero hm_pos.ne'
  rw [spectralConsistencyResidual_def, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, hm_inv_ne, false_or]
    constructor
    · intro h i j
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp (h i)
      have hsq := hsum j (Finset.mem_univ j)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · intro h i
      exact Finset.sum_eq_zero fun j _ ↦ by simp [h i j]
  · intro i _
    exact mul_nonneg (one_div_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-! ## Complex Observable Bias-Variance Decomposition -/

private lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * star v).re + ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private def crossTermCLM (v : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (star v)))

private lemma crossTermCLM_apply (v u : ℂ) :
    crossTermCLM v u = 2 * (u * star v).re := by
  simp [crossTermCLM]
  ring

/-- Bias-variance decomposition for a square-integrable complex random variable `Z`
around an arbitrary complex target `c`:
`𝔼[‖Z - c‖²] = ‖𝔼[Z] - c‖² + 𝔼[‖Z - 𝔼[Z]‖²]`. -/
theorem complex_sq_error_eq_bias_sq_add_variance {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {Z : Ω → ℂ} (hZ : MemLp Z 2 volume) (c : ℂ) :
    ∫ ω, ‖Z ω - c‖ ^ 2 = ‖(∫ ω, Z ω) - c‖ ^ 2 + ∫ ω, ‖Z ω - ∫ ω', Z ω'‖ ^ 2 := by
  set μ : ℂ := ∫ ω, Z ω
  have hZ_int : Integrable Z volume := hZ.integrable one_le_two
  have hZ_sub_int : Integrable (fun ω ↦ Z ω - μ) volume :=
    hZ_int.sub (integrable_const μ)
  have hZ_sub_memLp : MemLp (fun ω ↦ Z ω - μ) 2 volume :=
    hZ.sub (memLp_const μ)
  have h_norm_sq_int : Integrable (fun ω ↦ ‖Z ω - μ‖ ^ 2) volume := by
    have h2 := hZ_sub_memLp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [Real.rpow_two] using h2
  have h_cross_int : Integrable (fun ω ↦ crossTermCLM (μ - c) (Z ω - μ)) volume :=
    (crossTermCLM (μ - c)).integrable_comp hZ_sub_int
  have h_fst_two_int : Integrable (fun ω ↦ ‖Z ω - μ‖ ^ 2 + crossTermCLM (μ - c) (Z ω - μ)) volume :=
    h_norm_sq_int.add h_cross_int
  have h_const_int : Integrable (fun _ : Ω ↦ ‖μ - c‖ ^ 2) volume :=
    integrable_const _
  have h_ptwise : ∀ ω, ‖Z ω - c‖ ^ 2 =
      ‖Z ω - μ‖ ^ 2 + crossTermCLM (μ - c) (Z ω - μ) + ‖μ - c‖ ^ 2 := by
    intro ω
    have hsplit : Z ω - c = (Z ω - μ) + (μ - c) := by ring
    rw [hsplit, complex_norm_add_sq, crossTermCLM_apply]
  have h_mean_zero : ∫ ω, (Z ω - μ) = 0 := by
    rw [integral_sub hZ_int (integrable_const μ), integral_const]
    simp [μ]
  have h_cross_zero : ∫ ω, crossTermCLM (μ - c) (Z ω - μ) = 0 := by
    rw [(crossTermCLM (μ - c)).integral_comp_comm hZ_sub_int, h_mean_zero, map_zero]
  simp_rw [h_ptwise]
  rw [integral_add h_fst_two_int h_const_int, integral_add h_norm_sq_int h_cross_int,
    h_cross_zero, integral_const]
  simp only [probReal_univ, one_smul, add_zero]
  ring

/-! ## Kernel-Density Exploration Bonus and Reinforced SDMD Reward -/

/-- Kernel-density estimate at `x` from `n` historical initialization points `hist`
using kernel function `K : ℝ → ℝ` and bandwidth `h : ℝ`. -/
@[expose]
def kdeEstimate {M : Type*} [NormedAddCommGroup M] {n : ℕ}
    (K : ℝ → ℝ) (h : ℝ) (hist : Fin n → M) (x : M) : ℝ :=
  (1 / ((n : ℝ) * h)) * ∑ i : Fin n, K (‖x - hist i‖ / h)

/-- Definitional unfolding of `kdeEstimate`. -/
theorem kdeEstimate_def {M : Type*} [NormedAddCommGroup M] {n : ℕ}
    (K : ℝ → ℝ) (h : ℝ) (hist : Fin n → M) (x : M) :
    kdeEstimate K h hist x = (1 / ((n : ℝ) * h)) * ∑ i : Fin n, K (‖x - hist i‖ / h) :=
  rfl

/-- Nonnegativity of `kdeEstimate` for nonnegative kernels and nonnegative bandwidths. -/
theorem kdeEstimate_nonneg {M : Type*} [NormedAddCommGroup M] {n : ℕ}
    {K : ℝ → ℝ} (hK : ∀ r, 0 ≤ K r) {h : ℝ} (hh : 0 ≤ h) (hist : Fin n → M) (x : M) :
    0 ≤ kdeEstimate K h hist x := by
  rw [kdeEstimate_def]
  refine mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hh)) ?_
  exact Finset.sum_nonneg fun i _ ↦ hK _

/-- Reinforced SDMD reward combining baseline `R_0`, spectral-consistency penalty `L_SC`,
and inverse kernel-density exploration bonus `α_exp / (η + ε_dens)`. -/
@[expose]
def reinforcedSDMDReward (R_0 L_SC α_exp η ε_dens : ℝ) : ℝ :=
  R_0 - L_SC + α_exp * (1 / (η + ε_dens))

/-- Definitional unfolding of `reinforcedSDMDReward`. -/
theorem reinforcedSDMDReward_def (R_0 L_SC α_exp η ε_dens : ℝ) :
    reinforcedSDMDReward R_0 L_SC α_exp η ε_dens = R_0 - L_SC + α_exp * (1 / (η + ε_dens)) :=
  rfl

/-- Upper bound on the Reinforced SDMD reward when the residual, density estimate, and
exploration weight are nonnegative and `0 < ε_dens`. -/
theorem reinforcedSDMDReward_le {R_0 L_SC α_exp η ε_dens : ℝ}
    (hL : 0 ≤ L_SC) (hη : 0 ≤ η) (hα : 0 ≤ α_exp) (hε : 0 < ε_dens) :
    reinforcedSDMDReward R_0 L_SC α_exp η ε_dens ≤ R_0 + α_exp / ε_dens := by
  rw [reinforcedSDMDReward_def]
  have h1 : 1 / (η + ε_dens) ≤ 1 / ε_dens :=
    one_div_le_one_div_of_le hε (le_add_of_nonneg_left hη)
  have h2 : α_exp * (1 / (η + ε_dens)) ≤ α_exp / ε_dens := by
    rw [div_eq_mul_one_div α_exp ε_dens]
    exact mul_le_mul_of_nonneg_left h1 hα
  linarith

/-- The Reinforced SDMD reward is antitone in the spectral-consistency residual `L_SC`. -/
theorem reinforcedSDMDReward_anti_residual (R_0 α_exp η ε_dens : ℝ) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    reinforcedSDMDReward R_0 L₂ α_exp η ε_dens ≤
      reinforcedSDMDReward R_0 L₁ α_exp η ε_dens := by
  rw [reinforcedSDMDReward_def, reinforcedSDMDReward_def]
  linarith

/-- The Reinforced SDMD reward is antitone in the local density estimate `η` when
`0 ≤ α_exp`, `0 ≤ η₁`, and `0 < ε_dens`. -/
theorem reinforcedSDMDReward_anti_density (R_0 L_SC : ℝ) {α_exp η₁ η₂ ε_dens : ℝ}
    (hα : 0 ≤ α_exp) (hη₁ : 0 ≤ η₁) (hε : 0 < ε_dens) (hη : η₁ ≤ η₂) :
    reinforcedSDMDReward R_0 L_SC α_exp η₂ ε_dens ≤
      reinforcedSDMDReward R_0 L_SC α_exp η₁ ε_dens := by
  rw [reinforcedSDMDReward_def, reinforcedSDMDReward_def]
  have hpos : 0 < η₁ + ε_dens := add_pos_of_nonneg_of_pos hη₁ hε
  have hdiv : 1 / (η₂ + ε_dens) ≤ 1 / (η₁ + ε_dens) :=
    one_div_le_one_div_of_le hpos (add_le_add_left hη ε_dens)
  have hmul : α_exp * (1 / (η₂ + ε_dens)) ≤ α_exp * (1 / (η₁ + ε_dens)) :=
    mul_le_mul_of_nonneg_left hdiv hα
  linarith

/-! ## Bandit-SDMD Incremental Sample-Average Update -/

/-- Incremental sample-average update `Q ← Q + (n + 1)⁻¹ * (R - Q)` after `n` prior visits. -/
@[expose]
def banditSampleAvgUpdate (Q : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  Q + ((n + 1 : ℝ))⁻¹ * (R - Q)

/-- Definitional unfolding of `banditSampleAvgUpdate`. -/
theorem banditSampleAvgUpdate_def (Q : ℝ) (n : ℕ) (R : ℝ) :
    banditSampleAvgUpdate Q n R = Q + ((n + 1 : ℝ))⁻¹ * (R - Q) :=
  rfl

/-- Iterated incremental sample-average action value after `n` pulls with reward sequence `r`,
starting from initial estimate `Q_init`. -/
@[expose]
def banditSampleAvgIter (Q_init : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => Q_init
  | n + 1 => banditSampleAvgUpdate (banditSampleAvgIter Q_init r n) n (r n)

@[simp]
theorem banditSampleAvgIter_zero (Q_init : ℝ) (r : ℕ → ℝ) :
    banditSampleAvgIter Q_init r 0 = Q_init :=
  rfl

@[simp]
theorem banditSampleAvgIter_succ (Q_init : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    banditSampleAvgIter Q_init r (n + 1) =
      banditSampleAvgUpdate (banditSampleAvgIter Q_init r n) n (r n) :=
  rfl

/-- For every `n ≥ 1`, `n` incremental sample-average updates from any initialization `Q_init`
equal the exact arithmetic mean `(∑ k ∈ Finset.range n, r k) / n`. -/
theorem banditSampleAvgIter_eq_mean (Q_init : ℝ) (r : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    banditSampleAvgIter Q_init r n = (∑ k ∈ Finset.range n, r k) / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [banditSampleAvgUpdate]
  | succ k hk ih =>
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [banditSampleAvgIter_succ, banditSampleAvgUpdate, ih, Finset.sum_range_succ, Nat.cast_succ]
    field_simp [hk_ne, hk1_ne]
    ring

/-! ## DQN-SDMD Target, Soft Update, and Huber Loss -/

/-- One-step temporal-difference target `R + γ * max_{a'} Q(S', a'; θ⁻)` for a nonempty
finite action set `A`. -/
@[expose]
def dqnTDTarget {A : Type*} [Fintype A] [Nonempty A] (R γ : ℝ) (qNext : A → ℝ) : ℝ :=
  R + γ * Finset.univ.sup' Finset.univ_nonempty qNext

/-- Definitional unfolding of `dqnTDTarget`. -/
theorem dqnTDTarget_def {A : Type*} [Fintype A] [Nonempty A] (R γ : ℝ) (qNext : A → ℝ) :
    dqnTDTarget R γ qNext = R + γ * Finset.univ.sup' Finset.univ_nonempty qNext :=
  rfl

/-- Soft Polyak target-network update `θ⁻ ← τ • θ + (1 - τ) • θ⁻`. -/
@[expose]
def softTargetUpdate {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (τ : ℝ) (θ θ_target : Θ) : Θ :=
  τ • θ + (1 - τ) • θ_target

/-- Definitional unfolding of `softTargetUpdate`. -/
theorem softTargetUpdate_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (τ : ℝ) (θ θ_target : Θ) :
    softTargetUpdate τ θ θ_target = τ • θ + (1 - τ) • θ_target :=
  rfl

/-- The soft target update shrinks the discrepancy `θ_target - θ` by the factor `1 - τ`. -/
theorem softTargetUpdate_sub_eq {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (τ : ℝ) (θ θ_target : Θ) :
    softTargetUpdate τ θ θ_target - θ = (1 - τ) • (θ_target - θ) := by
  rw [softTargetUpdate_def]
  module

/-- Huber loss `L_δ(y, y_hat)` with threshold `δ`. -/
@[expose]
def huberLoss (δ y y_hat : ℝ) : ℝ :=
  if |y - y_hat| ≤ δ then (1 / 2) * (y - y_hat) ^ 2
  else δ * (|y - y_hat| - (1 / 2) * δ)

/-- Definitional unfolding of `huberLoss`. -/
theorem huberLoss_def (δ y y_hat : ℝ) :
    huberLoss δ y y_hat =
      if |y - y_hat| ≤ δ then (1 / 2) * (y - y_hat) ^ 2
      else δ * (|y - y_hat| - (1 / 2) * δ) :=
  rfl

/-- Huber loss is nonnegative for any `δ ≥ 0`. -/
theorem huberLoss_nonneg {δ y y_hat : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ huberLoss δ y y_hat := by
  rw [huberLoss_def]
  split_ifs with h
  · positivity
  · push Not at h
    refine mul_nonneg hδ ?_
    linarith

@[simp]
theorem huberLoss_self {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    huberLoss δ y y = 0 := by
  rw [huberLoss_def, sub_self, abs_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hδ h)]
  ring

/-- For `δ > 0`, the Huber loss vanishes if and only if `y = y_hat`. -/
theorem huberLoss_eq_zero_iff {δ y y_hat : ℝ} (hδ : 0 < δ) :
    huberLoss δ y y_hat = 0 ↔ y = y_hat := by
  rw [huberLoss_def]
  split_ifs with h
  · constructor
    · intro hzero
      have hsq : (y - y_hat) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro heq
      subst heq
      ring
  · push Not at h
    constructor
    · intro hzero
      have hpos : 0 < δ * (|y - y_hat| - (1 / 2) * δ) := by
        refine mul_pos hδ ?_
        linarith
      linarith
    · intro heq
      subst heq
      rw [sub_self, abs_zero] at h
      linarith

/-- Huber loss is symmetric in its target and prediction arguments. -/
theorem huberLoss_symm (δ y y_hat : ℝ) :
    huberLoss δ y y_hat = huberLoss δ y_hat y := by
  rw [huberLoss_def, huberLoss_def, abs_sub_comm, sub_sq_comm]

/-- Huber loss is bounded above by the squared-error half `(1 / 2) * (y - y_hat) ^ 2`. -/
theorem huberLoss_le_sq_half (δ y y_hat : ℝ) :
    huberLoss δ y y_hat ≤ (1 / 2) * (y - y_hat) ^ 2 := by
  rw [huberLoss_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have habs_sq : |y - y_hat| ^ 2 = (y - y_hat) ^ 2 := sq_abs (y - y_hat)
    have hdiff : (1 / 2) * (y - y_hat) ^ 2 - δ * (|y - y_hat| - (1 / 2) * δ) =
        (1 / 2) * (|y - y_hat| - δ) ^ 2 := by
      rw [← habs_sq]
      ring
    have hsq_nonneg : 0 ≤ (1 / 2) * (|y - y_hat| - δ) ^ 2 := by positivity
    linarith

private lemma abs_huberAux_sub_le_of_le {δ u v : ℝ} (hδ : 0 ≤ δ)
    (hu : |u| ≤ δ) (hv : δ < |v|) :
    |(1 / 2) * u ^ 2 - δ * (|v| - (1 / 2) * δ)| ≤ δ * |u - v| := by
  have hu_sq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have hdiff : δ * (|v| - (1 / 2) * δ) - (1 / 2) * u ^ 2 =
      δ * (|v| - |u|) - (1 / 2) * (δ - |u|) ^ 2 := by
    rw [hu_sq]
    ring
  have h1 : 0 ≤ δ - |u| := sub_nonneg.mpr hu
  have h2 : δ - |u| ≤ |v| - |u| := sub_le_sub_right hv.le |u|
  have h3 : δ - |u| ≤ δ := sub_le_self δ (abs_nonneg u)
  have hsq_le : (1 / 2) * (δ - |u|) ^ 2 ≤ δ * (|v| - |u|) := by
    calc
      (1 / 2) * (δ - |u|) ^ 2 ≤ 1 * (δ * (|v| - |u|)) := by
        rw [sq]
        exact mul_le_mul (by norm_num) (mul_le_mul h3 h2 h1 hδ) (by positivity) zero_le_one
      _ = δ * (|v| - |u|) := one_mul _
  have hnonneg : 0 ≤ δ * (|v| - (1 / 2) * δ) - (1 / 2) * u ^ 2 := by
    linarith
  have hupper : δ * (|v| - (1 / 2) * δ) - (1 / 2) * u ^ 2 ≤ δ * (|v| - |u|) := by
    have hsq_nonneg : 0 ≤ (1 / 2) * (δ - |u|) ^ 2 := by positivity
    linarith
  have habs_diff : |v| - |u| ≤ |u - v| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub v u
  calc
    |(1 / 2) * u ^ 2 - δ * (|v| - (1 / 2) * δ)|
        = |δ * (|v| - (1 / 2) * δ) - (1 / 2) * u ^ 2| := abs_sub_comm _ _
    _ = δ * (|v| - (1 / 2) * δ) - (1 / 2) * u ^ 2 := abs_of_nonneg hnonneg
    _ ≤ δ * (|v| - |u|) := hupper
    _ ≤ δ * |u - v| := mul_le_mul_of_nonneg_left habs_diff hδ

/-- Huber loss is `δ`-Lipschitz in its first argument (`0 < δ`). -/
theorem abs_huberLoss_sub_le {δ : ℝ} (hδ : 0 < δ) (y₁ y₂ y_hat : ℝ) :
    |huberLoss δ y₁ y_hat - huberLoss δ y₂ y_hat| ≤ δ * |y₁ - y₂| := by
  set u := y₁ - y_hat
  set v := y₂ - y_hat
  have huv : u - v = y₁ - y₂ := by simp [u, v]
  rw [← huv, huberLoss_def, huberLoss_def]
  have hu_eq : y₁ - y_hat = u := rfl
  have hv_eq : y₂ - y_hat = v := rfl
  rw [hu_eq, hv_eq]
  split_ifs with hu hv hv
  · have hfac : (1 / 2) * u ^ 2 - (1 / 2) * v ^ 2 = (1 / 2) * ((u + v) * (u - v)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul]
    have hsum : |u + v| ≤ 2 * δ := by
      calc
        |u + v| ≤ |u| + |v| := abs_add_le u v
        _ ≤ δ + δ := add_le_add hu hv
        _ = 2 * δ := (two_mul δ).symm
    calc
      1 / 2 * (|u + v| * |u - v|) ≤ 1 / 2 * (2 * δ * |u - v|) := by gcongr
      _ = δ * |u - v| := by ring
  · push Not at hv
    exact abs_huberAux_sub_le_of_le hδ.le hu hv
  · push Not at hu
    rw [abs_sub_comm, abs_sub_comm u v]
    exact abs_huberAux_sub_le_of_le hδ.le hv hu
  · push Not at hu hv
    have hfac : δ * (|u| - (1 / 2) * δ) - δ * (|v| - (1 / 2) * δ) = δ * (|u| - |v|) := by ring
    rw [hfac, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) hδ.le

/-! ## PPO-SDMD Generalized Advantage Estimation and Clipped Surrogate Objective -/

/-- One-step temporal-difference residual `δ_t = R_t + γ * V(t + 1) - V(t)`. -/
@[expose]
def tdResidual (R : ℕ → ℝ) (V : ℕ → ℝ) (γ : ℝ) (t : ℕ) : ℝ :=
  R t + γ * V (t + 1) - V t

/-- Definitional unfolding of `tdResidual`. -/
theorem tdResidual_def (R : ℕ → ℝ) (V : ℕ → ℝ) (γ : ℝ) (t : ℕ) :
    tdResidual R V γ t = R t + γ * V (t + 1) - V t :=
  rfl

/-- Generalized Advantage Estimation (GAE) over horizon `T` starting at step `t`:
`∑ l ∈ Finset.range (T - t), (γ * lam)^l * δ(t + l)`. -/
@[expose]
def gaeAdvantage (δ : ℕ → ℝ) (γ lam : ℝ) (T t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (T - t), (γ * lam) ^ l * δ (t + l)

/-- Definitional unfolding of `gaeAdvantage`. -/
theorem gaeAdvantage_def (δ : ℕ → ℝ) (γ lam : ℝ) (T t : ℕ) :
    gaeAdvantage δ γ lam T t = ∑ l ∈ Finset.range (T - t), (γ * lam) ^ l * δ (t + l) :=
  rfl

/-- When the GAE parameter `lam = 1`, the value terms telescope and `gaeAdvantage`
reduces to the `n`-step Monte Carlo return minus the baseline `V t` (`t ≤ T`). -/
theorem gaeAdvantage_one_eq (R V : ℕ → ℝ) (γ : ℝ) {T t : ℕ} (ht : t ≤ T) :
    gaeAdvantage (tdResidual R V γ) γ 1 T t =
      (∑ l ∈ Finset.range (T - t), γ ^ l * R (t + l)) + γ ^ (T - t) * V T - V t := by
  rw [gaeAdvantage_def]
  simp only [tdResidual_def, mul_one]
  have hterm : ∀ l : ℕ, γ ^ l * (R (t + l) + γ * V (t + l + 1) - V (t + l)) =
      γ ^ l * R (t + l) + (γ ^ (l + 1) * V (t + (l + 1)) - γ ^ l * V (t + l)) := by
    intro l
    rw [pow_succ', Nat.add_assoc]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun l ↦ γ ^ l * V (t + l)) (T - t)]
  simp only [pow_zero, Nat.add_zero, one_mul, Nat.add_sub_of_le ht]
  ring

/-- Clipped probability ratio `clip(r, 1 - ε_clip, 1 + ε_clip)`. -/
@[expose]
def ppoClipFactor (r ε_clip : ℝ) : ℝ :=
  max (1 - ε_clip) (min (1 + ε_clip) r)

/-- Definitional unfolding of `ppoClipFactor`. -/
theorem ppoClipFactor_def (r ε_clip : ℝ) :
    ppoClipFactor r ε_clip = max (1 - ε_clip) (min (1 + ε_clip) r) :=
  rfl

/-- Per-step PPO clipped surrogate objective term
`min(r * A, clip(r, 1 - ε_clip, 1 + ε_clip) * A)`. -/
@[expose]
def ppoSurrogateTerm (r A ε_clip : ℝ) : ℝ :=
  min (r * A) (ppoClipFactor r ε_clip * A)

/-- Definitional unfolding of `ppoSurrogateTerm`. -/
theorem ppoSurrogateTerm_def (r A ε_clip : ℝ) :
    ppoSurrogateTerm r A ε_clip = min (r * A) (ppoClipFactor r ε_clip * A) :=
  rfl

/-- When the advantage `A > 0` and `ε_clip ≥ 0`, the PPO surrogate term is bounded above
by `(1 + ε_clip) * A`. -/
theorem ppoSurrogateTerm_le_of_adv_pos {r A ε_clip : ℝ} (hA : 0 < A) (hε : 0 ≤ ε_clip) :
    ppoSurrogateTerm r A ε_clip ≤ (1 + ε_clip) * A := by
  rw [ppoSurrogateTerm_def, ppoClipFactor_def]
  refine le_trans (min_le_right _ _) ?_
  refine mul_le_mul_of_nonneg_right ?_ hA.le
  exact max_le (by linarith) (min_le_left _ _)

/-- For `A > 0` and `ε_clip ≥ 0`, the PPO surrogate term saturates at `(1 + ε_clip) * A`
when `1 + ε_clip ≤ r`. -/
theorem ppoSurrogateTerm_eq_of_adv_pos {r A ε_clip : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε_clip) (hr : 1 + ε_clip ≤ r) :
    ppoSurrogateTerm r A ε_clip = (1 + ε_clip) * A := by
  rw [ppoSurrogateTerm_def, ppoClipFactor_def]
  have hmin : min (1 + ε_clip) r = 1 + ε_clip := min_eq_left hr
  have hmax : max (1 - ε_clip) (1 + ε_clip) = 1 + ε_clip := max_eq_right (by linarith)
  rw [hmin, hmax]
  exact min_eq_right (mul_le_mul_of_nonneg_right hr hA.le)

/-- When the advantage `A < 0` and `ε_clip ≥ 0`, the PPO surrogate term is bounded above
by `(1 - ε_clip) * A`. -/
theorem ppoSurrogateTerm_le_of_adv_neg {r A ε_clip : ℝ} (hA : A < 0) (hε : 0 ≤ ε_clip) :
    ppoSurrogateTerm r A ε_clip ≤ (1 - ε_clip) * A := by
  rw [ppoSurrogateTerm_def, ppoClipFactor_def]
  by_cases hr : r ≤ 1 - ε_clip
  · have hle : r ≤ 1 + ε_clip := by linarith
    rw [min_eq_right hle, max_eq_left hr]
    exact min_le_right _ _
  · push Not at hr
    have hclip : 1 - ε_clip ≤ max (1 - ε_clip) (min (1 + ε_clip) r) :=
      le_max_of_le_right (le_min (by linarith) hr.le)
    exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hclip hA.le)

/-- For `A < 0` and `ε_clip ≥ 0`, the PPO surrogate term saturates at `(1 - ε_clip) * A`
when `r ≤ 1 - ε_clip`. -/
theorem ppoSurrogateTerm_eq_of_adv_neg {r A ε_clip : ℝ}
    (hA : A < 0) (hε : 0 ≤ ε_clip) (hr : r ≤ 1 - ε_clip) :
    ppoSurrogateTerm r A ε_clip = (1 - ε_clip) * A := by
  rw [ppoSurrogateTerm_def, ppoClipFactor_def]
  have hmin : min (1 + ε_clip) r = r := min_eq_right (by linarith)
  have hmax : max (1 - ε_clip) r = 1 - ε_clip := max_eq_left hr
  rw [hmin, hmax]
  exact min_eq_right (mul_le_mul_of_nonpos_right hr hA.le)

end Papers.arxiv_2509_04265

end
