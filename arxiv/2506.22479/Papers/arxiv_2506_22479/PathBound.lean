module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krisanu Sarkar, "Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning
Rates", arXiv:2506.22479 (v1), https://arxiv.org/abs/2506.22479v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2506_22479/README.md.
-/

public import Papers.arxiv_2506_22479.Defs
public import Papers.arxiv_2506_22479.MomentBounds

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.PSeries

/-!
# Path Squared-Displacement Bound for Hindsight-Guided Momentum

Formalization in Lean with standard axioms of the scheduled Hindsight-Guided Momentum (HGM)
dynamics, per-step and cumulative path squared-norm bounds, step-size schedule specializations,
and sharpness/non-vacuity witnesses from Appendix A (Theorem A.5 and Remarks) of Krisanu Sarkar,
*"Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning Rates"*,
`arXiv:2506.22479v1`.

## Main declarations

- **Scheduled HGM transitions and trajectories**: `hgmScheduledStep`, `hgmScheduledStep_def`,
  `hgmScheduledStep_step`, `hgmScheduledStep_firstMoment`, `hgmScheduledStep_firstMoment_apply`,
  `hgmScheduledStep_secondMoment`, `hgmScheduledStep_hindsight`, `hgmScheduledStep_params_eq_hat`,
  `hgmScheduledStep_const_one`, `norm_sq_hgmScheduledStep_params_sub`, `hgmScheduledRollout`,
  `hgmScheduledRollout_zero`, `hgmScheduledRollout_succ`, `hgmScheduledRollout_step`,
  `hgmScheduledRollout_add`, `hgmScheduledRollout_const_one`.
- **Hindsight invariance and EMA moment bridges**: `abs_hgmScheduledStep_hindsight_le_one`,
  `abs_hgmScheduledRollout_hindsight_le_one`, `abs_hgmScheduledRollout_init_hindsight_le_one`,
  `hgmScheduledRollout_init_firstMoment_eq_emaFirstMoment`,
  `hgmScheduledRollout_init_secondMoment_eq_emaSecondMoment`,
  `hgmFirstMomentHat_scheduledRollout_init_eq_emaFirstMomentHat`,
  `hgmSecondMomentHat_scheduledRollout_init_eq_emaSecondMomentHat`.
- **Per-step and cumulative path squared-norm bounds**: `norm_sq_hgmScheduledRollout_init_step_le`,
  `norm_sq_hgmScheduledRollout_init_step_le_paper`, `sum_norm_sq_hgmScheduledRollout_init_le_tight`,
  `sum_norm_sq_hgmScheduledRollout_init_le`,
  `sum_norm_sq_hgmScheduledRollout_init_le_of_gamma_nonneg`,
  `sum_norm_sq_hgmRollout_init_le_tight`, `sum_norm_sq_hgmRollout_init_le`.
- **Schedule specializations (`1 / √t` and `1 / t`)**: `sum_mul_inv_sqrt_sq`,
  `sum_norm_sq_hgmScheduledRollout_inv_sqrt_le`, `sum_norm_sq_hgmScheduledRollout_inv_le_harmonic`,
  `sum_norm_sq_hgmScheduledRollout_inv_le`.
- **Non-vacuity and hypothesis-sharpness witnesses**:
  `hgmPaperDefaultParams_path_bound_fin2_nonvacuous`,
  `exists_hgmScheduledRollout_gt_bound_of_beta2_zero`,
  `exists_hgmScheduledRollout_gt_bound_of_ratio_gt_one`.
- **Statement-discrepancy counterexamples and divergence witnesses**:
  `exists_counterexample_path_bound_neg_gamma`, `tendsto_harmonic_schedule_sum_atTop`,
  `not_converges_harmonic_schedule_sum`.

## Source correspondence

Anchored to compiled `main.tex` (`arXiv:2506.22479v1`):
- Appendix A Theorem A.5 scheduled learning rate `α_t = α h(t)` and `η_t = α_t exp(γ s_t)`
  (lines 573–591): `hgmScheduledStep`, `hgmScheduledRollout`, `norm_sq_hgmScheduledStep_params_sub`.
- Appendix A Theorem A.5 per-step and cumulative path bounds (lines 586–655):
  `norm_sq_hgmScheduledRollout_init_step_le`, `norm_sq_hgmScheduledRollout_init_step_le_paper`,
  `sum_norm_sq_hgmScheduledRollout_init_le_tight`, `sum_norm_sq_hgmScheduledRollout_init_le`,
  `sum_norm_sq_hgmScheduledRollout_init_le_of_gamma_nonneg`,
  `exists_counterexample_path_bound_neg_gamma`, and unscheduled specializations
  `sum_norm_sq_hgmRollout_init_le_tight`, `sum_norm_sq_hgmRollout_init_le`.
- Appendix A Theorem A.5 Remarks on `h(t) = 1 / t^{0.5}` and `h(t) = 1 / t` (lines 663–665):
  `sum_mul_inv_sqrt_sq`, `sum_norm_sq_hgmScheduledRollout_inv_sqrt_le`,
  `sum_norm_sq_hgmScheduledRollout_inv_le_harmonic`, `sum_norm_sq_hgmScheduledRollout_inv_le`,
  `tendsto_harmonic_schedule_sum_atTop`, `not_converges_harmonic_schedule_sum`.

## Formalization Notes

Formalization notes for Appendix A Theorem A.5 (`arXiv:2506.22479v1`; see also
`README.md#formalization-notes`):
1. **Sign of `γ` in the boxed display (line 654)**: the derivation sets `M = exp(|γ|)` (lines 586
   and 667) and `M^2 = exp(2 |γ|)` (line 648), whereas the boxed formula on line 654 writes
   `exp(2 γ)`. Both `sum_norm_sq_hgmScheduledRollout_init_le` (with `exp(2 * |cfg.gamma|)` for
   arbitrary real `cfg.gamma`) and `sum_norm_sq_hgmScheduledRollout_init_le_of_gamma_nonneg`
   (matching `exp(2 * cfg.gamma)` when `0 ≤ cfg.gamma`) are provided, together with a smooth
   convex bounded-gradient counterexample `exists_counterexample_path_bound_neg_gamma` for
   `γ < 0`.
2. **Bias-correction factor `(1 - β_1)^2` (line 632)**: as established in
   `emaFirstMomentHat_sq_div_emaSecondMomentHat_le`, the tighter bound without `(1 - β_1)^2` in
   the denominator holds (`sum_norm_sq_hgmScheduledRollout_init_le_tight`) and implies the printed
   bound (`sum_norm_sq_hgmScheduledRollout_init_le`). Notice that boundedness of gradients (remarked
   on line 668) is not required for the path bound itself because `g_{k,i}^2` cancels in the EMA
   moment ratio whenever `0 < β_2` and `β_1^2 / β_2 < 1`.
3. **Harmonic series remark (line 665)**: for `h(t) = 1 / t`, the sum `∑_{t=1}^T t h(t)^2` equals
   the `T`-th harmonic number `H_T = ∑_{t=1}^T 1 / t`
   (`sum_norm_sq_hgmScheduledRollout_inv_le_harmonic`), which grows logarithmically (`≤ 1 + log T`
   in `sum_norm_sq_hgmScheduledRollout_inv_le`) and diverges to `+∞`
   (`tendsto_harmonic_schedule_sum_atTop`) rather than converging to a finite constant as `T → ∞`
   (`not_converges_harmonic_schedule_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22479

open Optimization

/-! ### Scheduled HGM single-step transition and rollout -/

/-- Single HGM transition with multiplicative base-stepsize schedule `sched : ℕ → ℝ`: at `1`-indexed
step `t = st.step + 1`, scales the base learning rate to `α_t = cfg.lr * sched (st.step + 1)` so
that the modulated effective step size is `α_t * exp(cfg.gamma * s_t)`. -/
noncomputable def hgmScheduledStep (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) : HgmState d :=
  hgmStep { cfg with lr := cfg.lr * sched (st.step + 1) } st g

/-- Definitional unfolding of `hgmScheduledStep`. -/
theorem hgmScheduledStep_def (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    hgmScheduledStep cfg sched st g =
      hgmStep { cfg with lr := cfg.lr * sched (st.step + 1) } st g := rfl

@[simp, grind =]
theorem hgmScheduledStep_step (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmScheduledStep cfg sched st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem hgmScheduledStep_firstMoment (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmScheduledStep cfg sched st g).firstMoment =
      cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g := rfl

/-- Coordinatewise evaluation of `(hgmScheduledStep cfg sched st g).firstMoment`. -/
theorem hgmScheduledStep_firstMoment_apply (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
    (st : HgmState d) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmScheduledStep cfg sched st g).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i := rfl

@[simp, grind =]
theorem hgmScheduledStep_secondMoment (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmScheduledStep cfg sched st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 := rfl

@[simp, grind =]
theorem hgmScheduledStep_hindsight (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmScheduledStep cfg sched st g).hindsight =
      hgmSmoothSignal cfg.betaS st.hindsight (hgmCosineSim g st.firstMoment cfg.eps) := rfl

/-- Coordinatewise parameter update of `hgmScheduledStep` in terms of `hgmEffectiveLr`,
`hgmFirstMomentHat`, and `hgmSecondMomentHat` of the post-step state. -/
theorem hgmScheduledStep_params_eq_hat (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmScheduledStep cfg sched st g).params i = st.params i -
      hgmEffectiveLr (cfg.lr * sched (st.step + 1)) cfg.gamma
        (hgmScheduledStep cfg sched st g).hindsight *
        (hgmFirstMomentHat cfg (hgmScheduledStep cfg sched st g) i /
          (Real.sqrt (hgmSecondMomentHat cfg (hgmScheduledStep cfg sched st g) i) + cfg.eps)) := by
  rw [hgmScheduledStep_def, hgmStep_params_eq_hat]
  simp only [hgmFirstMomentHat_def, hgmSecondMomentHat_def]

@[simp, grind =]
theorem hgmScheduledStep_const_one (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    hgmScheduledStep cfg (fun _ ↦ 1) st g = hgmStep cfg st g := by
  rw [hgmScheduledStep_def]
  have hcfg : { cfg with lr := cfg.lr * 1 } = cfg := by
    ext <;> simp
  rw [hcfg]

/-- Exact squared Euclidean step norm `‖θ_t - θ_{t-1}‖ ^ 2` for a single scheduled HGM update. -/
theorem norm_sq_hgmScheduledStep_params_sub (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
    (st : HgmState d) (g : EuclideanSpace ℝ (Fin d)) :
    ‖(hgmScheduledStep cfg sched st g).params - st.params‖ ^ 2 =
      (hgmEffectiveLr (cfg.lr * sched (st.step + 1)) cfg.gamma
          (hgmScheduledStep cfg sched st g).hindsight) ^ 2 *
        ∑ i : Fin d,
          (hgmFirstMomentHat cfg (hgmScheduledStep cfg sched st g) i /
            (Real.sqrt (hgmSecondMomentHat cfg (hgmScheduledStep cfg sched st g) i) +
              cfg.eps)) ^ 2 := by
  rw [hgmScheduledStep_def, norm_sq_hgmStep_params_sub]
  simp only [hgmFirstMomentHat_def, hgmSecondMomentHat_def]

/-- `n`-step scheduled HGM rollout under a time-varying gradient oracle
`grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` and step-size schedule
`sched : ℕ → ℝ`. -/
noncomputable def hgmScheduledRollout (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → HgmState d → HgmState d
  | 0, st => st
  | n + 1, st =>
    let s := hgmScheduledRollout cfg sched grad n st
    hgmScheduledStep cfg sched s (grad s.step s.params)

section ScheduledRolloutAPI

variable (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
  (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem hgmScheduledRollout_zero (st : HgmState d) :
    hgmScheduledRollout cfg sched grad 0 st = st := rfl

@[simp, grind =]
theorem hgmScheduledRollout_succ (n : ℕ) (st : HgmState d) :
    hgmScheduledRollout cfg sched grad (n + 1) st =
      hgmScheduledStep cfg sched (hgmScheduledRollout cfg sched grad n st)
        (grad (hgmScheduledRollout cfg sched grad n st).step
          (hgmScheduledRollout cfg sched grad n st).params) := rfl

@[simp, grind =]
theorem hgmScheduledRollout_step (n : ℕ) (st : HgmState d) :
    (hgmScheduledRollout cfg sched grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [hgmScheduledRollout_succ, hgmScheduledStep_step, ih]; omega

/-- Semigroup composition law for `hgmScheduledRollout`. -/
theorem hgmScheduledRollout_add (m n : ℕ) (st : HgmState d) :
    hgmScheduledRollout cfg sched grad (m + n) st =
      hgmScheduledRollout cfg sched grad n (hgmScheduledRollout cfg sched grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, hgmScheduledRollout_succ, hgmScheduledRollout_succ, ih]

@[simp, grind =]
theorem hgmScheduledRollout_const_one (n : ℕ) (st : HgmState d) :
    hgmScheduledRollout cfg (fun _ ↦ 1) grad n st = hgmRollout cfg grad n st := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

end ScheduledRolloutAPI

/-! ### Hindsight bounds and EMA moment bridges along scheduled rollouts -/

/-- Single-step invariance of `|s_t| ≤ 1` under `hgmScheduledStep` when `β_s ∈ [0, 1]` and
`0 ≤ ε`. -/
theorem abs_hgmScheduledStep_hindsight_le_one (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
    (st : HgmState d) (g : EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1)
    (heps : 0 ≤ cfg.eps) (hs : |st.hindsight| ≤ 1) :
    |(hgmScheduledStep cfg sched st g).hindsight| ≤ 1 := by
  rw [hgmScheduledStep_def]
  exact abs_hgmStep_hindsight_le_one _ st g hβ0 hβ1 heps hs

/-- Rollout invariance of `|s_t| ≤ 1` along `hgmScheduledRollout` from any state satisfying
`|st.hindsight| ≤ 1` when `β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmScheduledRollout_hindsight_le_one (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ) (st : HgmState d)
    (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1) (heps : 0 ≤ cfg.eps) (hs : |st.hindsight| ≤ 1) :
    |(hgmScheduledRollout cfg sched grad n st).hindsight| ≤ 1 := by
  induction n with
  | zero => exact hs
  | succ n ih => exact abs_hgmScheduledStep_hindsight_le_one cfg sched _ _ hβ0 hβ1 heps ih

/-- Every `hgmScheduledRollout` iterate starting from `HgmState.init θ₀` satisfies `|s_n| ≤ 1` when
`β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmScheduledRollout_init_hindsight_le_one (cfg : HgmParams) (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1)
    (heps : 0 ≤ cfg.eps) :
    |(hgmScheduledRollout cfg sched grad n (HgmState.init θ₀)).hindsight| ≤ 1 :=
  abs_hgmScheduledRollout_hindsight_le_one cfg sched grad n (HgmState.init θ₀) hβ0 hβ1 heps
    (by simp)

/-- Coordinatewise bridge identifying the `firstMoment` field of `hgmScheduledRollout` from
`HgmState.init θ₀` with `emaFirstMoment`. -/
theorem hgmScheduledRollout_init_firstMoment_eq_emaFirstMoment (cfg : HgmParams) (sched : ℕ → ℝ)
    {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    (hgmScheduledRollout cfg sched grad n (HgmState.init θ₀)).firstMoment i =
      emaFirstMoment cfg.beta1
        (fun k ↦ grad k (hgmScheduledRollout cfg sched grad k (HgmState.init θ₀)).params i) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hgmScheduledRollout_succ, hgmScheduledStep_firstMoment_apply, hgmScheduledRollout_step,
      HgmState.init_step, Nat.zero_add, ih, emaFirstMoment_succ]

/-- Coordinatewise bridge identifying the `secondMoment` field of `hgmScheduledRollout` from
`HgmState.init θ₀` with `emaSecondMoment`. -/
theorem hgmScheduledRollout_init_secondMoment_eq_emaSecondMoment (cfg : HgmParams) (sched : ℕ → ℝ)
    {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    (hgmScheduledRollout cfg sched grad n (HgmState.init θ₀)).secondMoment i =
      emaSecondMoment cfg.beta2
        (fun k ↦ grad k (hgmScheduledRollout cfg sched grad k (HgmState.init θ₀)).params i) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hgmScheduledRollout_succ, hgmScheduledStep_secondMoment, hgmScheduledRollout_step,
      HgmState.init_step, Nat.zero_add, ih, emaSecondMoment_succ]

/-- Coordinatewise bridge identifying `hgmFirstMomentHat` along `hgmScheduledRollout` from
`HgmState.init θ₀` with `emaFirstMomentHat`. -/
theorem hgmFirstMomentHat_scheduledRollout_init_eq_emaFirstMomentHat (cfg : HgmParams)
    (sched : ℕ → ℝ) {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    hgmFirstMomentHat cfg (hgmScheduledRollout cfg sched grad n (HgmState.init θ₀)) i =
      emaFirstMomentHat cfg.beta1
        (fun k ↦ grad k (hgmScheduledRollout cfg sched grad k (HgmState.init θ₀)).params i) n := by
  rw [hgmFirstMomentHat_def, hgmScheduledRollout_step, HgmState.init_step, Nat.zero_add,
    hgmScheduledRollout_init_firstMoment_eq_emaFirstMoment, emaFirstMomentHat_def]

/-- Coordinatewise bridge identifying `hgmSecondMomentHat` along `hgmScheduledRollout` from
`HgmState.init θ₀` with `emaSecondMomentHat`. -/
theorem hgmSecondMomentHat_scheduledRollout_init_eq_emaSecondMomentHat (cfg : HgmParams)
    (sched : ℕ → ℝ) {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    hgmSecondMomentHat cfg (hgmScheduledRollout cfg sched grad n (HgmState.init θ₀)) i =
      emaSecondMomentHat cfg.beta2
        (fun k ↦ grad k (hgmScheduledRollout cfg sched grad k (HgmState.init θ₀)).params i) n := by
  rw [hgmSecondMomentHat_def, hgmScheduledRollout_step, HgmState.init_step, Nat.zero_add,
    hgmScheduledRollout_init_secondMoment_eq_emaSecondMoment, emaSecondMomentHat_def]

/-! ### Per-step and cumulative path squared-norm bounds -/

/-- Helper bounding `(m̂ / (√v̂ + ε)) ^ 2` by `m̂ ^ 2 / v̂` along an EMA sequence when `0 < β2 < 1`
and `0 < ε`, handling `v̂ = 0` via strict positivity of the geometric weights `β2 ^ (t - 1 - k)`. -/
private lemma ema_stabilized_step_sq_le_div {β1 β2 eps : ℝ} (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (heps : 0 < eps) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (emaFirstMomentHat β1 g t / (Real.sqrt (emaSecondMomentHat β2 g t) + eps)) ^ 2 ≤
      (emaFirstMomentHat β1 g t) ^ 2 / emaSecondMomentHat β2 g t := by
  have hv_nn : 0 ≤ emaSecondMomentHat β2 g t := emaSecondMomentHat_nonneg hβ2_0.le hβ2_1 g t
  rcases hv_nn.eq_or_lt with hv_zero | hv_pos
  · have ht_ne : t ≠ 0 := by omega
    have hden2_pos : 0 < 1 - β2 ^ t := sub_pos.mpr (pow_lt_one₀ hβ2_0.le hβ2_1 ht_ne)
    have h1β2_pos : 0 < 1 - β2 := sub_pos.mpr hβ2_1
    have hv_raw_zero : emaSecondMoment β2 g t = 0 := by
      have hdiv := hv_zero.symm
      rw [emaSecondMomentHat_def, div_eq_zero_iff] at hdiv
      exact hdiv.resolve_right hden2_pos.ne'
    have hg_zero : ∀ k ∈ Finset.range t, g k = 0 := by
      rw [emaSecondMoment_eq_sum, mul_eq_zero] at hv_raw_zero
      have hsum_zero := hv_raw_zero.resolve_left h1β2_pos.ne'
      have hterm_nn : ∀ k ∈ Finset.range t, 0 ≤ β2 ^ (t - 1 - k) * (g k) ^ 2 := fun k _ ↦
        mul_nonneg (pow_nonneg hβ2_0.le _) (sq_nonneg _)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
      intro k hk
      have hk_zero := hall k hk
      rw [mul_eq_zero] at hk_zero
      exact sq_eq_zero_iff.mp (hk_zero.resolve_left (pow_pos hβ2_0 _).ne')
    have hm_zero : emaFirstMomentHat β1 g t = 0 := by
      rw [emaFirstMomentHat_def, emaFirstMoment_eq_sum]
      have hsum1 : ∑ k ∈ Finset.range t, β1 ^ (t - 1 - k) * g k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hg_zero k hk, mul_zero]
      rw [hsum1, mul_zero, zero_div]
    rw [hm_zero, ← hv_zero]
    simp
  · have hsqrt_pos : 0 < Real.sqrt (emaSecondMomentHat β2 g t) := Real.sqrt_pos.mpr hv_pos
    have hden_le :
        emaSecondMomentHat β2 g t ≤ (Real.sqrt (emaSecondMomentHat β2 g t) + eps) ^ 2 := by
      calc emaSecondMomentHat β2 g t
          = (Real.sqrt (emaSecondMomentHat β2 g t)) ^ 2 := (Real.sq_sqrt hv_pos.le).symm
        _ ≤ (Real.sqrt (emaSecondMomentHat β2 g t) + eps) ^ 2 := by
          nlinarith [hsqrt_pos, heps]
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hv_pos hden_le

/-- Helper bounding `(hgmEffectiveLr (lr * a) gamma s) ^ 2` by `lr ^ 2 * a ^ 2 * exp(2 * |gamma|)`
whenever `|s| ≤ 1`, without sign restrictions on `lr`, `a`, or `gamma`. -/
private lemma sq_hgmEffectiveLr_mul_le {lr a gamma s : ℝ} (hs : |s| ≤ 1) :
    (hgmEffectiveLr (lr * a) gamma s) ^ 2 ≤ lr ^ 2 * a ^ 2 * Real.exp (2 * |gamma|) := by
  rw [hgmEffectiveLr_def]
  have hexp_sq : (Real.exp (gamma * s)) ^ 2 = Real.exp (2 * (gamma * s)) := by
    simpa [Nat.cast_ofNat] using (Real.exp_nat_mul (gamma * s) 2).symm
  have hgs : gamma * s ≤ |gamma| := by
    refine (le_abs_self (gamma * s)).trans ?_
    rw [abs_mul]
    calc |gamma| * |s| ≤ |gamma| * 1 := by gcongr
      _ = |gamma| := mul_one _
  calc (lr * a * Real.exp (gamma * s)) ^ 2
      = lr ^ 2 * a ^ 2 * (Real.exp (gamma * s)) ^ 2 := by ring
    _ = lr ^ 2 * a ^ 2 * Real.exp (2 * (gamma * s)) := by rw [hexp_sq]
    _ ≤ lr ^ 2 * a ^ 2 * Real.exp (2 * |gamma|) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
      positivity

/-- Tight single-step squared-displacement bound along `hgmScheduledRollout` from `HgmState.init θ₀`
under admissible hyperparameters with `0 < cfg.beta2` and `cfg.beta1 ^ 2 / cfg.beta2 < 1`:
`‖θ_{t+1} - θ_t‖ ^ 2 ≤ α ^ 2 * exp(2 * |γ|) * d / (1 - β₁ ^ 2 / β₂) * ((t + 1) * sched(t + 1) ^ 2)`.
-/
theorem norm_sq_hgmScheduledRollout_init_step_le {cfg : HgmParams} (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (t : ℕ) :
    ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
        (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) / (1 - cfg.beta1 ^ 2 / cfg.beta2) *
        (((t : ℝ) + 1) * (sched (t + 1)) ^ 2) := by
  let st_t := hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)
  let st_next := hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)
  let gSeq : Fin d → ℕ → ℝ :=
    fun i k ↦ grad k (hgmScheduledRollout cfg sched grad k (HgmState.init θ₀)).params i
  have hstep_eq : st_t.step + 1 = t + 1 := by
    simp [st_t]
  have hs_le : |st_next.hindsight| ≤ 1 :=
    abs_hgmScheduledRollout_init_hindsight_le_one cfg sched grad (t + 1) θ₀
      hcfg.betaS_nonneg hcfg.betaS_lt_one.le hcfg.eps_pos.le
  have hη_sq :
      (hgmEffectiveLr (cfg.lr * sched (t + 1)) cfg.gamma st_next.hindsight) ^ 2 ≤
        cfg.lr ^ 2 * (sched (t + 1)) ^ 2 * Real.exp (2 * |cfg.gamma|) :=
    sq_hgmEffectiveLr_mul_le hs_le
  have hcoord : ∀ i : Fin d,
      (hgmFirstMomentHat cfg st_next i /
          (Real.sqrt (hgmSecondMomentHat cfg st_next i) + cfg.eps)) ^ 2 ≤
        ((t : ℝ) + 1) / (1 - cfg.beta1 ^ 2 / cfg.beta2) := by
    intro i
    have hm_eq : hgmFirstMomentHat cfg st_next i = emaFirstMomentHat cfg.beta1 (gSeq i) (t + 1) :=
      hgmFirstMomentHat_scheduledRollout_init_eq_emaFirstMomentHat cfg sched grad θ₀ i (t + 1)
    have hv_eq : hgmSecondMomentHat cfg st_next i = emaSecondMomentHat cfg.beta2 (gSeq i) (t + 1) :=
      hgmSecondMomentHat_scheduledRollout_init_eq_emaSecondMomentHat cfg sched grad θ₀ i (t + 1)
    rw [hm_eq, hv_eq]
    refine (ema_stabilized_step_sq_le_div hβ2_pos hcfg.beta2_lt_one hcfg.eps_pos (gSeq i)
      (Nat.le_add_left 1 t)).trans ?_
    simpa [Nat.cast_add_one] using
      emaFirstMomentHat_sq_div_emaSecondMomentHat_le hcfg.beta1_nonneg hcfg.beta1_lt_one
        hβ2_pos hcfg.beta2_lt_one hρ (gSeq i) (Nat.le_add_left 1 t)
  have hsum_le :
      ∑ i : Fin d,
          (hgmFirstMomentHat cfg st_next i /
            (Real.sqrt (hgmSecondMomentHat cfg st_next i) + cfg.eps)) ^ 2 ≤
        (d : ℝ) * (((t : ℝ) + 1) / (1 - cfg.beta1 ^ 2 / cfg.beta2)) := by
    calc ∑ i : Fin d,
            (hgmFirstMomentHat cfg st_next i /
              (Real.sqrt (hgmSecondMomentHat cfg st_next i) + cfg.eps)) ^ 2
        ≤ ∑ _i : Fin d, ((t : ℝ) + 1) / (1 - cfg.beta1 ^ 2 / cfg.beta2) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * (((t : ℝ) + 1) / (1 - cfg.beta1 ^ 2 / cfg.beta2)) := by simp
  have hsum_nn :
      0 ≤ ∑ i : Fin d,
          (hgmFirstMomentHat cfg st_next i /
            (Real.sqrt (hgmSecondMomentHat cfg st_next i) + cfg.eps)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnorm_eq :
      ‖st_next.params - st_t.params‖ ^ 2 =
        (hgmEffectiveLr (cfg.lr * sched (t + 1)) cfg.gamma st_next.hindsight) ^ 2 *
          ∑ i : Fin d,
            (hgmFirstMomentHat cfg st_next i /
              (Real.sqrt (hgmSecondMomentHat cfg st_next i) + cfg.eps)) ^ 2 := by
    have hraw := norm_sq_hgmScheduledStep_params_sub cfg sched st_t (grad st_t.step st_t.params)
    simpa only [st_next, st_t, hgmScheduledRollout_succ, hstep_eq] using hraw
  change ‖st_next.params - st_t.params‖ ^ 2 ≤ _
  rw [hnorm_eq]
  calc (hgmEffectiveLr (cfg.lr * sched (t + 1)) cfg.gamma st_next.hindsight) ^ 2 *
          ∑ i : Fin d,
            (hgmFirstMomentHat cfg st_next i /
              (Real.sqrt (hgmSecondMomentHat cfg st_next i) + cfg.eps)) ^ 2
      ≤ (cfg.lr ^ 2 * (sched (t + 1)) ^ 2 * Real.exp (2 * |cfg.gamma|)) *
          ((d : ℝ) * (((t : ℝ) + 1) / (1 - cfg.beta1 ^ 2 / cfg.beta2))) :=
        mul_le_mul hη_sq hsum_le hsum_nn (by positivity)
    _ = cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) / (1 - cfg.beta1 ^ 2 / cfg.beta2) *
          (((t : ℝ) + 1) * (sched (t + 1)) ^ 2) := by ring

/-- Paper-denominator single-step squared-displacement bound along `hgmScheduledRollout` from
`HgmState.init θ₀` with `(1 - cfg.beta1) ^ 2` in the denominator. -/
theorem norm_sq_hgmScheduledRollout_init_step_le_paper {cfg : HgmParams} (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (t : ℕ) :
    ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
        (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (((t : ℝ) + 1) * (sched (t + 1)) ^ 2) := by
  refine (norm_sq_hgmScheduledRollout_init_step_le sched grad θ₀ hcfg hβ2_pos hρ t).trans ?_
  have h1β : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have h1β_sq_le : (1 - cfg.beta1) ^ 2 ≤ 1 := by
    nlinarith [hcfg.beta1_nonneg, hcfg.beta1_lt_one]
  have h1ρ : 0 < 1 - cfg.beta1 ^ 2 / cfg.beta2 := sub_pos.mpr hρ
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos h1β) h1ρ)
    (by nlinarith)

/-- Tight cumulative path squared-norm bound over `T` scheduled HGM steps from `HgmState.init θ₀`
(omitting the redundant `(1 - cfg.beta1) ^ 2` denominator factor). -/
theorem sum_norm_sq_hgmScheduledRollout_init_le_tight {cfg : HgmParams} (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) / (1 - cfg.beta1 ^ 2 / cfg.beta2) *
        ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦
    norm_sq_hgmScheduledRollout_init_step_le sched grad θ₀ hcfg hβ2_pos hρ t

/-- Cumulative path squared-norm bound over `T` scheduled HGM steps from `HgmState.init θ₀`: for
admissible hyperparameters with `0 < cfg.beta2` and `cfg.beta1 ^ 2 / cfg.beta2 < 1`,
`∑_{t=0}^{T-1} ‖θ_{t+1} - θ_t‖ ^ 2 ≤ α ^ 2 * exp(2 * |γ|) * d /
((1 - β₁) ^ 2 * (1 - β₁ ^ 2 / β₂)) * ∑_{t=0}^{T-1} (t + 1) * sched(t + 1) ^ 2`. -/
theorem sum_norm_sq_hgmScheduledRollout_init_le {cfg : HgmParams} (sched : ℕ → ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦
    norm_sq_hgmScheduledRollout_init_step_le_paper sched grad θ₀ hcfg hβ2_pos hρ t

/-- Specialization of `sum_norm_sq_hgmScheduledRollout_init_le` to nonnegative hindsight
sensitivity `0 ≤ cfg.gamma`, replacing `Real.exp (2 * |cfg.gamma|)` with `Real.exp (2 * cfg.gamma)`.
-/
theorem sum_norm_sq_hgmScheduledRollout_init_le_of_gamma_nonneg {cfg : HgmParams} (sched : ℕ → ℝ)
    {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (hγ : 0 ≤ cfg.gamma) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * cfg.gamma) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2 := by
  simpa [abs_of_nonneg hγ] using
    sum_norm_sq_hgmScheduledRollout_init_le sched grad θ₀ hcfg hβ2_pos hρ T

private lemma sum_range_add_one_eq (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Tight cumulative path squared-norm bound for unscheduled `hgmRollout` (`sched = 1`), giving the
closed-form factor `T * (T + 1) / 2`. -/
theorem sum_norm_sq_hgmRollout_init_le_tight {cfg : HgmParams} {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmRollout cfg grad (t + 1) (HgmState.init θ₀)).params -
          (hgmRollout cfg grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) / (1 - cfg.beta1 ^ 2 / cfg.beta2) *
        ((T : ℝ) * ((T : ℝ) + 1) / 2) := by
  have h := sum_norm_sq_hgmScheduledRollout_init_le_tight (fun _ ↦ 1) grad θ₀ hcfg hβ2_pos hρ T
  simpa [sum_range_add_one_eq] using h

/-- Cumulative path squared-norm bound for unscheduled `hgmRollout` (`sched = 1`) with the
`(1 - cfg.beta1) ^ 2` denominator factor and closed-form horizon factor `T * (T + 1) / 2`. -/
theorem sum_norm_sq_hgmRollout_init_le {cfg : HgmParams} {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmRollout cfg grad (t + 1) (HgmState.init θ₀)).params -
          (hgmRollout cfg grad t (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        ((T : ℝ) * ((T : ℝ) + 1) / 2) := by
  have h := sum_norm_sq_hgmScheduledRollout_init_le (fun _ ↦ 1) grad θ₀ hcfg hβ2_pos hρ T
  simpa [sum_range_add_one_eq] using h

/-! ### Step-size schedule specializations: `1 / √t` and `1 / t` -/

/-- Exact cancellation identity `∑ t ∈ Finset.range T, (t + 1) * (1 / √(t + 1)) ^ 2 = T` for the
inverse square-root step-size schedule. -/
theorem sum_mul_inv_sqrt_sq (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / Real.sqrt ((t : ℝ) + 1)) ^ 2 = (T : ℝ) := by
  have hcongr :
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / Real.sqrt ((t : ℝ) + 1)) ^ 2 =
        ∑ _t ∈ Finset.range T, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_pos : 0 < (t : ℝ) + 1 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt ht_pos.le, mul_one_div_cancel ht_pos.ne']
  rw [hcongr]
  simp

/-- Linear `O(T)` cumulative path squared-norm bound under the inverse square-root schedule
`sched k = 1 / √k`. -/
theorem sum_norm_sq_hgmScheduledRollout_inv_sqrt_le {cfg : HgmParams} {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) grad (t + 1)
            (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) grad t
            (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) * (T : ℝ) := by
  have h := sum_norm_sq_hgmScheduledRollout_init_le (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) grad θ₀
    hcfg hβ2_pos hρ T
  have hsched :
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / Real.sqrt ((t + 1 : ℕ) : ℝ)) ^ 2 = (T : ℝ) := by
    simpa [Nat.cast_add_one] using sum_mul_inv_sqrt_sq T
  rwa [hsched] at h

/-- Harmonic-number cumulative path squared-norm bound under the reciprocal schedule
`sched k = 1 / k`. -/
theorem sum_norm_sq_hgmScheduledRollout_inv_le_harmonic {cfg : HgmParams} {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg (fun k : ℕ ↦ 1 / (k : ℝ)) grad (t + 1)
            (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg (fun k : ℕ ↦ 1 / (k : ℝ)) grad t
            (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) := by
  have h := sum_norm_sq_hgmScheduledRollout_init_le (fun k : ℕ ↦ 1 / (k : ℝ)) grad θ₀
    hcfg hβ2_pos hρ T
  have hsched :
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / ((t + 1 : ℕ) : ℝ)) ^ 2 =
        ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_pos : 0 < (t : ℝ) + 1 := by positivity
    rw [Nat.cast_add_one]
    field_simp [ht_pos.ne']
  rwa [hsched] at h

/-- Logarithmic `O(1 + log T)` cumulative path squared-norm bound under the reciprocal schedule
`sched k = 1 / k` for `1 ≤ T`. -/
theorem sum_norm_sq_hgmScheduledRollout_inv_le {cfg : HgmParams} {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) (hβ2_pos : 0 < cfg.beta2)
    (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg (fun k : ℕ ↦ 1 / (k : ℝ)) grad (t + 1)
            (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg (fun k : ℕ ↦ 1 / (k : ℝ)) grad t
            (HgmState.init θ₀)).params‖ ^ 2 ≤
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (1 + Real.log T) := by
  refine (sum_norm_sq_hgmScheduledRollout_inv_le_harmonic grad θ₀ hcfg hβ2_pos hρ T).trans ?_
  have h1β : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have h1ρ : 0 < 1 - cfg.beta1 ^ 2 / cfg.beta2 := sub_pos.mpr hρ
  have hcoef_nn :
      0 ≤ cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (d : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) :=
    div_nonneg (by positivity) (mul_pos (sq_pos_of_pos h1β) h1ρ).le
  exact mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hT) hcoef_nn

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` under `hgmPaperDefaultParams` (`γ = 10`,
`β₁ = 0.9`, `β₂ = 0.99`) and the `1 / √t` schedule with nonzero gradient `(1, 1)`: the two-step
cumulative squared displacement is strictly positive and satisfies the path squared-norm upper
bound. -/
theorem hgmPaperDefaultParams_path_bound_fin2_nonvacuous :
    let cfg := hgmPaperDefaultParams
    let sched : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (k : ℝ)
    let grad : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![1, 1]
    let pathSum := ∑ t ∈ Finset.range 2,
      ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init 0)).params -
        (hgmScheduledRollout cfg sched grad t (HgmState.init 0)).params‖ ^ 2
    0 < pathSum ∧
      pathSum ≤ cfg.lr ^ 2 * Real.exp (2 * cfg.gamma) * 2 /
        ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) * 2 := by
  dsimp only
  set cfg := hgmPaperDefaultParams
  set sched : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (k : ℝ)
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set grad : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ g
  have hcfg : cfg.IsAdmissible := hgmPaperDefaultParams_isAdmissible
  have hβ2_pos : 0 < cfg.beta2 := by simp [cfg]
  have hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1 := hgmPaperDefaultParams_moment_ratio_lt_one
  have hstep1_ne :
      (hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params 0 -
        (hgmScheduledRollout cfg sched grad 0 (HgmState.init 0)).params 0 ≠ 0 := by
    simp only [hgmScheduledRollout_succ, hgmScheduledRollout_zero, hgmScheduledStep_def,
      HgmState.init_step, HgmState.init_params, HgmState.init_firstMoment,
      HgmState.init_secondMoment, HgmState.init_hindsight, hgmStep_params_apply, PiLp.zero_apply,
      Pi.zero_apply, hgmCosineSim_zero_right, hgmSmoothSignal_self, hgmEffectiveLr_zero_signal,
      grad, g, Matrix.cons_val_zero, sched, Nat.zero_add, Nat.cast_one, Real.sqrt_one, cfg,
      hgmPaperDefaultParams_lr, hgmPaperDefaultParams_beta1, hgmPaperDefaultParams_beta2,
      hgmPaperDefaultParams_eps]
    norm_num
  have hvec_ne :
      (hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params -
        (hgmScheduledRollout cfg sched grad 0 (HgmState.init 0)).params ≠ 0 := by
    intro hzero
    exact hstep1_ne (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero)
  have hpos :
      0 < ∑ t ∈ Finset.range 2,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init 0)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init 0)).params‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0_pos :
        0 < ‖(hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params -
            (hgmScheduledRollout cfg sched grad 0 (HgmState.init 0)).params‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hvec_ne)
    have h1_nn :
        0 ≤ ‖(hgmScheduledRollout cfg sched grad 2 (HgmState.init 0)).params -
            (hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params‖ ^ 2 :=
      sq_nonneg _
    linarith
  have hub := sum_norm_sq_hgmScheduledRollout_inv_sqrt_le grad 0 hcfg hβ2_pos hρ 2
  have hγ_nn : 0 ≤ cfg.gamma := by simp [cfg]
  rw [abs_of_nonneg hγ_nn] at hub
  exact ⟨hpos, by simpa [sched] using hub⟩

/-- Sharpness counterexample showing `0 < cfg.beta2` cannot be dropped from
`sum_norm_sq_hgmScheduledRollout_init_le` even when `cfg.IsAdmissible` and
`cfg.beta1 ^ 2 / cfg.beta2 < 1` hold under totalized real division (`x / 0 = 0`): for
`cfg.beta1 = 1 / 2`, `cfg.beta2 = 0`, `cfg.eps = 1 / 100`, and a single unit gradient pulse at
step `0` followed by `0` at step `1`, the cumulative squared displacement exceeds `10000 / 9`
whereas the path-bound right-hand side equals `12`. -/
theorem exists_hgmScheduledRollout_gt_bound_of_beta2_zero :
    ∃ (cfg : HgmParams) (sched : ℕ → ℝ)
      (grad : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      cfg.IsAdmissible ∧ cfg.beta2 = 0 ∧ cfg.beta1 ^ 2 / cfg.beta2 < 1 ∧
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (1 : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2) <
      ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 := by
  let cfg : HgmParams :=
    { lr := 1, beta1 := 1 / 2, beta2 := 0, gamma := 0, betaS := 0, eps := 1 / 100 }
  let sched : ℕ → ℝ := fun _ ↦ 1
  let g₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let grad : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ if k = 0 then g₀ else 0
  have hcfg : cfg.IsAdmissible := by rw [HgmParams.isAdmissible_iff]; norm_num [cfg]
  refine ⟨cfg, sched, grad, 0, 2, hcfg, rfl, by norm_num [cfg], ?_⟩
  have hrhs :
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (1 : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (∑ t ∈ Finset.range 2, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2) = 12 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cfg, sched]
    norm_num
  have hstep2 :
      ((hgmScheduledRollout cfg sched grad 2 (HgmState.init 0)).params -
        (hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params) 0 = -(100 / 3 : ℝ) := by
    dsimp only [sched]
    rw [hgmScheduledRollout_const_one, hgmScheduledRollout_const_one, hgmRollout_succ,
      hgmRollout_succ, hgmRollout_zero, PiLp.sub_apply, hgmStep_params_apply, sub_sub_cancel_left]
    simp only [hgmStep_step, HgmState.init_step, hgmStep_firstMoment_apply,
      HgmState.init_firstMoment, PiLp.zero_apply, cfg, hgmEffectiveLr_zero_gamma, grad, ite_true,
      show (1 : ℕ) ≠ 0 by omega, ite_false, g₀, Matrix.cons_val_zero]
    norm_num
  have hnorm2 :
      (100 / 3 : ℝ) ^ 2 ≤
        ‖(hgmScheduledRollout cfg sched grad 2 (HgmState.init 0)).params -
          (hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, hstep2]
    norm_num
  rw [hrhs, Finset.sum_range_succ, Finset.sum_range_one]
  have hnn1 :
      0 ≤ ‖(hgmScheduledRollout cfg sched grad 1 (HgmState.init 0)).params -
          (hgmScheduledRollout cfg sched grad 0 (HgmState.init 0)).params‖ ^ 2 :=
    sq_nonneg _
  linarith

/-- Sharpness counterexample showing `cfg.beta1 ^ 2 / cfg.beta2 < 1` cannot be dropped from
`sum_norm_sq_hgmScheduledRollout_init_le` when `cfg.IsAdmissible` and `0 < cfg.beta2`: for
`cfg.beta1 = 9 / 10` and `cfg.beta2 = 1 / 2`, `1 < cfg.beta1 ^ 2 / cfg.beta2` makes the theorem's
right-hand side strictly negative while the actual squared displacement is strictly positive. -/
theorem exists_hgmScheduledRollout_gt_bound_of_ratio_gt_one :
    ∃ (cfg : HgmParams) (sched : ℕ → ℝ)
      (grad : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      cfg.IsAdmissible ∧ 0 < cfg.beta2 ∧ 1 < cfg.beta1 ^ 2 / cfg.beta2 ∧
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (1 : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2) <
      ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init θ₀)).params‖ ^ 2 := by
  let cfg : HgmParams :=
    { lr := 1, beta1 := 9 / 10, beta2 := 1 / 2, gamma := 0, betaS := 0, eps := 1 }
  let sched : ℕ → ℝ := fun _ ↦ 1
  let g₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let grad : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ g₀
  have hcfg : cfg.IsAdmissible := by rw [HgmParams.isAdmissible_iff]; norm_num [cfg]
  refine ⟨cfg, sched, grad, 0, 1, hcfg, by norm_num [cfg], by norm_num [cfg], ?_⟩
  have hrhs_neg :
      cfg.lr ^ 2 * Real.exp (2 * |cfg.gamma|) * (1 : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (∑ t ∈ Finset.range 1, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2) < 0 := by
    rw [Finset.sum_range_one]
    simp only [cfg, sched]
    norm_num
  have hlhs_nn :
      0 ≤ ∑ t ∈ Finset.range 1,
        ‖(hgmScheduledRollout cfg sched grad (t + 1) (HgmState.init 0)).params -
          (hgmScheduledRollout cfg sched grad t (HgmState.init 0)).params‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-! ### Statement-discrepancy counterexamples and harmonic-series divergence -/

/-- Counterexample showing that the boxed path bound in Appendix A Theorem A.5 (`main.tex` line 654)
with `Real.exp (2 * cfg.gamma)` in place of `Real.exp (2 * |cfg.gamma|)` fails when
`cfg.gamma < 0` on smooth convex losses with bounded gradients: for `d = 2`, `T = 1`,
`cfg = { lr := 1, beta1 := 1 / 4, beta2 := 1 / 2, gamma := -2, betaS := 1 / 2, eps := 1 / 10 }`,
`sched = 1`, `f _ x = x 0 + x 1` (`G = 2`, `GInf = 1`), and `θ₀ = 0`, the printed bound is at most
`16 / 63` while the squared displacement equals `200 / 121`. -/
theorem exists_counterexample_path_bound_neg_gamma :
    ∃ (cfg : HgmParams) (sched : ℕ → ℝ) (G GInf : ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 2)) (T : ℕ),
      cfg.IsAdmissible ∧ 0 < cfg.beta1 ∧ 0 < cfg.beta2 ∧
      cfg.beta1 ^ 2 / cfg.beta2 < 1 ∧ 0 < cfg.betaS ∧ cfg.gamma < 0 ∧
      1 ≤ T ∧ 0 < G ∧ 0 < GInf ∧
      (∀ t, ConvexOn ℝ Set.univ (f t) ∧ Differentiable ℝ (f t) ∧
        (∀ x, ‖gradient (f t) x‖ ≤ G ∧ ‖(gradient (f t) x).ofLp‖ ≤ GInf)) ∧
      cfg.lr ^ 2 * Real.exp (2 * cfg.gamma) * (2 : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2) <
      ∑ t ∈ Finset.range T,
        ‖(hgmScheduledRollout cfg sched (fun k ↦ gradient (f k)) (t + 1)
            (HgmState.init θ₀)).params -
          (hgmScheduledRollout cfg sched (fun k ↦ gradient (f k)) t
            (HgmState.init θ₀)).params‖ ^ 2 := by
  let cfg : HgmParams :=
    { lr := 1, beta1 := 1 / 4, beta2 := 1 / 2, gamma := -2, betaS := 1 / 2, eps := 1 / 10 }
  let sched : ℕ → ℝ := fun _ ↦ 1
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) c
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ L x
  have hcfg : cfg.IsAdmissible := by
    rw [HgmParams.isAdmissible_iff]
    norm_num [cfg]
  have hgrad : ∀ t x, gradient (f t) x = c := fun t x ↦ by
    have hfderiv : HasFDerivAt (f t) L x := L.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient
  have hnorm_c : ‖c‖ ≤ (2 : ℝ) := by
    have hsq : ‖c‖ ^ 2 = 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, c]
      norm_num
    nlinarith [norm_nonneg c]
  have hnorm_inf_c : ‖c.ofLp‖ ≤ (1 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp [c]
  refine ⟨cfg, sched, 2, 1, f, 0, 1, hcfg, by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], le_rfl, by norm_num, by norm_num,
    fun t ↦ ⟨L.toLinearMap.convexOn convex_univ, L.differentiable, fun x ↦
      ⟨by rw [hgrad t x]; exact hnorm_c, by rw [hgrad t x]; exact hnorm_inf_c⟩⟩, ?_⟩
  have hexp_le : Real.exp (2 * cfg.gamma) ≤ 1 / 16 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hneg : 2 * cfg.gamma = -(4 : ℝ) := by norm_num [cfg]
    rw [hneg, Real.exp_neg]
    have hinv : (Real.exp 4)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
    linarith
  have hlhs_eq :
      cfg.lr ^ 2 * Real.exp (2 * cfg.gamma) * (2 : ℝ) /
          ((1 - cfg.beta1) ^ 2 * (1 - cfg.beta1 ^ 2 / cfg.beta2)) *
        (∑ t ∈ Finset.range 1, ((t : ℝ) + 1) * (sched (t + 1)) ^ 2) =
      (256 / 63 : ℝ) * Real.exp (2 * cfg.gamma) := by
    rw [Finset.sum_range_one]
    have hlr : cfg.lr = 1 := rfl
    have hb1 : cfg.beta1 = 1 / 4 := rfl
    have hb2 : cfg.beta2 = 1 / 2 := rfl
    have hs : sched (0 + 1) = 1 := rfl
    rw [hlr, hb1, hb2, hs]
    norm_num
    ring
  have hrhs_eq :
      ∑ t ∈ Finset.range 1,
          ‖(hgmScheduledRollout cfg sched (fun k ↦ gradient (f k)) (t + 1)
              (HgmState.init 0)).params -
            (hgmScheduledRollout cfg sched (fun k ↦ gradient (f k)) t
              (HgmState.init 0)).params‖ ^ 2 = 200 / 121 := by
    rw [Finset.sum_range_one]
    have hcoord : ∀ i : Fin 2,
        (hgmScheduledRollout cfg sched (fun k ↦ gradient (f k)) 1 (HgmState.init 0)).params i -
          (hgmScheduledRollout cfg sched (fun k ↦ gradient (f k)) 0 (HgmState.init 0)).params i =
        -(10 / 11 : ℝ) := by
      intro i
      have hci : c i = 1 := by fin_cases i <;> rfl
      simp only [hgmScheduledRollout_succ, hgmScheduledRollout_zero, hgmScheduledStep_def,
        HgmState.init_step, HgmState.init_params, HgmState.init_firstMoment,
        HgmState.init_secondMoment, HgmState.init_hindsight, hgmStep_params_apply, PiLp.zero_apply,
        Pi.zero_apply, hgmCosineSim_zero_right, hgmSmoothSignal_self, hgmEffectiveLr_zero_signal,
        hgrad, hci, sched]
      have hlr : cfg.lr = 1 := rfl
      have hb1 : cfg.beta1 = 1 / 4 := rfl
      have hb2 : cfg.beta2 = 1 / 2 := rfl
      have heps : cfg.eps = 1 / 10 := rfl
      rw [hlr, hb1, hb2, heps]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
      hcoord 0, hcoord 1]
    norm_num
  linarith

/-- Divergence of the reciprocal-schedule weight sum `∑_{t=0}^{T-1} (t + 1) * (1 / (t + 1))^2`
to `Filter.atTop`, refuting the remark in Appendix A Theorem A.5 (`main.tex` line 665) that this
sum converges to a finite constant as `T → ∞`. -/
theorem tendsto_harmonic_schedule_sum_atTop :
    Filter.Tendsto
      (fun T : ℕ ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / ((t : ℝ) + 1)) ^ 2)
      Filter.atTop Filter.atTop := by
  have hfun :
      (fun T : ℕ ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / ((t : ℝ) + 1)) ^ 2) =
        fun T : ℕ ↦ ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) := by
    funext T
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    field_simp [ht.ne']
  rw [hfun]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Non-convergence of the reciprocal-schedule weight sum `∑_{t=0}^{T-1} (t + 1) * (1 / (t + 1))^2`
to any finite real limit `L` as `T → ∞`, refuting the remark in Appendix A Theorem A.5
(`main.tex` line 665). -/
theorem not_converges_harmonic_schedule_sum :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun T : ℕ ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (1 / ((t : ℝ) + 1)) ^ 2)
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_harmonic_schedule_sum_atTop L hL

end Papers.arxiv_2506_22479
