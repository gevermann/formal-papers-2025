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
public import Papers.arxiv_2506_22479.PathBound

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Convex.Differentiability

/-!
# Online Convex Regret Bounds and Average-Regret Convergence for HGM

Formalization in Lean with standard axioms of the decaying-momentum, inverse-square-root-stepsize
Hindsight-Guided Momentum (HGM) dynamics, repaired data-dependent and `O(√T)` online convex
regret bounds, `O(1 / √T)` average-regret convergence, and counterexamples to the unhomogenized
printed regret display from Section 5 (Theorem 5.1, Corollary 5.2) and Appendix A (Theorem A.6) of
Krisanu Sarkar, *"Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning
Rates"*, `arXiv:2506.22479v1`.

## Main declarations

- **Decaying-momentum HGM transitions and rollouts**: `hgmDecayingStep`, `hgmDecayingStep_def`,
  `hgmDecayingStep_step`, `hgmDecayingStep_firstMoment`, `hgmDecayingStep_firstMoment_apply`,
  `hgmDecayingStep_secondMoment`, `hgmDecayingStep_hindsight`, `hgmDecayingStep_params_eq_hat`,
  `hgmDecayingRollout`, `hgmDecayingRollout_zero`, `hgmDecayingRollout_succ`,
  `hgmDecayingRollout_step`, `hgmDecayingRollout_add`,
  `abs_hgmDecayingRollout_init_hindsight_le_one`,
  `hgmDecayingRollout_init_firstMoment_eq_emaDecayingFirstMoment`,
  `hgmDecayingRollout_init_secondMoment_eq_emaSecondMoment`,
  `hgmFirstMomentHat_decayingRollout_init_eq_emaDecayingFirstMomentHat`,
  `hgmSecondMomentHat_decayingRollout_init_eq_emaSecondMomentHat`.
- **Single-step regret decomposition & inverse step-size weights**: `hgmInvStepWeight`,
  `hgmInvStepWeight_def`, `hgmInvStepWeight_nonneg`, `hgmInvStepWeight_le_of_bdd`,
  `hgmDecayingRollout_coord_grad_inner_eq`.
- **Repaired HGM online regret and average-regret convergence theorems**:
  `hgmDecaying_regret_le_of_mono`, `hgmDecaying_regret_le_sqrt_horizon`,
  `hgmDecaying_avgRegret_le_div_sqrt`, `hgmDecaying_avgRegret_eventually_lt`.
- **Statement discrepancy witnesses**: `exists_counterexample_regret_bound`,
  `exists_counterexample_moment_ratio_cond`.

## Source correspondence

Anchored to compiled `main.tex` (`arXiv:2506.22479v1`):
- Section 5 (lines 174–193) and Appendix A Theorem A.6 (lines 671–773): decaying momentum
  `β_{1,t} = β₁ λ^{t-1}`, inverse-square-root stepsize `α_t = α / √t`, hindsight modulation
  `η_t = α_t exp(γ s_t)`, single-step coordinate decomposition
  `hgmDecayingRollout_coord_grad_inner_eq`, and repaired regret bounds
  `hgmDecaying_regret_le_of_mono` and `hgmDecaying_regret_le_sqrt_horizon`.
- Section 5 Corollary 5.2 (lines 199–205): `O(1 / √T)` average-regret bound
  `hgmDecaying_avgRegret_le_div_sqrt` and asymptotic no-regret convergence
  `hgmDecaying_avgRegret_eventually_lt`.

## Formalization Notes

Statement discrepancies in Section 5 (Theorem 5.1) and Appendix A (Theorem A.6) documented and
resolved here (see also `README.md#formalization-notes`):
1. **Regret upper bound scaling, missing `α` factor, and step-size monotonicity (lines 185–190,
   687–691)**: the printed regret bound omits the learning-rate factor `α` in its second term,
   inherits the degree-`2` `G_∞ ‖g_{1:T,i}‖_2` scaling from Lemmas A.3–A.4, states diameter
   bounds only among `{θ_1, ..., θ_T}` rather than relative to the comparator `θ*`, and assumes
   monotonicity of modulated inverse step sizes without stating it. At `T = 1` on a smooth `1`-D
   linear loss (`exists_counterexample_regret_bound`), the printed bound is strictly smaller than
   `R(1)`. Both `hgmDecaying_regret_le_of_mono` and `hgmDecaying_regret_le_sqrt_horizon` restore
   the exact constants and hypotheses.
2. **Decay-ratio condition typo (lines 176 and 681)**: `γ = √(1 - β₁^2) / √(1 - β₂) < 1` is
   equivalent to `β₂ < β₁^2` (`1 < β₁^2 / β₂`), inverting the condition `β₁^2 / β₂ < 1` used in
   Lemma A.4 and Theorem A.5 (`exists_counterexample_moment_ratio_cond`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22479

open Optimization

/-! ### Decaying-momentum, `1 / √t`-scheduled HGM transitions and rollouts -/

/-- Single HGM step with inverse-square-root base stepsize `α_t = cfg.lr / √(st.step + 1)` and
geometrically decaying momentum `β_{1,t} = cfg.beta1 * lam ^ st.step`. -/
noncomputable def hgmDecayingStep (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) : HgmState d :=
  let t := st.step + 1
  let β1t := cfg.beta1 * lam ^ st.step
  let m : EuclideanSpace ℝ (Fin d) := β1t • st.firstMoment + (1 - β1t) • g
  let v : Fin d → ℝ := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
  let mHat : Fin d → ℝ := fun i ↦ m i / (1 - cfg.beta1 ^ t)
  let vHat : Fin d → ℝ := fun i ↦ v i / (1 - cfg.beta2 ^ t)
  let c : ℝ := hgmCosineSim g st.firstMoment cfg.eps
  let s : ℝ := hgmSmoothSignal cfg.betaS st.hindsight c
  let η : ℝ := hgmEffectiveLr (cfg.lr / Real.sqrt (t : ℝ)) cfg.gamma s
  { step := t
    params := WithLp.toLp 2 (fun i ↦
      st.params i - η * (mHat i / (Real.sqrt (vHat i) + cfg.eps)))
    firstMoment := m
    secondMoment := v
    hindsight := s }

/-- Definitional unfolding of `hgmDecayingStep`. -/
theorem hgmDecayingStep_def (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    hgmDecayingStep cfg lam st g =
      { step := st.step + 1
        params := WithLp.toLp 2 (fun i ↦ st.params i -
          hgmEffectiveLr (cfg.lr / Real.sqrt ((st.step + 1 : ℕ) : ℝ)) cfg.gamma
            (hgmSmoothSignal cfg.betaS st.hindsight
              (hgmCosineSim g st.firstMoment cfg.eps)) *
            ((((cfg.beta1 * lam ^ st.step) • st.firstMoment +
                (1 - cfg.beta1 * lam ^ st.step) • g) i /
                (1 - cfg.beta1 ^ (st.step + 1))) /
              (Real.sqrt ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
                (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)))
        firstMoment :=
          (cfg.beta1 * lam ^ st.step) • st.firstMoment + (1 - cfg.beta1 * lam ^ st.step) • g
        secondMoment := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
        hindsight := hgmSmoothSignal cfg.betaS st.hindsight
          (hgmCosineSim g st.firstMoment cfg.eps) } := rfl

@[simp, grind =]
theorem hgmDecayingStep_step (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmDecayingStep cfg lam st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem hgmDecayingStep_firstMoment (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmDecayingStep cfg lam st g).firstMoment =
      (cfg.beta1 * lam ^ st.step) • st.firstMoment + (1 - cfg.beta1 * lam ^ st.step) • g := rfl

/-- Coordinatewise evaluation of `(hgmDecayingStep cfg lam st g).firstMoment`. -/
theorem hgmDecayingStep_firstMoment_apply (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmDecayingStep cfg lam st g).firstMoment i =
      (cfg.beta1 * lam ^ st.step) * st.firstMoment i + (1 - cfg.beta1 * lam ^ st.step) * g i :=
  rfl

@[simp, grind =]
theorem hgmDecayingStep_secondMoment (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmDecayingStep cfg lam st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 := rfl

@[simp, grind =]
theorem hgmDecayingStep_hindsight (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmDecayingStep cfg lam st g).hindsight =
      hgmSmoothSignal cfg.betaS st.hindsight (hgmCosineSim g st.firstMoment cfg.eps) := rfl

/-- Coordinatewise parameter update of `hgmDecayingStep` in terms of `hgmEffectiveLr`,
`hgmFirstMomentHat`, and `hgmSecondMomentHat` of the post-step state. -/
theorem hgmDecayingStep_params_eq_hat (cfg : HgmParams) (lam : ℝ) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmDecayingStep cfg lam st g).params i = st.params i -
      hgmEffectiveLr (cfg.lr / Real.sqrt ((st.step + 1 : ℕ) : ℝ)) cfg.gamma
        (hgmDecayingStep cfg lam st g).hindsight *
        (hgmFirstMomentHat cfg (hgmDecayingStep cfg lam st g) i /
          (Real.sqrt (hgmSecondMomentHat cfg (hgmDecayingStep cfg lam st g) i) + cfg.eps)) := rfl

/-- `n`-step decaying-momentum HGM rollout under a time-varying gradient oracle
`grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hgmDecayingRollout (cfg : HgmParams) (lam : ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → HgmState d → HgmState d
  | 0, st => st
  | n + 1, st =>
    let s := hgmDecayingRollout cfg lam grad n st
    hgmDecayingStep cfg lam s (grad s.step s.params)

section DecayingRolloutAPI

variable (cfg : HgmParams) (lam : ℝ) {d : ℕ}
  (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem hgmDecayingRollout_zero (st : HgmState d) :
    hgmDecayingRollout cfg lam grad 0 st = st := rfl

@[simp, grind =]
theorem hgmDecayingRollout_succ (n : ℕ) (st : HgmState d) :
    hgmDecayingRollout cfg lam grad (n + 1) st =
      hgmDecayingStep cfg lam (hgmDecayingRollout cfg lam grad n st)
        (grad (hgmDecayingRollout cfg lam grad n st).step
          (hgmDecayingRollout cfg lam grad n st).params) := rfl

@[simp, grind =]
theorem hgmDecayingRollout_step (n : ℕ) (st : HgmState d) :
    (hgmDecayingRollout cfg lam grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [hgmDecayingRollout_succ, hgmDecayingStep_step, ih]; omega

/-- Semigroup composition law for `hgmDecayingRollout`. -/
theorem hgmDecayingRollout_add (m n : ℕ) (st : HgmState d) :
    hgmDecayingRollout cfg lam grad (m + n) st =
      hgmDecayingRollout cfg lam grad n (hgmDecayingRollout cfg lam grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, hgmDecayingRollout_succ, hgmDecayingRollout_succ, ih]

end DecayingRolloutAPI

/-- Every `hgmDecayingRollout` iterate starting from `HgmState.init θ₀` satisfies `|s_n| ≤ 1` when
`β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmDecayingRollout_init_hindsight_le_one (cfg : HgmParams) (lam : ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1)
    (heps : 0 ≤ cfg.eps) :
    |(hgmDecayingRollout cfg lam grad n (HgmState.init θ₀)).hindsight| ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hgmDecayingRollout_succ, hgmDecayingStep_hindsight]
    exact abs_hgmSmoothSignal_le_one hβ0 hβ1 ih (abs_hgmCosineSim_le_one _ _ heps)

/-- Coordinatewise bridge identifying the `firstMoment` field of `hgmDecayingRollout` from
`HgmState.init θ₀` with `emaDecayingFirstMoment`. -/
theorem hgmDecayingRollout_init_firstMoment_eq_emaDecayingFirstMoment (cfg : HgmParams) (lam : ℝ)
    {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    (hgmDecayingRollout cfg lam grad n (HgmState.init θ₀)).firstMoment i =
      emaDecayingFirstMoment cfg.beta1 lam
        (fun k ↦ grad k (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hgmDecayingRollout_succ, hgmDecayingStep_firstMoment_apply, hgmDecayingRollout_step,
      HgmState.init_step, Nat.zero_add, ih, emaDecayingFirstMoment_succ]

/-- Coordinatewise bridge identifying the `secondMoment` field of `hgmDecayingRollout` from
`HgmState.init θ₀` with `emaSecondMoment`. -/
theorem hgmDecayingRollout_init_secondMoment_eq_emaSecondMoment (cfg : HgmParams) (lam : ℝ)
    {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    (hgmDecayingRollout cfg lam grad n (HgmState.init θ₀)).secondMoment i =
      emaSecondMoment cfg.beta2
        (fun k ↦ grad k (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hgmDecayingRollout_succ, hgmDecayingStep_secondMoment, hgmDecayingRollout_step,
      HgmState.init_step, Nat.zero_add, ih, emaSecondMoment_succ]

/-- Coordinatewise bridge identifying `hgmFirstMomentHat` along `hgmDecayingRollout` from
`HgmState.init θ₀` with `emaDecayingFirstMomentHat`. -/
theorem hgmFirstMomentHat_decayingRollout_init_eq_emaDecayingFirstMomentHat (cfg : HgmParams)
    (lam : ℝ) {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    hgmFirstMomentHat cfg (hgmDecayingRollout cfg lam grad n (HgmState.init θ₀)) i =
      emaDecayingFirstMomentHat cfg.beta1 lam
        (fun k ↦ grad k (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i) n := by
  rw [hgmFirstMomentHat_def, hgmDecayingRollout_step, HgmState.init_step, Nat.zero_add,
    hgmDecayingRollout_init_firstMoment_eq_emaDecayingFirstMoment, emaDecayingFirstMomentHat_def]

/-- Coordinatewise bridge identifying `hgmSecondMomentHat` along `hgmDecayingRollout` from
`HgmState.init θ₀` with `emaSecondMomentHat`. -/
theorem hgmSecondMomentHat_decayingRollout_init_eq_emaSecondMomentHat (cfg : HgmParams)
    (lam : ℝ) {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℕ) :
    hgmSecondMomentHat cfg (hgmDecayingRollout cfg lam grad n (HgmState.init θ₀)) i =
      emaSecondMomentHat cfg.beta2
        (fun k ↦ grad k (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i) n := by
  rw [hgmSecondMomentHat_def, hgmDecayingRollout_step, HgmState.init_step, Nat.zero_add,
    hgmDecayingRollout_init_secondMoment_eq_emaSecondMoment, emaSecondMomentHat_def]

/-! ### Modulated inverse step-size weights and single-step coordinate regret identity -/

/-- Effective inverse step-size weight
`((1 - β₁^{t+1}) / (1 - β₁ λ^t)) * ((√v̂_{t+1,i} + ε) / (2 η_t))` governing the telescoping
squared-distance term in the online convex regret decomposition for `hgmDecayingRollout`. -/
noncomputable def hgmInvStepWeight (cfg : HgmParams) (lam : ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) : ℝ :=
  let stNext := hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)
  let η := hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight
  ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
    ((Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps) / (2 * η))

/-- Definitional unfolding of `hgmInvStepWeight`. -/
theorem hgmInvStepWeight_def (cfg : HgmParams) (lam : ℝ) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    hgmInvStepWeight cfg lam grad θ₀ t i =
      ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
        ((Real.sqrt (hgmSecondMomentHat cfg
            (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)) i) + cfg.eps) /
          (2 * hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma
            (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)).hindsight)) := rfl

/-- Nonnegativity of `hgmInvStepWeight` for admissible `cfg` and `lam ∈ [0, 1]`. -/
theorem hgmInvStepWeight_nonneg {cfg : HgmParams} {lam : ℝ} (hcfg : cfg.IsAdmissible)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    0 ≤ hgmInvStepWeight cfg lam grad θ₀ t i := by
  rw [hgmInvStepWeight_def]
  have h1 : 0 ≤ 1 - cfg.beta1 ^ (t + 1) :=
    sub_nonneg.mpr (pow_le_one₀ hcfg.beta1_nonneg hcfg.beta1_lt_one.le)
  have hβ1t : cfg.beta1 * lam ^ t < 1 := by
    have : cfg.beta1 * lam ^ t ≤ cfg.beta1 := by
      nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1]
    linarith [hcfg.beta1_lt_one]
  have h2 : 0 < 1 - cfg.beta1 * lam ^ t := sub_pos.mpr hβ1t
  have hη : 0 < hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma
      (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)).hindsight :=
    hgmEffectiveLr_pos (div_pos hcfg.lr_pos (Real.sqrt_pos.mpr (by positivity)))
  have hnum : 0 ≤ Real.sqrt (hgmSecondMomentHat cfg
      (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)) i) + cfg.eps :=
    (sqrt_hgmSecondMomentHat_add_eps_pos cfg _ i hcfg.eps_pos).le
  exact mul_nonneg (div_nonneg h1 h2.le) (div_nonneg hnum (by positivity))

private lemma emaSecondMomentHat_le_sq_of_bdd {β2 GInf : ℝ} (hβ2_0 : 0 ≤ β2) (hβ2_1 : β2 < 1)
    (hG : 0 ≤ GInf) (g : ℕ → ℝ) (n : ℕ) (hbdd : ∀ k < n, |g k| ≤ GInf) :
    emaSecondMomentHat β2 g n ≤ GInf ^ 2 := by
  cases n with
  | zero =>
    rw [emaSecondMomentHat_zero]
    exact sq_nonneg GInf
  | succ m =>
    have hden : 0 < 1 - β2 ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero m))
    have h1β2 : 0 < 1 - β2 := sub_pos.mpr hβ2_1
    have hsum_geom : (1 - β2) * ∑ k ∈ Finset.range (m + 1), β2 ^ (m - k) = 1 - β2 ^ (m + 1) := by
      have href : ∑ k ∈ Finset.range (m + 1), β2 ^ (m - k) =
          ∑ j ∈ Finset.range (m + 1), β2 ^ j := by
        simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j ↦ β2 ^ j) (m + 1)
      rw [href]
      induction (m + 1) with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hv_le : emaSecondMoment β2 g (m + 1) ≤ (1 - β2 ^ (m + 1)) * GInf ^ 2 := by
      rw [emaSecondMoment_eq_sum]
      simp only [Nat.add_sub_cancel]
      calc (1 - β2) * ∑ k ∈ Finset.range (m + 1), β2 ^ (m - k) * (g k) ^ 2
          ≤ (1 - β2) * ∑ k ∈ Finset.range (m + 1), β2 ^ (m - k) * GInf ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) h1β2.le
            have hgk := hbdd k (Finset.mem_range.mp hk)
            have hsq : (g k) ^ 2 ≤ GInf ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hG])
            exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hβ2_0 _)
        _ = ((1 - β2) * ∑ k ∈ Finset.range (m + 1), β2 ^ (m - k)) * GInf ^ 2 := by
            rw [← Finset.sum_mul, mul_assoc]
        _ = (1 - β2 ^ (m + 1)) * GInf ^ 2 := by rw [hsum_geom]
    rw [emaSecondMomentHat_def, div_le_iff₀ hden]
    linarith

/-- Envelope upper bound on `hgmInvStepWeight cfg lam grad θ₀ t i` when coordinate gradients up to
step `t` are bounded by `GInf`. -/
theorem hgmInvStepWeight_le_of_bdd {cfg : HgmParams} {lam GInf : ℝ} (hcfg : cfg.IsAdmissible)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hG : 0 ≤ GInf) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d)
    (hbdd : ∀ k ≤ t,
      |grad k (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i| ≤ GInf) :
    hgmInvStepWeight cfg lam grad θ₀ t i ≤
      Real.exp |cfg.gamma| * (GInf + cfg.eps) * Real.sqrt ((t : ℝ) + 1) /
        (2 * cfg.lr * (1 - cfg.beta1)) := by
  rw [hgmInvStepWeight_def]
  set stNext := hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)
  have h1β1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have hβ1t_lt : cfg.beta1 * lam ^ t < 1 := by
    have : cfg.beta1 * lam ^ t ≤ cfg.beta1 := by
      nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1]
    linarith [hcfg.beta1_lt_one]
  have hden_β : 0 < 1 - cfg.beta1 * lam ^ t := sub_pos.mpr hβ1t_lt
  have hratio_β : (1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t) ≤ 1 / (1 - cfg.beta1) := by
    have hnum_le : 1 - cfg.beta1 ^ (t + 1) ≤ 1 := by
      linarith [pow_nonneg hcfg.beta1_nonneg (t + 1)]
    have hden_ge : 1 - cfg.beta1 ≤ 1 - cfg.beta1 * lam ^ t := by
      nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1]
    exact div_le_div₀ zero_le_one hnum_le h1β1 hden_ge
  have hv_le : hgmSecondMomentHat cfg stNext i ≤ GInf ^ 2 := by
    rw [hgmSecondMomentHat_decayingRollout_init_eq_emaSecondMomentHat]
    exact emaSecondMomentHat_le_sq_of_bdd hcfg.beta2_nonneg hcfg.beta2_lt_one hG _ (t + 1)
      fun k hk ↦ hbdd k (Nat.lt_succ_iff.mp hk)
  have hsqrt_v : Real.sqrt (hgmSecondMomentHat cfg stNext i) ≤ GInf := by
    calc Real.sqrt (hgmSecondMomentHat cfg stNext i)
        ≤ Real.sqrt (GInf ^ 2) := Real.sqrt_le_sqrt hv_le
      _ = GInf := Real.sqrt_sq hG
  have hs_le : |stNext.hindsight| ≤ 1 :=
    abs_hgmDecayingRollout_init_hindsight_le_one cfg lam grad (t + 1) θ₀
      hcfg.betaS_nonneg hcfg.betaS_lt_one.le hcfg.eps_pos.le
  have hlr_pos : 0 < cfg.lr := hcfg.lr_pos
  have heps_nn : 0 ≤ cfg.eps := hcfg.eps_pos.le
  have hlr_t_nn : 0 ≤ cfg.lr / Real.sqrt ((t : ℝ) + 1) :=
    div_nonneg hlr_pos.le (Real.sqrt_nonneg _)
  have hη_ge : (cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp (-|cfg.gamma|) ≤
      hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight :=
    hgmEffectiveLr_ge_of_abs_le_one hlr_t_nn hs_le
  have hη_pos : 0 < hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight :=
    hgmEffectiveLr_pos (div_pos hlr_pos (Real.sqrt_pos.mpr (by positivity)))
  have hη_lb_pos : 0 < (cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp (-|cfg.gamma|) :=
    mul_pos (div_pos hlr_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hfrac_le :
      (Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps) /
          (2 * hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight) ≤
        (GInf + cfg.eps) /
          (2 * ((cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp (-|cfg.gamma|))) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hprod :
      ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
          ((Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps) /
            (2 * hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight)) ≤
        (1 / (1 - cfg.beta1)) *
          ((GInf + cfg.eps) /
            (2 * ((cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp (-|cfg.gamma|)))) := by
    exact mul_le_mul hratio_β hfrac_le (div_nonneg (by positivity) (by positivity)) (by positivity)
  refine hprod.trans_eq ?_
  have hs_ne : Real.sqrt ((t : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [h1β1.ne', hlr_pos.ne', hs_ne]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero |cfg.gamma|]

/-- Exact single-step coordinate identity decomposing `g_t i * (θ_t i - θStar i)` along
`hgmDecayingRollout` into a telescoping squared-distance difference, a squared normalized-moment
term, and a decaying-momentum remainder. -/
theorem hgmDecayingRollout_coord_grad_inner_eq {cfg : HgmParams} {lam : ℝ}
    (hcfg : cfg.IsAdmissible) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    let st := hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)
    let stNext := hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)
    let η := hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight
    grad t st.params i * (st.params i - θStar i) =
      hgmInvStepWeight cfg lam grad θ₀ t i *
          ((st.params i - θStar i) ^ 2 - (stNext.params i - θStar i) ^ 2) +
        ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
          (η / (2 * (Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps))) *
          (hgmFirstMomentHat cfg stNext i) ^ 2 -
        ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
          st.firstMoment i * (st.params i - θStar i) := by
  dsimp only
  set st := hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)
  set stNext := hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)
  set η := hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight
  have hst_step : st.step = t := by simp [st]
  have hnext_eq : stNext = hgmDecayingStep cfg lam st (grad t st.params) := by
    simp [stNext, st, hgmDecayingRollout_succ]
  have hparams : stNext.params i = st.params i -
      η * (hgmFirstMomentHat cfg stNext i /
        (Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps)) := by
    rw [hnext_eq, hgmDecayingStep_params_eq_hat]
    simp only [hst_step, η, hnext_eq, Nat.cast_add_one]
  have hη_pos : 0 < η :=
    hgmEffectiveLr_pos (div_pos hcfg.lr_pos (Real.sqrt_pos.mpr (by positivity)))
  have hden_v_pos : 0 < Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps :=
    sqrt_hgmSecondMomentHat_add_eps_pos cfg stNext i hcfg.eps_pos
  have hsq_id :
      hgmFirstMomentHat cfg stNext i * (st.params i - θStar i) =
        ((Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps) / (2 * η)) *
            ((st.params i - θStar i) ^ 2 - (stNext.params i - θStar i) ^ 2) +
          (η / (2 * (Real.sqrt (hgmSecondMomentHat cfg stNext i) + cfg.eps))) *
            (hgmFirstMomentHat cfg stNext i) ^ 2 := by
    rw [hparams]
    field_simp [hη_pos.ne', hden_v_pos.ne']
    ring
  have hβ1t_lt : cfg.beta1 * lam ^ t < 1 := by
    have : cfg.beta1 * lam ^ t ≤ cfg.beta1 := by
      nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1]
    linarith [hcfg.beta1_lt_one]
  have h1β1t_ne : 1 - cfg.beta1 * lam ^ t ≠ 0 := (sub_pos.mpr hβ1t_lt).ne'
  have hm_rec :
      (1 - cfg.beta1 ^ (t + 1)) * hgmFirstMomentHat cfg stNext i =
        (cfg.beta1 * lam ^ t) * st.firstMoment i +
          (1 - cfg.beta1 * lam ^ t) * grad t st.params i := by
    have hstNext_step : stNext.step = t + 1 := by simp [stNext]
    have hden1_ne : 1 - cfg.beta1 ^ (t + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hcfg.beta1_nonneg hcfg.beta1_lt_one (Nat.succ_ne_zero t))).ne'
    rw [hgmFirstMomentHat_def, hstNext_step, mul_div_cancel₀ _ hden1_ne, hnext_eq,
      hgmDecayingStep_firstMoment_apply, hst_step]
  have hg_rel :
      grad t st.params i * (st.params i - θStar i) =
        ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
            (hgmFirstMomentHat cfg stNext i * (st.params i - θStar i)) -
          ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
            st.firstMoment i * (st.params i - θStar i) := by
    have h1 :
        grad t st.params i =
          ((1 - cfg.beta1 ^ (t + 1)) * hgmFirstMomentHat cfg stNext i -
            (cfg.beta1 * lam ^ t) * st.firstMoment i) / (1 - cfg.beta1 * lam ^ t) := by
      rw [eq_div_iff h1β1t_ne]
      linarith
    rw [h1]
    field_simp [h1β1t_ne]
  rw [hg_rel, hsq_id, hgmInvStepWeight_def]
  dsimp only [stNext, η]
  ring

/-! ### Repaired HGM online regret bounds and average-regret convergence -/

private lemma hgmDecaying_coord_regret_summand_le {cfg : HgmParams} {lam DInf GInf : ℝ}
    (hcfg : cfg.IsAdmissible) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ DInf) (hG : 0 ≤ GInf)
    (hβ2_pos : 0 < cfg.beta2)
    {d : ℕ} (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) (i : Fin d)
    (hbdd_g : ∀ t < T,
      |grad t (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params i| ≤ GInf)
    (hbdd_θ : ∀ t ≤ T,
      |(hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params i - θStar i| ≤ DInf)
    (hmono : ∀ t < T - 1,
      hgmInvStepWeight cfg lam grad θ₀ t i ≤ hgmInvStepWeight cfg lam grad θ₀ (t + 1) i) :
    ∑ t ∈ Finset.range T,
        grad t (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params i *
          ((hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params i - θStar i) ≤
      Real.exp |cfg.gamma| *
        (DInf ^ 2 * Real.sqrt (T : ℝ) * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
          (cfg.lr / (2 * (1 - cfg.beta1))) *
            ∑ t ∈ Finset.range T,
              (emaDecayingFirstMomentHat cfg.beta1 lam
                  (fun k ↦ grad k
                    (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i) (t + 1)) ^ 2 /
                Real.sqrt (((t : ℝ) + 1) *
                  emaSecondMomentHat cfg.beta2
                    (fun k ↦ grad k
                      (hgmDecayingRollout cfg lam grad k (HgmState.init θ₀)).params i) (t + 1)) +
          cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  let θSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params
  let gCoord : ℕ → ℝ := fun k ↦ grad k (θSeq k) i
  have h1β1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hM_ge_one : 1 ≤ Real.exp |cfg.gamma| := Real.one_le_exp (abs_nonneg _)
  have hdecomp :
      ∑ t ∈ Finset.range (m + 1), grad t (θSeq t) i * (θSeq t i - θStar i) =
        (∑ t ∈ Finset.range (m + 1),
            hgmInvStepWeight cfg lam grad θ₀ t i *
              ((θSeq t i - θStar i) ^ 2 - (θSeq (t + 1) i - θStar i) ^ 2)) +
          (∑ t ∈ Finset.range (m + 1),
            ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
              (hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma
                  (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)).hindsight /
                (2 * (Real.sqrt (hgmSecondMomentHat cfg
                  (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)) i) + cfg.eps))) *
              (hgmFirstMomentHat cfg
                (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)) i) ^ 2) -
          (∑ t ∈ Finset.range (m + 1),
            ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
              (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
              (θSeq t i - θStar i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact hgmDecayingRollout_coord_grad_inner_eq hcfg hlam0 hlam1.le grad θ₀ θStar t i
  have hterm1 :
      ∑ t ∈ Finset.range (m + 1),
          hgmInvStepWeight cfg lam grad θ₀ t i *
            ((θSeq t i - θStar i) ^ 2 - (θSeq (t + 1) i - θStar i) ^ 2) ≤
        Real.exp |cfg.gamma| *
          (DInf ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (GInf + cfg.eps) /
            (2 * cfg.lr * (1 - cfg.beta1))) := by
    have htel := sum_mul_sub_le_mul_of_bdd
      (A := fun t ↦ hgmInvStepWeight cfg lam grad θ₀ t i)
      (B := fun t ↦ (θSeq t i - θStar i) ^ 2)
      (n := m) (M := DInf ^ 2)
      (hgmInvStepWeight_nonneg hcfg hlam0 hlam1.le grad θ₀ 0 i)
      (fun t ht ↦ hmono t (by omega))
      (sq_nonneg _)
      fun t ht ↦ sq_le_sq.mpr (by
        rw [abs_of_nonneg hD]
        exact hbdd_θ t (by omega))
    refine htel.trans ?_
    have hw_le := hgmInvStepWeight_le_of_bdd hcfg hlam0 hlam1.le hG grad θ₀ m i
      fun k hk ↦ hbdd_g k (by omega)
    have hmul := mul_le_mul_of_nonneg_right hw_le (sq_nonneg DInf)
    refine hmul.trans_eq ?_
    rw [Nat.cast_add_one]
    ring
  have hterm2 :
      ∑ t ∈ Finset.range (m + 1),
          ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
            (hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma
                (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)).hindsight /
              (2 * (Real.sqrt (hgmSecondMomentHat cfg
                (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)) i) + cfg.eps))) *
            (hgmFirstMomentHat cfg
              (hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)) i) ^ 2 ≤
        Real.exp |cfg.gamma| * ((cfg.lr / (2 * (1 - cfg.beta1))) *
          ∑ t ∈ Finset.range (m + 1),
            (emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
              Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat cfg.beta2 gCoord (t + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    set stNext := hgmDecayingRollout cfg lam grad (t + 1) (HgmState.init θ₀)
    have hratio_β :
        (1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t) ≤ 1 / (1 - cfg.beta1) := by
      have hnum_le : 1 - cfg.beta1 ^ (t + 1) ≤ 1 := by
        linarith [pow_nonneg hcfg.beta1_nonneg (t + 1)]
      have hden_ge : 1 - cfg.beta1 ≤ 1 - cfg.beta1 * lam ^ t := by
        nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1.le]
      exact div_le_div₀ zero_le_one hnum_le h1β1 hden_ge
    have hratio_β_nn : 0 ≤ (1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t) := by
      have hnum_nn : 0 ≤ 1 - cfg.beta1 ^ (t + 1) :=
        sub_nonneg.mpr (pow_le_one₀ hcfg.beta1_nonneg hcfg.beta1_lt_one.le)
      have hden_pos : 0 < 1 - cfg.beta1 * lam ^ t := by
        have : cfg.beta1 * lam ^ t ≤ cfg.beta1 := by
          nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1.le]
        linarith [hcfg.beta1_lt_one]
      exact div_nonneg hnum_nn hden_pos.le
    have hs_le : |stNext.hindsight| ≤ 1 :=
      abs_hgmDecayingRollout_init_hindsight_le_one cfg lam grad (t + 1) θ₀
        hcfg.betaS_nonneg hcfg.betaS_lt_one.le hcfg.eps_pos.le
    have hη_le :
        hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight ≤
          (cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp |cfg.gamma| :=
      hgmEffectiveLr_le_of_abs_le_one
        (div_nonneg hcfg.lr_pos.le (Real.sqrt_nonneg _)) hs_le
    have hm_eq : hgmFirstMomentHat cfg stNext i =
        emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1) :=
      hgmFirstMomentHat_decayingRollout_init_eq_emaDecayingFirstMomentHat cfg lam grad θ₀ i (t + 1)
    have hv_eq : hgmSecondMomentHat cfg stNext i = emaSecondMomentHat cfg.beta2 gCoord (t + 1) :=
      hgmSecondMomentHat_decayingRollout_init_eq_emaSecondMomentHat cfg lam grad θ₀ i (t + 1)
    have hstep_sq :
        (emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
            (Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) + cfg.eps) ≤
          (emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
            Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) := by
      have hv_nn : 0 ≤ emaSecondMomentHat cfg.beta2 gCoord (t + 1) :=
        emaSecondMomentHat_nonneg hcfg.beta2_nonneg hcfg.beta2_lt_one gCoord (t + 1)
      rcases hv_nn.eq_or_lt with hv_zero | hv_pos
      · have hden2_pos : 0 < 1 - cfg.beta2 ^ (t + 1) :=
          sub_pos.mpr (pow_lt_one₀ hcfg.beta2_nonneg hcfg.beta2_lt_one (Nat.succ_ne_zero t))
        have h1β2 : 0 < 1 - cfg.beta2 := sub_pos.mpr hcfg.beta2_lt_one
        have hv_raw_zero : emaSecondMoment cfg.beta2 gCoord (t + 1) = 0 := by
          have hdiv := hv_zero.symm
          rw [emaSecondMomentHat_def, div_eq_zero_iff] at hdiv
          exact hdiv.resolve_right hden2_pos.ne'
        have hg_zero : ∀ k ∈ Finset.range (t + 1), gCoord k = 0 := by
          rw [emaSecondMoment_eq_sum, mul_eq_zero] at hv_raw_zero
          have hsum_zero := hv_raw_zero.resolve_left h1β2.ne'
          have hterm_nn : ∀ k ∈ Finset.range (t + 1),
              0 ≤ cfg.beta2 ^ (t + 1 - 1 - k) * (gCoord k) ^ 2 := fun k _ ↦
            mul_nonneg (pow_nonneg hcfg.beta2_nonneg _) (sq_nonneg _)
          have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
          intro k hk
          have hk_zero := hall k hk
          rw [mul_eq_zero] at hk_zero
          exact sq_eq_zero_iff.mp (hk_zero.resolve_left (pow_pos hβ2_pos _).ne')
        have hm_zero : emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1) = 0 := by
          have hm_raw : emaDecayingFirstMoment cfg.beta1 lam gCoord (t + 1) = 0 := by
            have hbound := abs_emaDecayingFirstMoment_le_sum hcfg.beta1_nonneg hcfg.beta1_lt_one
              hlam0 hlam1.le gCoord (t + 1)
            have hsum0 : ∑ k ∈ Finset.range (t + 1),
                cfg.beta1 ^ (t + 1 - 1 - k) * |gCoord k| = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by rw [hg_zero k hk, abs_zero, mul_zero]
            rw [hsum0] at hbound
            exact abs_nonpos_iff.mp hbound
          rw [emaDecayingFirstMomentHat_def, hm_raw, zero_div]
        rw [hm_zero, ← hv_zero]
        simp
      · have hsqrt_pos : 0 < Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) :=
          Real.sqrt_pos.mpr hv_pos
        exact div_le_div_of_nonneg_left (sq_nonneg _) hsqrt_pos (by linarith [hcfg.eps_pos])
    rw [hm_eq, hv_eq]
    have hlr_pos : 0 < cfg.lr := hcfg.lr_pos
    have h1β1t_ne : 1 - cfg.beta1 * lam ^ t ≠ 0 := by
      have : cfg.beta1 * lam ^ t ≤ cfg.beta1 := by
        nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1.le]
      linarith [hcfg.beta1_lt_one]
    have hden_v_pos : 0 < Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) + cfg.eps := by
      have : 0 ≤ Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) := Real.sqrt_nonneg _
      linarith [hcfg.eps_pos]
    have hs_ne : Real.sqrt ((t : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrewrite :
        ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
            (hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight /
              (2 * (Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) + cfg.eps))) *
            (emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 =
          ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
            (hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight / 2) *
            ((emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
              (Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) + cfg.eps)) := by
      field_simp [h1β1t_ne, hden_v_pos.ne', hs_ne]
    rw [hrewrite]
    have hη_nn : 0 ≤ hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight :=
      hgmEffectiveLr_nonneg (div_nonneg hlr_pos.le (Real.sqrt_nonneg _))
    have hrhs12_nn :
        0 ≤ (1 / (1 - cfg.beta1)) *
          (((cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp |cfg.gamma|) / 2) :=
      mul_nonneg (div_nonneg zero_le_one h1β1.le)
        (div_nonneg (mul_nonneg (div_nonneg hlr_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
          zero_le_two)
    calc ((1 - cfg.beta1 ^ (t + 1)) / (1 - cfg.beta1 * lam ^ t)) *
            (hgmEffectiveLr (cfg.lr / Real.sqrt ((t : ℝ) + 1)) cfg.gamma stNext.hindsight / 2) *
            ((emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
              (Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1)) + cfg.eps))
        ≤ (1 / (1 - cfg.beta1)) *
            (((cfg.lr / Real.sqrt ((t : ℝ) + 1)) * Real.exp |cfg.gamma|) / 2) *
            ((emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
              Real.sqrt (emaSecondMomentHat cfg.beta2 gCoord (t + 1))) := by
          refine mul_le_mul ?_ hstep_sq (div_nonneg (sq_nonneg _) hden_v_pos.le) hrhs12_nn
          exact mul_le_mul hratio_β (div_le_div_of_nonneg_right hη_le zero_le_two)
            (div_nonneg hη_nn zero_le_two) (div_nonneg zero_le_one h1β1.le)
      _ = Real.exp |cfg.gamma| * ((cfg.lr / (2 * (1 - cfg.beta1))) *
            ((emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
              Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat cfg.beta2 gCoord (t + 1)))) := by
          rw [Real.sqrt_mul (by positivity)]
          field_simp [h1β1.ne', hs_ne]
  have hterm3 :
      -(∑ t ∈ Finset.range (m + 1),
          ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
            (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
            (θSeq t i - θStar i)) ≤
        Real.exp |cfg.gamma| * (cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) := by
    have habs_sum :
        |∑ t ∈ Finset.range (m + 1),
            ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
              (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
              (θSeq t i - θStar i)| ≤
          cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) := by
      calc |∑ t ∈ Finset.range (m + 1),
              ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
                (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
                (θSeq t i - θStar i)|
          ≤ ∑ t ∈ Finset.range (m + 1),
              |((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
                (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
                (θSeq t i - θStar i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range (m + 1),
              (cfg.beta1 * DInf * GInf / (1 - cfg.beta1)) * lam ^ t := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_lt : t < m + 1 := Finset.mem_range.mp ht
            have hβ1t_nn : 0 ≤ cfg.beta1 * lam ^ t :=
              mul_nonneg hcfg.beta1_nonneg (pow_nonneg hlam0 t)
            have hden_ge : 1 - cfg.beta1 ≤ 1 - cfg.beta1 * lam ^ t := by
              nlinarith [hcfg.beta1_nonneg, pow_le_one₀ (n := t) hlam0 hlam1.le]
            have hden_pos : 0 < 1 - cfg.beta1 * lam ^ t := lt_of_lt_of_le h1β1 hden_ge
            have hcoef : (cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t) ≤
                (cfg.beta1 * lam ^ t) / (1 - cfg.beta1) :=
              div_le_div_of_nonneg_left hβ1t_nn h1β1 hden_ge
            have hm_le :
                |(hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i| ≤ GInf := by
              rw [hgmDecayingRollout_init_firstMoment_eq_emaDecayingFirstMoment]
              exact abs_emaDecayingFirstMoment_le_of_bdd hcfg.beta1_nonneg hcfg.beta1_lt_one
                hlam0 hlam1.le hG gCoord t fun k hk ↦ hbdd_g k (by omega)
            have hθ_le : |θSeq t i - θStar i| ≤ DInf := hbdd_θ t (by omega)
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hβ1t_nn hden_pos.le)]
            calc (cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t) *
                  |(hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i| *
                  |θSeq t i - θStar i|
                ≤ ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1)) * GInf * DInf := by
                  have h12 :
                      (cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t) *
                          |(hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i| ≤
                        ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1)) * GInf :=
                    mul_le_mul hcoef hm_le (abs_nonneg _) (div_nonneg hβ1t_nn h1β1.le)
                  exact mul_le_mul h12 hθ_le (abs_nonneg _) (by positivity)
              _ = (cfg.beta1 * DInf * GInf / (1 - cfg.beta1)) * lam ^ t := by ring
        _ = (cfg.beta1 * DInf * GInf / (1 - cfg.beta1)) *
              ∑ t ∈ Finset.range (m + 1), lam ^ t := by rw [← Finset.mul_sum]
        _ ≤ (cfg.beta1 * DInf * GInf / (1 - cfg.beta1)) * (1 / (1 - lam)) := by
            have hgeom : ∑ t ∈ Finset.range (m + 1), lam ^ t ≤ 1 / (1 - lam) := by
              have hid : (1 - lam) * ∑ t ∈ Finset.range (m + 1), lam ^ t = 1 - lam ^ (m + 1) := by
                induction (m + 1) with
                | zero => simp
                | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
              rw [le_div_iff₀' h1lam, hid]
              linarith [pow_nonneg hlam0 (m + 1)]
            have hpref_nn : 0 ≤ cfg.beta1 * DInf * GInf / (1 - cfg.beta1) :=
              div_nonneg (mul_nonneg (mul_nonneg hcfg.beta1_nonneg hD) hG) h1β1.le
            exact mul_le_mul_of_nonneg_left hgeom hpref_nn
        _ = cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) := by
            field_simp [h1β1.ne', h1lam.ne']
    have hneg_le :
        -(∑ t ∈ Finset.range (m + 1),
            ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
              (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
              (θSeq t i - θStar i)) ≤
          cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) :=
      (neg_le_abs _).trans habs_sum
    have hβ1_nn : 0 ≤ cfg.beta1 := hcfg.beta1_nonneg
    have hconst_nn : 0 ≤ cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) := by
      positivity
    calc -(∑ t ∈ Finset.range (m + 1),
            ((cfg.beta1 * lam ^ t) / (1 - cfg.beta1 * lam ^ t)) *
              (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).firstMoment i *
              (θSeq t i - θStar i))
        ≤ 1 * (cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) := by linarith
      _ ≤ Real.exp |cfg.gamma| *
            (cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) :=
          mul_le_mul_of_nonneg_right hM_ge_one hconst_nn
  rw [hdecomp, sub_eq_add_neg]
  calc _ ≤ Real.exp |cfg.gamma| *
            (DInf ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (GInf + cfg.eps) /
              (2 * cfg.lr * (1 - cfg.beta1))) +
          Real.exp |cfg.gamma| * ((cfg.lr / (2 * (1 - cfg.beta1))) *
            ∑ t ∈ Finset.range (m + 1),
              (emaDecayingFirstMomentHat cfg.beta1 lam gCoord (t + 1)) ^ 2 /
                Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat cfg.beta2 gCoord (t + 1))) +
          Real.exp |cfg.gamma| *
            (cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = _ := by ring

/-- Repaired data-dependent online convex regret bound for HGM with inverse-square-root stepsize
`α_t = α / √t` and geometrically decaying momentum `β_{1,t} = β₁ λ^{t-1}` (Section 5 Theorem 5.1
and Appendix A Theorem A.6). -/
theorem hgmDecaying_regret_le_of_mono {cfg : HgmParams} {lam DInf GInf : ℝ}
    (hcfg : cfg.IsAdmissible) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ DInf) (hG : 0 ≤ GInf)
    (hβ2_pos : 0 < cfg.beta2) (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1)
    {d T : ℕ} (hT : 1 ≤ T) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t)
      (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params)
    (hbdd_g : ∀ t < T, ∀ i : Fin d,
      |gradient (f t)
        (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i| ≤
        GInf)
    (hbdd_θ : ∀ t ≤ T, ∀ i : Fin d,
      |(hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i -
        θStar i| ≤ DInf)
    (hmono : ∀ i : Fin d, ∀ t < T - 1,
      hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ t i ≤
        hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ (t + 1) i) :
    onlineRegret T f
        (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
          (HgmState.init θ₀)).params) θStar ≤
      Real.exp |cfg.gamma| * ∑ i : Fin d,
        (DInf ^ 2 * Real.sqrt (T : ℝ) * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
          cfg.lr * Real.sqrt (1 + Real.log (T : ℝ)) /
            (2 * (1 - cfg.beta1) ^ 3 *
              (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) *
            ‖coordGradHistory T
              (fun t ↦ gradient (f t) (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
                (HgmState.init θ₀)).params) i‖ +
          cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) := by
  let grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k ↦ gradient (f k)
  let θSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params
  refine (onlineRegret_le_sum_coord_gradient T f θSeq θStar hf_conv hf_diff).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (hgmDecaying_coord_regret_summand_le hcfg hlam0 hlam1 hD hG hβ2_pos grad θ₀ θStar hT i
    (fun t ht ↦ hbdd_g t ht i) (fun t ht ↦ hbdd_θ t ht i) (hmono i)).trans ?_
  have hmom := sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_coordGradHistory
    hcfg.beta1_nonneg hcfg.beta1_lt_one hlam0 hlam1.le hβ2_pos hcfg.beta2_lt_one hρ hT
    (fun t ↦ grad t (θSeq t)) i
  have hlr_pos : 0 < cfg.lr := hcfg.lr_pos
  have h1β1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have hr1 : Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have h1r : 0 < 1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2) := sub_pos.mpr hr1
  have hsβ2 : 0 < Real.sqrt (1 - cfg.beta2) := Real.sqrt_pos.mpr (sub_pos.mpr hcfg.beta2_lt_one)
  have hcoef_nn : 0 ≤ cfg.lr / (2 * (1 - cfg.beta1)) := by positivity
  have hmul_mom := mul_le_mul_of_nonneg_left hmom hcoef_nn
  have hprod_eq :
      (cfg.lr / (2 * (1 - cfg.beta1))) *
          (Real.sqrt (1 + Real.log (T : ℝ)) /
              ((1 - cfg.beta1) ^ 2 *
                (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) *
            ‖coordGradHistory T (fun t ↦ grad t (θSeq t)) i‖) =
        cfg.lr * Real.sqrt (1 + Real.log (T : ℝ)) /
          (2 * (1 - cfg.beta1) ^ 3 *
            (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) *
          ‖coordGradHistory T (fun t ↦ grad t (θSeq t)) i‖ := by
    field_simp [h1β1.ne', h1r.ne', hsβ2.ne']
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  linarith [hmul_mom, hprod_eq]

/-- Worst-case `O(√T)` online convex regret bound for `hgmDecayingRollout` (`1 ≤ T`). -/
theorem hgmDecaying_regret_le_sqrt_horizon {cfg : HgmParams} {lam DInf GInf : ℝ}
    (hcfg : cfg.IsAdmissible) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ DInf) (hG : 0 ≤ GInf)
    (hβ2_pos : 0 < cfg.beta2) (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1)
    {d T : ℕ} (hT : 1 ≤ T) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t)
      (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params)
    (hbdd_g : ∀ t < T, ∀ i : Fin d,
      |gradient (f t)
        (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i| ≤
        GInf)
    (hbdd_θ : ∀ t ≤ T, ∀ i : Fin d,
      |(hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i -
        θStar i| ≤ DInf)
    (hmono : ∀ i : Fin d, ∀ t < T - 1,
      hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ t i ≤
        hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ (t + 1) i) :
    onlineRegret T f
        (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
          (HgmState.init θ₀)).params) θStar ≤
      Real.exp |cfg.gamma| * (d : ℝ) *
        (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
          cfg.lr * GInf /
            ((1 - cfg.beta1) ^ 3 *
              (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
          cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) *
        Real.sqrt (T : ℝ) := by
  let grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k ↦ gradient (f k)
  let θSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (hgmDecayingRollout cfg lam grad t (HgmState.init θ₀)).params
  have hlr_pos : 0 < cfg.lr := hcfg.lr_pos
  have hβ1_nn : 0 ≤ cfg.beta1 := hcfg.beta1_nonneg
  have h1β1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hr1 : Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have h1r : 0 < 1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2) := sub_pos.mpr hr1
  have hsβ2 : 0 < Real.sqrt (1 - cfg.beta2) := Real.sqrt_pos.mpr (sub_pos.mpr hcfg.beta2_lt_one)
  have hsqrtT_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    simpa using Real.sqrt_le_sqrt hT_real
  refine (onlineRegret_le_sum_coord_gradient T f θSeq θStar hf_conv hf_diff).trans ?_
  have hcoord : ∀ i : Fin d,
      ∑ t ∈ Finset.range T, grad t (θSeq t) i * (θSeq t i - θStar i) ≤
        Real.exp |cfg.gamma| *
          (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
            cfg.lr * GInf /
              ((1 - cfg.beta1) ^ 3 *
                (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
            cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) *
          Real.sqrt (T : ℝ) := by
    intro i
    refine (hgmDecaying_coord_regret_summand_le hcfg hlam0 hlam1 hD hG hβ2_pos grad θ₀ θStar hT i
      (fun t ht ↦ hbdd_g t ht i) (fun t ht ↦ hbdd_θ t ht i) (hmono i)).trans ?_
    have hmom := sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sqrt_horizon
      hcfg.beta1_nonneg hcfg.beta1_lt_one hlam0 hlam1.le hβ2_pos hcfg.beta2_lt_one hρ hG T
      (fun t ↦ grad t (θSeq t) i) (fun t ht ↦ hbdd_g t ht i)
    have hcoef_nn : 0 ≤ cfg.lr / (2 * (1 - cfg.beta1)) := by positivity
    have hmul_mom := mul_le_mul_of_nonneg_left hmom hcoef_nn
    have hprod_eq :
        (cfg.lr / (2 * (1 - cfg.beta1))) *
            (2 * GInf * Real.sqrt (T : ℝ) /
              ((1 - cfg.beta1) ^ 2 *
                (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2))) =
          (cfg.lr * GInf /
            ((1 - cfg.beta1) ^ 3 *
              (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2))) *
            Real.sqrt (T : ℝ) := by
      field_simp [h1β1.ne', h1r.ne', hsβ2.ne']
    have hconst_nn : 0 ≤ cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) := by
      positivity
    have hconst_le :
        cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) ≤
          (cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) * Real.sqrt (T : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hsqrtT_ge hconst_nn
    have hfirst_eq :
        DInf ^ 2 * Real.sqrt (T : ℝ) * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) =
          (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1))) * Real.sqrt (T : ℝ) := by
      ring
    have hsum_le :
        DInf ^ 2 * Real.sqrt (T : ℝ) * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
            (cfg.lr / (2 * (1 - cfg.beta1))) *
              ∑ t ∈ Finset.range T,
                (emaDecayingFirstMomentHat cfg.beta1 lam (fun t ↦ grad t (θSeq t) i) (t + 1)) ^ 2 /
                  Real.sqrt (((t : ℝ) + 1) *
                    emaSecondMomentHat cfg.beta2 (fun t ↦ grad t (θSeq t) i) (t + 1)) +
            cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)) ≤
          (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
            cfg.lr * GInf /
              ((1 - cfg.beta1) ^ 3 *
                (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
            cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) *
          Real.sqrt (T : ℝ) := by
      linarith [hmul_mom, hprod_eq, hconst_le, hfirst_eq]
    calc Real.exp |cfg.gamma| *
            (DInf ^ 2 * Real.sqrt (T : ℝ) * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
              (cfg.lr / (2 * (1 - cfg.beta1))) *
                ∑ t ∈ Finset.range T,
                  (emaDecayingFirstMomentHat cfg.beta1 lam
                      (fun k ↦ grad k (θSeq k) i) (t + 1)) ^ 2 /
                    Real.sqrt (((t : ℝ) + 1) *
                      emaSecondMomentHat cfg.beta2 (fun k ↦ grad k (θSeq k) i) (t + 1)) +
              cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)))
        ≤ Real.exp |cfg.gamma| *
            ((DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
              cfg.lr * GInf /
                ((1 - cfg.beta1) ^ 3 *
                  (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
              cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) *
            Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)
      _ = _ := by ring
  calc ∑ i : Fin d, ∑ t ∈ Finset.range T, grad t (θSeq t) i * (θSeq t i - θStar i)
      ≤ ∑ _i : Fin d,
          Real.exp |cfg.gamma| *
            (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
              cfg.lr * GInf /
                ((1 - cfg.beta1) ^ 3 *
                  (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
              cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) *
            Real.sqrt (T : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- Corollary 5.2 (`O(1 / √T)` average regret bound): for `1 ≤ T`, the average regret
`R(T) / T` of `hgmDecayingRollout` is bounded by `C / √T`. -/
theorem hgmDecaying_avgRegret_le_div_sqrt {cfg : HgmParams} {lam DInf GInf : ℝ}
    (hcfg : cfg.IsAdmissible) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ DInf) (hG : 0 ≤ GInf)
    (hβ2_pos : 0 < cfg.beta2) (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1)
    {d T : ℕ} (hT : 1 ≤ T) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t)
      (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params)
    (hbdd_g : ∀ t < T, ∀ i : Fin d,
      |gradient (f t)
        (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i| ≤
        GInf)
    (hbdd_θ : ∀ t ≤ T, ∀ i : Fin d,
      |(hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i -
        θStar i| ≤ DInf)
    (hmono : ∀ i : Fin d, ∀ t < T - 1,
      hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ t i ≤
        hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ (t + 1) i) :
    onlineRegret T f
          (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
            (HgmState.init θ₀)).params) θStar /
        (T : ℝ) ≤
      Real.exp |cfg.gamma| * (d : ℝ) *
        (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
          cfg.lr * GInf /
            ((1 - cfg.beta1) ^ 3 *
              (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
          cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) /
        Real.sqrt (T : ℝ) := by
  have hreg := hgmDecaying_regret_le_sqrt_horizon hcfg hlam0 hlam1 hD hG hβ2_pos hρ hT f θ₀ θStar
    hf_conv hf_diff hbdd_g hbdd_θ hmono
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hdiv := div_le_div_of_nonneg_right hreg hT_pos.le
  have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
    (Real.mul_self_sqrt hT_pos.le).symm
  calc onlineRegret T f
          (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
            (HgmState.init θ₀)).params) θStar /
        (T : ℝ)
      ≤ Real.exp |cfg.gamma| * (d : ℝ) *
          (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
            cfg.lr * GInf /
              ((1 - cfg.beta1) ^ 3 *
                (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
            cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam))) *
          Real.sqrt (T : ℝ) /
        (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
          rw [← hT_eq]
          exact hdiv
    _ = _ := by field_simp [hsT_pos.ne']

/-- Corollary 5.2 (no-regret convergence): for every `δ > 0`, the average regret `R(T) / T` of
`hgmDecayingRollout` is eventually strictly below `δ`. -/
theorem hgmDecaying_avgRegret_eventually_lt {cfg : HgmParams} {lam DInf GInf : ℝ}
    (hcfg : cfg.IsAdmissible) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ DInf) (hG : 0 ≤ GInf)
    (hβ2_pos : 0 < cfg.beta2) (hρ : cfg.beta1 ^ 2 / cfg.beta2 < 1)
    {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t, DifferentiableAt ℝ (f t)
      (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params)
    (hbdd_g : ∀ t, ∀ i : Fin d,
      |gradient (f t)
        (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i| ≤
        GInf)
    (hbdd_θ : ∀ t, ∀ i : Fin d,
      |(hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t (HgmState.init θ₀)).params i -
        θStar i| ≤ DInf)
    (hmono : ∀ i : Fin d, ∀ t,
      hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ t i ≤
        hgmInvStepWeight cfg lam (fun k ↦ gradient (f k)) θ₀ (t + 1) i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      onlineRegret T f
          (fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
            (HgmState.init θ₀)).params) θStar /
        (T : ℝ) < δ := by
  let C : ℝ := Real.exp |cfg.gamma| * (d : ℝ) *
    (DInf ^ 2 * (GInf + cfg.eps) / (2 * cfg.lr * (1 - cfg.beta1)) +
      cfg.lr * GInf /
        ((1 - cfg.beta1) ^ 3 *
          (1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2)) * Real.sqrt (1 - cfg.beta2)) +
      cfg.beta1 * DInf * GInf / ((1 - cfg.beta1) * (1 - lam)))
  have hlr_pos : 0 < cfg.lr := hcfg.lr_pos
  have hβ1_nn : 0 ≤ cfg.beta1 := hcfg.beta1_nonneg
  have heps_nn : 0 ≤ cfg.eps := hcfg.eps_pos.le
  have h1β1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hr1 : Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have h1r : 0 < 1 - Real.sqrt (cfg.beta1 ^ 2 / cfg.beta2) := sub_pos.mpr hr1
  have hsβ2 : 0 < Real.sqrt (1 - cfg.beta2) := Real.sqrt_pos.mpr (sub_pos.mpr hcfg.beta2_lt_one)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / δ) ^ 2)
  refine ⟨max 1 N, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left 1 N) hT
  have hTN : N ≤ T := le_trans (le_max_right 1 N) hT
  have havg := hgmDecaying_avgRegret_le_div_sqrt hcfg hlam0 hlam1 hD hG hβ2_pos hρ hT1 f θ₀ θStar
    (fun t _ ↦ hf_conv t) (fun t _ ↦ hf_diff t) (fun t _ i ↦ hbdd_g t i)
    (fun t _ i ↦ hbdd_θ t i) (fun i t _ ↦ hmono i t)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hsT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hC_lt : C < δ * Real.sqrt (T : ℝ) := by
    have hTN_real : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTN
    have hsq_lt : (C / δ) ^ 2 < (T : ℝ) := lt_of_lt_of_le hN hTN_real
    have hdiv_lt : C / δ < Real.sqrt (T : ℝ) :=
      (Real.lt_sqrt (div_nonneg hC_nn hδ.le)).mpr hsq_lt
    rwa [div_lt_iff₀ hδ, mul_comm] at hdiv_lt
  refine havg.trans_lt ?_
  rw [div_lt_iff₀ hsT_pos]
  exact hC_lt

/-! ### Statement discrepancy witnesses for Section 5 and Appendix A Theorem A.6 -/

/-- Counterexample showing that the printed regret display in Section 5 (Theorem 5.1) and Appendix A
(Theorem A.6) fails already at `T = 1` on `EuclideanSpace ℝ (Fin 1)` under smooth convex linear
losses with bounded gradients, bounded pairwise and comparator diameter on `[0, 1]` with `θ* = 0`
as an `argmin`, and both `exp(|γ|)` and `exp(|λ|)` prefactors. -/
theorem exists_counterexample_regret_bound :
    ∃ (cfg : HgmParams) (lam D DInf G GInf : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ₀ θStar : EuclideanSpace ℝ (Fin 1)),
      let θSeq := fun t ↦ (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) t
        (HgmState.init θ₀)).params
      let gSeq := fun t ↦ gradient (f t) (θSeq t)
      let v1 := (hgmDecayingRollout cfg lam (fun k ↦ gradient (f k)) 1
        (HgmState.init θ₀)).secondMoment 0
      let γ := cfg.beta1 ^ 2 / cfg.beta2
      let printedSum :=
        D ^ 2 * Real.sqrt 1 / (2 * cfg.lr * (1 - cfg.beta1)) * Real.sqrt v1 +
          (1 + cfg.beta1) * GInf /
            ((1 - cfg.beta1) * Real.sqrt (1 - cfg.beta2) * (1 - γ) ^ 2) *
            ‖coordGradHistory 1 gSeq 0‖ +
          DInf ^ 2 * GInf /
            (2 * cfg.lr * (1 - cfg.beta1) * (1 - lam) ^ 2 * Real.sqrt (1 - cfg.beta2))
      cfg.IsAdmissible ∧ 0 < cfg.beta2 ∧ cfg.beta1 ^ 2 / cfg.beta2 < 1 ∧
      0 < lam ∧ lam < 1 ∧ 0 < D ∧ 0 < DInf ∧ 0 < G ∧ 0 < GInf ∧
      (∀ t, ConvexOn ℝ Set.univ (f t) ∧ Differentiable ℝ (f t) ∧
        (∀ x, ‖gradient (f t) x‖ ≤ G ∧ ‖(gradient (f t) x).ofLp‖ ≤ GInf)) ∧
      ‖θ₀ - θStar‖ ≤ D ∧ ‖(θ₀ - θStar).ofLp‖ ≤ DInf ∧
      (∀ m ≤ 1, ∀ n ≤ 1, ‖θSeq m - θSeq n‖ ≤ D ∧ ‖(θSeq m - θSeq n).ofLp‖ ≤ DInf) ∧
      (∀ t ≤ 1, ‖θSeq t - θStar‖ ≤ D ∧ ‖(θSeq t - θStar).ofLp‖ ≤ DInf) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ x 0 → x 0 ≤ 1 → f 0 θStar ≤ f 0 x) ∧
      Real.exp |cfg.gamma| * printedSum < onlineRegret 1 f θSeq θStar ∧
      Real.exp |lam| * printedSum < onlineRegret 1 f θSeq θStar := by
  let cfg : HgmParams :=
    { lr := 1000, beta1 := 0, beta2 := 1 / 2, gamma := 0, betaS := 0, eps := 1 }
  let r : ℝ := 1 / 1000
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ inner ℝ c x
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hcfg : cfg.IsAdmissible := by rw [HgmParams.isAdmissible_iff]; norm_num [cfg]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hf_eq : ∀ t, f t = ⇑(r • p0) := fun _ ↦ by
    ext x
    simp [f, c, p0, PiLp.inner_apply, mul_comm]
  have hfd : ∀ t x, HasFDerivAt (f t) (r • p0) x := fun t x ↦
    (hf_eq t) ▸ (p0.hasFDerivAt.const_smul r)
  have hgrad : ∀ t x, gradient (f t) x = c := fun t x ↦ by
    have hg : HasGradientAt (f t) c x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd t x using 1
      ext h
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, c, p0, mul_comm]
    exact hg.gradient
  have hnorm_c : ‖c‖ = r := by
    have hsq : ‖c‖ ^ 2 = r ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, c]
    rw [← Real.sqrt_sq (norm_nonneg c), hsq, Real.sqrt_sq (by norm_num [r])]
  have hnorm_inf_c : ‖c.ofLp‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg (by norm_num [r])).mpr fun _ ↦ by simp [c, r]
  have hθSeq1 :
      (hgmDecayingRollout cfg (1 / 2) (fun k ↦ gradient (f k)) 1
        (HgmState.init θ₀)).params 0 = 1 / 1001 := by
    simp only [hgmDecayingRollout_succ, hgmDecayingRollout_zero, hgmDecayingStep_def,
      HgmState.init_step, HgmState.init_params, HgmState.init_firstMoment,
      HgmState.init_secondMoment, HgmState.init_hindsight, Pi.zero_apply,
      hgmCosineSim_zero_right, hgmSmoothSignal_self, hgmEffectiveLr_zero_signal, hgrad, c, r,
      θ₀, cfg, Matrix.cons_val_zero]
    have hsq : Real.sqrt (((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * (1 / 1000 : ℝ) ^ 2) /
        (1 - (1 / 2 : ℝ) ^ (0 + 1))) = 1 / 1000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
      congr 1
      norm_num
    rw [hsq]
    norm_num
  have hunit : ∀ t ≤ 1,
      0 ≤ (hgmDecayingRollout cfg (1 / 2) (fun k ↦ gradient (f k)) t
        (HgmState.init θ₀)).params 0 ∧
      (hgmDecayingRollout cfg (1 / 2) (fun k ↦ gradient (f k)) t
        (HgmState.init θ₀)).params 0 ≤ 1 := by
    intro t ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · simp [θ₀]
    · rw [hθSeq1]
      norm_num
  have hdist : ∀ u v : EuclideanSpace ℝ (Fin 1),
      0 ≤ u 0 → u 0 ≤ 1 → 0 ≤ v 0 → v 0 ≤ 1 →
      ‖u - v‖ ≤ 1 ∧ ‖(u - v).ofLp‖ ≤ 1 := by
    intro u v hu0 hu1 hv0 hv1
    have habs : |u 0 - v 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨?_, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i; exact habs⟩
    have hsq : ‖u - v‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
      nlinarith
    nlinarith [norm_nonneg (u - v)]
  have hθ₀_dist := hdist θ₀ 0 (by simp [θ₀]) (by simp [θ₀]) (by simp) (by simp)
  refine ⟨cfg, 1 / 2, 1, 1, r, r, f, θ₀, 0, hcfg, by norm_num [cfg], by norm_num [cfg],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [r], by norm_num [r],
    fun t ↦ ⟨(hf_eq t) ▸ (r • p0).toLinearMap.convexOn convex_univ,
      fun x ↦ (hfd t x).differentiableAt,
      fun x ↦ ⟨by rw [hgrad t x, hnorm_c], by rw [hgrad t x]; exact hnorm_inf_c⟩⟩,
    hθ₀_dist.1, hθ₀_dist.2,
    fun m hm n hn ↦ hdist _ _ (hunit m hm).1 (hunit m hm).2 (hunit n hn).1 (hunit n hn).2,
    fun t ht ↦ hdist _ 0 (hunit t ht).1 (hunit t ht).2 (by simp) (by simp),
    fun x hx0 _ ↦ by
      have h0 : f 0 0 = 0 := inner_zero_right c
      have hx : f 0 x = (1 / 1000 : ℝ) * x 0 := by
        simp [f, c, r, PiLp.inner_apply, mul_comm]
      rw [h0, hx]
      exact mul_nonneg (by norm_num) hx0,
    ?_⟩
  dsimp only
  have hreg : onlineRegret 1 f
      (fun t ↦ (hgmDecayingRollout cfg (1 / 2) (fun k ↦ gradient (f k)) t
        (HgmState.init θ₀)).params) 0 = 1 / 1000 := by
    rw [onlineRegret_def, Finset.sum_range_one]
    simp [f, c, θ₀, r, PiLp.inner_apply]
  have hv1 : (hgmDecayingRollout cfg (1 / 2) (fun k ↦ gradient (f k)) 1
      (HgmState.init θ₀)).secondMoment 0 = (1 / 2) * (1 / 1000) ^ 2 := by
    simp only [hgmDecayingRollout_succ, hgmDecayingRollout_zero, hgmDecayingStep_secondMoment,
      HgmState.init_secondMoment, Pi.zero_apply, hgrad, c, r, cfg]
    norm_num
  have hhist : ‖coordGradHistory 1
      (fun t ↦ gradient (f t) (hgmDecayingRollout cfg (1 / 2) (fun k ↦ gradient (f k)) t
        (HgmState.init θ₀)).params) 0‖ = 1 / 1000 := by
    rw [norm_coordGradHistory]
    simp only [Finset.range_one, Finset.sum_singleton, hgrad, c, r]
    exact Real.sqrt_sq (by norm_num)
  rw [hreg, hv1, hhist]
  have hsqrt1 : Real.sqrt ((1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsqrt2_gt : (1 / 2 : ℝ) < Real.sqrt (1 - (1 / 2 : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt (1 - (1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have hterm_a :
      (1 : ℝ) ^ 2 * Real.sqrt 1 / (2 * 1000 * (1 - 0)) *
          Real.sqrt ((1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2) ≤
        1 / 2000000 := by
    have : (1 : ℝ) ^ 2 * Real.sqrt 1 / (2 * 1000 * (1 - 0)) = 1 / 2000 := by norm_num
    rw [this]
    linarith
  have hterm_b :
      (1 + 0) * (1 / 1000 : ℝ) / ((1 - 0) * Real.sqrt (1 - 1 / 2) * (1 - 0 ^ 2 / (1 / 2)) ^ 2) *
          (1 / 1000) <
        1 / 500000 := by
    have hrew :
        (1 + 0) * (1 / 1000 : ℝ) / ((1 - 0) * Real.sqrt (1 - 1 / 2) * (1 - 0 ^ 2 / (1 / 2)) ^ 2) *
            (1 / 1000) =
          (1 / 1000000) / Real.sqrt (1 - 1 / 2) := by ring
    rw [hrew, div_lt_iff₀ hsqrt2_pos]
    linarith
  have hterm_c :
      (1 : ℝ) ^ 2 * (1 / 1000 : ℝ) /
          (2 * 1000 * (1 - 0) * (1 - 1 / 2) ^ 2 * Real.sqrt (1 - 1 / 2)) <
        1 / 250000 := by
    have hrew :
        (1 : ℝ) ^ 2 * (1 / 1000 : ℝ) /
            (2 * 1000 * (1 - 0) * (1 - 1 / 2) ^ 2 * Real.sqrt (1 - 1 / 2)) =
          (1 / 500000) / Real.sqrt (1 - 1 / 2) := by ring
    rw [hrew, div_lt_iff₀ hsqrt2_pos]
    linarith
  simp only [cfg, r] at hterm_a hterm_b hterm_c ⊢
  refine ⟨by rw [abs_zero, Real.exp_zero, one_mul]; linarith, ?_⟩
  have hexp_pos : 0 < Real.exp |(1 / 2 : ℝ)| := Real.exp_pos _
  have hexp_le : Real.exp |(1 / 2 : ℝ)| ≤ 2 := by
    rw [abs_of_pos (by norm_num)]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at h2
    linarith
  nlinarith

/-- Witness showing that the condition `√(1 - β₁^2) / √(1 - β₂) < 1` stated in Section 5 and
Appendix A Theorem A.6 holds for `(β₁, β₂) = (1 / 2, 1 / 8)`, where `1 < β₁^2 / β₂` violates
the decay-ratio hypothesis `β₁^2 / β₂ < 1` required in Lemma A.4 and Theorem A.5. -/
theorem exists_counterexample_moment_ratio_cond :
    ∃ β1 β2 : ℝ,
      0 < β1 ∧ β1 < 1 ∧ 0 < β2 ∧ β2 < 1 ∧
      Real.sqrt (1 - β1 ^ 2) / Real.sqrt (1 - β2) < 1 ∧
      1 < β1 ^ 2 / β2 := by
  refine ⟨1 / 2, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have hpos : 0 < Real.sqrt (1 - (1 / 8 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_one hpos, Real.sqrt_lt_sqrt_iff (by norm_num)]
  norm_num

end Papers.arxiv_2506_22479
