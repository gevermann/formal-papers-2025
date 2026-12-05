module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhrom G. Oripov, Andrew Dienstfrey, Adam
   N. McCaughan, Sonia M. Buckley, "Scaling of hardware-compatible perturbative training
   algorithms", arXiv:2501.15403 (v1), https://arxiv.org/abs/2501.15403v1, DOI:
   https://doi.org/10.1063/5.0258271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Optimizers and Multiplexed Gradient Descent Algorithm

Formalization of the optimization update rules, warmup schedule, normalization factor, and
block-accumulation training loop for Multiplexed Gradient Descent (MGD) from Oripov, Dienstfrey,
McCaughan, and Buckley (`arXiv:2501.15403v1`).

## Main declarations

- **Vanilla SGD on `EuclideanSpace ℝ (Fin N)`**: `vanillaSgdStep`, `vanillaSgdStep_def`,
  `vanillaSgdStep_apply`, `vanillaSgdStep_zero_lr`, `vanillaSgdStep_zero_grad`,
  `vanillaSgdRollout`, `vanillaSgdRollout_zero`, `vanillaSgdRollout_succ`,
  `vanillaSgdRollout_add`, `vanillaSgdRollout_eq_sub_sum`, `vanillaSgdRollout_apply`,
  `norm_sq_vanillaSgdStep_sub`, `norm_sq_vanillaSgdStep_sub_self`.
- **Adam optimizer and warmup schedule**: `mgdAdamStep`, `mgdAdamStep_def`, `mgdAdamStep_step`,
  `mgdAdamStep_firstMoment`, `mgdAdamStep_secondMoment`, `mgdAdamStep_params`,
  `mgdAdamStep_params_eq`, `mgdAdamStep_secondMoment_nonneg`, `mgdAdamStep_denom_pos`,
  `mgdAdamWarmupLr`, `mgdAdamWarmupLr_def`, `mgdAdamWarmupLr_of_lt`, `mgdAdamWarmupLr_of_le`,
  `mgdAdamWarmupLr_nonneg`, `mgdAdamWarmupLr_le`, `mgdDefaultWarmup`, `mgdAdamRollout`,
  `mgdAdamRollout_zero`, `mgdAdamRollout_succ`, `mgdAdamRollout_step`,
  `mgdAdamRollout_warmup_params_eq`, `mgdAdamRollout_init_warmup_params_eq`,
  `abs_mgdAdamStep_params_sub_eq`, `abs_mgdAdamStep_params_sub_le`,
  `mgdAdamStep_firstMoment_sq_le_of_beta_eq`,
  `mgdAdamRollout_init_firstMoment_sq_le_of_beta_eq`,
  `abs_mgdAdamRollout_init_firstMoment_le_sqrt_of_beta_eq`,
  `abs_mgdAdamStep_params_sub_lt_of_beta_eq`,
  `abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq`,
  `abs_mgdAdamRollout_init_params_sub_lt_of_beta_eq`.
- **Normalization factor `Γ` and MGD block-accumulation training loop**: `mgdNormFactor`,
  `mgdNormFactor_def`, `mgdNormFactor_pos`, `mgdNormFactor_sq`, `mgdNormFactor_tau_one`,
  `mgdNormFactor_one_param`, `mgdWeightErrorSignal`, `mgdWeightErrorSignal_apply`,
  `mgdNodeErrorSignal`, `mgdNodeErrorSignal_apply`,
  `mgdNodeErrorSignal_eq_weightErrorSignal_mul`, `mgdBlockAccum`, `mgdBlockAccum_def`,
  `mgdBlockUpdate`, `mgdBlockUpdate_def`, `mgdBlockUpdate_apply`, `mgdBlockAccum_rescaled`,
  `mgdBlockAccum_rescaled_normFactor`, `mgdBlockUpdate_rescaled_eq`, `mgdOuterRollout`,
  `mgdOuterRollout_zero`, `mgdOuterRollout_succ`, `mgdOuterRollout_eq_sub_sum`,
  `mgdAdam_warmup_1000_witness`, `mgdAdam_equalDecay_step_lt_witness`,
  `mgdNormFactor_and_blockAccum_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2501.15403v1`):
- `\label{eq:vanillaupdate}`: `vanillaSgdStep`, `vanillaSgdRollout`, `vanillaSgdRollout_eq_sub_sum`,
  `norm_sq_vanillaSgdStep_sub`.
- `\label{eq:adam}` and initial 1000-iteration warmup (`\eta = 0`): `mgdAdamStep`,
  `mgdAdamWarmupLr`, `mgdDefaultWarmup`, `mgdAdamRollout`, `mgdAdamStep_secondMoment_nonneg`,
  `mgdAdamStep_denom_pos`, `mgdAdamRollout_warmup_params_eq`, `abs_mgdAdamStep_params_sub_le`,
  `abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq`.
- `\label{symbols}` (`\Gamma = \delta^2 \sqrt{K} \sqrt{1 + (K - 1) / \tau_\theta}`) and
  `\label{mgdalgorithm}`: `mgdNormFactor`, `mgdNormFactor_pos`, `mgdNormFactor_sq`,
  `mgdWeightErrorSignal`, `mgdNodeErrorSignal`, `mgdBlockAccum`, `mgdBlockUpdate`,
  `mgdBlockAccum_rescaled`, `mgdOuterRollout`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15403

/-! ### Vanilla stochastic gradient descent -/

/-- Single vanilla stochastic gradient descent (SGD) parameter update `W' = W - η • G` on
`EuclideanSpace ℝ (Fin N)` for learning rate `η` and gradient estimate `G`. -/
noncomputable def vanillaSgdStep {N : ℕ} (η : ℝ)
    (W G : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  W - η • G

/-- Definitional unfolding of `vanillaSgdStep`. -/
theorem vanillaSgdStep_def {N : ℕ} (η : ℝ) (W G : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdStep η W G = W - η • G := rfl

@[simp, grind =]
theorem vanillaSgdStep_apply {N : ℕ} (η : ℝ) (W G : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    vanillaSgdStep η W G i = W i - η * G i := rfl

@[simp, grind =]
theorem vanillaSgdStep_zero_lr {N : ℕ} (W G : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdStep 0 W G = W := by
  simp [vanillaSgdStep_def]

@[simp, grind =]
theorem vanillaSgdStep_zero_grad {N : ℕ} (η : ℝ) (W : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdStep η W 0 = W := by
  simp [vanillaSgdStep_def]

/-- `n`-step vanilla SGD rollout from initial weights `W₀` under a time-varying gradient
oracle `grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)`. -/
noncomputable def vanillaSgdRollout {N : ℕ} (η : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  | 0, W₀ => W₀
  | n + 1, W₀ =>
    let W := vanillaSgdRollout η grad n W₀
    vanillaSgdStep η W (grad n W)

@[simp, grind =]
theorem vanillaSgdRollout_zero {N : ℕ} (η : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (W₀ : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdRollout η grad 0 W₀ = W₀ := rfl

@[simp, grind =]
theorem vanillaSgdRollout_succ {N : ℕ} (η : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (n : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdRollout η grad (n + 1) W₀ =
      vanillaSgdStep η (vanillaSgdRollout η grad n W₀)
        (grad n (vanillaSgdRollout η grad n W₀)) := rfl

/-- Semigroup composition law for `vanillaSgdRollout` with a time-shifted gradient oracle. -/
theorem vanillaSgdRollout_add {N : ℕ} (η : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (m n : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdRollout η grad (m + n) W₀ =
      vanillaSgdRollout η (fun k W ↦ grad (m + k) W) n
        (vanillaSgdRollout η grad m W₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, vanillaSgdRollout_succ, vanillaSgdRollout_succ, ih]

/-- Telescoping rollout identity for vanilla SGD: after `n` steps from `W₀`, the parameter
vector equals `W₀ - η • ∑ k ∈ Finset.range n, grad k (vanillaSgdRollout η grad k W₀)`. -/
theorem vanillaSgdRollout_eq_sub_sum {N : ℕ} (η : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (n : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) :
    vanillaSgdRollout η grad n W₀ =
      W₀ - η • ∑ k ∈ Finset.range n, grad k (vanillaSgdRollout η grad k W₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [vanillaSgdRollout_succ, vanillaSgdStep_def, Finset.sum_range_succ, smul_add,
      ← sub_sub, ← ih]

/-- Coordinatewise evaluation of `n`-step vanilla SGD rollout from `W₀`. -/
theorem vanillaSgdRollout_apply {N : ℕ} (η : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (n : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    vanillaSgdRollout η grad n W₀ i =
      W₀ i - η * ∑ k ∈ Finset.range n, grad k (vanillaSgdRollout η grad k W₀) i := by
  rw [vanillaSgdRollout_eq_sub_sum]
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Quadratic step norm identity for vanilla SGD relative to any reference vector `W_star`:
`‖W' - W_star‖ ^ 2 = ‖W - W_star‖ ^ 2 - 2 * η * ⟪W - W_star, G⟫_ℝ + η ^ 2 * ‖G‖ ^ 2`. -/
theorem norm_sq_vanillaSgdStep_sub {N : ℕ} (η : ℝ)
    (W W_star G : EuclideanSpace ℝ (Fin N)) :
    ‖vanillaSgdStep η W G - W_star‖ ^ 2 =
      ‖W - W_star‖ ^ 2 - 2 * η * inner ℝ (W - W_star) G + η ^ 2 * ‖G‖ ^ 2 := by
  rw [vanillaSgdStep_def, sub_right_comm, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Squared displacement norm of a single vanilla SGD step:
`‖vanillaSgdStep η W G - W‖ ^ 2 = η ^ 2 * ‖G‖ ^ 2`. -/
theorem norm_sq_vanillaSgdStep_sub_self {N : ℕ} (η : ℝ)
    (W G : EuclideanSpace ℝ (Fin N)) :
    ‖vanillaSgdStep η W G - W‖ ^ 2 = η ^ 2 * ‖G‖ ^ 2 := by
  simp [norm_sq_vanillaSgdStep_sub]

/-! ### Adam optimizer and warmup schedule -/

/-- Single Adam update rule without bias correction:
`m_t = β₁ * m_{t-1} + (1 - β₁) * G`, `v_t = β₂ * v_{t-1} + (1 - β₂) * G ^ 2`, and
`W_t = W_{t-1} - η * (m_t / (√(v_t) + ε))`. -/
noncomputable def mgdAdamStep {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) :
    Optimization.AdamState (Fin N) :=
  let m : Fin N → ℝ := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * G i
  let v : Fin N → ℝ := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (G i) ^ 2
  { step := st.step + 1
    params := fun i ↦ st.params i - cfg.lr * (m i / (Real.sqrt (v i) + cfg.eps))
    firstMoment := m
    secondMoment := v }

/-- Definitional unfolding of `mgdAdamStep`. -/
theorem mgdAdamStep_def {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) :
    mgdAdamStep cfg st G =
      { step := st.step + 1
        params := fun i ↦ st.params i - cfg.lr *
          ((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * G i) /
            (Real.sqrt (cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (G i) ^ 2) +
              cfg.eps))
        firstMoment := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * G i
        secondMoment := fun i ↦
          cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (G i) ^ 2 } :=
  rfl

@[simp, grind =]
theorem mgdAdamStep_step {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) :
    (mgdAdamStep cfg st G).step = st.step + 1 := rfl

@[simp, grind =]
theorem mgdAdamStep_firstMoment {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N) :
    (mgdAdamStep cfg st G).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * G i := rfl

@[simp, grind =]
theorem mgdAdamStep_secondMoment {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N) :
    (mgdAdamStep cfg st G).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (G i) ^ 2 := rfl

@[simp, grind =]
theorem mgdAdamStep_params {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N) :
    (mgdAdamStep cfg st G).params i = st.params i - cfg.lr *
      ((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * G i) /
        (Real.sqrt (cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (G i) ^ 2) +
          cfg.eps)) := rfl

/-- Parameter update of `mgdAdamStep` expressed via post-step first and second moments. -/
theorem mgdAdamStep_params_eq {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N) :
    (mgdAdamStep cfg st G).params i = st.params i - cfg.lr *
      ((mgdAdamStep cfg st G).firstMoment i /
        (Real.sqrt ((mgdAdamStep cfg st G).secondMoment i) + cfg.eps)) := rfl

/-- Single-step nonnegativity preservation of the second moment `v_t` when `β₂ ∈ [0, 1]`. -/
theorem mgdAdamStep_secondMoment_nonneg {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment i) :
    0 ≤ (mgdAdamStep cfg st G).secondMoment i :=
  add_nonneg (mul_nonneg hβ2_0 hv) (mul_nonneg (sub_nonneg.mpr hβ2_1) (sq_nonneg _))

/-- Strict positivity of the Adam update denominator `√(v_t(i)) + ε` whenever `0 < ε`.
When `0 ≤ st.secondMoment i` and `β₂ ∈ [0, 1]`, `mgdAdamStep_secondMoment_nonneg` ensures
the square root receives a nonnegative radicand. -/
theorem mgdAdamStep_denom_pos {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N)
    (heps : 0 < cfg.eps) :
    0 < Real.sqrt ((mgdAdamStep cfg st G).secondMoment i) + cfg.eps :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps

/-- Piecewise-constant warmup learning rate schedule: returns `0` for `t < warmup` and `η`
for `warmup ≤ t`. -/
def mgdAdamWarmupLr (η : ℝ) (warmup t : ℕ) : ℝ :=
  if t < warmup then 0 else η

/-- Definitional unfolding of `mgdAdamWarmupLr`. -/
theorem mgdAdamWarmupLr_def (η : ℝ) (warmup t : ℕ) :
    mgdAdamWarmupLr η warmup t = if t < warmup then 0 else η := rfl

@[simp, grind =]
theorem mgdAdamWarmupLr_of_lt {η : ℝ} {warmup t : ℕ} (ht : t < warmup) :
    mgdAdamWarmupLr η warmup t = 0 := by
  simp [mgdAdamWarmupLr_def, ht]

@[simp, grind =]
theorem mgdAdamWarmupLr_of_le {η : ℝ} {warmup t : ℕ} (ht : warmup ≤ t) :
    mgdAdamWarmupLr η warmup t = η := by
  simp [mgdAdamWarmupLr_def, Nat.not_lt.mpr ht]

/-- Warmup learning rate is nonnegative whenever `0 ≤ η`. -/
theorem mgdAdamWarmupLr_nonneg {η : ℝ} (hη : 0 ≤ η) (warmup t : ℕ) :
    0 ≤ mgdAdamWarmupLr η warmup t := by
  rw [mgdAdamWarmupLr_def]
  split_ifs
  · exact le_rfl
  · exact hη

/-- Warmup learning rate is bounded above by `η` whenever `0 ≤ η`. -/
theorem mgdAdamWarmupLr_le {η : ℝ} (hη : 0 ≤ η) (warmup t : ℕ) :
    mgdAdamWarmupLr η warmup t ≤ η := by
  rw [mgdAdamWarmupLr_def]
  split_ifs
  · exact hη
  · exact le_rfl

/-- Default warmup iteration count (`1000` steps) during which the Adam learning rate is `0`. -/
def mgdDefaultWarmup : ℕ := 1000

@[simp, grind =]
theorem mgdDefaultWarmup_eq : mgdDefaultWarmup = 1000 := rfl

/-- `n`-step Adam rollout from state `st` with warmup duration `warmup` and time-varying
gradient oracle `grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)`. During iterations `t < warmup`,
the step learning rate is `0`, warming up `firstMoment` and `secondMoment` while holding
`params` fixed; for `warmup ≤ t`, steps use `cfg.lr`. -/
noncomputable def mgdAdamRollout {N : ℕ} (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) :
    ℕ → Optimization.AdamState (Fin N) → Optimization.AdamState (Fin N)
  | 0, st => st
  | n + 1, st =>
    let s := mgdAdamRollout cfg warmup grad n st
    let stepCfg : Optimization.AdamParams :=
      { cfg with lr := mgdAdamWarmupLr cfg.lr warmup s.step }
    mgdAdamStep stepCfg s (grad s.step s.params)

@[simp, grind =]
theorem mgdAdamRollout_zero {N : ℕ} (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (st : Optimization.AdamState (Fin N)) :
    mgdAdamRollout cfg warmup grad 0 st = st := rfl

@[simp, grind =]
theorem mgdAdamRollout_succ {N : ℕ} (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ)
    (st : Optimization.AdamState (Fin N)) :
    mgdAdamRollout cfg warmup grad (n + 1) st =
      let s := mgdAdamRollout cfg warmup grad n st
      mgdAdamStep { cfg with lr := mgdAdamWarmupLr cfg.lr warmup s.step } s
        (grad s.step s.params) := rfl

@[simp, grind =]
theorem mgdAdamRollout_step {N : ℕ} (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ)
    (st : Optimization.AdamState (Fin N)) :
    (mgdAdamRollout cfg warmup grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [mgdAdamRollout_succ, mgdAdamStep_step, ih]; omega

/-- Exact parameter invariance during warmup: for any initial state `st` and iteration count
`n` with `st.step + n ≤ warmup`, all `n` steps use learning rate `0` and leave `params`
unchanged. -/
theorem mgdAdamRollout_warmup_params_eq {N : ℕ} (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ)
    (st : Optimization.AdamState (Fin N)) (hn : st.step + n ≤ warmup) :
    (mgdAdamRollout cfg warmup grad n st).params = st.params := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mgdAdamRollout_succ]
    ext i
    have hlt : (mgdAdamRollout cfg warmup grad n st).step < warmup := by
      rw [mgdAdamRollout_step]; omega
    simp only [mgdAdamStep_params, mgdAdamWarmupLr_of_lt hlt, zero_mul, sub_zero]
    exact congrFun (ih (by omega)) i

/-- Exact parameter invariance during the initial `warmup` iterations starting from
`Optimization.AdamState.init θ₀` (e.g. `warmup = 1000`): for all `n ≤ warmup`,
`(mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).params = θ₀`. -/
theorem mgdAdamRollout_init_warmup_params_eq {N : ℕ} (cfg : Optimization.AdamParams)
    (warmup : ℕ) (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ) (θ₀ : Fin N → ℝ)
    (hn : n ≤ warmup) :
    (mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).params = θ₀ := by
  rw [mgdAdamRollout_warmup_params_eq cfg warmup grad n (Optimization.AdamState.init θ₀)
    (by rw [Optimization.AdamState.init_step, Nat.zero_add]; exact hn),
    Optimization.AdamState.init_params]

/-- Exact coordinatewise displacement magnitude of `mgdAdamStep` when `0 ≤ cfg.lr` and
`0 < cfg.eps`. -/
theorem abs_mgdAdamStep_params_sub_eq {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N)
    (hlr : 0 ≤ cfg.lr) (heps : 0 < cfg.eps) :
    |(mgdAdamStep cfg st G).params i - st.params i| =
      cfg.lr * |(mgdAdamStep cfg st G).firstMoment i| /
        (Real.sqrt ((mgdAdamStep cfg st G).secondMoment i) + cfg.eps) := by
  have hden := mgdAdamStep_denom_pos cfg st G i heps
  rw [mgdAdamStep_params_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
    abs_of_nonneg hlr, abs_of_pos hden, mul_div_assoc]

/-- Coordinatewise step bound `|W'(i) - W(i)| ≤ η * |m'(i)| / ε` for `mgdAdamStep` under
admissible hyperparameters. -/
theorem abs_mgdAdamStep_params_sub_le {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N)
    (hcfg : cfg.IsAdmissible) :
    |(mgdAdamStep cfg st G).params i - st.params i| ≤
      cfg.lr * |(mgdAdamStep cfg st G).firstMoment i| / cfg.eps := by
  rw [abs_mgdAdamStep_params_sub_eq cfg st G i hcfg.lr_pos.le hcfg.eps_pos]
  exact div_le_div_of_nonneg_left (mul_nonneg hcfg.lr_pos.le (abs_nonneg _)) hcfg.eps_pos
    (by linarith [Real.sqrt_nonneg ((mgdAdamStep cfg st G).secondMoment i)])

/-- Single-step preservation of the Cauchy–Schwarz moment inequality
`m_t(i) ^ 2 ≤ v_t(i)` when `β₁ = β₂ ∈ [0, 1]`. -/
theorem mgdAdamStep_firstMoment_sq_le_of_beta_eq {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N)
    (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 ≤ 1) (hβ : cfg.beta1 = cfg.beta2)
    (hcs : (st.firstMoment i) ^ 2 ≤ st.secondMoment i) :
    ((mgdAdamStep cfg st G).firstMoment i) ^ 2 ≤ (mgdAdamStep cfg st G).secondMoment i := by
  rw [mgdAdamStep_firstMoment, mgdAdamStep_secondMoment, ← hβ]
  set β := cfg.beta1
  set m := st.firstMoment i
  set v := st.secondMoment i
  set g := G i
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1_1
  have hcs' : 0 ≤ v - m ^ 2 := sub_nonneg.mpr hcs
  have hdiff :
      β * v + (1 - β) * g ^ 2 - (β * m + (1 - β) * g) ^ 2 =
        β * (1 - β) * (m - g) ^ 2 + β * (v - m ^ 2) := by
    ring
  have hnonneg : 0 ≤ β * (1 - β) * (m - g) ^ 2 + β * (v - m ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg hβ1_0 h1β) (sq_nonneg _)) (mul_nonneg hβ1_0 hcs')
  linarith

/-- Equal-decay (`β₁ = β₂ ∈ [0, 1]`) Cauchy–Schwarz invariant `m_n(i) ^ 2 ≤ v_n(i)` along
`mgdAdamRollout` initialized at `Optimization.AdamState.init θ₀`. -/
theorem mgdAdamRollout_init_firstMoment_sq_le_of_beta_eq {N : ℕ}
    (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ) (θ₀ : Fin N → ℝ) (i : Fin N)
    (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 ≤ 1) (hβ : cfg.beta1 = cfg.beta2) :
    ((mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).firstMoment i) ^ 2 ≤
      (mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).secondMoment i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mgdAdamRollout_succ]
    let stepCfg : Optimization.AdamParams :=
      { cfg with
        lr := mgdAdamWarmupLr cfg.lr warmup
          (mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).step }
    exact mgdAdamStep_firstMoment_sq_le_of_beta_eq stepCfg _ _ i hβ1_0 hβ1_1 hβ ih

/-- Square-root Cauchy–Schwarz bound `|m_n(i)| ≤ √(v_n(i))` along `mgdAdamRollout` initialized
at `Optimization.AdamState.init θ₀` when `β₁ = β₂ ∈ [0, 1]`. -/
theorem abs_mgdAdamRollout_init_firstMoment_le_sqrt_of_beta_eq {N : ℕ}
    (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ) (θ₀ : Fin N → ℝ) (i : Fin N)
    (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 ≤ 1) (hβ : cfg.beta1 = cfg.beta2) :
    |(mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).firstMoment i| ≤
      Real.sqrt
        ((mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).secondMoment i) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (mgdAdamRollout_init_firstMoment_sq_le_of_beta_eq cfg warmup grad n θ₀ i hβ1_0 hβ1_1 hβ)

/-- Single-step strict `< η` coordinate displacement bound under equal decay `β₁ = β₂`,
admissible hyperparameters, and the Cauchy–Schwarz invariant `m(i) ^ 2 ≤ v(i)` (in particular,
when initialized at zero moments). -/
theorem abs_mgdAdamStep_params_sub_lt_of_beta_eq {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (G : Fin N → ℝ) (i : Fin N)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2)
    (hcs : (st.firstMoment i) ^ 2 ≤ st.secondMoment i) :
    |(mgdAdamStep cfg st G).params i - st.params i| < cfg.lr := by
  have hm_sq := mgdAdamStep_firstMoment_sq_le_of_beta_eq cfg st G i
    hcfg.beta1_nonneg hcfg.beta1_lt_one.le hβ hcs
  have hm_le : |(mgdAdamStep cfg st G).firstMoment i| ≤
      Real.sqrt ((mgdAdamStep cfg st G).secondMoment i) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hm_sq
  rw [abs_mgdAdamStep_params_sub_eq cfg st G i hcfg.lr_pos.le hcfg.eps_pos,
    div_lt_iff₀ (mgdAdamStep_denom_pos cfg st G i hcfg.eps_pos)]
  nlinarith [hcfg.lr_pos, hcfg.eps_pos]

/-- Under equal decay `β₁ = β₂` and admissible hyperparameters, every coordinate step along
`mgdAdamRollout` initialized at `Optimization.AdamState.init θ₀` strictly satisfies
`|W_{n+1}(i) - W_n(i)| < η` for all `n : ℕ` (both during and after warmup). -/
theorem abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq {N : ℕ}
    (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ) (θ₀ : Fin N → ℝ) (i : Fin N)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) :
    |(mgdAdamRollout cfg warmup grad (n + 1) (Optimization.AdamState.init θ₀)).params i -
        (mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).params i| <
      cfg.lr := by
  set s := mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)
  set η_eff := mgdAdamWarmupLr cfg.lr warmup s.step
  set stepCfg : Optimization.AdamParams := { cfg with lr := η_eff }
  have hη_nonneg : 0 ≤ η_eff := mgdAdamWarmupLr_nonneg hcfg.lr_pos.le warmup s.step
  have hη_le : η_eff ≤ cfg.lr := mgdAdamWarmupLr_le hcfg.lr_pos.le warmup s.step
  have hm_le : |(mgdAdamStep stepCfg s (grad s.step s.params)).firstMoment i| ≤
      Real.sqrt ((mgdAdamStep stepCfg s (grad s.step s.params)).secondMoment i) := by
    simpa [mgdAdamRollout_succ, s, stepCfg] using
      abs_mgdAdamRollout_init_firstMoment_le_sqrt_of_beta_eq cfg warmup grad (n + 1) θ₀ i
        hcfg.beta1_nonneg hcfg.beta1_lt_one.le hβ
  rw [mgdAdamRollout_succ]
  change |(mgdAdamStep stepCfg s (grad s.step s.params)).params i - s.params i| < cfg.lr
  rw [abs_mgdAdamStep_params_sub_eq stepCfg s (grad s.step s.params) i hη_nonneg hcfg.eps_pos,
    div_lt_iff₀ (mgdAdamStep_denom_pos stepCfg s (grad s.step s.params) i hcfg.eps_pos)]
  have hmul1 : η_eff * |(mgdAdamStep stepCfg s (grad s.step s.params)).firstMoment i| ≤
      cfg.lr * |(mgdAdamStep stepCfg s (grad s.step s.params)).firstMoment i| :=
    mul_le_mul_of_nonneg_right hη_le (abs_nonneg _)
  have hmul2 : cfg.lr * |(mgdAdamStep stepCfg s (grad s.step s.params)).firstMoment i| ≤
      cfg.lr * Real.sqrt ((mgdAdamStep stepCfg s (grad s.step s.params)).secondMoment i) :=
    mul_le_mul_of_nonneg_left hm_le hcfg.lr_pos.le
  nlinarith [hcfg.lr_pos, hcfg.eps_pos]

/-- Strict cumulative coordinate drift bound `|W_n(i) - θ₀(i)| < n * η` for `n ≠ 0` along
`mgdAdamRollout` initialized at `Optimization.AdamState.init θ₀` under `β₁ = β₂`. -/
theorem abs_mgdAdamRollout_init_params_sub_lt_of_beta_eq {N : ℕ}
    (cfg : Optimization.AdamParams) (warmup : ℕ)
    (grad : ℕ → (Fin N → ℝ) → (Fin N → ℝ)) (n : ℕ) (θ₀ : Fin N → ℝ) (i : Fin N)
    (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (hn : n ≠ 0) :
    |(mgdAdamRollout cfg warmup grad n (Optimization.AdamState.init θ₀)).params i - θ₀ i| <
      (n : ℝ) * cfg.lr := by
  induction n with
  | zero => contradiction
  | succ m ih =>
    have hstep := abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq cfg warmup grad m θ₀ i hcfg hβ
    have htri := abs_sub_le
      ((mgdAdamRollout cfg warmup grad (m + 1) (Optimization.AdamState.init θ₀)).params i)
      ((mgdAdamRollout cfg warmup grad m (Optimization.AdamState.init θ₀)).params i)
      (θ₀ i)
    by_cases hm : m = 0
    · subst hm
      simp only [mgdAdamRollout_zero, Optimization.AdamState.init_params] at hstep
      simpa using hstep
    · have hprev := (ih hm).le
      push_cast
      linarith

/-! ### Normalization factor and MGD block-accumulation training loop -/

/-- MGD normalization factor `Γ = δ ^ 2 * √K * √(1 + (K - 1) / τ)` for perturbation amplitude
`δ`, perturbed parameter count `K`, and averaging period `τ`. -/
noncomputable def mgdNormFactor (δ : ℝ) (K τ : ℕ) : ℝ :=
  δ ^ 2 * Real.sqrt K * Real.sqrt (1 + ((K : ℝ) - 1) / (τ : ℝ))

/-- Definitional unfolding of `mgdNormFactor`. -/
theorem mgdNormFactor_def (δ : ℝ) (K τ : ℕ) :
    mgdNormFactor δ K τ = δ ^ 2 * Real.sqrt K * Real.sqrt (1 + ((K : ℝ) - 1) / (τ : ℝ)) :=
  rfl

/-- Strict positivity of `mgdNormFactor δ K τ` whenever `δ ≠ 0`, `0 < K`, and `0 < τ`. -/
theorem mgdNormFactor_pos {δ : ℝ} {K τ : ℕ} (hδ : δ ≠ 0) (hK : 0 < K) (hτ : 0 < τ) :
    0 < mgdNormFactor δ K τ := by
  rw [mgdNormFactor_def]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hratio : 0 ≤ ((K : ℝ) - 1) / (τ : ℝ) := div_nonneg (sub_nonneg.mpr hK_ge) hτ_pos.le
  exact mul_pos (mul_pos (sq_pos_iff.mpr hδ) (Real.sqrt_pos.mpr hK_pos))
    (Real.sqrt_pos.mpr (by linarith))

/-- Squared normalization factor identity:
`mgdNormFactor δ K τ ^ 2 = δ ^ 4 * K * (1 + (K - 1) / τ)`. -/
theorem mgdNormFactor_sq (δ : ℝ) (K τ : ℕ) :
    mgdNormFactor δ K τ ^ 2 = δ ^ 4 * K * (1 + ((K : ℝ) - 1) / (τ : ℝ)) := by
  rw [mgdNormFactor_def]
  cases K with
  | zero => simp
  | succ k =>
    have hnonneg : 0 ≤ 1 + (((k + 1 : ℕ) : ℝ) - 1) / (τ : ℝ) := by
      have hsub : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
      rw [hsub]
      exact add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg τ))
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hnonneg]
    ring

/-- Unaveraged (`τ = 1`) specialization of `mgdNormFactor`: `Γ = δ ^ 2 * K`. -/
theorem mgdNormFactor_tau_one (δ : ℝ) (K : ℕ) :
    mgdNormFactor δ K 1 = δ ^ 2 * K := by
  rw [mgdNormFactor_def]
  simp only [Nat.cast_one, div_one, add_sub_cancel]
  rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg K)]

/-- Single-parameter (`K = 1`) specialization of `mgdNormFactor`: `Γ = δ ^ 2`. -/
theorem mgdNormFactor_one_param (δ : ℝ) (τ : ℕ) :
    mgdNormFactor δ 1 τ = δ ^ 2 := by
  simp [mgdNormFactor_def]

/-- Weight-perturbation MGD error signal `e_m = ΔC * θ_m / Γ` for cost change `ΔC`,
normalization factor `Γ`, and perturbation vector `θ : Fin K → ℝ`. -/
noncomputable def mgdWeightErrorSignal {K : ℕ} (ΔC Γ : ℝ) (θ : Fin K → ℝ) : Fin K → ℝ :=
  fun m ↦ ΔC * θ m / Γ

@[simp, grind =]
theorem mgdWeightErrorSignal_apply {K : ℕ} (ΔC Γ : ℝ) (θ : Fin K → ℝ) (m : Fin K) :
    mgdWeightErrorSignal ΔC Γ θ m = ΔC * θ m / Γ := rfl

/-- Node-perturbation MGD error signal `e_{m,j} = ΔC * θ_m * x_j / Γ` for cost change `ΔC`,
normalization factor `Γ`, node perturbation vector `θ : Fin K → ℝ`, and layer input
`x : Fin d → ℝ`. -/
noncomputable def mgdNodeErrorSignal {K d : ℕ} (ΔC Γ : ℝ) (θ : Fin K → ℝ) (x : Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  fun m j ↦ ΔC * θ m * x j / Γ

@[simp, grind =]
theorem mgdNodeErrorSignal_apply {K d : ℕ} (ΔC Γ : ℝ) (θ : Fin K → ℝ) (x : Fin d → ℝ)
    (m : Fin K) (j : Fin d) :
    mgdNodeErrorSignal ΔC Γ θ x m j = ΔC * θ m * x j / Γ := rfl

/-- Factorization of the node-perturbation error signal as the weight-perturbation error signal
multiplied by the presynaptic activation `x j`. -/
theorem mgdNodeErrorSignal_eq_weightErrorSignal_mul {K d : ℕ} (ΔC Γ : ℝ) (θ : Fin K → ℝ)
    (x : Fin d → ℝ) (m : Fin K) (j : Fin d) :
    mgdNodeErrorSignal ΔC Γ θ x m j = mgdWeightErrorSignal ΔC Γ θ m * x j := by
  simp [mul_div_right_comm]

/-- Block gradient accumulator over a `τ`-step MGD integration window:
`G_m = ∑ t : Fin τ, mgdWeightErrorSignal (ΔC t) Γ (θ t) m`. -/
noncomputable def mgdBlockAccum {τ K : ℕ} (ΔC : Fin τ → ℝ) (θ : Fin τ → Fin K → ℝ)
    (Γ : ℝ) (m : Fin K) : ℝ :=
  ∑ t : Fin τ, mgdWeightErrorSignal (ΔC t) Γ (θ t) m

/-- Definitional unfolding of `mgdBlockAccum`. -/
theorem mgdBlockAccum_def {τ K : ℕ} (ΔC : Fin τ → ℝ) (θ : Fin τ → Fin K → ℝ)
    (Γ : ℝ) (m : Fin K) :
    mgdBlockAccum ΔC θ Γ m = ∑ t : Fin τ, mgdWeightErrorSignal (ΔC t) Γ (θ t) m := rfl

/-- End-of-block parameter update `Θ' = Θ - η • G` for learning rate `η`, parameter vector
`Θ : Fin K → ℝ`, and accumulated gradient approximation `G : Fin K → ℝ`. -/
def mgdBlockUpdate {K : ℕ} (η : ℝ) (Θ G : Fin K → ℝ) : Fin K → ℝ :=
  Θ - η • G

/-- Definitional unfolding of `mgdBlockUpdate`. -/
theorem mgdBlockUpdate_def {K : ℕ} (η : ℝ) (Θ G : Fin K → ℝ) :
    mgdBlockUpdate η Θ G = Θ - η • G := rfl

@[simp, grind =]
theorem mgdBlockUpdate_apply {K : ℕ} (η : ℝ) (Θ G : Fin K → ℝ) (m : Fin K) :
    mgdBlockUpdate η Θ G m = Θ m - η * G m := rfl

/-- Rescaling identity for `mgdBlockAccum`: when `Γ ≠ 0`, rescaling the accumulated MGD
gradient signal by `Γ / (τ * δ ^ 2)` yields `(∑ t, ΔC t * θ t m) / (τ * δ ^ 2)`,
matching the MGD gradient estimator for perturbation variance `σ_m ^ 2 = δ ^ 2`. -/
theorem mgdBlockAccum_rescaled {τ K : ℕ} (ΔC : Fin τ → ℝ) (θ : Fin τ → Fin K → ℝ)
    (Γ δ : ℝ) (hΓ : Γ ≠ 0) (m : Fin K) :
    (Γ / ((τ : ℝ) * δ ^ 2)) * mgdBlockAccum ΔC θ Γ m =
      (∑ t : Fin τ, ΔC t * θ t m) / ((τ : ℝ) * δ ^ 2) := by
  rw [mgdBlockAccum_def]
  simp only [mgdWeightErrorSignal_apply]
  rw [← Finset.sum_div, div_mul_div_comm, mul_comm Γ, mul_div_mul_right _ _ hΓ]

/-- Rescaling identity specialized to `Γ = mgdNormFactor δ K τ` when `δ ≠ 0`, `0 < K`,
and `0 < τ`. -/
theorem mgdBlockAccum_rescaled_normFactor {τ K : ℕ} (ΔC : Fin τ → ℝ)
    (θ : Fin τ → Fin K → ℝ) (δ : ℝ) (hδ : δ ≠ 0) (hK : 0 < K) (hτ : 0 < τ)
    (m : Fin K) :
    (mgdNormFactor δ K τ / ((τ : ℝ) * δ ^ 2)) *
        mgdBlockAccum ΔC θ (mgdNormFactor δ K τ) m =
      (∑ t : Fin τ, ΔC t * θ t m) / ((τ : ℝ) * δ ^ 2) :=
  mgdBlockAccum_rescaled ΔC θ (mgdNormFactor δ K τ) δ
    (mgdNormFactor_pos hδ hK hτ).ne' m

/-- Learning-rate absorption identity: updating parameters with `mgdBlockAccum ΔC θ Γ` at
rescaled learning rate `η * (Γ / (τ * δ ^ 2))` equals updating with the exact MGD gradient
estimator `(∑ t, ΔC t * θ t m) / (τ * δ ^ 2)` at learning rate `η`. -/
theorem mgdBlockUpdate_rescaled_eq {τ K : ℕ} (η Γ δ : ℝ) (hΓ : Γ ≠ 0)
    (Θ : Fin K → ℝ) (ΔC : Fin τ → ℝ) (θ : Fin τ → Fin K → ℝ) :
    mgdBlockUpdate (η * (Γ / ((τ : ℝ) * δ ^ 2))) Θ (mgdBlockAccum ΔC θ Γ) =
      mgdBlockUpdate η Θ (fun m ↦ (∑ t : Fin τ, ΔC t * θ t m) / ((τ : ℝ) * δ ^ 2)) := by
  ext m
  simp only [mgdBlockUpdate_apply]
  rw [mul_assoc, mgdBlockAccum_rescaled ΔC θ Γ δ hΓ m]

/-- `B`-block outer MGD training loop: each block `b : ℕ` evaluates a `τ`-step window of
cost changes and perturbations `(ΔC, θ)` at current parameters `Θ`, accumulates
`G = mgdBlockAccum ΔC θ Γ`, updates `Θ ← mgdBlockUpdate η Θ G`, and resets `G` to `0`. -/
noncomputable def mgdOuterRollout {τ K : ℕ} (η Γ : ℝ)
    (blockEval : ℕ → (Fin K → ℝ) → (Fin τ → ℝ) × (Fin τ → Fin K → ℝ)) :
    ℕ → (Fin K → ℝ) → (Fin K → ℝ)
  | 0, Θ₀ => Θ₀
  | b + 1, Θ₀ =>
    let Θ := mgdOuterRollout η Γ blockEval b Θ₀
    let sample := blockEval b Θ
    mgdBlockUpdate η Θ (mgdBlockAccum sample.1 sample.2 Γ)

@[simp, grind =]
theorem mgdOuterRollout_zero {τ K : ℕ} (η Γ : ℝ)
    (blockEval : ℕ → (Fin K → ℝ) → (Fin τ → ℝ) × (Fin τ → Fin K → ℝ))
    (Θ₀ : Fin K → ℝ) :
    mgdOuterRollout η Γ blockEval 0 Θ₀ = Θ₀ := rfl

@[simp, grind =]
theorem mgdOuterRollout_succ {τ K : ℕ} (η Γ : ℝ)
    (blockEval : ℕ → (Fin K → ℝ) → (Fin τ → ℝ) × (Fin τ → Fin K → ℝ))
    (b : ℕ) (Θ₀ : Fin K → ℝ) :
    mgdOuterRollout η Γ blockEval (b + 1) Θ₀ =
      let Θ := mgdOuterRollout η Γ blockEval b Θ₀
      let sample := blockEval b Θ
      mgdBlockUpdate η Θ (mgdBlockAccum sample.1 sample.2 Γ) := rfl

/-- Telescoping block-sum identity for `mgdOuterRollout`. -/
theorem mgdOuterRollout_eq_sub_sum {τ K : ℕ} (η Γ : ℝ)
    (blockEval : ℕ → (Fin K → ℝ) → (Fin τ → ℝ) × (Fin τ → Fin K → ℝ))
    (b : ℕ) (Θ₀ : Fin K → ℝ) :
    mgdOuterRollout η Γ blockEval b Θ₀ =
      Θ₀ - η • ∑ k ∈ Finset.range b,
        let sample := blockEval k (mgdOuterRollout η Γ blockEval k Θ₀)
        mgdBlockAccum sample.1 sample.2 Γ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mgdOuterRollout_succ, mgdBlockUpdate_def, Finset.sum_range_succ, smul_add,
      ← sub_sub, ← ih]

/-! ### Non-vacuity and benchmark witnesses -/

/-- Benchmark witness on `Fin 2 → ℝ` for the `1000`-iteration Adam warmup schedule under
`Optimization.adamDefaultParams`: parameters remain identically equal to `θ₀ = ![1, -1]`
through iteration `1000`, and the post-warmup step `1001` obeys the coordinate step bound
`|W₁₀₀₁(i) - θ₀(i)| ≤ η * |m₁₀₀₁(i)| / ε`. -/
theorem mgdAdam_warmup_1000_witness :
    let cfg := Optimization.adamDefaultParams
    let θ₀ : Fin 2 → ℝ := ![1, -1]
    let grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ ![2, -3]
    cfg.IsAdmissible ∧
      (mgdAdamRollout cfg mgdDefaultWarmup grad 1000
        (Optimization.AdamState.init θ₀)).params = θ₀ ∧
      ∀ i : Fin 2,
        |(mgdAdamRollout cfg mgdDefaultWarmup grad 1001
            (Optimization.AdamState.init θ₀)).params i - θ₀ i| ≤
          cfg.lr *
            |(mgdAdamRollout cfg mgdDefaultWarmup grad 1001
                (Optimization.AdamState.init θ₀)).firstMoment i| / cfg.eps := by
  intro cfg θ₀ grad
  have h1000 :
      (mgdAdamRollout cfg mgdDefaultWarmup grad 1000
        (Optimization.AdamState.init θ₀)).params = θ₀ :=
    mgdAdamRollout_init_warmup_params_eq cfg mgdDefaultWarmup grad 1000 θ₀ (by simp)
  refine ⟨Optimization.adamDefaultParams_isAdmissible, h1000, fun i ↦ ?_⟩
  generalize hs :
      mgdAdamRollout cfg mgdDefaultWarmup grad 1000 (Optimization.AdamState.init θ₀) = s
  have hs_step : s.step = 1000 := by
    rw [← hs, mgdAdamRollout_step, Optimization.AdamState.init_step, Nat.zero_add]
  have hs_params : s.params = θ₀ := by rw [← hs, h1000]
  have hle : mgdDefaultWarmup ≤ s.step := by rw [hs_step, mgdDefaultWarmup_eq]
  have hstepCfg :
      ({ cfg with lr := mgdAdamWarmupLr cfg.lr mgdDefaultWarmup s.step } :
        Optimization.AdamParams) = cfg := by
    ext
    · exact mgdAdamWarmupLr_of_le hle
    · rfl
    · rfl
    · rfl
  have hbound := abs_mgdAdamStep_params_sub_le cfg s (grad s.step s.params) i
    Optimization.adamDefaultParams_isAdmissible
  rw [mgdAdamRollout_succ, hs]
  dsimp only
  rw [hstepCfg, ← congrFun hs_params i]
  exact hbound

/-- Benchmark witness on `Fin 2 → ℝ` for the equal-decay (`β₁ = β₂ = 9 / 10`) Cauchy–Schwarz
step bound: every step along the `1000`-iteration warmup rollout moves each coordinate strictly
by less than `η = 1 / 1000`. -/
theorem mgdAdam_equalDecay_step_lt_witness :
    let cfg : Optimization.AdamParams :=
      { lr := 1 / 1000, beta1 := 9 / 10, beta2 := 9 / 10, eps := 1 / 100000000 }
    let θ₀ : Fin 2 → ℝ := ![1, -1]
    let grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ ![2, -3]
    cfg.IsAdmissible ∧ cfg.beta1 = cfg.beta2 ∧
      ∀ (n : ℕ) (i : Fin 2),
        |(mgdAdamRollout cfg mgdDefaultWarmup grad (n + 1)
            (Optimization.AdamState.init θ₀)).params i -
          (mgdAdamRollout cfg mgdDefaultWarmup grad n
            (Optimization.AdamState.init θ₀)).params i| < cfg.lr := by
  intro cfg θ₀ grad
  have hcfg : cfg.IsAdmissible := by
    rw [Optimization.AdamParams.isAdmissible_iff]
    norm_num [cfg]
  exact ⟨hcfg, rfl, fun n i ↦
    abs_mgdAdamRollout_init_step_lt_lr_of_beta_eq cfg mgdDefaultWarmup grad n θ₀ i hcfg rfl⟩

/-- Benchmark witness on `Fin 2` for `mgdNormFactor`, `mgdBlockAccum`, and
`mgdBlockAccum_rescaled_normFactor` with `δ = 1 / 10`, `K = 2`, and `τ = 2`: verifies strict
positivity of `Γ`, `Γ ^ 2 = 3 / 10000`, and exact recovery of the rescaled MGD gradient
estimator value `10` on coordinate `0`. -/
theorem mgdNormFactor_and_blockAccum_witness :
    let δ : ℝ := 1 / 10
    let ΔC : Fin 2 → ℝ := ![3, -1]
    let θ : Fin 2 → Fin 2 → ℝ := ![ ![1 / 10, -1 / 10], ![1 / 10, 1 / 10] ]
    0 < mgdNormFactor δ 2 2 ∧
      mgdNormFactor δ 2 2 ^ 2 = 3 / 10000 ∧
      (mgdNormFactor δ 2 2 / (((2 : ℕ) : ℝ) * δ ^ 2)) *
          mgdBlockAccum ΔC θ (mgdNormFactor δ 2 2) 0 = 10 := by
  intro δ ΔC θ
  refine ⟨mgdNormFactor_pos (by norm_num) (by omega) (by omega), ?_, ?_⟩
  · rw [mgdNormFactor_sq]
    norm_num
  · rw [mgdBlockAccum_rescaled_normFactor ΔC θ δ (by norm_num) (by omega) (by omega) 0]
    simp [Fin.sum_univ_two, ΔC, θ, δ]
    norm_num

end Papers.arxiv_2501_15403
