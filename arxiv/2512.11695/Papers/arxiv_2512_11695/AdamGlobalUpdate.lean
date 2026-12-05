module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11695.Regularization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Quantitative Convergence and Step-Size Analysis for the Adam Global Update

Quantitative step-displacement, strong-convexity gradient-residual, single-step zero-regularization
contraction, `L`-smooth objective decrease, and fixed-step-size overshoot analysis for the Adam
global-update solver (`globalUpdateAdam`) from *Particle Image Velocimetry Refinement via Consensus
ADMM for Active Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- **Unconditional Adam rollout step and cumulative displacement bounds**:
  `Papers.arxiv_2512_11695.abs_adamRollout_init_step_le_const`,
  `Papers.arxiv_2512_11695.norm_globalUpdateAdam_sub_le`.
- **Strong-convexity gradient residual bound**:
  `Papers.arxiv_2512_11695.norm_globalUpdateAdam_sub_exact_le_of_grad`.
- **Single-step contraction under zero spatial regularization**:
  `Papers.arxiv_2512_11695.globalUpdateAdam_one_zeroReg_coord`,
  `Papers.arxiv_2512_11695.norm_globalUpdateAdam_one_sub_exact_le`.
- **Single-step objective descent for general nonnegative regularization**:
  `Papers.arxiv_2512_11695.globalUpdateObj_one_adam_le`.
- **Fixed `η = 0.01` overshoot witness**:
  `Papers.arxiv_2512_11695.globalUpdateAdam_paper_overshoot_witness`.

## Source correspondence

Anchored to `sections/method.tex` (L173--192, `arXiv:2512.11695v3`):

- `sections/method.tex` (L173--192):
  `abs_adamRollout_init_step_le_const`, `norm_globalUpdateAdam_sub_le`,
  `norm_globalUpdateAdam_sub_exact_le_of_grad`, `globalUpdateAdam_one_zeroReg_coord`,
  `norm_globalUpdateAdam_one_sub_exact_le`, `globalUpdateObj_one_adam_le`, and
  `globalUpdateAdam_paper_overshoot_witness` (L173 specifies `K₂ = 30, η = 0.01`, whereas L179
  parameterizes `η`; the overshoot witness shows why `η` must be sufficiently small to contract
  monotonically near the minimizer rather than contracting unconditionally for `η = 0.01`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### 1. Unconditional Adam rollout step and cumulative displacement bounds -/

section UnconditionalDisplacement

private lemma adamRollout_init_firstMoment_eq_sum {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    let st : ℕ → Optimization.AdamState ι := fun k ↦
      Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀)
    (st n).firstMoment i =
      (1 - cfg.beta1) * ∑ k ∈ Finset.range n,
        cfg.beta1 ^ (n - 1 - k) * grad k (st k).params i := by
  intro st
  induction n with
  | zero =>
    simp [st]
  | succ n ih =>
    have hstep : (st n).step = n := by
      simp [st]
    have hrec : (st (n + 1)).firstMoment i =
        cfg.beta1 * (st n).firstMoment i + (1 - cfg.beta1) * grad n (st n).params i := by
      simp only [st, Optimization.adamRollout_succ, Optimization.adamStep_firstMoment, hstep]
    rw [hrec, ih, Finset.sum_range_succ, Nat.add_sub_cancel]
    have hcongr : ∑ k ∈ Finset.range n, cfg.beta1 ^ (n - k) * grad k (st k).params i =
        ∑ k ∈ Finset.range n, cfg.beta1 * (cfg.beta1 ^ (n - 1 - k) * grad k (st k).params i) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hcongr, ← Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring

private lemma adamRollout_init_secondMoment_eq_sum {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    let st : ℕ → Optimization.AdamState ι := fun k ↦
      Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀)
    (st n).secondMoment i =
      (1 - cfg.beta2) * ∑ k ∈ Finset.range n,
        cfg.beta2 ^ (n - 1 - k) * (grad k (st k).params i) ^ 2 := by
  intro st
  induction n with
  | zero =>
    simp [st]
  | succ n ih =>
    have hstep : (st n).step = n := by
      simp [st]
    have hrec : (st (n + 1)).secondMoment i =
        cfg.beta2 * (st n).secondMoment i +
          (1 - cfg.beta2) * (grad n (st n).params i) ^ 2 := by
      simp only [st, Optimization.adamRollout_succ, Optimization.adamStep_secondMoment, hstep]
    rw [hrec, ih, Finset.sum_range_succ, Nat.add_sub_cancel]
    have hcongr : ∑ k ∈ Finset.range n, cfg.beta2 ^ (n - k) * (grad k (st k).params i) ^ 2 =
        ∑ k ∈ Finset.range n,
          cfg.beta2 * (cfg.beta2 ^ (n - 1 - k) * (grad k (st k).params i) ^ 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hcongr, ← Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring

private lemma geom_sum_ratio_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((90 / 111 : ℝ) ^ (n - k)) ≤ 37 / 7 := by
  have href : ∑ k ∈ Finset.range (n + 1), ((90 / 111 : ℝ) ^ (n - k)) =
      ∑ m ∈ Finset.range (n + 1), (90 / 111 : ℝ) ^ m := by
    have h := Finset.sum_range_reflect (fun m ↦ (90 / 111 : ℝ) ^ m) (n + 1)
    simpa [Nat.succ_sub_succ_eq_sub] using h
  rw [href, geom_sum_eq (by norm_num)]
  have hpow_nonneg : 0 ≤ (90 / 111 : ℝ) ^ (n + 1) := by positivity
  have halg : ((90 / 111 : ℝ) ^ (n + 1) - 1) / (90 / 111 - 1) =
      37 / 7 - (37 / 7) * (90 / 111 : ℝ) ^ (n + 1) := by ring
  linarith

private lemma one_sub_pow_pos_local {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {t : ℕ} (ht : t ≠ 0) :
    0 < 1 - β ^ t := by
  linarith [pow_lt_one₀ h0 h1 ht]

/-- Unconditional per-step coordinatewise displacement bound `|θ_{n+1}(i) - θ_n(i)| ≤ 73 * η`
for `globalUpdateAdamParams η` (`β₁ = 0.9`, `β₂ = 0.999`, `ε = 10⁻⁸`) along any time-varying
gradient sequence `grad`. -/
theorem abs_adamRollout_init_step_le_const {ι : Type*} {η : ℝ} (hη : 0 < η)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    |(Optimization.adamRollout (globalUpdateAdamParams η) grad (n + 1)
        (Optimization.AdamState.init θ₀)).params i -
      (Optimization.adamRollout (globalUpdateAdamParams η) grad n
        (Optimization.AdamState.init θ₀)).params i| ≤ 73 * η := by
  set cfg := globalUpdateAdamParams η
  set st : ℕ → Optimization.AdamState ι := fun k ↦
    Optimization.adamRollout cfg grad k (Optimization.AdamState.init θ₀)
  set g : ℕ → ℝ := fun k ↦ grad k (st k).params i
  have hm_eq : (st (n + 1)).firstMoment i =
      (1 / 10 : ℝ) * ∑ k ∈ Finset.range (n + 1), (9 / 10 : ℝ) ^ (n - k) * g k := by
    have h := adamRollout_init_firstMoment_eq_sum cfg grad (n + 1) θ₀ i
    simp only [Nat.add_sub_cancel, cfg, globalUpdateAdamParams_beta1] at h
    have h10 : (1 - (9 / 10 : ℝ)) = 1 / 10 := by norm_num
    rw [h10] at h
    exact h
  have hv_eq : (st (n + 1)).secondMoment i =
      (1 / 1000 : ℝ) * ∑ k ∈ Finset.range (n + 1), (999 / 1000 : ℝ) ^ (n - k) * (g k) ^ 2 := by
    have h := adamRollout_init_secondMoment_eq_sum cfg grad (n + 1) θ₀ i
    simp only [Nat.add_sub_cancel, cfg, globalUpdateAdamParams_beta2] at h
    have h1000 : (1 - (999 / 1000 : ℝ)) = 1 / 1000 := by norm_num
    rw [h1000] at h
    exact h
  set r : ℝ := Real.sqrt (999 / 1000)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 999 / 1000 := Real.sq_sqrt (by norm_num)
  let u : ℕ → ℝ := fun k ↦ ((9 / 10 : ℝ) / r) ^ (n - k)
  let v : ℕ → ℝ := fun k ↦ r ^ (n - k) * g k
  have huv : ∑ k ∈ Finset.range (n + 1), (9 / 10 : ℝ) ^ (n - k) * g k =
      ∑ k ∈ Finset.range (n + 1), u k * v k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u, v]
    have hrk : r ^ (n - k) ≠ 0 := pow_ne_zero _ hr_pos.ne'
    rw [div_pow (9 / 10 : ℝ) r (n - k), ← mul_assoc, div_mul_cancel₀ _ hrk]
  have hu_sq : ∑ k ∈ Finset.range (n + 1), u k ^ 2 ≤ 37 / 7 := by
    have hcongr : ∑ k ∈ Finset.range (n + 1), u k ^ 2 =
        ∑ k ∈ Finset.range (n + 1), (90 / 111 : ℝ) ^ (n - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [u]
      rw [← pow_mul, mul_comm (n - k) 2, pow_mul, div_pow, hr_sq]
      norm_num
    rw [hcongr]
    exact geom_sum_ratio_le n
  have hv_sq : ∑ k ∈ Finset.range (n + 1), v k ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (999 / 1000 : ℝ) ^ (n - k) * (g k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v]
    rw [mul_pow, ← pow_mul, mul_comm (n - k) 2, pow_mul, hr_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) u v
  rw [← huv, hv_sq] at hcs
  have hsum_v_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (999 / 1000 : ℝ) ^ (n - k) * (g k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hsum_sq_le : (∑ k ∈ Finset.range (n + 1), (9 / 10 : ℝ) ^ (n - k) * g k) ^ 2 ≤
      (37 / 7 : ℝ) * ∑ k ∈ Finset.range (n + 1), (999 / 1000 : ℝ) ^ (n - k) * (g k) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hu_sq hsum_v_nonneg)
  have hm_sq_le : ((st (n + 1)).firstMoment i) ^ 2 ≤
      (370 / 7 : ℝ) * (st (n + 1)).secondMoment i := by
    rw [hm_eq, hv_eq, mul_pow]
    linarith
  have hstep_eq : (st (n + 1)).step = n + 1 := by simp [st]
  have h2_pos : (0 : ℝ) < 1 - (999 / 1000 : ℝ) ^ (n + 1) :=
    one_sub_pow_pos_local (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  have h1_lb : (1 / 10 : ℝ) ≤ 1 - (9 / 10 : ℝ) ^ (n + 1) := by
    have hpow : (9 / 10 : ℝ) ^ (n + 1) ≤ (9 / 10 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    linarith
  have h2_ub : 1 - (999 / 1000 : ℝ) ^ (n + 1) ≤ 1 := by
    have hpow : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hv_nonneg : 0 ≤ (st (n + 1)).secondMoment i := by
    rw [hv_eq]
    exact mul_nonneg (by norm_num) hsum_v_nonneg
  have hmHat_sq : (Optimization.adamFirstMomentHat cfg (st (n + 1)) i) ^ 2 ≤
      (73 : ℝ) ^ 2 * Optimization.adamSecondMomentHat cfg (st (n + 1)) i := by
    rw [Optimization.adamFirstMomentHat_def, Optimization.adamSecondMomentHat_def, hstep_eq]
    simp only [cfg, globalUpdateAdamParams_beta1, globalUpdateAdamParams_beta2]
    rw [div_pow]
    have hden1_sq : (1 / 100 : ℝ) ≤ (1 - (9 / 10 : ℝ) ^ (n + 1)) ^ 2 := by nlinarith
    have hdiv1 : ((st (n + 1)).firstMoment i) ^ 2 / (1 - (9 / 10 : ℝ) ^ (n + 1)) ^ 2 ≤
        ((st (n + 1)).firstMoment i) ^ 2 / (1 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden1_sq
    have hdiv2 : (st (n + 1)).secondMoment i ≤
        (st (n + 1)).secondMoment i / (1 - (999 / 1000 : ℝ) ^ (n + 1)) :=
      le_div_self hv_nonneg h2_pos h2_ub
    calc
      ((st (n + 1)).firstMoment i) ^ 2 / (1 - (9 / 10 : ℝ) ^ (n + 1)) ^ 2
        ≤ ((st (n + 1)).firstMoment i) ^ 2 / (1 / 100 : ℝ) := hdiv1
      _ = 100 * ((st (n + 1)).firstMoment i) ^ 2 := by ring
      _ ≤ 100 * ((370 / 7 : ℝ) * (st (n + 1)).secondMoment i) := by gcongr
      _ ≤ (73 : ℝ) ^ 2 * (st (n + 1)).secondMoment i := by nlinarith
      _ ≤ (73 : ℝ) ^ 2 *
          ((st (n + 1)).secondMoment i / (1 - (999 / 1000 : ℝ) ^ (n + 1))) := by gcongr
  have hmHat_abs : |Optimization.adamFirstMomentHat cfg (st (n + 1)) i| ≤
      73 * Real.sqrt (Optimization.adamSecondMomentHat cfg (st (n + 1)) i) := by
    have hsqrt := Real.sqrt_le_sqrt hmHat_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 73)] at hsqrt
    exact hsqrt
  have hstep_succ : st (n + 1) =
    Optimization.adamStep cfg (st n) (grad (st n).step (st n).params) :=
    rfl
  rw [show (Optimization.adamRollout (globalUpdateAdamParams η) grad (n + 1)
      (Optimization.AdamState.init θ₀)).params i = (st (n + 1)).params i from rfl,
    show (Optimization.adamRollout (globalUpdateAdamParams η) grad n
      (Optimization.AdamState.init θ₀)).params i = (st n).params i from rfl,
    hstep_succ, Optimization.abs_adamStep_params_sub_eq cfg (st n) (grad (st n).step (st n).params)
      i (globalUpdateAdamParams_lr η ▸ hη.le) (by simp [cfg])]
  rw [← hstep_succ]
  have hden_pos : 0 < Real.sqrt (Optimization.adamSecondMomentHat cfg (st (n + 1)) i) + cfg.eps :=
    Optimization.sqrt_adamSecondMomentHat_add_eps_pos cfg (st (n + 1)) i (by simp [cfg])
  rw [div_le_iff₀ hden_pos]
  have hclr : cfg.lr = η := globalUpdateAdamParams_lr η
  have hceps : 0 < cfg.eps := by simp [cfg]
  rw [hclr]
  nlinarith

private lemma card_grid (H W : ℕ) : Fintype.card (Grid H W) = W * H := by
  change Fintype.card (Fin W × Fin H) = W * H
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Unconditional Euclidean displacement bound for `K₂` steps of `globalUpdateAdam` with gain
`η > 0`: `‖globalUpdateAdam η ... z₀ K₂ - z₀‖ ≤ 73 * √(2 * W * H) * K₂ * η`. -/
theorem norm_globalUpdateAdam_sub_le {H W : ℕ} {η : ℝ} (hη : 0 < η) (N : ℕ)
    (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (uBar dBar z₀ : FlowField (Grid H W)) (K₂ : ℕ) :
    ‖globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ - z₀‖ ≤
      73 * Real.sqrt (2 * (W * H : ℕ)) * (K₂ : ℝ) * η := by
  let gradFn : ℕ → (Fin 2 × Grid H W → ℝ) → (Fin 2 × Grid H W → ℝ) := fun _ z ↦
    WithLp.ofLp (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) (WithLp.toLp 2 z))
  let st : ℕ → Optimization.AdamState (Fin 2 × Grid H W) := fun k ↦
    Optimization.adamRollout (globalUpdateAdamParams η) gradFn k
      (Optimization.AdamState.init (WithLp.ofLp z₀))
  have hcoord : ∀ k : ℕ, ∀ i : Fin 2 × Grid H W, |(st k).params i - z₀ i| ≤ 73 * (k : ℝ) * η := by
    intro k i
    induction k with
    | zero =>
      simp [st]
    | succ k ih =>
      have hstep := abs_adamRollout_init_step_le_const hη gradFn k (WithLp.ofLp z₀) i
      have htri := abs_sub_le ((st (k + 1)).params i) ((st k).params i) (z₀ i)
      push_cast
      linarith
  have hsq : ‖globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ - z₀‖ ^ 2 ≤
      (73 * Real.sqrt (2 * (W * H : ℕ)) * (K₂ : ℝ) * η) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin 2 × Grid H W,
        ‖(globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ - z₀) i‖ ^ 2 ≤
          (73 * (K₂ : ℝ) * η) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have hi : (globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ - z₀) i =
          (st K₂).params i - z₀ i := by
        rw [PiLp.sub_apply, globalUpdateAdam_def, globalUpdateAdamState_def,
          Optimization.adamFeedback_def]
      rw [hi]
      exact sq_le_sq' (neg_le_of_abs_le (hcoord K₂ i)) (le_of_abs_le (hcoord K₂ i))
    calc
      ∑ i : Fin 2 × Grid H W,
          ‖(globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ - z₀) i‖ ^ 2
        ≤ ∑ _i : Fin 2 × Grid H W, (73 * (K₂ : ℝ) * η) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card (Fin 2 × Grid H W) : ℝ) * (73 * (K₂ : ℝ) * η) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 * (W * H : ℕ) : ℝ) * (73 * (K₂ : ℝ) * η) ^ 2 := by
          rw [Fintype.card_prod, Fintype.card_fin, card_grid]
          push_cast
          rfl
      _ = (73 * Real.sqrt (2 * (W * H : ℕ)) * (K₂ : ℝ) * η) ^ 2 := by
          have hsqrt_sq : (Real.sqrt (2 * (W * H : ℕ))) ^ 2 = (2 * (W * H : ℕ) : ℝ) :=
            Real.sq_sqrt (by positivity)
          calc
            (2 * (W * H : ℕ) : ℝ) * (73 * (K₂ : ℝ) * η) ^ 2
              = (Real.sqrt (2 * (W * H : ℕ))) ^ 2 * (73 * (K₂ : ℝ) * η) ^ 2 := by rw [hsqrt_sq]
            _ = (73 * Real.sqrt (2 * (W * H : ℕ)) * (K₂ : ℝ) * η) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

end UnconditionalDisplacement

/-! ### 2. Strong-convexity gradient residual bound -/

section StrongConvexityResidual

/-- Strong-convexity error bound relating distance to the global minimizer `zStar` to the
gradient norm at `globalUpdateAdam ... z₀ K₂`:
`(N * ρ) * ‖z_{K₂} - z*‖ ≤ ‖∇L(z_{K₂})‖`. -/
theorem norm_globalUpdateAdam_sub_exact_le_of_grad {H W N : ℕ} (_hN : 0 < N)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (uBar dBar z₀ zStar : FlowField (Grid H W))
    (hzStar : IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K (uBar + dBar)) Set.univ zStar)
    (η : ℝ) (K₂ : ℕ) :
    ((N : ℝ) * ρ) * ‖globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ - zStar‖ ≤
      ‖globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar)
        (globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂)‖ := by
  have hgrad0 : globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) zStar = 0 :=
    (isMinOn_globalUpdateObj_iff_grad_eq_zero N hρ.le hS hAcc hDiv K (uBar + dBar) zStar).mp hzStar
  have hcoerc := mul_norm_le_norm_globalUpdateGrad_sub N hρ.le hS hAcc hDiv K (uBar + dBar)
    (globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂) zStar
  rw [hgrad0, sub_zero] at hcoerc
  exact hcoerc

end StrongConvexityResidual

/-! ### 3. Explicit `K₂ = 1` contraction when `λ_s = λ_acc = λ_div = 0` -/

section ZeroRegularizationContraction

private lemma globalUpdateGrad_zeroReg {H W : ℕ} (N : ℕ) (ρ : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (target z : FlowField (Grid H W)) :
    globalUpdateGrad N ρ 0 0 0 K target z = ((N : ℝ) * ρ) • (z - target) := by
  simp [globalUpdateGrad_def, pivRegGrad_def]

/-- Exact coordinatewise error recursion after `K₂ = 1` Adam step when
`λ_s = λ_acc = λ_div = 0`:
`z₁(ℓ) - target(ℓ) = (1 - η * (N * ρ) / ((N * ρ) * |z₀(ℓ) - target(ℓ)| + ε)) * (z₀(ℓ) - target(ℓ))`.
-/
theorem globalUpdateAdam_one_zeroReg_coord {H W : ℕ} (η : ℝ) (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) (ℓ : Fin 2 × Grid H W) :
    globalUpdateAdam η N ρ 0 0 0 K uBar dBar z₀ 1 ℓ - (uBar + dBar) ℓ =
      (1 - η * ((N : ℝ) * ρ) /
        (((N : ℝ) * ρ) * |z₀ ℓ - (uBar + dBar) ℓ| + (1 / 100000000 : ℝ))) *
        (z₀ ℓ - (uBar + dBar) ℓ) := by
  have hstep :
      globalUpdateAdam η N ρ 0 0 0 K uBar dBar z₀ 1 ℓ =
        (Optimization.adamStep (globalUpdateAdamParams η)
          (Optimization.AdamState.init (WithLp.ofLp z₀))
          (WithLp.ofLp (globalUpdateGrad N ρ 0 0 0 K (uBar + dBar) z₀))).params ℓ := by
    rw [globalUpdateAdam_def, globalUpdateAdamState_def, Optimization.adamFeedback_succ,
      Optimization.adamFeedback_zero]
    rfl
  rw [hstep, Optimization.adamStep_init_params (globalUpdateAdamParams η)
    (WithLp.ofLp z₀) (WithLp.ofLp (globalUpdateGrad N ρ 0 0 0 K (uBar + dBar) z₀))
    ℓ (by norm_num) (by norm_num)]
  have hg :
      (WithLp.ofLp (globalUpdateGrad N ρ 0 0 0 K (uBar + dBar) z₀)) ℓ =
        ((N : ℝ) * ρ) * (z₀ ℓ - (uBar + dBar) ℓ) := by
    rw [globalUpdateGrad_zeroReg]
    simp
  have hz₀_eq : (WithLp.ofLp z₀) ℓ = z₀ ℓ := rfl
  rw [hz₀_eq, hg, globalUpdateAdamParams_lr, globalUpdateAdamParams_eps]
  have habs_mul : |((N : ℝ) * ρ) * (z₀ ℓ - (uBar + dBar) ℓ)| =
      ((N : ℝ) * ρ) * |z₀ ℓ - (uBar + dBar) ℓ| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hρ)]
  rw [habs_mul]
  ring

/-- Single-step Euclidean contraction of `globalUpdateAdam` (`K₂ = 1`) when
`λ_s = λ_acc = λ_div = 0`, `0 < N`, `0 < ρ`, `0 < η`, and `η * (N * ρ) ≤ 10⁻⁸`. -/
theorem norm_globalUpdateAdam_one_sub_exact_le {H W N : ℕ} (hN : 0 < N) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hstep : η * ((N : ℝ) * ρ) ≤ (1 / 100000000 : ℝ))
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) :
    ‖globalUpdateAdam η N ρ 0 0 0 K uBar dBar z₀ 1 - (uBar + dBar)‖ ≤
      (1 - η * ((N : ℝ) * ρ) /
        (((N : ℝ) * ρ) * ‖z₀ - (uBar + dBar)‖ + (1 / 100000000 : ℝ))) *
        ‖z₀ - (uBar + dBar)‖ := by
  set target : FlowField (Grid H W) := uBar + dBar
  set τ : ℝ := (N : ℝ) * ρ
  set ε : ℝ := (1 / 100000000 : ℝ)
  set cNorm : ℝ := 1 - η * τ / (τ * ‖z₀ - target‖ + ε)
  have hτ_pos : 0 < τ := mul_pos (Nat.cast_pos.mpr hN) hρ
  have hε_pos : 0 < ε := by norm_num
  have hdenNorm_pos : 0 < τ * ‖z₀ - target‖ + ε := by positivity
  have hcNorm_nonneg : 0 ≤ cNorm := by
    dsimp only [cNorm]
    rw [sub_nonneg, div_le_one hdenNorm_pos]
    have h0 : 0 ≤ τ * ‖z₀ - target‖ := by positivity
    linarith
  have hsq : ‖globalUpdateAdam η N ρ 0 0 0 K uBar dBar z₀ 1 - target‖ ^ 2 ≤
      (cNorm * ‖z₀ - target‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hcoord := globalUpdateAdam_one_zeroReg_coord η N hρ.le K uBar dBar z₀ ℓ
    set cCoord : ℝ := 1 - η * τ / (τ * |z₀ ℓ - target ℓ| + ε)
    have hdenCoord_pos : 0 < τ * |z₀ ℓ - target ℓ| + ε := by positivity
    have hcoord_abs_le : |z₀ ℓ - target ℓ| ≤ ‖z₀ - target‖ := by
      have hle := PiLp.norm_apply_le (z₀ - target) ℓ
      simpa [Real.norm_eq_abs] using hle
    have hden_le : τ * |z₀ ℓ - target ℓ| + ε ≤ τ * ‖z₀ - target‖ + ε := by gcongr
    have hfrac_le : η * τ / (τ * ‖z₀ - target‖ + ε) ≤
        η * τ / (τ * |z₀ ℓ - target ℓ| + ε) :=
      div_le_div_of_nonneg_left (by positivity) hdenCoord_pos hden_le
    have hc_le : cCoord ≤ cNorm := sub_le_sub_left hfrac_le 1
    have hc_nonneg : 0 ≤ cCoord := by
      dsimp only [cCoord]
      rw [sub_nonneg, div_le_one hdenCoord_pos]
      have h0 : 0 ≤ τ * |z₀ ℓ - target ℓ| := by positivity
      linarith
    have hcoord' : (globalUpdateAdam η N ρ 0 0 0 K uBar dBar z₀ 1 - target) ℓ =
        cCoord * (z₀ ℓ - target ℓ) := hcoord
    rw [Real.norm_eq_abs, sq_abs, hcoord', Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hc_le) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hcNorm_nonneg (norm_nonneg _))

end ZeroRegularizationContraction

/-! ### 4. General `K₂ = 1` objective-value decrease for `λ_s, λ_acc, λ_div ≥ 0` -/

section GeneralObjectiveDecrease

/-- Single-step objective decrease for `globalUpdateAdam` (`K₂ = 1`) under general nonnegative
weights `λ_s, λ_acc, λ_div ≥ 0` whenever
`0 < η ≤ 10⁻⁸ / globalUpdateLip H W N ρ lamS lamAcc lamDiv K`. -/
theorem globalUpdateObj_one_adam_le {H W N : ℕ} (hN : 0 < N)
    {ρ lamS lamAcc lamDiv η : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (hη : 0 < η) (K : Fin 3 × Fin 3 → ℝ)
    (hstep : η ≤ (1 / 100000000 : ℝ) / globalUpdateLip H W N ρ lamS lamAcc lamDiv K)
    (uBar dBar z₀ : FlowField (Grid H W)) :
    let target : FlowField (Grid H W) := uBar + dBar
    let z₁ : FlowField (Grid H W) := globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ 1
    let g₀ : FlowField (Grid H W) := globalUpdateGrad N ρ lamS lamAcc lamDiv K target z₀
    globalUpdateObj N ρ lamS lamAcc lamDiv K target z₁ ≤
      globalUpdateObj N ρ lamS lamAcc lamDiv K target z₀ -
        (η / 2) * ∑ ℓ : Fin 2 × Grid H W, (g₀ ℓ) ^ 2 / (|g₀ ℓ| + (1 / 100000000 : ℝ)) := by
  intro target z₁ g₀
  set ε : ℝ := (1 / 100000000 : ℝ)
  have hsmooth := hasLipschitzGrad_globalUpdateObj N hρ.le hS hAcc hDiv K target
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq z₀ z₁
  have hL_pos : 0 < globalUpdateLip H W N ρ lamS lamAcc lamDiv K := by
    have hpiv_nn : 0 ≤ pivRegLip H W lamS lamAcc lamDiv K := by
      rw [pivRegLip_def, smoothnessRegLip_def, accelRegLip_def, divRegLip_def]
      positivity
    have hτ_pos : 0 < (N : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hN) hρ
    rw [globalUpdateLip_def]
    linarith
  have hLη : globalUpdateLip H W N ρ lamS lamAcc lamDiv K * η ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ hL_pos]
    exact hstep
  have hdiff : ∀ ℓ : Fin 2 × Grid H W,
      z₁ ℓ - z₀ ℓ = -η * (g₀ ℓ / (|g₀ ℓ| + ε)) := fun ℓ ↦ by
    have h1 : z₁ ℓ =
        (Optimization.adamStep (globalUpdateAdamParams η)
          (Optimization.AdamState.init (WithLp.ofLp z₀)) (WithLp.ofLp g₀)).params ℓ := by
      dsimp only [z₁]
      rw [globalUpdateAdam_def, globalUpdateAdamState_def, Optimization.adamFeedback_succ,
        Optimization.adamFeedback_zero]
      rfl
    rw [h1, Optimization.adamStep_init_params (globalUpdateAdamParams η)
      (WithLp.ofLp z₀) (WithLp.ofLp g₀) ℓ (by norm_num) (by norm_num)]
    have hz₀_eq : (WithLp.ofLp z₀) ℓ = z₀ ℓ := rfl
    have hg₀_eq : (WithLp.ofLp g₀) ℓ = g₀ ℓ := rfl
    rw [hz₀_eq, hg₀_eq, globalUpdateAdamParams_lr, globalUpdateAdamParams_eps]
    ring
  have hinner : ⟪g₀, z₁ - z₀⟫_ℝ =
      -η * ∑ ℓ : Fin 2 × Grid H W, (g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [PiLp.sub_apply, hdiff ℓ, RCLike.inner_apply, conj_trivial]
    ring
  have hquad : (globalUpdateLip H W N ρ lamS lamAcc lamDiv K / 2) * ‖z₁ - z₀‖ ^ 2 ≤
      (η / 2) * ∑ ℓ : Fin 2 × Grid H W, (g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hden_pos : 0 < |g₀ ℓ| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) (by norm_num)
    have hratio : globalUpdateLip H W N ρ lamS lamAcc lamDiv K * η / (|g₀ ℓ| + ε) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith [abs_nonneg (g₀ ℓ)]
    rw [Real.norm_eq_abs, sq_abs, show (z₁ - z₀) ℓ = z₁ ℓ - z₀ ℓ from rfl, hdiff ℓ]
    have hterm_eq :
        (globalUpdateLip H W N ρ lamS lamAcc lamDiv K / 2) * (-η * (g₀ ℓ / (|g₀ ℓ| + ε))) ^ 2 =
          (globalUpdateLip H W N ρ lamS lamAcc lamDiv K * η / (|g₀ ℓ| + ε)) *
            ((η / 2) * ((g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε))) := by
      ring
    have hrhs_nn : 0 ≤ (η / 2) * ((g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε)) := by
      have h1 : 0 ≤ (g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε) := div_nonneg (sq_nonneg _) hden_pos.le
      have h2 : 0 ≤ η / 2 := by positivity
      exact mul_nonneg h2 h1
    calc
      (globalUpdateLip H W N ρ lamS lamAcc lamDiv K / 2) * (-η * (g₀ ℓ / (|g₀ ℓ| + ε))) ^ 2
        = (globalUpdateLip H W N ρ lamS lamAcc lamDiv K * η / (|g₀ ℓ| + ε)) *
            ((η / 2) * ((g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε))) := hterm_eq
      _ ≤ 1 * ((η / 2) * ((g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε))) :=
          mul_le_mul_of_nonneg_right hratio hrhs_nn
      _ = (η / 2) * ((g₀ ℓ) ^ 2 / (|g₀ ℓ| + ε)) := one_mul _
  linarith

end GeneralObjectiveDecrease

/-! ### 5. Fixed `η = 0.01` overshoot witness -/

section OvershootWitness

/-- Concrete `2 × 2` grid witness (`N = 2`, `ρ = 1`, `λ_s = λ_acc = λ_div = 0`, `target = 0`)
showing that for `z₀ = constFlowField ![1 / 1000, 0]`, a single step of `globalUpdateAdam` at the
paper learning rate `η = 0.01` overshoots the exact minimizer `0` in Euclidean norm:
`‖z₀ - 0‖ < ‖globalUpdateAdam (1 / 100) 2 1 0 0 0 discreteLoG3x3 0 0 z₀ 1 - 0‖`. -/
theorem globalUpdateAdam_paper_overshoot_witness :
    let target : FlowField (Grid 2 2) := 0
    let z₀ : FlowField (Grid 2 2) := constFlowField (WithLp.toLp 2 ![1 / 1000, 0])
    ‖z₀ - target‖ <
      ‖globalUpdateAdam (1 / 100) 2 1 0 0 0 discreteLoG3x3 target 0 z₀ 1 - target‖ := by
  intro target z₀
  set z₁ : FlowField (Grid 2 2) :=
    globalUpdateAdam (1 / 100) 2 1 0 0 0 discreteLoG3x3 target 0 z₀ 1
  have hz₀_x : ∀ p : Grid 2 2, z₀ (0, p) = 1 / 1000 := fun p ↦ by
    simp [z₀]
  have hz₀_y : ∀ p : Grid 2 2, z₀ (1, p) = 0 := fun p ↦ by
    simp [z₀]
  have hz₁_x : ∀ p : Grid 2 2,
      z₁ (0, p) = 1 / 1000 - (1 / 100) * ((2 / 1000 : ℝ) / ((2 / 1000 : ℝ) + 1 / 100000000)) :=
    fun p ↦ by
      have hc := globalUpdateAdam_one_zeroReg_coord (1 / 100) 2 zero_le_one
        discreteLoG3x3 target 0 z₀ (0, p)
      have htar : (target + 0) (0, p) = 0 := by simp [target]
      rw [htar, hz₀_x p] at hc
      norm_num at hc ⊢
      linarith
  have hz₁_y : ∀ p : Grid 2 2, z₁ (1, p) = 0 := fun p ↦ by
    have hc := globalUpdateAdam_one_zeroReg_coord (1 / 100) 2 zero_le_one
      discreteLoG3x3 target 0 z₀ (1, p)
    have htar : (target + 0) (1, p) = 0 := by simp [target]
    rw [htar, hz₀_y p] at hc
    norm_num at hc ⊢
    exact hc
  have hnorm0 : ‖z₀ - target‖ ^ 2 = 4 * (1 / 1000 : ℝ) ^ 2 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hz₀_x, hz₀_y, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.card_univ, card_grid, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
  have hnorm1 :
      ‖z₁ - target‖ ^ 2 =
        4 * (1 / 1000 - (1 / 100) * ((2 / 1000 : ℝ) / ((2 / 1000 : ℝ) + 1 / 100000000))) ^ 2 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hz₁_x, hz₁_y, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.card_univ, card_grid, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsq_lt : ‖z₀ - target‖ ^ 2 < ‖z₁ - target‖ ^ 2 := by
    rw [hnorm0, hnorm1]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

end OvershootWitness

end Papers.arxiv_2512_11695
