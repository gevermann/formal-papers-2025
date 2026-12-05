module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.StochasticRates

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples to Unguarded Deterministic and Stochastic IGAHD Claims

Six self-contained formal counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms are split across `Counterexamples.lean` (the four examples
below) and `StochCounterexamples.lean` (two `ℕ × Bool` stochastic noise counterexamples).

## Main declarations

* `Papers.«arxiv-2509.19561».counterexample_lyaperr_tail_not_summable`:
  disproves summability of the full-energy error inner-product tail `∑ ⟪v_{κ+1}, M_κ⟫` when
  error summability `DetErrorSummable` is omitted as in `lem:lyaperr`.
* `Papers.«arxiv-2509.19561».counterexample_det_grad_sum_without_step_lower_bound`:
  disproves `∑ s_k k^2 ‖∇f(y_k)‖^2 < ∞` when `inf_k s_k = 0`, using `s_k = 1 / (2000 k^3)` on
  the one-dimensional quadratic `f(z) = z^2 / 2`.
* `Papers.«arxiv-2509.19561».counterexample_stoch_grad_sum_without_step_lower_bound`:
  disproves `∑ s_k k^2 condSqNorm` a.s., `∑ s_k k^2 𝔼[‖∇f(y_k)‖^2] < ∞`, and
  `∑ s_k k^2 𝔼[‖∇f(x_k)‖^2] < ∞` under `StochVarSummable`, `StochL2VarSummable`, and proportional
  damping `β_k = √(s_k) / 4 < √(s_k) / 2` when `inf_k s_k = 0`.
* `Papers.«arxiv-2509.19561».counterexample_stoch_exp_rate_without_burnin`:
  disproves the unguarded expectation value bound anchored at `V_0` (without burn-in `V_{k₀}`)
  at iteration `k = 4` with `α = 50`, `s = 1 / 4`, `β = 1 / 8`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Shared Quadratic Objective Helpers -/

section SharedQuad

private lemma quadProblem : ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 := by
  obtain ⟨_, _, hprob, _⟩ := trivialQuadInexactIGAHD; exact hprob

private lemma argminSet_quad_eq_singleton : argminSet (fun z : ℝ ↦ z ^ 2 / 2) = {0} := by
  ext z; rw [mem_argminSet_iff_forall_le, mem_singleton_iff]
  exact ⟨fun hz ↦ sq_eq_zero_iff.1 (le_antisymm (by linarith [hz 0]) (sq_nonneg z)),
    by rintro rfl y; nlinarith [sq_nonneg y]⟩

private lemma zero_mem_argminSet_quad : (0 : ℝ) ∈ argminSet (fun z : ℝ ↦ z ^ 2 / 2) := by
  rw [argminSet_quad_eq_singleton]; exact mem_singleton 0

private lemma sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end SharedQuad

/-! ### Counterexample 1: Lyapunov Tail Divergence Without Error Summability (`lem:lyaperr`) -/

section LyapTailCounterexample

/-- Counterexample to unconditioned full Lyapunov energy `detEnergy` (`lem:lyaperr`): under all
hypotheses of `lem:lyaperr` (`ConvexSmoothProblem`, `IsInexactIGAHD`, `α = 3`, `s k = 1`,
`β k = √(s k) / 2`, `0 ∈ argminSet f`, without error summability `DetErrorSummable`), the
infinite error inner-product tail `⟪detLyapVec ... (κ + 1), detCombinedErr ... κ⟫_ℝ` diverges. -/
theorem counterexample_lyaperr_tail_not_summable :
    ∃ (x y Mx My : ℕ → ℝ) (s β : ℕ → ℝ),
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsInexactIGAHD id x y Mx My s β 3 1 ∧
      (∀ k, 0 ≤ β k ∧ β k ≤ √(s k) / 2) ∧
      (0 : ℝ) ∈ argminSet (fun z : ℝ ↦ z ^ 2 / 2) ∧
      ¬ Summable (fun κ : ℕ ↦
        ⟪detLyapVec id x s β 3 0 (κ + 1), detCombinedErr Mx My s β 3 κ⟫_ℝ) := by
  let s : ℕ → ℝ := fun _ ↦ 1
  let β : ℕ → ℝ := fun _ ↦ 1 / 2
  let Mx : ℕ → ℝ := 0
  let My : ℕ → ℝ := fun _ ↦ 4
  let x : ℕ → ℝ := fun k ↦ if k ≤ 1 then 0 else -4
  let y : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else
      x k + alphaCoeff 3 k * (x k - x (k - 1)) - (1 / 2 : ℝ) * x k +
        ((1 / 2 : ℝ) * (1 - 1 / (k : ℝ))) * x (k - 1)
  refine ⟨x, y, Mx, My, s, β, quadProblem, ?_, fun _ ↦ by norm_num [s, β],
    zero_mem_argminSet_quad, ?_⟩
  · rw [isInexactIGAHD_iff]
    refine ⟨le_rfl, by simp [x], fun _ ↦ ⟨by norm_num [s], by norm_num [s]⟩, fun _ ↦ le_rfl,
      fun _ ↦ by norm_num [s, β], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only [y]; rw [ite_eq_right (by omega)]
      simp [s, β, Mx, smul_eq_mul]
    · dsimp only [x]; rw [ite_eq_right (by omega)]
      simp [s, My, smul_eq_mul]
  · intro hsum
    have hle : ∀ κ : ℕ, 2 ≤ κ →
        ⟪detLyapVec id x s β 3 0 (κ + 1), detCombinedErr Mx My s β 3 κ⟫_ℝ ≤ -1 := by
      intro κ hκ
      have hx_k : x κ = -4 := by dsimp only [x]; exact ite_eq_right (by omega)
      have hx_succ : x (κ + 1) = -4 := by dsimp only [x]; exact ite_eq_right (by omega)
      have hv : detLyapVec id x s β 3 0 (κ + 1) = -4 - (κ : ℝ) := by
        rw [detLyapVec_apply, Nat.add_sub_cancel, hx_k, hx_succ, timeScale_succ]
        simp only [id_eq, sub_zero, s, β, Real.sqrt_one, mul_one, smul_eq_mul]
        ring
      have herr : detCombinedErr Mx My s β 3 κ = 2 * (κ : ℝ) := by
        rw [detCombinedErr_apply, timeScale_succ]
        simp only [Mx, My, s, Pi.zero_apply, smul_eq_mul]
        ring
      rw [hv, herr, RCLike.inner_apply, conj_trivial]
      have hκ2 : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
      nlinarith
    have h01 : (0 : ℝ) ≤ -1 := le_of_tendsto_of_tendsto hsum.tendsto_atTop_zero
      tendsto_const_nhds (eventually_atTop.2 ⟨2, hle⟩)
    linarith

end LyapTailCounterexample

/-! ### Counterexamples 2–3: Deterministic & Stochastic Gradient Sums Without Step Lower Bound -/

section DetCounterexample

private def detStep (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2000 : ℝ) else 1 / (2000 * (k : ℝ) ^ 3)
private def detBeta (η : ℝ) (k : ℕ) : ℝ := η * √(detStep k) / 2

private lemma detStep_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    detStep k = 1 / (2000 * (k : ℝ) ^ 3) := by
  unfold detStep; rw [ite_eq_right_iff]; intro h; exact (hk h).elim

private lemma detStep_pos (k : ℕ) : 0 < detStep k := by
  by_cases hk : k = 0
  · subst hk; simp [detStep]
  · rw [detStep_of_ne_zero hk]
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk); positivity

private lemma detStep_le_init (k : ℕ) : detStep k ≤ 1 / 2000 := by
  by_cases hk : k = 0
  · subst hk; simp [detStep]
  · rw [detStep_of_ne_zero hk]
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hk)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma detStep_succ_le (k : ℕ) : detStep (k + 1) ≤ detStep k := by
  cases k with
  | zero => simp [detStep]
  | succ m =>
      rw [detStep_of_ne_zero (Nat.succ_ne_zero _), detStep_of_ne_zero (Nat.succ_ne_zero _)]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      gcongr

private lemma detBeta_mul_sqrt (η : ℝ) (k : ℕ) :
    detBeta η k * √(detStep k) = η * detStep k / 2 := by
  unfold detBeta
  rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt (detStep_pos k).le]

private def detYStep (η xPrev xCurr : ℝ) (k : ℕ) : ℝ :=
  xCurr + alphaCoeff 3 k * (xCurr - xPrev) - (η * detStep k / 2) * xCurr +
    (η * detStep (k - 1) / 2 * (1 - 1 / (k : ℝ))) * xPrev

private def detPair (η : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | m + 1 =>
      let p := detPair η m
      (p.2, (1 - detStep (m + 1)) * detYStep η p.1 p.2 (m + 1))

private def detX (η : ℝ) (k : ℕ) : ℝ := (detPair η k).1
private def detY (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => detYStep η (detX η m) (detX η (m + 1)) (m + 1)

private lemma detX_step (η : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    detX η (k + 1) = (1 - detStep k) * detY η k := by
  cases k with | zero => omega | succ m => rfl
private lemma detY_step (η : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    detY η k = detYStep η (detX η (k - 1)) (detX η k) k := by
  cases k with | zero => omega | succ m => rfl

private lemma inv_sq_sum_le_two_sub_inv :
    ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Ico 1 (m + 1), (1 / (j : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
      by_cases hn : n = 0
      · subst hn; norm_num
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hstep : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [show 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring]
          exact one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.2 hn1) (by positivity))
            (by push_cast; nlinarith)
        linarith [ih hn1]

private lemma inv_sq_sum_le_two (k : ℕ) : ∑ j ∈ Finset.Ico 1 k, (1 / (j : ℝ) ^ 2) ≤ 2 := by
  cases k with
  | zero => norm_num
  | succ m =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · linarith [inv_sq_sum_le_two_sub_inv m (Nat.pos_of_ne_zero hm),
          show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]

private lemma abs_le_of_sub_one_le {a : ℝ} (h : |a - 1| ≤ 2 / 5) : |a| ≤ 7 / 5 := by
  have := abs_add_le (a - 1) 1; rw [sub_add_cancel, abs_one] at this; linarith

private lemma detY_sub_detX_abs_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hxk : |detX η k| ≤ 2) (hxp : |detX η (k - 1)| ≤ 2) :
    |detY η k - detX η k| ≤
      |alphaCoeff 3 k| * |detX η k - detX η (k - 1)| + detStep k + detStep (k - 1) := by
  rw [detY_step η hk]; unfold detYStep
  rw [show detX η k + alphaCoeff 3 k * (detX η k - detX η (k - 1)) -
        (η * detStep k / 2) * detX η k +
        (η * detStep (k - 1) / 2 * (1 - 1 / (k : ℝ))) * detX η (k - 1) - detX η k =
      alphaCoeff 3 k * (detX η k - detX η (k - 1)) + (-(η * detStep k / 2) * detX η k) +
        ((η * detStep (k - 1) / 2 * (1 - 1 / (k : ℝ))) * detX η (k - 1)) by ring]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1k_nn : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hk1
  have h1k_le : 1 - 1 / (k : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
  have ht1 : |-(η * detStep k / 2) * detX η k| ≤ detStep k := by
    have hs := detStep_pos k
    have hηd : η * detStep k / 2 ≤ detStep k / 2 := by nlinarith
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (detX η k)]
  have ht2 : |(η * detStep (k - 1) / 2 * (1 - 1 / (k : ℝ))) * detX η (k - 1)| ≤
      detStep (k - 1) := by
    have hs0 := detStep_pos (k - 1)
    have hηd : η * detStep (k - 1) / 2 ≤ detStep (k - 1) / 2 := by nlinarith
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) h1k_nn)]
    have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ η * detStep (k - 1) / 2) h1k_le
    nlinarith [abs_nonneg (detX η (k - 1))]
  have h1 := abs_add_le
    (alphaCoeff 3 k * (detX η k - detX η (k - 1)) + (-(η * detStep k / 2) * detX η k))
    ((η * detStep (k - 1) / 2 * (1 - 1 / (k : ℝ))) * detX η (k - 1))
  have h2 := abs_add_le (alphaCoeff 3 k * (detX η k - detX η (k - 1)))
    (-(η * detStep k / 2) * detX η k)
  rw [abs_mul] at h2; linarith

private lemma detX_diff_abs_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hxk : |detX η k| ≤ 2) (hxp : |detX η (k - 1)| ≤ 2) :
    |detX η (k + 1) - detX η k| ≤
      |alphaCoeff 3 k| * |detX η k - detX η (k - 1)| + 3 * detStep k + detStep (k - 1) := by
  rw [detX_step η hk, show (1 - detStep k) * detY η k - detX η k =
      (1 - detStep k) * (detY η k - detX η k) + (-(detStep k * detX η k)) by ring]
  have hs_pos := detStep_pos k; have hs_le := detStep_le_init k
  have h1 : |(1 - detStep k) * (detY η k - detX η k)| ≤ |detY η k - detX η k| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h2 : |-(detStep k * detX η k)| ≤ 2 * detStep k := by
    rw [abs_neg, abs_mul, abs_of_pos hs_pos]; nlinarith
  linarith [abs_add_le ((1 - detStep k) * (detY η k - detX η k)) (-(detStep k * detX η k)),
    detY_sub_detX_abs_le hη0 hη1 hk hxk hxp]

private lemma detX_two_sub_one_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    |detX η 2 - detX η 1| ≤ 1 / 500 := by
  have h := detX_diff_abs_le hη0 hη1 (k := 1) le_rfl (by change |(1 : ℝ)| ≤ 2; norm_num)
    (by change |(1 : ℝ)| ≤ 2; norm_num)
  have h10 : detX η 1 = 1 ∧ detX η 0 = 1 := ⟨rfl, rfl⟩
  rw [h10.1, h10.2, sub_self, abs_zero, mul_zero, zero_add, detStep_of_ne_zero (by omega),
    show detStep 0 = 1 / 2000 by simp [detStep]] at h
  rw [h10.1]; linarith

private lemma detX_vel_step_ge_four {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {k : ℕ} (hk4 : 4 ≤ k)
    (hxk : |detX η k| ≤ 2) (hxp : |detX η (k - 1)| ≤ 2)
    (hvm : (k : ℝ) ^ 2 * |detX η k - detX η (k - 1)| ≤ 1 / 10) :
    ((k + 1 : ℕ) : ℝ) ^ 2 * |detX η (k + 1) - detX η k| ≤ 1 / 10 := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdiff := detX_diff_abs_le hη0 hη1 hk1 hxk hxp
  have ha_nn : 0 ≤ ((k : ℝ) - 3) / (k : ℝ) := div_nonneg (by linarith) hkpos.le
  rw [show alphaCoeff 3 k = ((k : ℝ) - 3) / (k : ℝ) by rw [alphaCoeff_of_pos 3 hk1]; field_simp,
    abs_of_nonneg ha_nn] at hdiff
  have hsp : detStep (k - 1) ≤ 8 / (2000 * (k : ℝ) ^ 3) := by
    have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [detStep_of_ne_zero (by omega), div_le_div_iff₀ (by positivity) (by positivity),
      Nat.cast_sub hk1, Nat.cast_one]
    have := pow_le_pow_left₀ hkpos.le (show (k : ℝ) ≤ 2 * ((k : ℝ) - 1) by linarith) 3
    linarith [show (2 * ((k : ℝ) - 1)) ^ 3 = 8 * ((k : ℝ) - 1) ^ 3 by ring]
  have hprev_le : |detX η k - detX η (k - 1)| ≤ 1 / (10 * (k : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have htermA : ((k + 1 : ℕ) : ℝ) ^ 2 *
      (((k : ℝ) - 3) / (k : ℝ) * |detX η k - detX η (k - 1)|) ≤
      1 / 10 - 1 / (10 * (k : ℝ)) := by
    refine (show ((k + 1 : ℕ) : ℝ) ^ 2 *
        (((k : ℝ) - 3) / (k : ℝ) * |detX η k - detX η (k - 1)|) ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * (((k : ℝ) - 3) / (k : ℝ) * (1 / (10 * (k : ℝ) ^ 2))) by
        gcongr).trans ?_
    rw [show 1 / 10 - 1 / (10 * (k : ℝ)) = ((k : ℝ) - 1) / (10 * (k : ℝ)) by field_simp,
      show ((k + 1 : ℕ) : ℝ) ^ 2 * (((k : ℝ) - 3) / (k : ℝ) * (1 / (10 * (k : ℝ) ^ 2))) =
        (((k : ℝ) + 1) ^ 2 * ((k : ℝ) - 3)) / (10 * (k : ℝ) ^ 3) by push_cast; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_s : 3 * detStep k + detStep (k - 1) ≤ 11 / (2000 * (k : ℝ) ^ 3) := by
    rw [detStep_of_ne_zero (by omega)]
    linarith [show 3 * (1 / (2000 * (k : ℝ) ^ 3)) + 8 / (2000 * (k : ℝ) ^ 3) =
      11 / (2000 * (k : ℝ) ^ 3) by ring]
  have htermB :
      ((k + 1 : ℕ) : ℝ) ^ 2 * (3 * detStep k + detStep (k - 1)) ≤ 1 / (10 * (k : ℝ)) := by
    have hkp1_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by push_cast; nlinarith
    have hnn : 0 ≤ 3 * detStep k + detStep (k - 1) :=
      add_nonneg (by linarith [detStep_pos k]) (detStep_pos (k - 1)).le
    calc ((k + 1 : ℕ) : ℝ) ^ 2 * (3 * detStep k + detStep (k - 1))
        ≤ (4 * (k : ℝ) ^ 2) * (11 / (2000 * (k : ℝ) ^ 3)) := by gcongr
      _ = 44 / (2000 * (k : ℝ)) := by field_simp; ring
      _ ≤ 1 / (10 * (k : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]

private lemma detX_invariant {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ k : ℕ,
      (|detX η k - 1| ≤ (1 / 5 : ℝ) * ∑ j ∈ Finset.Ico 1 k, (1 / (j : ℝ) ^ 2)) ∧
      (1 ≤ k → (k : ℝ) ^ 2 * |detX η k - detX η (k - 1)| ≤ 1 / 10) := fun k ↦ by
  induction k with
  | zero => exact ⟨by change |(1 : ℝ) - 1| ≤ _; norm_num, fun h ↦ by omega⟩
  | succ m ih =>
      rcases ih with ⟨hsum_m, hvel_m⟩
      cases m with
      | zero =>
          exact ⟨by change |(1 : ℝ) - 1| ≤ _; norm_num,
            fun _ ↦ by change _ * |(1 : ℝ) - 1| ≤ _; norm_num⟩
      | succ n =>
          set k := n + 1
          have hk1 : 1 ≤ k := Nat.succ_pos n
          have hxk7 : |detX η k| ≤ 7 / 5 :=
            abs_le_of_sub_one_le (by linarith [inv_sq_sum_le_two k])
          have hxk : |detX η k| ≤ 2 := by linarith
          have hxp : |detX η (k - 1)| ≤ 2 := by
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            have hdv : |detX η k - detX η (k - 1)| ≤ 1 / 10 := by
              nlinarith [hvel_m hk1, abs_nonneg (detX η k - detX η (k - 1))]
            have htri := abs_add_le (detX η k) (-(detX η k - detX η (k - 1)))
            rw [show detX η k + -(detX η k - detX η (k - 1)) = detX η (k - 1) by ring,
              abs_neg] at htri
            linarith
          have hvel_succ : ((k + 1 : ℕ) : ℝ) ^ 2 * |detX η (k + 1) - detX η k| ≤ 1 / 10 := by
            by_cases hk1_eq : k = 1
            · rw [hk1_eq]; norm_num; linarith [detX_two_sub_one_le hη0 hη1]
            · by_cases hk2_eq : k = 2
              · have hdiff := detX_diff_abs_le hη0 hη1 hk1 hxk hxp; rw [hk2_eq] at hdiff ⊢
                rw [alphaCoeff_of_pos 3 (by norm_num), detStep_of_ne_zero (by omega),
                  detStep_of_ne_zero (by omega)] at hdiff
                norm_num at hdiff ⊢; linarith [detX_two_sub_one_le hη0 hη1]
              · by_cases hk3_eq : k = 3
                · have hdiff := detX_diff_abs_le hη0 hη1 hk1 hxk hxp; rw [hk3_eq] at hdiff ⊢
                  rw [alphaCoeff_of_pos 3 (by norm_num), detStep_of_ne_zero (by omega),
                    detStep_of_ne_zero (by omega)] at hdiff
                  norm_num at hdiff ⊢; linarith
                · exact detX_vel_step_ge_four hη0 hη1 (by omega) hxk hxp (hvel_m hk1)
          refine ⟨?_, fun _ ↦ hvel_succ⟩
          have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          have hstep_le : |detX η (k + 1) - detX η k| ≤ (1 / 5 : ℝ) * (1 / (k : ℝ) ^ 2) := by
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
            have hk_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
            rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hkpos)]
            nlinarith [abs_nonneg (detX η (k + 1) - detX η k)]
          have htri : |detX η (k + 1) - 1| ≤ |detX η (k + 1) - detX η k| + |detX η k - 1| := by
            simpa [sub_add_sub_cancel] using abs_add_le (detX η (k + 1) - detX η k) (detX η k - 1)
          linarith

private lemma half_le_detX {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) :
    (1 / 2 : ℝ) ≤ detX η k := by
  have hinv := detX_invariant hη0 hη1 k
  have hsub : |detX η k - 1| ≤ 2 / 5 := by linarith [inv_sq_sum_le_two k, hinv.1]
  linarith [(abs_le.1 hsub).1]

private lemma half_le_detY {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ≤ detY η k := by
  have hinv_k := detX_invariant hη0 hη1 k
  have hxk_sub : |detX η k - 1| ≤ 2 / 5 := by linarith [inv_sq_sum_le_two k, hinv_k.1]
  have hxk : |detX η k| ≤ 2 := by linarith [abs_le_of_sub_one_le hxk_sub]
  have hxp : |detX η (k - 1)| ≤ 2 := by
    linarith [abs_le_of_sub_one_le (show |detX η (k - 1) - 1| ≤ 2 / 5 by
      linarith [inv_sq_sum_le_two (k - 1), (detX_invariant hη0 hη1 (k - 1)).1])]
  have hdy := detY_sub_detX_abs_le hη0 hη1 hk hxk hxp
  have hdy_le : |detY η k - detX η k| ≤ 1 / 10 := by
    by_cases hk1 : k = 1
    · subst hk1; have h10 : detX η 1 = 1 ∧ detX η 0 = 1 := ⟨rfl, rfl⟩
      rw [h10.1, h10.2, sub_self, abs_zero, mul_zero, zero_add] at hdy
      rw [h10.1]; linarith [detStep_le_init 1, detStep_le_init 0]
    · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have ha_abs : |alphaCoeff 3 k| ≤ 1 := by
        rw [alphaCoeff_of_pos 3 hk, abs_le]
        have h3k : (3 : ℝ) / (k : ℝ) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 3 / (k : ℝ) by positivity]⟩
      have hdiff_le : |detX η k - detX η (k - 1)| ≤ 1 / 40 := by
        have h4le : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith [hinv_k.2 hk, abs_nonneg (detX η k - detX η (k - 1))]
      have hmul : |alphaCoeff 3 k| * |detX η k - detX η (k - 1)| ≤ 1 / 40 :=
        (mul_le_mul ha_abs hdiff_le (abs_nonneg _) zero_le_one).trans (by norm_num)
      linarith [detStep_le_init k, detStep_le_init (k - 1)]
  linarith [(abs_le.1 hxk_sub).1, (abs_le.1 hdy_le).1]

private lemma det_harmonic_not_summable {g : ℕ → ℝ} (hg : ∀ k ≥ 1, (1 / 2 : ℝ) ≤ g k) :
    ¬ Summable (fun k : ℕ ↦ detStep k * (k : ℝ) ^ 2 * ‖id (g k)‖ ^ 2) := by
  intro hsum
  have hlow : ∀ k : ℕ, (1 / 8000 : ℝ) * (1 / (k : ℝ)) ≤
      detStep k * (k : ℝ) ^ 2 * ‖id (g k)‖ ^ 2 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
      have hgsq : (1 / 4 : ℝ) ≤ ‖id (g k)‖ ^ 2 := by
        rw [id_eq, Real.norm_eq_abs, sq_abs]; nlinarith [hg k (Nat.pos_of_ne_zero hk)]
      rw [detStep_of_ne_zero hk,
        show 1 / (2000 * (k : ℝ) ^ 3) * (k : ℝ) ^ 2 = 1 / (2000 * (k : ℝ)) by field_simp]
      have := mul_le_mul_of_nonneg_left hgsq (show (0 : ℝ) ≤ 1 / (2000 * (k : ℝ)) by positivity)
      have heq : (1 / 8000 : ℝ) * (1 / (k : ℝ)) = 1 / (2000 * (k : ℝ)) * (1 / 4 : ℝ) := by ring
      linarith
  have hscaled : Summable (fun k : ℕ ↦ (1 / 8000 : ℝ) * (1 / (k : ℝ))) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hlow hsum
  exact Real.not_summable_one_div_natCast (by simpa [mul_assoc] using hscaled.mul_left 8000)

/-- Deterministic counterexample showing that the weighted squared-gradient sum
`∑ s_k k^2 ‖∇f(y_k)‖^2` can diverge when `inf_k s_k = 0`, even for the smooth convex quadratic
`f(z) = z^2 / 2` with zero gradient errors and `β_k = √(s_k) / 2`. -/
theorem counterexample_det_grad_sum_without_step_lower_bound :
    ∃ (x y : ℕ → ℝ) (s β : ℕ → ℝ),
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsInexactIGAHD id x y 0 0 s β 3 1 ∧
      (∀ k, β k = 1 * √(s k) / 2) ∧
      DetErrorSummable s (0 : ℕ → ℝ) 0 ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖id (y k)‖ ^ 2) := by
  refine ⟨detX 1, detY 1, detStep, detBeta 1, quadProblem, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · rw [isInexactIGAHD_iff]
    refine ⟨le_rfl, rfl, fun k ↦ ⟨detStep_pos k, by linarith [detStep_le_init k]⟩,
      detStep_succ_le, fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hsq : 0 < √(detStep k) := Real.sqrt_pos.2 (detStep_pos k)
      exact ⟨by unfold detBeta; positivity, by unfold detBeta; linarith⟩
    · rw [detY_step 1 hk]; unfold detYStep
      simp only [id_eq, Pi.zero_apply, add_zero, smul_eq_mul, detBeta_mul_sqrt]
    · rw [detX_step 1 hk]; simp only [id_eq, Pi.zero_apply, add_zero, smul_eq_mul]; ring
  · rw [detErrorSummable_iff]; refine ⟨?_, ?_⟩ <;> simp [summable_zero]
  · exact det_harmonic_not_summable (fun _ hk ↦ half_le_detY zero_le_one le_rfl hk)

/-- Bounded-iterate strengthening of `counterexample_det_grad_sum_without_step_lower_bound`:
the zero-noise trajectory `x` with `s_k = 1 / (2000 k^3)` and `β_k = √(s_k) / 2` also satisfies
`BddAbove (Set.range fun k ↦ ‖x k‖)`. -/
theorem counterexample_det_grad_sum_without_step_lower_bound_bdd :
    ∃ (x y : ℕ → ℝ) (s β : ℕ → ℝ),
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsInexactIGAHD id x y 0 0 s β 3 1 ∧
      (∀ k, β k = 1 * √(s k) / 2) ∧
      DetErrorSummable s (0 : ℕ → ℝ) 0 ∧
      BddAbove (Set.range fun k ↦ ‖x k‖) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖id (y k)‖ ^ 2) := by
  refine ⟨detX 1, detY 1, detStep, detBeta 1, quadProblem, ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [isInexactIGAHD_iff]
    refine ⟨le_rfl, rfl, fun k ↦ ⟨detStep_pos k, by linarith [detStep_le_init k]⟩,
      detStep_succ_le, fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hsq : 0 < √(detStep k) := Real.sqrt_pos.2 (detStep_pos k)
      exact ⟨by unfold detBeta; positivity, by unfold detBeta; linarith⟩
    · rw [detY_step 1 hk]; unfold detYStep
      simp only [id_eq, Pi.zero_apply, add_zero, smul_eq_mul, detBeta_mul_sqrt]
    · rw [detX_step 1 hk]; simp only [id_eq, Pi.zero_apply, add_zero, smul_eq_mul]; ring
  · rw [detErrorSummable_iff]; refine ⟨?_, ?_⟩ <;> simp [summable_zero]
  · refine ⟨7 / 5, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    have hinv := (detX_invariant zero_le_one le_rfl k).1
    exact abs_le_of_sub_one_le (by linarith [inv_sq_sum_le_two k])
  · exact det_harmonic_not_summable (fun _ hk ↦ half_le_detY zero_le_one le_rfl hk)

/-- Stochastic counterexample showing that even under `StochVarSummable`, `StochL2VarSummable`,
and proportional Hessian-driven damping `β_k = (1 / 2) * √(s_k) / 2` (`0 < β_k < √(s_k) / 2`),
all three `s_k k^2`-weighted gradient sums (`condSqNorm`, `𝔼[‖∇f(y_k)‖²]`, and
`𝔼[‖∇f(x_k)‖²]`) can still diverge when `inf_k s_k = 0`. -/
theorem counterexample_stoch_grad_sum_without_step_lower_bound :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (x y Gx GxPrev Gy : ℕ → Ω → ℝ) (s β : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsStochIGAHD ℱ 𝒢 μ id x y Gx GxPrev Gy 0 0 0 s β 3 1 ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      StochVarSummable ℱ μ (0 : ℕ → Ω → ℝ) 0 0 s ∧
      StochL2VarSummable μ (0 : ℕ → Ω → ℝ) 0 0 s ∧
      (∀ᵐ ω ∂μ, ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 *
        condSqNorm (ℱ k) μ (fun ω' ↦ id (y k ω')) ω)) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖id (y k ω)‖ ^ 2 ∂μ) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖id (x k ω)‖ ^ 2 ∂μ) := by
  let mU : MeasurableSpace Unit := inferInstance
  let ℱ : Filtration ℕ mU := ⟨fun _ ↦ mU, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let μ : Measure Unit := Measure.dirac ()
  let x : ℕ → Unit → ℝ := fun k _ ↦ detX (1 / 2) k
  let y : ℕ → Unit → ℝ := fun k _ ↦ detY (1 / 2) k
  refine ⟨Unit, mU, μ, ℱ, fun _ ↦ mU, x, y, x, fun k _ ↦ detX (1 / 2) (k - 1), y,
    detStep, detBeta (1 / 2), inferInstance, quadProblem, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, rfl, fun k ↦ ⟨detStep_pos k, by linarith [detStep_le_init k]⟩,
      detStep_succ_le, fun k ↦ ?_, fun k hk _ ↦ ?_, fun k hk _ ↦ ?_,
      fun _ _ ↦ by simp, fun _ _ ↦ by dsimp only [x]; simp, fun _ _ ↦ by simp,
      fun _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_zero, fun _ ↦ stronglyMeasurable_zero,
      fun _ ↦ stronglyMeasurable_zero, memLp_const _,
      fun _ ↦ ⟨MemLp.zero, MemLp.zero, MemLp.zero⟩, fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, fun k ↦ by
        rw [show (fun ω : Unit ↦ ⟪(0 : ℕ → Unit → ℝ) k ω, (0 : ℕ → Unit → ℝ) k ω⟫_ℝ) = 0 by
          ext; simp]; simp⟩
    · have hsq : 0 < √(detStep k) := Real.sqrt_pos.2 (detStep_pos k)
      exact ⟨by unfold detBeta; positivity, by unfold detBeta; linarith⟩
    · dsimp only [x, y]; rw [detY_step (1 / 2) hk]; unfold detYStep
      simp only [smul_eq_mul, detBeta_mul_sqrt]
    · dsimp only [x, y]; rw [detX_step (1 / 2) hk]
      simp only [smul_eq_mul]; ring
  · have hEll : InEllPPlus ℱ μ 2
        (fun k ω ↦ detStep k * (k : ℝ) * condStd (ℱ k) μ (0 : Unit → ℝ) ω) := by
      refine inEllPPlus_iff.2 ⟨by norm_num, inEllPlus_iff.2
        ⟨fun k ↦ (stronglyMeasurable_condStd _ _ _).const_mul _,
          fun k ω ↦ mul_nonneg (mul_nonneg (detStep_pos k).le (Nat.cast_nonneg k))
            (condStd_nonneg _ _ _ _)⟩, ae_of_all μ fun ω ↦ ?_⟩
      simp [condStd_apply, condSqNorm_apply, summable_zero]
    have hEllP : InEllPPlus ℱ μ 2
        (fun k ω ↦ detStep (k - 1) * (k : ℝ) * condStd (ℱ k) μ (0 : Unit → ℝ) ω) := by
      refine inEllPPlus_iff.2 ⟨by norm_num, inEllPlus_iff.2
        ⟨fun k ↦ (stronglyMeasurable_condStd _ _ _).const_mul _,
          fun k ω ↦ mul_nonneg (mul_nonneg (detStep_pos (k - 1)).le (Nat.cast_nonneg k))
            (condStd_nonneg _ _ _ _)⟩, ae_of_all μ fun ω ↦ ?_⟩
      simp [condStd_apply, condSqNorm_apply, summable_zero]
    exact stochVarSummable_iff.2 ⟨hEll, hEllP, hEll⟩
  · rw [stochL2VarSummable_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [summable_zero]
  · refine ae_of_all μ fun ω ↦ ?_
    have hconst : (fun k : ℕ ↦ detStep k * (k : ℝ) ^ 2 *
        condSqNorm (ℱ k) μ (fun ω' ↦ id (y k ω')) ω) =
        fun k : ℕ ↦ detStep k * (k : ℝ) ^ 2 * ‖id (detY (1 / 2) k)‖ ^ 2 := by
      ext k
      rw [condSqNorm_apply,
        show (fun ω' : Unit ↦ ‖id (y k ω')‖ ^ 2) = fun _ : Unit ↦ ‖id (detY (1 / 2) k)‖ ^ 2 by rfl,
        condExp_const (ℱ.le k) _, max_eq_right (sq_nonneg _)]
    rw [hconst]
    exact det_harmonic_not_summable (fun _ hk ↦ half_le_detY (by norm_num) (by norm_num) hk)
  · simpa [y, μ] using
      det_harmonic_not_summable (fun _ hk ↦ half_le_detY (by norm_num) (by norm_num) hk)
  · simpa [x, μ] using
      det_harmonic_not_summable (fun k _ ↦ half_le_detX (by norm_num) (by norm_num) k)

end DetCounterexample

/-! ### Counterexample 2: Expectation Rate Without Burn-In Time -/

section BurnInCounterexample

private def burnYStep (xPrev xCurr : ℝ) (k : ℕ) : ℝ :=
  xCurr + alphaCoeff 50 k * (xCurr - xPrev) - (1 / 16 : ℝ) * xCurr +
    ((1 / 16 : ℝ) * (1 - 1 / (k : ℝ))) * xPrev

private def burnPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | m + 1 => let p := burnPair m; (p.2, (3 / 4 : ℝ) * burnYStep p.1 p.2 (m + 1))

private def burnX (k : ℕ) : ℝ := (burnPair k).1
private def burnY : ℕ → ℝ
  | 0 => 0
  | m + 1 => burnYStep (burnX m) (burnX (m + 1)) (m + 1)

private lemma burnX_four_le : burnX 4 ≤ -50 := by
  have ha1 : alphaCoeff 50 1 = -49 := by rw [alphaCoeff_of_pos 50 (by norm_num)]; norm_num
  have ha2 : alphaCoeff 50 2 = -24 := by rw [alphaCoeff_of_pos 50 (by norm_num)]; norm_num
  have ha3 : alphaCoeff 50 3 = -(47 / 3 : ℝ) := by
    rw [alphaCoeff_of_pos 50 (by norm_num)]; norm_num
  have h1 : burnPair 1 = (1, (3 / 4 : ℝ) * burnYStep 1 1 1) := rfl
  have h2 : burnPair 2 =
      ((burnPair 1).2, (3 / 4 : ℝ) * burnYStep (burnPair 1).1 (burnPair 1).2 2) := rfl
  have h3 : burnPair 3 =
      ((burnPair 2).2, (3 / 4 : ℝ) * burnYStep (burnPair 2).1 (burnPair 2).2 3) := rfl
  rw [show burnX 4 = (burnPair 3).2 from rfl, h3, h2, h1]; unfold burnYStep
  rw [ha1, ha2, ha3]; norm_num

/-- Counterexample showing that the unguarded expectation objective-value bound anchored at `V_0`
(rather than a post-burn-in anchor `V_{k₀}`) fails already at iteration `k = 4` for `α = 50`,
`s = 1 / 4`, `β = 1 / 8`, and zero stochastic gradient noise on `f(z) = z^2 / 2`. -/
theorem counterexample_stoch_exp_rate_without_burnin :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (𝒢 : ℕ → MeasurableSpace Unit) (x y Gx GxPrev : ℕ → Unit → ℝ),
      let μ : Measure Unit := Measure.dirac ()
      let s : ℕ → ℝ := fun _ ↦ 1 / 4
      let β : ℕ → ℝ := fun _ ↦ 1 / 8
      let α : ℝ := 50
      let e : ℕ → Unit → ℝ := stochErrorCoeff
        (fun n ↦ condStd (ℱ n) μ (0 : Unit → ℝ))
        (fun n ↦ condStd (ℱ n) μ (0 : Unit → ℝ))
        (fun n ↦ condStd (ℱ n) μ (0 : Unit → ℝ)) s β
      IsProbabilityMeasure μ ∧
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsStochIGAHD ℱ 𝒢 μ id x y Gx GxPrev y 0 0 0 s β α 1 ∧
      0 ∈ argminSet (fun z : ℝ ↦ z ^ 2 / 2) ∧
      ∫ ω, ((x 4 ω) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) ∂μ >
        (((α - 1) ^ 2 / 2) * Metric.infDist (x 0 ()) (argminSet (fun z : ℝ ↦ z ^ 2 / 2)) ^ 2 +
          ∑ i ∈ Finset.Icc (1 : ℕ) 4, (i : ℝ) ^ 2 * ∫ ω, e i ω ∂μ) /
          (s 4 * ((4 : ℝ) - 1) ^ 2) := by
  let mU : MeasurableSpace Unit := inferInstance
  let ℱ : Filtration ℕ mU := ⟨fun _ ↦ mU, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  refine ⟨ℱ, fun _ ↦ mU, fun k _ ↦ burnX k, fun k _ ↦ burnY k, fun k _ ↦ burnX k,
    fun k _ ↦ burnX (k - 1), inferInstance, quadProblem, ?_, zero_mem_argminSet_quad, ?_⟩
  · refine ⟨by norm_num, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl,
      fun _ ↦ ⟨by norm_num, by rw [sqrt_quarter]; norm_num⟩,
      fun k hk _ ↦ ?_, fun k hk _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_zero,
      fun _ ↦ stronglyMeasurable_zero, fun _ ↦ stronglyMeasurable_zero, memLp_const (burnX 0),
      fun _ ↦ ⟨MemLp.zero, MemLp.zero, MemLp.zero⟩, fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, fun k ↦ by
        rw [show (fun ω : Unit ↦ ⟪(0 : ℕ → Unit → ℝ) k ω, (0 : ℕ → Unit → ℝ) k ω⟫_ℝ) = 0 by
          ext; simp]; simp⟩
    · cases k with
      | zero => omega
      | succ m =>
          change burnYStep (burnX m) (burnX (m + 1)) (m + 1) = _
          unfold burnYStep; rw [sqrt_quarter]; simp only [smul_eq_mul, Nat.add_sub_cancel]; ring
    · cases k with
      | zero => omega
      | succ m =>
          change (3 / 4 : ℝ) * burnY (m + 1) = burnY (m + 1) - (1 / 4 : ℝ) • burnY (m + 1)
          simp only [smul_eq_mul]; ring
  · have he0 : ∀ i : ℕ, ∫ ω, stochErrorCoeff
        (fun n ↦ condStd (ℱ n) (Measure.dirac ()) (0 : Unit → ℝ))
        (fun n ↦ condStd (ℱ n) (Measure.dirac ()) (0 : Unit → ℝ))
        (fun n ↦ condStd (ℱ n) (Measure.dirac ()) (0 : Unit → ℝ))
        (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) i ω ∂Measure.dirac () = 0 := fun _ ↦ by
      simp [stochErrorCoeff_apply]
    have hinf : Metric.infDist (burnX 0) (argminSet (fun z : ℝ ↦ z ^ 2 / 2)) = 1 := by
      rw [argminSet_quad_eq_singleton, Metric.infDist_singleton]; change dist (1 : ℝ) 0 = 1
      norm_num
    rw [integral_dirac, hinf]; simp only [he0, mul_zero, Finset.sum_const_zero, add_zero]
    nlinarith [burnX_four_le]

end BurnInCounterexample

end Papers.arxiv_2509_19561

end
