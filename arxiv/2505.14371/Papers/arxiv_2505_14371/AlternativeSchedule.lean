module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14371.QuantizationBounds
public import Papers.arxiv_2505_14371.StochasticProcess

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Alternative Learning-Rate Schedule, Quasi-Descent, and Squared-Norm Bounds

Formalization of the alternative AdaGrad-type learning-rate schedule, energy and quasi-descent
inequalities, martingale cross-term
vanishing on `RunHistory`, and sum-of-squared-norms bounds for `arXiv:2505.14371v1`.

## Main declarations
- **Schedules & AdaGrad**: `cumDiffSq`, `nodeAvgVec`, `avgFeedback_eq_nodeAvgVec`, `cumFeedbackSq`,
  `altEta`, `altGamma`, `altEta_le_altGamma`, `altEta_antitone`, `altGamma_antitone`, `altPrimalX`,
  `altPrimalX_eq_odaPrimalX`, `cumFeedbackSq_le_two_mul`, `expected_cumFeedbackSq_le_two_mul`,
  `expected_cumFeedbackSq_nodeBatch_le`, `adagrad_power_sum_le`, `sum_div_cumFeedbackSq_shift_le`,
  `inv_altEta_sub_sum_diff_sq_le`.
- **Energy, template & norm bounds**: `odaSurrogateHalfX`, `odaSurrogateHalfX_eq`,
  `energy_identity_oda`, `energy_inequality_oda`, `cross_term_noise_bound_oda`, `quasi_descent_oda`,
  `norm_nodeAvgVec_sub_sq_le_three_lipschitz`, `sum_half_gamma_norm_sub_sq_le`,
  `altMartingaleCross`, `alt_template_inequality`, `altNormBoundA`, `altNormBoundB`,
  `sum_sq_norm_telescoping_le`, `sum_diff_threshold_split_le`,
  `threshold_mu_bound_printed_counterexample`, `sum_sq_norm_alt_pathwise_le`,
  `sum_expected_sq_norm_alt_le`, `integral_altMartingaleCross_eq_zero`.

## Source correspondence
- `asb_model.tex`: `\label{sec:almost_sure_boundedness_model}`,
  `\label{eq:learning_rate_alt}`.
- `appendix.tex`: `\label{lem:lambda_bound}`–`\label{lem:bound_negative_difference_X}`,
  `\label{prop:energy_Q-OptDA+X}`–`\label{lem:template_inequality}`,
  `\label{lem:bound_sum_square_norm_1}`–`\label{lem:bound_on_sum_of_square_norms}`.

## Formalization Notes
- In `arXiv:2505.14371v1`, `appendix.tex`, `\label{lem:bound_sum_square_norm_2}` (lines 1043–1057)
  and `\label{lem:bound_on_sum_of_square_norms}` (line 1079), squaring
  $\eta_{\bar{t}} \ge \frac{1}{12 L^2}$ gives $\mu_{\bar{t}-2} \le 144 L^4$ rather than $114 L^2$
  (or $144 L^2$), hence $3 L^2 \mu_{\bar{t}-2} \le 432 L^6$ rather than $432 L^4$ (refuted on
  $\mathbb{R}$ by `threshold_mu_bound_printed_counterexample` for $L = 2, J = 30, x_1 = 15, t = 3$;
  repaired to $432 L^6 + 24 J^2$ in `sum_diff_threshold_split_le` and `altNormBoundB`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology Papers.arxiv_2505_14371
open MeasureTheory
namespace Papers.arxiv_2505_14371
/-! ### 1. Cumulative Norms, Alternative Learning Rates, and AdaGrad-Type Lemmas -/
section AlternativeLearningRates
variable {E : Type*} [NormedAddCommGroup E]
/-- Cumulative squared iterate difference $\mu_t = \sum_{s=1}^t \|X_s - X_{s+1}\|^2$. -/
def cumDiffSq (X : ℕ → E) (t : ℕ) : ℝ := ∑ s ∈ Finset.Icc 1 t, ‖X s - X (s + 1)‖ ^ 2
/-- Definitional unfolding of `cumDiffSq`. -/
lemma cumDiffSq_def (X : ℕ → E) (t : ℕ) :
    cumDiffSq X t = ∑ s ∈ Finset.Icc 1 t, ‖X s - X (s + 1)‖ ^ 2 := rfl
/-- At $t = 0$, $\mu_0 = 0$. -/
@[simp, grind =] lemma cumDiffSq_zero (X : ℕ → E) : cumDiffSq X 0 = 0 := by simp [cumDiffSq]
/-- Nonnegativity $\mu_t \ge 0$. -/
lemma cumDiffSq_nonneg (X : ℕ → E) (t : ℕ) : 0 ≤ cumDiffSq X t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Monotonicity of $\mu_t$ in $t$. -/
lemma cumDiffSq_mono (X : ℕ → E) : Monotone (cumDiffSq X) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun _ _ _ ↦ sq_nonneg _
section NormedSpace
variable [NormedSpace ℝ E] {K : ℕ}
/-- Node-averaged vector $\bar{V} = \frac{1}{K} \sum_{k=1}^K V_k$ across $K$ nodes. -/
def nodeAvgVec (v : Fin K → E) : E := (1 / (K : ℝ)) • ∑ k : Fin K, v k
/-- Definitional unfolding of `nodeAvgVec`. -/
lemma nodeAvgVec_def (v : Fin K → E) : nodeAvgVec v = (1 / (K : ℝ)) • ∑ k : Fin K, v k := rfl
/-- Compatibility between `avgFeedback` and `nodeAvgVec` at step $t$. -/
lemma avgFeedback_eq_nodeAvgVec (Vhat : ℕ → Fin K → E) (t : ℕ) :
    avgFeedback Vhat t = nodeAvgVec (Vhat t) := by rw [avgFeedback_def, nodeAvgVec_def]
/-- At the zero family, `nodeAvgVec` vanishes. -/
@[simp, grind =] lemma nodeAvgVec_zero : nodeAvgVec (0 : Fin K → E) = 0 := by simp [nodeAvgVec]
/-- Linearity of `nodeAvgVec` over pointwise addition. -/
lemma nodeAvgVec_add (u v : Fin K → E) :
    nodeAvgVec (fun k ↦ u k + v k) = nodeAvgVec u + nodeAvgVec v := by
  simp only [nodeAvgVec_def, Finset.sum_add_distrib, smul_add]
/-- Linearity of `nodeAvgVec` over pointwise subtraction. -/
lemma nodeAvgVec_sub (u v : Fin K → E) :
    nodeAvgVec (fun k ↦ u k - v k) = nodeAvgVec u - nodeAvgVec v := by
  simp only [nodeAvgVec_def, Finset.sum_sub_distrib, smul_sub]
private lemma norm_nodeAvgVec (v : Fin K → E) : ‖nodeAvgVec v‖ = ‖∑ k : Fin K, v k‖ / (K : ℝ) := by
  rw [nodeAvgVec_def, norm_smul, Real.norm_eq_abs, abs_one_div, Nat.abs_cast, one_div_mul_eq_div]
/-- Triangle bound $\|\mathrm{nodeAvgVec}\ v\| \le J$ when $K > 0$ and $\|v_k\| \le J$. -/
lemma norm_nodeAvgVec_le_of_forall_le (hK : 0 < K) {v : Fin K → E} {J : ℝ}
    (hv : ∀ k : Fin K, ‖v k‖ ≤ J) : ‖nodeAvgVec v‖ ≤ J := by
  rw [norm_nodeAvgVec, div_le_iff₀ (Nat.cast_pos.mpr hK)]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ hv k).trans_eq <| by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- Cauchy–Schwarz bound $\|\mathrm{nodeAvgVec}\ v\|^2 \le \frac{1}{K} \sum_{k=1}^K \|v_k\|^2$. -/
lemma norm_nodeAvgVec_sq_le_avg_norm_sq (hK : 0 < K) (v : Fin K → E) :
    ‖nodeAvgVec v‖ ^ 2 ≤ (1 / (K : ℝ)) * ∑ k : Fin K, ‖v k‖ ^ 2 := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [norm_nodeAvgVec, div_pow, one_div_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]
  linarith [mul_le_mul_of_nonneg_right (norm_sum_sq_le_card_mul_sum_norm_sq v) hK_pos.le]
/-- Cumulative squared feedback norm $\lambda_t = \sum_{s=1}^t \|\bar{\hat{V}}_s\|^2$. -/
def cumFeedbackSq (Vhat : ℕ → Fin K → E) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, ‖nodeAvgVec (Vhat s)‖ ^ 2
/-- Definitional unfolding of `cumFeedbackSq`. -/
lemma cumFeedbackSq_def (Vhat : ℕ → Fin K → E) (t : ℕ) :
    cumFeedbackSq Vhat t = ∑ s ∈ Finset.Icc 1 t, ‖nodeAvgVec (Vhat s)‖ ^ 2 := rfl
/-- At $t = 0$, $\lambda_0 = 0$. -/
@[simp, grind =] lemma cumFeedbackSq_zero (Vhat : ℕ → Fin K → E) : cumFeedbackSq Vhat 0 = 0 := by
  simp [cumFeedbackSq]
/-- Nonnegativity $\lambda_t \ge 0$. -/
lemma cumFeedbackSq_nonneg (Vhat : ℕ → Fin K → E) (t : ℕ) : 0 ≤ cumFeedbackSq Vhat t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Monotonicity of $\lambda_t$ in $t$. -/
lemma cumFeedbackSq_mono (Vhat : ℕ → Fin K → E) : Monotone (cumFeedbackSq Vhat) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun _ _ _ ↦ sq_nonneg _
/-- Alternative primary learning-rate schedule $\eta_t = (1 + \lambda_{t-2} + \mu_{t-2})^{-1/2}$. -/
def altEta (Vhat : ℕ → Fin K → E) (X : ℕ → E) (t : ℕ) : ℝ :=
  1 / Real.sqrt (1 + cumFeedbackSq Vhat (t - 2) + cumDiffSq X (t - 2))
/-- Definitional unfolding of `altEta`. -/
lemma altEta_def (Vhat : ℕ → Fin K → E) (X : ℕ → E) (t : ℕ) :
    altEta Vhat X t = 1 / Real.sqrt (1 + cumFeedbackSq Vhat (t - 2) + cumDiffSq X (t - 2)) := rfl
/-- Alternative extrapolation schedule $\gamma_t = (1 + \lambda_{t-2})^{-(1/2 - \hat{q})}$. -/
def altGamma (Vhat : ℕ → Fin K → E) (qHat : ℝ) (t : ℕ) : ℝ :=
  1 / (1 + cumFeedbackSq Vhat (t - 2)) ^ (1 / 2 - qHat)
/-- Definitional unfolding of `altGamma`. -/
lemma altGamma_def (Vhat : ℕ → Fin K → E) (qHat : ℝ) (t : ℕ) :
    altGamma Vhat qHat t = 1 / (1 + cumFeedbackSq Vhat (t - 2)) ^ (1 / 2 - qHat) := rfl
/-- For $t \le 2$, $\eta_t = 1$. -/
lemma altEta_eq_one_of_le_two (Vhat : ℕ → Fin K → E) (X : ℕ → E) {t : ℕ} (ht : t ≤ 2) :
    altEta Vhat X t = 1 := by simp [altEta, Nat.sub_eq_zero_of_le ht]
/-- At $t = 1$, $\eta_1 = 1$. -/
@[simp, grind =] lemma altEta_one (Vhat : ℕ → Fin K → E) (X : ℕ → E) : altEta Vhat X 1 = 1 :=
  altEta_eq_one_of_le_two Vhat X (by decide)
/-- At $t = 2$, $\eta_2 = 1$. -/
@[simp, grind =] lemma altEta_two (Vhat : ℕ → Fin K → E) (X : ℕ → E) : altEta Vhat X 2 = 1 :=
  altEta_eq_one_of_le_two Vhat X le_rfl
/-- Initial primary learning-rate equality $\eta_1 = \eta_2$. -/
lemma altEta_one_eq_two (Vhat : ℕ → Fin K → E) (X : ℕ → E) : altEta Vhat X 1 = altEta Vhat X 2 :=
  by rw [altEta_one, altEta_two]
/-- For $t \le 2$, $\gamma_t = 1$. -/
lemma altGamma_eq_one_of_le_two (Vhat : ℕ → Fin K → E) (qHat : ℝ) {t : ℕ} (ht : t ≤ 2) :
    altGamma Vhat qHat t = 1 := by simp [altGamma, Nat.sub_eq_zero_of_le ht]
/-- At $t = 1$, $\gamma_1 = 1$. -/
@[simp, grind =] lemma altGamma_one (Vhat : ℕ → Fin K → E) (qHat : ℝ) : altGamma Vhat qHat 1 = 1 :=
  altGamma_eq_one_of_le_two Vhat qHat (by decide)
/-- At $t = 2$, $\gamma_2 = 1$. -/
@[simp, grind =] lemma altGamma_two (Vhat : ℕ → Fin K → E) (qHat : ℝ) : altGamma Vhat qHat 2 = 1 :=
  altGamma_eq_one_of_le_two Vhat qHat le_rfl
/-- Initial extrapolation learning-rate equality $\gamma_1 = \gamma_2$. -/
lemma altGamma_one_eq_two (Vhat : ℕ → Fin K → E) (qHat : ℝ) :
    altGamma Vhat qHat 1 = altGamma Vhat qHat 2 := by rw [altGamma_one, altGamma_two]
/-- Strict positivity $0 < \eta_t$. -/
lemma altEta_pos (Vhat : ℕ → Fin K → E) (X : ℕ → E) (t : ℕ) : 0 < altEta Vhat X t :=
  one_div_pos.mpr <| Real.sqrt_pos.mpr <| by
    linarith [cumFeedbackSq_nonneg Vhat (t - 2), cumDiffSq_nonneg X (t - 2)]
/-- Reciprocal identity $1 / \eta_t = \sqrt{1 + \lambda_{t-2} + \mu_{t-2}}$. -/
lemma one_div_altEta (Vhat : ℕ → Fin K → E) (X : ℕ → E) (t : ℕ) :
    1 / altEta Vhat X t = Real.sqrt (1 + cumFeedbackSq Vhat (t - 2) + cumDiffSq X (t - 2)) :=
  one_div_one_div _
/-- Upper bound $\eta_t \le 1$. -/
lemma altEta_le_one (Vhat : ℕ → Fin K → E) (X : ℕ → E) (t : ℕ) : altEta Vhat X t ≤ 1 := by
  have := add_nonneg (cumFeedbackSq_nonneg Vhat (t - 2)) (cumDiffSq_nonneg X (t - 2))
  rw [altEta_def, div_le_one (Real.sqrt_pos.mpr (by linarith))]
  exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
/-- Bound $\eta_t \le 1 / \sqrt{1 + \lambda_{t-2}}$. -/
lemma altEta_le_inv_sqrt_cumFeedbackSq (Vhat : ℕ → Fin K → E) (X : ℕ → E) (t : ℕ) :
    altEta Vhat X t ≤ 1 / Real.sqrt (1 + cumFeedbackSq Vhat (t - 2)) :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [cumFeedbackSq_nonneg Vhat (t - 2)]))
    (Real.sqrt_le_sqrt (by linarith [cumDiffSq_nonneg X (t - 2)]))
/-- Strict positivity $0 < \gamma_t$. -/
lemma altGamma_pos (Vhat : ℕ → Fin K → E) (qHat : ℝ) (t : ℕ) : 0 < altGamma Vhat qHat t :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (by linarith [cumFeedbackSq_nonneg Vhat (t - 2)]) _)
/-- Upper bound $\gamma_t \le 1$ when $\hat{q} \le 1 / 2$. -/
lemma altGamma_le_one (Vhat : ℕ → Fin K → E) {qHat : ℝ} (hq : qHat ≤ 1 / 2) (t : ℕ) :
    altGamma Vhat qHat t ≤ 1 := by
  have h1 : 1 ≤ 1 + cumFeedbackSq Vhat (t - 2) := by linarith [cumFeedbackSq_nonneg Vhat (t - 2)]
  exact (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mpr
    (Real.one_le_rpow h1 (sub_nonneg.mpr hq))
/-- For $\hat{q} \le 1 / 4$, $\gamma_t^2 \le 1 / \sqrt{1 + \lambda_{t-2}}$. -/
lemma altGamma_sq_le_inv_sqrt_cumFeedbackSq (Vhat : ℕ → Fin K → E) {qHat : ℝ} (hq : qHat ≤ 1 / 4)
    (t : ℕ) : altGamma Vhat qHat t ^ 2 ≤ 1 / Real.sqrt (1 + cumFeedbackSq Vhat (t - 2)) := by
  have h1 : 1 ≤ 1 + cumFeedbackSq Vhat (t - 2) := by linarith [cumFeedbackSq_nonneg Vhat (t - 2)]
  rw [altGamma_def, div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    Real.sqrt_eq_rpow]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith))
/-- Scale separation $\eta_t \le \gamma_t$ whenever $0 \le \hat{q}$. -/
theorem altEta_le_altGamma (Vhat : ℕ → Fin K → E) (X : ℕ → E) {qHat : ℝ} (hq0 : 0 ≤ qHat)
    (t : ℕ) : altEta Vhat X t ≤ altGamma Vhat qHat t := by
  have h1 : 1 ≤ 1 + cumFeedbackSq Vhat (t - 2) := by linarith [cumFeedbackSq_nonneg Vhat (t - 2)]
  refine (altEta_le_inv_sqrt_cumFeedbackSq Vhat X t).trans ?_; rw [Real.sqrt_eq_rpow, altGamma_def]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
/-- The primary learning-rate schedule $\eta_t$ is antitone in $t$. -/
theorem altEta_antitone (Vhat : ℕ → Fin K → E) (X : ℕ → E) : Antitone (altEta Vhat X) :=
  fun a _ hab ↦ one_div_le_one_div_of_le (Real.sqrt_pos.mpr <| by
      linarith [cumFeedbackSq_nonneg Vhat (a - 2), cumDiffSq_nonneg X (a - 2)])
    (Real.sqrt_le_sqrt <| by
      linarith [cumFeedbackSq_mono Vhat (Nat.sub_le_sub_right hab 2),
        cumDiffSq_mono X (Nat.sub_le_sub_right hab 2)])
/-- The extrapolation schedule $\gamma_t$ is antitone in $t$ when $\hat{q} \le 1 / 2$. -/
theorem altGamma_antitone (Vhat : ℕ → Fin K → E) {qHat : ℝ} (hq : qHat ≤ 1 / 2) :
    Antitone (altGamma Vhat qHat) := fun a _ hab ↦ one_div_le_one_div_of_le
  (Real.rpow_pos_of_pos (by linarith [cumFeedbackSq_nonneg Vhat (a - 2)]) _)
  (Real.rpow_le_rpow (by linarith [cumFeedbackSq_nonneg Vhat (a - 2)])
    (by linarith [cumFeedbackSq_mono Vhat (Nat.sub_le_sub_right hab 2)]) (sub_nonneg.mpr hq))
/-- Canonical closed-loop primal sequence $X_t = x_1 + \eta_t Y_t$ under the alternative primary
schedule, defined by well-founded recursion on $t$. -/
def altPrimalX (x1 : E) (Vhat : ℕ → Fin K → E) : ℕ → E
  | 0 | 1 => x1
  | t + 2 =>
      let prev : ℕ → E := fun s ↦ if s < t + 2 then altPrimalX x1 Vhat s else 0
      (x1 : E) + (1 / Real.sqrt (1 + cumFeedbackSq Vhat t +
        ∑ s ∈ Finset.Icc 1 t, ‖prev s - prev (s + 1)‖ ^ 2)) • odaDualY Vhat (t + 2)
termination_by t => t
decreasing_by omega
/-- At $t = 0$, `altPrimalX x1 Vhat 0 = x1`. -/
@[simp, grind =] lemma altPrimalX_zero (x1 : E) (Vhat : ℕ → Fin K → E) :
    altPrimalX x1 Vhat 0 = x1 := by rw [altPrimalX]
/-- At $t = 1$, `altPrimalX x1 Vhat 1 = x1`. -/
@[simp, grind =] lemma altPrimalX_one (x1 : E) (Vhat : ℕ → Fin K → E) :
    altPrimalX x1 Vhat 1 = x1 := by rw [altPrimalX]
/-- Closed-loop fixed-point identity for `altPrimalX`. -/
theorem altPrimalX_eq_odaPrimalX (x1 : E) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    altPrimalX x1 Vhat t = odaPrimalX x1 (altEta Vhat (altPrimalX x1 Vhat)) Vhat t := by
  match t with
  | 0 | 1 => simp [odaPrimalX_def]
  | n + 2 =>
      rw [altPrimalX, odaPrimalX_def, altEta_def, Nat.add_sub_cancel, cumDiffSq_def]; congr 5
      exact Finset.sum_congr rfl fun s hs ↦ by
        have := (Finset.mem_Icc.mp hs).2
        simp [show s < n + 2 by omega, show s + 1 < n + 2 by omega]
/-- Stepwise feedback norm bound: $\|\bar{\hat{V}}\|^2 \le 2 (J^2 + \sigma^2)$. -/
theorem norm_nodeAvgVec_add_sq_le_two_mul (hK : 0 < K) (V U : Fin K → E) {J σ : ℝ}
    (hV : (1 / (K : ℝ)) * (∑ k : Fin K, ‖V k‖ ^ 2) ≤ J ^ 2)
    (hU : (1 / (K : ℝ)) * (∑ k : Fin K, ‖U k‖ ^ 2) ≤ σ ^ 2) :
    ‖nodeAvgVec (fun k ↦ V k + U k)‖ ^ 2 ≤ 2 * (J ^ 2 + σ ^ 2) := by
  rw [nodeAvgVec_add]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (nodeAvgVec V) (nodeAvgVec U)) 2
  nlinarith [sq_nonneg (‖nodeAvgVec V‖ - ‖nodeAvgVec U‖),
    norm_nodeAvgVec_sq_le_avg_norm_sq hK V, norm_nodeAvgVec_sq_le_avg_norm_sq hK U]
/-- Pointwise cumulative feedback norm bound $\lambda_T \le 2 T (J^2 + \sigma^2)$. -/
theorem cumFeedbackSq_le_two_mul (Vhat : ℕ → Fin K → E) (T : ℕ) {J σ : ℝ}
    (hstep : ∀ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (Vhat t)‖ ^ 2 ≤ 2 * (J ^ 2 + σ ^ 2)) :
    cumFeedbackSq Vhat T ≤ 2 * (T : ℝ) * (J ^ 2 + σ ^ 2) :=
  (Finset.sum_le_sum hstep).trans_eq <| by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
/-- Expectation bound $\mathbb{E}[\lambda_T] \le 2 T (J^2 + \sigma_{\mathrm{b}}^2)$. -/
theorem expected_cumFeedbackSq_le_two_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V U : Ω → ℕ → Fin K → E) (T : ℕ) {J σBatch : ℝ}
    (hintV : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖nodeAvgVec (fun k ↦ V ω t k + U ω t k)‖ ^ 2) μ)
    (hintU : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖nodeAvgVec (U ω t)‖ ^ 2) μ)
    (hV : ∀ ω, ∀ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (V ω t)‖ ^ 2 ≤ J ^ 2)
    (hU : ∀ t ∈ Finset.Icc 1 T, (∫ ω, ‖nodeAvgVec (U ω t)‖ ^ 2 ∂μ) ≤ σBatch ^ 2) :
    (∫ ω, cumFeedbackSq (fun t k ↦ V ω t k + U ω t k) T ∂μ) ≤
      2 * (T : ℝ) * (J ^ 2 + σBatch ^ 2) := by
  simp_rw [cumFeedbackSq_def]; rw [integral_finsetSum (Finset.Icc 1 T) hintV]
  refine (Finset.sum_le_sum fun t ht ↦ (?_ : _ ≤ 2 * (J ^ 2 + σBatch ^ 2))).trans_eq <| by
    simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
  have hmono := integral_mono (g := fun ω ↦ 2 * J ^ 2 + 2 * ‖nodeAvgVec (U ω t)‖ ^ 2)
    (hintV t ht) ((integrable_const (2 * J ^ 2)).add ((hintU t ht).const_mul 2)) fun ω ↦ by
      rw [nodeAvgVec_add]
      have := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (nodeAvgVec (V ω t)) (nodeAvgVec (U ω t))) 2
      nlinarith [sq_nonneg (‖nodeAvgVec (V ω t)‖ - ‖nodeAvgVec (U ω t)‖), hV ω t ht]
  rw [integral_add (integrable_const _) ((hintU t ht).const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hmono; linarith [hU t ht]
private lemma sub_div_rpow_le_rpow_sub_div {s0 s1 q : ℝ} (hs0 : 0 ≤ s0) (hs1 : 0 < s1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : (s1 - s0) / s1 ^ q ≤ (s1 ^ (1 - q) - s0 ^ (1 - q)) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1; have hs1_1q := Real.rpow_pos_of_pos hs1 (1 - q)
  have hgm := Real.geom_mean_le_arith_mean2_weighted h1q.le hq0 (div_nonneg hs0 hs1.le)
    zero_le_one (sub_add_cancel 1 q); rw [Real.one_rpow, mul_one] at hgm
  have hmul := mul_le_mul_of_nonneg_right
    (show (1 - q) * (1 - s0 / s1) ≤ 1 - (s0 / s1) ^ (1 - q) by linarith) hs1_1q.le
  rw [show (1 - q) * (1 - s0 / s1) * s1 ^ (1 - q) = (1 - q) * ((s1 - s0) / s1 ^ q) by
      rw [one_sub_div hs1.ne', sub_eq_add_neg, Real.rpow_add hs1, Real.rpow_one,
        Real.rpow_neg hs1.le]; field_simp [hs1.ne', (Real.rpow_pos_of_pos hs1 q).ne'],
    show (1 - (s0 / s1) ^ (1 - q)) * s1 ^ (1 - q) = s1 ^ (1 - q) - s0 ^ (1 - q) by
      rw [sub_mul, one_mul, Real.div_rpow hs0 hs1.le, div_mul_cancel₀ _ hs1_1q.ne']] at hmul
  rwa [le_div_iff₀' h1q]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Generalized AdaGrad power-sum inequality for $\varepsilon \ge 0$, $0 \le q < 1$, $a_t \ge 0$. -/
theorem adagrad_power_sum_le (T : ℕ) {ε q : ℝ} (hε : 0 ≤ ε) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a : ℕ → ℝ) (ha : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t) :
    (∑ t ∈ Finset.Icc 1 T, a t / (ε + ∑ s ∈ Finset.Icc 1 t, a s) ^ q) ≤
      (1 / (1 - q)) * (∑ t ∈ Finset.Icc 1 T, a t) ^ (1 - q) := by
  let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s
  refine (Finset.sum_le_sum fun t ht ↦ (?_ : _ ≤ (S t ^ (1 - q) - S (t - 1) ^ (1 - q)) /
      (1 - q))).trans_eq ?_
  · have hSt_eq : S t = S (t - 1) + a t := by
      simpa [S, Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1] using
        Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (t - 1))) a
    have hSt1_nn : 0 ≤ S (t - 1) := Finset.sum_nonneg fun s hs ↦ ha s <|
      Finset.Icc_subset_Icc_right ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2) hs
    by_cases hat0 : a t = 0
    · simp [hat0, hSt_eq]
    · have hSt_pos : 0 < S t := by linarith [lt_of_le_of_ne (ha t ht) (Ne.symm hat0)]
      refine (div_le_div_of_nonneg_left (ha t ht) (Real.rpow_pos_of_pos hSt_pos q)
        (Real.rpow_le_rpow hSt_pos.le (by linarith) hq0)).trans ?_
      rw [show a t = S t - S (t - 1) by linarith]
      exact sub_div_rpow_le_rpow_sub_div hSt1_nn hSt_pos hq0 hq1
  · rw [← Finset.sum_div, ← one_div_mul_eq_div]; congr 1
    have htele : ∀ n, (∑ t ∈ Finset.Icc 1 n, (S t ^ (1 - q) - S (t - 1) ^ (1 - q))) =
        S n ^ (1 - q) - S 0 ^ (1 - q) := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    rw [htele, show S 0 = 0 by simp [S], Real.zero_rpow (sub_pos.mpr hq1).ne', sub_zero]
private lemma sum_shift_sub_le_nat (f : ℕ → ℝ) (hf0 : ∀ k, 0 ≤ f k) (hf_zero : f 0 ≤ 1)
    (T s : ℕ) : (∑ t ∈ Finset.Icc 1 T, (f (t - s) - f t)) ≤ (s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp_rw [show ∀ t : ℕ, f (t - (s + 1)) - f t =
        (f ((t - 1) - s) - f (t - s)) + (f (t - s) - f t) from fun t ↦ by
      rw [show t - (s + 1) = (t - 1) - s by omega]; ring]
    rw [Finset.sum_add_distrib, Nat.cast_add, Nat.cast_one, add_comm (s : ℝ) 1]
    refine add_le_add ?_ ih; clear ih; let g : ℕ → ℝ := fun k ↦ f (k - s)
    have htele : (∑ t ∈ Finset.Icc 1 T, (g (t - 1) - g t)) = if T = 0 then 0 else g 0 - g T := by
      induction T with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ihn]
        rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
    change (∑ t ∈ Finset.Icc 1 T, (g (t - 1) - g t)) ≤ 1; rw [htele]
    split_ifs <;> [norm_num; linarith [show g 0 ≤ 1 by simpa [g] using hf_zero, hf0 (T - s)]]
/-- Shifted AdaGrad fraction sum bound for $\|\bar{\hat{V}}_t\|^2 \le 2(J^2 + \sigma^2)$. -/
theorem sum_div_cumFeedbackSq_shift_le (Vhat : ℕ → Fin K → E) (T s : ℕ) {r J σ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hJσ : 0 ≤ J ^ 2 + σ ^ 2)
    (hstep : ∀ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (Vhat t)‖ ^ 2 ≤ 2 * (J ^ 2 + σ ^ 2)) :
    (∑ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (Vhat t)‖ ^ 2 / (1 + cumFeedbackSq Vhat (t - s)) ^ r) ≤
      cumFeedbackSq Vhat T ^ (1 - r) / (1 - r) + 2 * (s : ℝ) * (J ^ 2 + σ ^ 2) := by
  let f : ℕ → ℝ := fun k ↦ 1 / (1 + cumFeedbackSq Vhat k) ^ r
  have hf_anti : Antitone f := fun a _ hab ↦
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith [cumFeedbackSq_nonneg Vhat a]) r)
      (Real.rpow_le_rpow (by linarith [cumFeedbackSq_nonneg Vhat a])
        (by linarith [cumFeedbackSq_mono Vhat hab]) hr0)
  have hsum : (∑ t ∈ Finset.Icc 1 T,
      ‖nodeAvgVec (Vhat t)‖ ^ 2 / (1 + cumFeedbackSq Vhat (t - s)) ^ r) ≤
      ∑ t ∈ Finset.Icc 1 T, (‖nodeAvgVec (Vhat t)‖ ^ 2 / (1 + cumFeedbackSq Vhat t) ^ r +
        2 * (J ^ 2 + σ ^ 2) * (f (t - s) - f t)) := Finset.sum_le_sum fun t ht ↦ by
    have := mul_le_mul_of_nonneg_right (hstep t ht) (sub_nonneg.mpr (hf_anti (Nat.sub_le t s)))
    have : ‖nodeAvgVec (Vhat t)‖ ^ 2 / (1 + cumFeedbackSq Vhat (t - s)) ^ r =
        ‖nodeAvgVec (Vhat t)‖ ^ 2 / (1 + cumFeedbackSq Vhat t) ^ r +
          ‖nodeAvgVec (Vhat t)‖ ^ 2 * (f (t - s) - f t) := by simp only [f]; ring
    linarith
  have hada := adagrad_power_sum_le T zero_le_one hr0 hr1
    (fun t ↦ ‖nodeAvgVec (Vhat t)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
  have hsh := mul_le_mul_of_nonneg_left
    (sum_shift_sub_le_nat f (fun k ↦ one_div_nonneg.mpr
      (Real.rpow_nonneg (by linarith [cumFeedbackSq_nonneg Vhat k]) r)) (by simp [f]) T s)
    (by linarith : 0 ≤ 2 * (J ^ 2 + σ ^ 2))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [← cumFeedbackSq_def, one_div_mul_eq_div] at hada; linarith
private lemma sqrt_add_le_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
  exact Real.sqrt_le_sqrt <| by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
/-- Inverse primary step-size bound $a / \eta_{T+1} - b \sum \|X_t - X_{t+1}\|^2 / \eta_t$. -/
theorem inv_altEta_sub_sum_diff_sq_le (Vhat : ℕ → Fin K → E) (X : ℕ → E) (T : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a / altEta Vhat X (T + 1) -
      b * (∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / altEta Vhat X t) ≤
      a * Real.sqrt (1 + cumFeedbackSq Vhat (T - 1)) + a ^ 2 / (4 * b) := by
  have h1 : a / altEta Vhat X (T + 1) ≤
      a * Real.sqrt (1 + cumFeedbackSq Vhat (T - 1)) + a * Real.sqrt (cumDiffSq X (T - 1)) := by
    rw [div_eq_mul_one_div, one_div_altEta, show (T + 1) - 2 = T - 1 by omega, ← mul_add]
    exact mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt
      (by linarith [cumFeedbackSq_nonneg Vhat (T - 1)]) (cumDiffSq_nonneg X (T - 1))) ha
  have h2 : cumDiffSq X (T - 1) ≤ ∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / altEta Vhat X t :=
    (cumDiffSq_mono X (Nat.sub_le T 1)).trans <| Finset.sum_le_sum fun t _ ↦
      (le_div_iff₀ (altEta_pos Vhat X t)).mpr
        (mul_le_of_le_one_right (sq_nonneg _) (altEta_le_one _ _ t))
  let x := Real.sqrt (cumDiffSq X (T - 1))
  have hq : a ^ 2 / (4 * b) - (a * x - b * x ^ 2) = b * (x - a / (2 * b)) ^ 2 := by
    field_simp [hb.ne']; ring
  have hx2 : b * x ^ 2 = b * cumDiffSq X (T - 1) := by
    dsimp only [x]; rw [Real.sq_sqrt (cumDiffSq_nonneg X (T - 1))]
  have hnn : 0 ≤ b * (x - a / (2 * b)) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  dsimp only [x] at hq hnn hx2; linarith [mul_le_mul_of_nonneg_left h2 hb.le]
/-- Expanded $\sqrt{\lambda_{T-1}}$ corollary of `inv_altEta_sub_sum_diff_sq_le`. -/
lemma inv_altEta_sub_sum_diff_sq_le_sqrt (Vhat : ℕ → Fin K → E) (X : ℕ → E) (T : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a / altEta Vhat X (T + 1) -
      b * (∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / altEta Vhat X t) ≤
      a * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + a + a ^ 2 / (4 * b) := by
  have := inv_altEta_sub_sum_diff_sq_le Vhat X T ha hb
  have hsqrt := sqrt_add_le_add_sqrt zero_le_one (cumFeedbackSq_nonneg Vhat (T - 1))
  rw [Real.sqrt_one] at hsqrt; linarith [mul_le_mul_of_nonneg_left hsqrt ha]
end NormedSpace
section BatchVariance
variable [InnerProductSpace ℝ E] [CompleteSpace E]
/-- $K$-node batch variance reduction $\mathbb{E}[\lambda_T] \le 2 T (J^2 + \sigma^2 / K)$. -/
theorem expected_cumFeedbackSq_nodeBatch_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K) (A : Fin K → E → E) (U : E → Ω → E)
    (x : ℕ → E) (T : ℕ) {J σ : ℝ} (hA : ∀ k : Fin K, ∀ y : E, ‖A k y‖ ≤ J)
    (hU : IsAbsoluteNoise μ U σ) :
    (∫ ωs : NodeBatch Ω K, cumFeedbackSq (fun t k ↦ A k (x t) + U (x t) (nodeSample ωs k)) T
      ∂nodeBatchMeasure μ K) ≤ 2 * (T : ℝ) * (J ^ 2 + σ ^ 2 / (K : ℝ)) := by
  let ν := nodeBatchMeasure μ K; have hσ : 0 ≤ σ ^ 2 / (K : ℝ) := by positivity
  have hu_int : ∀ t, Integrable (fun ωs ↦ nodeAvgVec (fun k ↦ U (x t) (nodeSample ωs k))) ν :=
    fun t ↦ by simp only [nodeAvgVec_def]; exact (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_comp_nodeSample μ k (hU.integrable (x t))).smul _
  have hu_sq : ∀ t, Integrable (fun ωs ↦ ‖nodeAvgVec (fun k ↦ U (x t) (nodeSample ωs k))‖ ^ 2) ν :=
    fun t ↦ Integrable.mono' ((integrable_finsetSum Finset.univ fun k _ ↦
      integrable_comp_nodeSample μ k (hU.integrable_norm_sq (x t))).const_mul (1 / (K : ℝ)))
      ((continuous_pow 2).comp_aestronglyMeasurable (hu_int t).norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_nodeAvgVec_sq_le_avg_norm_sq hK _)
  rw [← Real.sq_sqrt hσ]
  refine expected_cumFeedbackSq_le_two_mul ν (fun _ t k ↦ A k (x t))
    (fun ωs t k ↦ U (x t) (nodeSample ωs k)) T (fun t _ ↦ ?_) (fun t _ ↦ hu_sq t)
    (fun _ t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_nodeAvgVec_le_of_forall_le hK fun k ↦ hA k (x t)) 2) fun t _ ↦ ?_
  · let v0 := nodeAvgVec (fun k ↦ A k (x t))
    rw [show (fun ωs : NodeBatch Ω K ↦
          ‖nodeAvgVec (fun k ↦ A k (x t) + U (x t) (nodeSample ωs k))‖ ^ 2) =
        fun ωs ↦ (‖v0‖ ^ 2 + 2 * ⟪v0, nodeAvgVec (fun k ↦ U (x t) (nodeSample ωs k))⟫) +
          ‖nodeAvgVec (fun k ↦ U (x t) (nodeSample ωs k))‖ ^ 2 from
      funext fun _ ↦ by rw [nodeAvgVec_add, norm_add_sq_real]]
    exact ((integrable_const _).add
      (((innerSL ℝ v0).integrable_comp (hu_int t)).const_mul 2)).add (hu_sq t)
  · rw [Real.sq_sqrt hσ]; simpa only [← nodeAvgVec_def] using integral_norm_avg_nodeSample_sq_le μ
      (fun _ : Fin K ↦ U (x t)) (fun _ ↦ hU.integrable (x t)) (fun _ ↦ hU.integrable_norm_sq (x t))
      (fun _ ↦ hU.mean_zero (x t)) (fun _ ↦ hU.variance_le (x t))
end BatchVariance
end AlternativeLearningRates
/-! ### 2. Energy Identity, Cross-Term Noise Bound, Quasi-Descent, and Template Inequality -/
section EnergyAndTemplate
variable {E : Type*} [NormedAddCommGroup E]

/-- Three-term squared norm difference bound. -/
lemma norm_sub_sq_le_three_add (a b c d : E) :
    ‖a - d‖ ^ 2 ≤ 3 * ‖a - b‖ ^ 2 + 3 * ‖b - c‖ ^ 2 + 3 * ‖c - d‖ ^ 2 := by
  have htri : ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
    rw [show a - d = (a - b) + (b - c) + (c - d) by abel]
    linarith [norm_add_le (a - b + (b - c)) (c - d), norm_add_le (a - b) (b - c)]
  have := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖), sq_nonneg (‖b - c‖ - ‖c - d‖),
    sq_nonneg (‖c - d‖ - ‖a - b‖)]
private lemma sum_energy_telescope_le (X : ℕ → E) (η : ℕ → ℝ) (p : E) {T : ℕ} (hT : 1 ≤ T)
    (hη_pos : 0 < η (T + 1)) :
    ‖X 1 - p‖ ^ 2 / (2 * η 2) - ‖X 2 - p‖ ^ 2 / (2 * η 2) +
      (∑ t ∈ Finset.Icc 2 T, (‖X t - p‖ ^ 2 / (2 * η t) - ‖X (t + 1) - p‖ ^ 2 / (2 * η (t + 1)) +
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X 1 - p‖ ^ 2)) ≤
      ‖X 1 - p‖ ^ 2 / (2 * η (T + 1)) := by
  suffices h : ‖X 1 - p‖ ^ 2 / (2 * η 2) - ‖X 2 - p‖ ^ 2 / (2 * η 2) +
      (∑ t ∈ Finset.Icc 2 T, (‖X t - p‖ ^ 2 / (2 * η t) - ‖X (t + 1) - p‖ ^ 2 / (2 * η (t + 1)) +
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X 1 - p‖ ^ 2)) =
      ‖X 1 - p‖ ^ 2 / (2 * η (T + 1)) - ‖X (T + 1) - p‖ ^ 2 / (2 * η (T + 1)) by
    rw [h]; linarith [div_nonneg (sq_nonneg ‖X (T + 1) - p‖) (by linarith : 0 ≤ 2 * η (T + 1))]
  clear hη_pos; induction T, hT using Nat.le_induction with
  | base => simp
  | succ m _ ihm => rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ← add_assoc, ihm]; ring
variable [InnerProductSpace ℝ E] {K : ℕ}
/-- Noise-removed surrogate midpoint $\tilde{X}_{t+1/2} = X_{t+1/2} + (\eta_t + \gamma_t) U$. -/
def odaSurrogateHalfX (x1 : E) (η γ : ℕ → ℝ) (V U : ℕ → Fin K → E) (t : ℕ) : E :=
  odaMidpointX x1 γ η (fun s k ↦ V s k + U s k) t + (η t + γ t) • nodeAvgVec (U (t - 1))
/-- Definitional unfolding of `odaSurrogateHalfX`. -/
lemma odaSurrogateHalfX_def (x1 : E) (η γ : ℕ → ℝ) (V U : ℕ → Fin K → E) (t : ℕ) :
    odaSurrogateHalfX x1 η γ V U t =
      odaMidpointX x1 γ η (fun s k ↦ V s k + U s k) t + (η t + γ t) • nodeAvgVec (U (t - 1)) := rfl
/-- Exact noise-cancellation identity for $\tilde{X}_{t+1/2}$ when $2 \le t$. -/
theorem odaSurrogateHalfX_eq (x1 : E) (η γ : ℕ → ℝ) (V U : ℕ → Fin K → E) {t : ℕ} (ht : 2 ≤ t) :
    odaSurrogateHalfX x1 η γ V U t =
      x1 - η t • (∑ s ∈ Finset.Icc 1 (t - 2), nodeAvgVec (fun k ↦ V s k + U s k)) -
        (γ t + η t) • nodeAvgVec (V (t - 1)) := by
  have hts : t - 2 + 1 = t - 1 := by omega
  rw [odaSurrogateHalfX_def, odaMidpointX_def, odaPrimalX_def, odaDualY_def]
  simp_rw [avgFeedback_eq_nodeAvgVec]; rw [← hts, Finset.sum_Icc_succ_top (by omega), hts]
  rw [nodeAvgVec_add]; simp only [neg_add, smul_add, smul_neg, add_smul]; abel
/-- Difference $\tilde{X}_{t+1/2} - X_{t+1/2} = (\eta_t + \gamma_t) \mathbf{U}_{t-1/2}$. -/
@[simp, grind =] lemma odaSurrogateHalfX_sub_odaMidpointX (x1 : E) (η γ : ℕ → ℝ)
    (V U : ℕ → Fin K → E) (t : ℕ) :
    odaSurrogateHalfX x1 η γ V U t - odaMidpointX x1 γ η (fun s k ↦ V s k + U s k) t =
      (η t + γ t) • nodeAvgVec (U (t - 1)) := add_sub_cancel_left _ _
private lemma two_inner_sub_sub (a b c : E) :
    2 * ⟪a - b, b - c⟫ = ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 := by
  rw [show a - c = (a - b) + (b - c) by abel, norm_add_sq_real]; ring
/-- Exact one-step energy identity for optimistic dual averaging iterates. -/
theorem energy_identity_oda (x1 : E) (η γ : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (p : E)
    {t : ℕ} (ht : 1 ≤ t) (hηt : η t ≠ 0) (hηt1 : η (t + 1) ≠ 0) :
    ‖odaPrimalX x1 η Vhat (t + 1) - p‖ ^ 2 / η (t + 1) =
      ‖odaPrimalX x1 η Vhat t - p‖ ^ 2 / η t -
        ‖odaPrimalX x1 η Vhat t - odaPrimalX x1 η Vhat (t + 1)‖ ^ 2 / η t +
        (1 / η (t + 1) - 1 / η t) * (‖odaPrimalX x1 η Vhat 1 - p‖ ^ 2 -
          ‖odaPrimalX x1 η Vhat 1 - odaPrimalX x1 η Vhat (t + 1)‖ ^ 2) -
        2 * ⟪nodeAvgVec (Vhat t), odaMidpointX x1 γ η Vhat t - p⟫ -
        2 * γ t * ⟪nodeAvgVec (Vhat t), nodeAvgVec (Vhat (t - 1))⟫ +
        2 * ⟪nodeAvgVec (Vhat t), odaPrimalX x1 η Vhat t - odaPrimalX x1 η Vhat (t + 1)⟫ := by
  let X := odaPrimalX x1 η Vhat
  have hv : nodeAvgVec (Vhat t) =
      (1 / η t) • (X t - X (t + 1)) + (1 / η (t + 1) - 1 / η t) • (x1 - X (t + 1)) := by
    rw [← avgFeedback_eq_nodeAvgVec, ← avgFeedback_eq_odaPrimalX_sub x1 η Vhat ht hηt hηt1]
    simp only [X, smul_sub, sub_smul]; abel
  have hinner1 : 2 * ⟪nodeAvgVec (Vhat t), X (t + 1) - p⟫ =
      ‖X t - p‖ ^ 2 / η t - ‖X (t + 1) - p‖ ^ 2 / η (t + 1) - ‖X t - X (t + 1)‖ ^ 2 / η t +
        (1 / η (t + 1) - 1 / η t) * (‖x1 - p‖ ^ 2 - ‖x1 - X (t + 1)‖ ^ 2) := by
    nth_rw 1 [hv]; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
    have h1 := two_inner_sub_sub (X t) (X (t + 1)) p; have h2 := two_inner_sub_sub x1 (X (t + 1)) p
    linear_combination (1 / η t) * h1 + (1 / η (t + 1) - 1 / η t) * h2
  have hinner2 : ⟪nodeAvgVec (Vhat t), X (t + 1) - p⟫ =
      ⟪nodeAvgVec (Vhat t), odaMidpointX x1 γ η Vhat t - p⟫ +
        γ t * ⟪nodeAvgVec (Vhat t), nodeAvgVec (Vhat (t - 1))⟫ -
        ⟪nodeAvgVec (Vhat t), X t - X (t + 1)⟫ := by
    rw [show X (t + 1) - p =
        (odaMidpointX x1 γ η Vhat t - p) + γ t • nodeAvgVec (Vhat (t - 1)) - (X t - X (t + 1)) by
      dsimp only [X]; rw [odaMidpointX_def, avgFeedback_eq_nodeAvgVec]; abel,
      inner_sub_right, inner_add_right, inner_smul_right]
  rw [odaPrimalX_one]; dsimp only [X] at hinner1 hinner2; linarith
private lemma two_inner_le_mul_sq_add_div_sq (u v : E) {c : ℝ} (hc : 0 < c) :
    2 * ⟪u, v⟫ ≤ c * ‖u‖ ^ 2 + ‖v‖ ^ 2 / c := by
  have := mul_le_mul_of_nonneg_left (real_inner_le_norm u v) zero_le_two
  have : c * ‖u‖ ^ 2 + ‖v‖ ^ 2 / c - 2 * (‖u‖ * ‖v‖) = (c * ‖u‖ - ‖v‖) ^ 2 / c := by
    field_simp [hc.ne']; ring
  linarith [div_nonneg (sq_nonneg (c * ‖u‖ - ‖v‖)) hc.le]
/-- One-step energy inequality for optimistic dual averaging when $0 < \eta_{t+1} \le \eta_t$. -/
theorem energy_inequality_oda (x1 : E) (η γ : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (p : E)
    {t : ℕ} (ht : 1 ≤ t) (hη_pos : 0 < η (t + 1)) (hη_le : η (t + 1) ≤ η t) :
    ‖odaPrimalX x1 η Vhat (t + 1) - p‖ ^ 2 / η (t + 1) ≤
      ‖odaPrimalX x1 η Vhat t - p‖ ^ 2 / η t +
        (1 / η (t + 1) - 1 / η t) * ‖odaPrimalX x1 η Vhat 1 - p‖ ^ 2 -
        2 * ⟪nodeAvgVec (Vhat t), odaMidpointX x1 γ η Vhat t - p⟫ -
        2 * γ t * ⟪nodeAvgVec (Vhat t), nodeAvgVec (Vhat (t - 1))⟫ +
        η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 +
        min (η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 -
          ‖odaPrimalX x1 η Vhat t - odaPrimalX x1 η Vhat (t + 1)‖ ^ 2 / (2 * η t)) 0 := by
  let X := odaPrimalX x1 η Vhat; have hηt_pos : 0 < η t := lt_of_lt_of_le hη_pos hη_le
  have hid := energy_identity_oda x1 η γ Vhat p ht hηt_pos.ne' hη_pos.ne'
  have hinv_nn := sub_nonneg.mpr (one_div_le_one_div_of_le hη_pos hη_le)
  have hdrop : (1 / η (t + 1) - 1 / η t) * (‖X 1 - p‖ ^ 2 - ‖X 1 - X (t + 1)‖ ^ 2) ≤
      (1 / η (t + 1) - 1 / η t) * ‖X 1 - p‖ ^ 2 := by nlinarith [sq_nonneg ‖X 1 - X (t + 1)‖]
  have hy1 := two_inner_le_mul_sq_add_div_sq (nodeAvgVec (Vhat t)) (X t - X (t + 1)) hηt_pos
  have hy2 := two_inner_le_mul_sq_add_div_sq (nodeAvgVec (Vhat t)) (X t - X (t + 1))
    (mul_pos zero_lt_two hηt_pos)
  have hhalf : ‖X t - X (t + 1)‖ ^ 2 / η t = 2 * (‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) := by ring
  have hmin : 2 * ⟪nodeAvgVec (Vhat t), X t - X (t + 1)⟫ - ‖X t - X (t + 1)‖ ^ 2 / η t ≤
      η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 +
        min (η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 - ‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) 0 := by
    rw [add_min]; exact le_min (by linarith) (by linarith)
  dsimp only [X] at hdrop hmin; linarith
/-- Pointwise cross-term expansion and $L$-Lipschitz bound via $\tilde{X}_{t+1/2}$. -/
theorem cross_term_noise_bound_oda (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E)
    {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (V U : ℕ → Fin K → E) {t : ℕ}
    (hγ : 0 ≤ γ t) (hVt : ∀ k, V t k = A k (odaMidpointX x1 γ η (fun s j ↦ V s j + U s j) t)) :
    -2 * γ t * ⟪nodeAvgVec (fun k ↦ V t k + U t k),
        nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)⟫ ≤
      -γ t * ‖nodeAvgVec (V t)‖ ^ 2 - γ t * ‖nodeAvgVec (V (t - 1))‖ ^ 2 +
        γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 +
        L * (γ t ^ 2 + (γ t + η t) ^ 2) * ‖nodeAvgVec (U (t - 1))‖ ^ 2 -
        2 * γ t * ⟪nodeAvgVec (U t), nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)⟫ -
        2 * γ t * ⟪nodeAvgVec (fun k ↦ A k (odaSurrogateHalfX x1 η γ V U t)),
          nodeAvgVec (U (t - 1))⟫ := by
  let Vhat : ℕ → Fin K → E := fun s k ↦ V s k + U s k
  let Vtilde : Fin K → E := fun k ↦ A k (odaSurrogateHalfX x1 η γ V U t)
  have hpol : -2 * γ t * ⟪nodeAvgVec (V t), nodeAvgVec (V (t - 1))⟫ =
      -γ t * ‖nodeAvgVec (V t)‖ ^ 2 - γ t * ‖nodeAvgVec (V (t - 1))‖ ^ 2 +
        γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 := by rw [norm_sub_sq_real]; ring
  have hdiff : ‖nodeAvgVec Vtilde - nodeAvgVec (V t)‖ ≤
      L * |η t + γ t| * ‖nodeAvgVec (U (t - 1))‖ := by
    rw [← nodeAvgVec_sub]; refine (norm_nodeAvgVec_le_of_forall_le hK fun k ↦ by
      dsimp only [Vtilde]; rw [hVt k]; exact (hL k).norm_sub_le _ _).trans_eq ?_
    rw [odaSurrogateHalfX_sub_odaMidpointX, norm_smul, Real.norm_eq_abs]; ring
  have hcs : 2 * γ t * ⟪nodeAvgVec Vtilde - nodeAvgVec (V t), nodeAvgVec (U (t - 1))⟫ ≤
      L * (γ t ^ 2 + (γ t + η t) ^ 2) * ‖nodeAvgVec (U (t - 1))‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (real_inner_le_norm (nodeAvgVec Vtilde - nodeAvgVec (V t))
      (nodeAvgVec (U (t - 1)))) (by linarith : 0 ≤ 2 * γ t)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff
      (norm_nonneg (nodeAvgVec (U (t - 1))))) (by linarith : 0 ≤ 2 * γ t)
    have h3 : 2 * |η t + γ t| * γ t ≤ γ t ^ 2 + (γ t + η t) ^ 2 := by
      have : |η t + γ t| ^ 2 = (γ t + η t) ^ 2 := by rw [sq_abs]; ring
      nlinarith [sq_nonneg (|η t + γ t| - γ t)]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (hL ⟨0, hK⟩).pos.le)
      (sq_nonneg ‖nodeAvgVec (U (t - 1))‖)]
  have hexpand : -2 * γ t * ⟪nodeAvgVec (Vhat t), nodeAvgVec (Vhat (t - 1))⟫ =
      -2 * γ t * ⟪nodeAvgVec (V t), nodeAvgVec (V (t - 1))⟫ +
        2 * γ t * ⟪nodeAvgVec Vtilde - nodeAvgVec (V t), nodeAvgVec (U (t - 1))⟫ -
        2 * γ t * ⟪nodeAvgVec (U t), nodeAvgVec (Vhat (t - 1))⟫ -
        2 * γ t * ⟪nodeAvgVec Vtilde, nodeAvgVec (U (t - 1))⟫ := by
    nth_rw 1 [nodeAvgVec_add (V t) (U t)]; rw [inner_add_left]
    nth_rw 1 [nodeAvgVec_add (V (t - 1)) (U (t - 1))]; rw [inner_add_right, inner_sub_left]; ring
  dsimp only [Vhat, Vtilde] at *; linarith
/-- One-step deterministic quasi-descent inequality for optimistic dual averaging. -/
theorem quasi_descent_oda (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E) {L : ℝ}
    (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (V U : ℕ → Fin K → E) (p : E) {t : ℕ}
    (ht : 1 ≤ t) (hη_pos : 0 < η (t + 1)) (hη_le : η (t + 1) ≤ η t) (hγ : 0 ≤ γ t)
    (hVt : ∀ k : Fin K, V t k = A k (odaMidpointX x1 γ η (fun s j ↦ V s j + U s j) t)) :
    ‖odaPrimalX x1 η (fun s k ↦ V s k + U s k) (t + 1) - p‖ ^ 2 / η (t + 1) ≤
      ‖odaPrimalX x1 η (fun s k ↦ V s k + U s k) t - p‖ ^ 2 / η t +
        (1 / η (t + 1) - 1 / η t) * ‖odaPrimalX x1 η (fun s k ↦ V s k + U s k) 1 - p‖ ^ 2 -
        2 * ⟪nodeAvgVec (V t), odaMidpointX x1 γ η (fun s k ↦ V s k + U s k) t - p⟫ -
        γ t * ‖nodeAvgVec (V t)‖ ^ 2 - γ t * ‖nodeAvgVec (V (t - 1))‖ ^ 2 +
        γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 +
        min (η t * ‖nodeAvgVec (fun k ↦ V t k + U t k)‖ ^ 2 -
          ‖odaPrimalX x1 η (fun s k ↦ V s k + U s k) t -
            odaPrimalX x1 η (fun s k ↦ V s k + U s k) (t + 1)‖ ^ 2 / (2 * η t)) 0 +
        η t * ‖nodeAvgVec (fun k ↦ V t k + U t k)‖ ^ 2 +
        L * ((γ t + η t) ^ 2 + γ t ^ 2) * ‖nodeAvgVec (U (t - 1))‖ ^ 2 -
        2 * ⟪nodeAvgVec (U t), odaMidpointX x1 γ η (fun s k ↦ V s k + U s k) t - p⟫ -
        2 * γ t * ⟪nodeAvgVec (U t), nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)⟫ -
        2 * γ t * ⟪nodeAvgVec (fun k ↦ A k (odaSurrogateHalfX x1 η γ V U t)),
          nodeAvgVec (U (t - 1))⟫ := by
  have henergy := energy_inequality_oda x1 η γ (fun s k ↦ V s k + U s k) p ht hη_pos hη_le
  have hnoise := cross_term_noise_bound_oda hK x1 η γ A hL V U hγ hVt
  nth_rw 1 [nodeAvgVec_add (V t) (U t)] at henergy; rw [inner_add_left] at henergy; linarith
private lemma norm_nodeAvgVec_op_sub_sq_le (hK : 0 < K) (A : Fin K → E → E) {L : ℝ}
    (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (u v : E) :
    ‖nodeAvgVec (fun k ↦ A k u) - nodeAvgVec (fun k ↦ A k v)‖ ^ 2 ≤ L ^ 2 * ‖u - v‖ ^ 2 := by
  rw [← nodeAvgVec_sub]; linarith [mul_pow L ‖u - v‖ 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_nodeAvgVec_le_of_forall_le hK fun k ↦
      (hL k).norm_sub_le u v) 2]
/-- Stepwise operator difference bound retaining the primal operator difference. -/
lemma norm_nodeAvgVec_sub_sq_le_three_primal (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E)
    {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (Vhat V : ℕ → Fin K → E) (t : ℕ)
    (hVt : ∀ k : Fin K, V t k = A k (odaMidpointX x1 γ η Vhat t))
    (hVt1 : ∀ k : Fin K, V (t - 1) k = A k (odaMidpointX x1 γ η Vhat (t - 1))) :
    ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 ≤
      3 * L ^ 2 * γ t ^ 2 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2 +
        3 * ‖nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η Vhat t)) -
          nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η Vhat (t - 1)))‖ ^ 2 +
        3 * L ^ 2 * γ (t - 1) ^ 2 * ‖nodeAvgVec (Vhat (t - 2))‖ ^ 2 := by
  let Vp : ℕ → Fin K → E := fun s k ↦ A k (odaPrimalX x1 η Vhat s)
  have hmid : ∀ s, (∀ k : Fin K, V s k = A k (odaMidpointX x1 γ η Vhat s)) →
      ‖nodeAvgVec (V s) - nodeAvgVec (Vp s)‖ ^ 2 ≤
        L ^ 2 * γ s ^ 2 * ‖nodeAvgVec (Vhat (s - 1))‖ ^ 2 := fun s hVs ↦ by
    rw [show V s = fun k ↦ A k (odaMidpointX x1 γ η Vhat s) from funext hVs]
    refine (norm_nodeAvgVec_op_sub_sq_le hK A hL _ _).trans ?_
    rw [odaMidpointX_def, sub_sub_cancel_left, avgFeedback_eq_nodeAvgVec, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; linarith
  have h3 := norm_sub_sq_le_three_add (nodeAvgVec (V t)) (nodeAvgVec (Vp t))
    (nodeAvgVec (Vp (t - 1))) (nodeAvgVec (V (t - 1)))
  have h1 := hmid t hVt; have h2 := hmid (t - 1) hVt1
  rw [norm_sub_rev (nodeAvgVec (V (t - 1))), show t - 1 - 1 = t - 2 by omega] at h2
  dsimp only [Vp] at h3 h1 h2; linarith
/-- Stepwise three-term $L$-Lipschitz operator difference bound. -/
theorem norm_nodeAvgVec_sub_sq_le_three_lipschitz (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ)
    (A : Fin K → E → E) {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k))
    (Vhat V : ℕ → Fin K → E) (t : ℕ) (hVt : ∀ k, V t k = A k (odaMidpointX x1 γ η Vhat t))
    (hVt1 : ∀ k, V (t - 1) k = A k (odaMidpointX x1 γ η Vhat (t - 1))) :
    ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 ≤
      3 * L ^ 2 * γ t ^ 2 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2 +
        3 * L ^ 2 * ‖odaPrimalX x1 η Vhat t - odaPrimalX x1 η Vhat (t - 1)‖ ^ 2 +
        3 * L ^ 2 * γ (t - 1) ^ 2 * ‖nodeAvgVec (Vhat (t - 2))‖ ^ 2 := by
  linarith [norm_nodeAvgVec_sub_sq_le_three_primal hK x1 η γ A hL Vhat V t hVt hVt1,
    norm_nodeAvgVec_op_sub_sq_le hK A hL (odaPrimalX x1 η Vhat t) (odaPrimalX x1 η Vhat (t - 1))]
private lemma sum_Icc_two_gamma_shift_le (γ b : ℕ → ℝ) (hγ_pos : ∀ t, 0 ≤ γ t)
    (hγ_anti : Antitone γ) (hb0 : b 0 = 0) (hb_nonneg : ∀ t, 0 ≤ b t) (T : ℕ) :
    (∑ t ∈ Finset.Icc 2 T, γ t * γ (t - 1) ^ 2 * b (t - 2)) ≤
      ∑ t ∈ Finset.Icc 2 T, γ t ^ 3 * b (t - 1) := by
  refine (?_ : _ ≤ ∑ t ∈ Finset.Icc 2 (T - 1), γ t ^ 3 * b (t - 1)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun t _ _ ↦ mul_nonneg (pow_nonneg (hγ_pos t) 3) (hb_nonneg (t - 1)))
  induction T with
  | zero => simp
  | succ n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [hb0]
    · have hn1 : n - 1 + 1 = n := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), Nat.add_sub_cancel,
        show n + 1 - 2 = n - 1 by omega]
      conv_rhs => rw [← hn1, Finset.sum_Icc_succ_top (by omega : 2 ≤ n - 1 + 1), hn1]
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hγ_anti (Nat.le_succ n)) (sq_nonneg (γ n)))
        (hb_nonneg (n - 1))
      linarith [show γ n * γ n ^ 2 * b (n - 1) = γ n ^ 3 * b (n - 1) by ring]
private lemma sum_gamma_norm_sub_sq_le_primal (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ)
    (A : Fin K → E → E) {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k))
    (Vhat V : ℕ → Fin K → E) (T : ℕ) (hinit : Vhat 0 = 0) (hγ_pos : ∀ t, 0 ≤ γ t)
    (hγ_anti : Antitone γ)
    (hV : ∀ s ∈ Finset.Icc 1 T, ∀ k : Fin K, V s k = A k (odaMidpointX x1 γ η Vhat s)) :
    (∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2) ≤
      6 * L ^ 2 * (∑ t ∈ Finset.Icc 2 T, γ t ^ 3 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2) +
        3 * ∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η Vhat t)) -
          nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η Vhat (t - 1)))‖ ^ 2 := by
  have hs := Finset.sum_le_sum (s := Finset.Icc 2 T) fun t ht ↦ (by
    have ht2 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
    have h3 := norm_nodeAvgVec_sub_sq_le_three_primal hK x1 η γ A hL Vhat V t
      (hV t (Finset.mem_Icc.mpr ⟨by omega, htT⟩))
      (hV (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    linarith [mul_le_mul_of_nonneg_left h3 (hγ_pos t)] :
    γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 ≤
      3 * L ^ 2 * (γ t ^ 3 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2) +
        3 * (γ t * ‖nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η Vhat t)) -
          nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η Vhat (t - 1)))‖ ^ 2) +
        3 * L ^ 2 * (γ t * γ (t - 1) ^ 2 * ‖nodeAvgVec (Vhat (t - 2))‖ ^ 2))
  have hshift := sum_Icc_two_gamma_shift_le γ (fun s ↦ ‖nodeAvgVec (Vhat s)‖ ^ 2)
    hγ_pos hγ_anti (by simp [hinit]) (fun _ ↦ sq_nonneg _) T
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith [mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ 3 * L ^ 2)]
/-- Summed operator difference bound under zero initialization $\hat{V}_0 = 0$. -/
theorem sum_half_gamma_norm_sub_sq_le (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E)
    {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (Vhat V : ℕ → Fin K → E) (T : ℕ)
    (hinit : Vhat 0 = 0) (hγ_pos : ∀ t, 0 ≤ γ t) (hγ_anti : Antitone γ)
    (hV : ∀ s ∈ Finset.Icc 1 T, ∀ k : Fin K, V s k = A k (odaMidpointX x1 γ η Vhat s)) :
    (∑ t ∈ Finset.Icc 2 T, (γ t / 2) * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2) ≤
      3 * L ^ 2 * (∑ t ∈ Finset.Icc 2 T, γ t ^ 3 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2) +
        (3 * L ^ 2 / 2) * ∑ t ∈ Finset.Icc 2 T,
          γ t * ‖odaPrimalX x1 η Vhat t - odaPrimalX x1 η Vhat (t - 1)‖ ^ 2 := by
  have hp := sum_gamma_norm_sub_sq_le_primal hK x1 η γ A hL Vhat V T hinit hγ_pos hγ_anti hV
  have hlip := Finset.sum_le_sum (s := Finset.Icc 2 T) fun t _ ↦ mul_le_mul_of_nonneg_left
    (norm_nodeAvgVec_op_sub_sq_le hK A hL (odaPrimalX x1 η Vhat t) (odaPrimalX x1 η Vhat (t - 1)))
    (hγ_pos t)
  simp_rw [← mul_assoc, mul_comm (γ _) (L ^ 2), mul_assoc] at hlip; rw [← Finset.mul_sum] at hlip
  have hhalf : (∑ t ∈ Finset.Icc 2 T, (γ t / 2) * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2) =
      (1 / 2) * ∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
/-- Step $t = 1$ inner-product energy identity under $\hat{V}_0 = 0$ and $\eta_1 = \eta_2 \ne 0$. -/
lemma oda_step_one_inner_eq (x1 : E) (η γ : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (p : E)
    (hinit : Vhat 0 = 0) (hη12 : η 1 = η 2) (hη2 : η 2 ≠ 0) :
    ⟪nodeAvgVec (Vhat 1), odaMidpointX x1 γ η Vhat 1 - p⟫ =
      ‖odaPrimalX x1 η Vhat 1 - p‖ ^ 2 / (2 * η 2) -
        ‖odaPrimalX x1 η Vhat 2 - p‖ ^ 2 / (2 * η 2) +
        (η 1 / 2) * ‖nodeAvgVec (Vhat 1)‖ ^ 2 := by
  have hX2 : odaPrimalX x1 η Vhat 2 - p = (x1 - p) - η 2 • nodeAvgVec (Vhat 1) := by
    rw [odaPrimalX_def, odaDualY_def, show Finset.Icc 1 (2 - 1) = {1} from rfl,
      Finset.sum_singleton, avgFeedback_eq_nodeAvgVec, smul_neg]; abel
  have hnorm : ‖odaPrimalX x1 η Vhat 2 - p‖ ^ 2 = ‖x1 - p‖ ^ 2 -
      2 * η 2 * ⟪nodeAvgVec (Vhat 1), x1 - p⟫ + η 2 ^ 2 * ‖nodeAvgVec (Vhat 1)‖ ^ 2 := by
    rw [hX2, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      real_inner_comm (x1 - p), mul_pow, sq_abs]; linarith
  rw [odaPrimalX_one, odaMidpointX_one_of_zero x1 γ η fun k ↦ congrFun hinit k, hη12, hnorm]
  field_simp [hη2]; ring
private lemma sum_Icc_one_eq_add_Icc_two (f : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, f t) = f 1 + ∑ t ∈ Finset.Icc 2 T, f t := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ m _ ihm =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), add_assoc]
/-- Linear martingale cross-term functional accumulating the three noise inner products. -/
def altMartingaleCross (x1 : E) (γ η : ℕ → ℝ) (A : Fin K → E → E) (V U : ℕ → Fin K → E)
    (p : E) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ⟪nodeAvgVec (U t), odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) t - p⟫) +
    (∑ t ∈ Finset.Icc 2 T,
      γ t * ⟪nodeAvgVec (U t), nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)⟫) +
    ∑ t ∈ Finset.Icc 2 T,
      γ t * ⟪nodeAvgVec (fun k ↦ A k (odaSurrogateHalfX x1 η γ V U t)), nodeAvgVec (U (t - 1))⟫
/-- Definitional unfolding of `altMartingaleCross`. -/
lemma altMartingaleCross_def (x1 : E) (γ η : ℕ → ℝ) (A : Fin K → E → E) (V U : ℕ → Fin K → E)
    (p : E) (T : ℕ) : altMartingaleCross x1 γ η A V U p T =
      (∑ t ∈ Finset.Icc 1 T,
          ⟪nodeAvgVec (U t), odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) t - p⟫) +
        (∑ t ∈ Finset.Icc 2 T,
          γ t * ⟪nodeAvgVec (U t), nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)⟫) +
        ∑ t ∈ Finset.Icc 2 T,
          γ t * ⟪nodeAvgVec (fun k ↦ A k (odaSurrogateHalfX x1 η γ V U t)),
            nodeAvgVec (U (t - 1))⟫ := rfl
private lemma alt_quasi_descent_sum_ge2 (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E)
    {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (V U : ℕ → Fin K → E) (p : E)
    (T : ℕ) (hη_pos : ∀ s, 0 < η s) (hη_anti : Antitone η) (hηγ : ∀ s, η s ≤ γ s)
    (hV : ∀ s ∈ Finset.Icc 1 T, ∀ k : Fin K,
      V s k = A k (odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) s)) :
    let Vhat : ℕ → Fin K → E := fun r j ↦ V r j + U r j
    let X := odaPrimalX x1 η Vhat; let Xh := odaMidpointX x1 γ η Vhat
    2 * (∑ t ∈ Finset.Icc 2 T, ⟪nodeAvgVec (V t), Xh t - p⟫) +
      (∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V t)‖ ^ 2) +
      (∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V (t - 1))‖ ^ 2) +
      2 * (∑ t ∈ Finset.Icc 2 T, ⟪nodeAvgVec (U t), Xh t - p⟫) +
      2 * (∑ t ∈ Finset.Icc 2 T, γ t * ⟪nodeAvgVec (U t), nodeAvgVec (Vhat (t - 1))⟫) +
      2 * (∑ t ∈ Finset.Icc 2 T,
        γ t * ⟪nodeAvgVec (fun k ↦ A k (odaSurrogateHalfX x1 η γ V U t)),
          nodeAvgVec (U (t - 1))⟫) ≤
    2 * (∑ t ∈ Finset.Icc 2 T, (‖X t - p‖ ^ 2 / (2 * η t) -
        ‖X (t + 1) - p‖ ^ 2 / (2 * η (t + 1)) +
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X 1 - p‖ ^ 2)) +
      (∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2) +
      (∑ t ∈ Finset.Icc 2 T,
        min (η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 - ‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) 0) +
      (∑ t ∈ Finset.Icc 2 T, η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) +
      5 * L * (∑ t ∈ Finset.Icc 2 T, γ t ^ 2 * ‖nodeAvgVec (U (t - 1))‖ ^ 2) := by
  intro Vhat X Xh; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
  have hγt : 0 ≤ γ t := le_trans (hη_pos t).le (hηγ t)
  have hqd := quasi_descent_oda hK x1 η γ A hL V U p ht1 (hη_pos (t + 1))
    (hη_anti (Nat.le_succ t)) hγt (hV t (Finset.mem_Icc.mpr ⟨ht1, (Finset.mem_Icc.mp ht).2⟩))
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by nlinarith [hηγ t, (hη_pos t).le, hγt] : (γ t + η t) ^ 2 + γ t ^ 2 ≤ 5 * γ t ^ 2)
    (hL ⟨0, hK⟩).pos.le) (sq_nonneg ‖nodeAvgVec (U (t - 1))‖)
  have hdiv : ‖X t - p‖ ^ 2 / η t - ‖X (t + 1) - p‖ ^ 2 / η (t + 1) +
      (1 / η (t + 1) - 1 / η t) * ‖X 1 - p‖ ^ 2 =
      2 * (‖X t - p‖ ^ 2 / (2 * η t) - ‖X (t + 1) - p‖ ^ 2 / (2 * η (t + 1)) +
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X 1 - p‖ ^ 2) := by ring
  dsimp only [Vhat, X, Xh] at hdiv ⊢; linarith
/-- Exact deterministic alternative-schedule template inequality with `- altMartingaleCross`. -/
theorem alt_template_inequality (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E) {L : ℝ}
    (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (V U : ℕ → Fin K → E) (p : E) {T : ℕ}
    (hT : 1 ≤ T) (hinit : ∀ k : Fin K, V 0 k + U 0 k = 0)
    (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η) (hη12 : η 1 = η 2)
    (hγ_anti : Antitone γ) (hηγ : ∀ t, η t ≤ γ t)
    (hV : ∀ s ∈ Finset.Icc 1 T, ∀ k : Fin K,
      V s k = A k (odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) s)) :
    (∑ t ∈ Finset.Icc 1 T,
        ⟪nodeAvgVec (V t), odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) t - p⟫) ≤
      ‖odaPrimalX x1 η (fun r j ↦ V r j + U r j) 1 - p‖ ^ 2 / (2 * η (T + 1)) +
        (∑ t ∈ Finset.Icc 1 T, (η t / 2) * ‖nodeAvgVec (fun k ↦ V t k + U t k)‖ ^ 2) +
        3 * L ^ 2 * (∑ t ∈ Finset.Icc 2 T,
          γ t ^ 3 * ‖nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)‖ ^ 2) +
        (3 * L ^ 2 / 2) * (∑ t ∈ Finset.Icc 2 T,
          γ t * ‖odaPrimalX x1 η (fun r j ↦ V r j + U r j) t -
            odaPrimalX x1 η (fun r j ↦ V r j + U r j) (t - 1)‖ ^ 2) +
        (5 * L / 2) * (∑ t ∈ Finset.Icc 2 T, γ t ^ 2 * ‖nodeAvgVec (U (t - 1))‖ ^ 2) -
        altMartingaleCross x1 γ η A V U p T := by
  let Vhat : ℕ → Fin K → E := fun r j ↦ V r j + U r j
  let X := odaPrimalX x1 η Vhat; let Xh := odaMidpointX x1 γ η Vhat
  have hVhat0 : Vhat 0 = 0 := funext hinit
  have hγ_pos : ∀ t, 0 ≤ γ t := fun t ↦ le_trans (hη_pos t).le (hηγ t)
  have hstep1 := oda_step_one_inner_eq x1 η γ Vhat p hVhat0 hη12 (hη_pos 2).ne'
  rw [show ⟪nodeAvgVec (Vhat 1), Xh 1 - p⟫ = ⟪nodeAvgVec (V 1), Xh 1 - p⟫ +
      ⟪nodeAvgVec (U 1), Xh 1 - p⟫ by
    change ⟪nodeAvgVec (fun k ↦ V 1 k + U 1 k), _⟫ = _
    rw [nodeAvgVec_add, inner_add_left]] at hstep1
  have hsum := alt_quasi_descent_sum_ge2 hK x1 η γ A hL V U p T hη_pos hη_anti hηγ hV
  have hmin0 := Finset.sum_nonpos (s := Finset.Icc 2 T) fun t _ ↦
    min_le_right (η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 - ‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) 0
  have hV1nn := Finset.sum_nonneg (s := Finset.Icc 2 T) fun t _ ↦
    mul_nonneg (hγ_pos t) (sq_nonneg ‖nodeAvgVec (V t)‖)
  have hV2nn := Finset.sum_nonneg (s := Finset.Icc 2 T) fun t _ ↦
    mul_nonneg (hγ_pos t) (sq_nonneg ‖nodeAvgVec (V (t - 1))‖)
  have hhalf_diff : (∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2) =
      2 * ∑ t ∈ Finset.Icc 2 T, (γ t / 2) * ‖nodeAvgVec (V t) - nodeAvgVec (V (t - 1))‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hhalf_η : (∑ t ∈ Finset.Icc 2 T, η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) =
      2 * ∑ t ∈ Finset.Icc 2 T, (η t / 2) * ‖nodeAvgVec (Vhat t)‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit_V := sum_Icc_one_eq_add_Icc_two (fun t ↦ ⟪nodeAvgVec (V t), Xh t - p⟫) hT
  have hsplit_U := sum_Icc_one_eq_add_Icc_two (fun t ↦ ⟪nodeAvgVec (U t), Xh t - p⟫) hT
  have hsplit_η := sum_Icc_one_eq_add_Icc_two (fun t ↦ (η t / 2) * ‖nodeAvgVec (Vhat t)‖ ^ 2) hT
  have htele := sum_energy_telescope_le X η p hT (hη_pos (T + 1))
  have hd12 := sum_half_gamma_norm_sub_sq_le hK x1 η γ A hL Vhat V T hVhat0 hγ_pos hγ_anti hV
  rw [altMartingaleCross_def]; dsimp only [Vhat, X, Xh] at *; linarith
end EnergyAndTemplate
/-! ### 3. Sum of Squared Norms Bounds and Threshold-Splitting Counterexample -/
section SumOfSquaredNorms
variable {E : Type*} [NormedAddCommGroup E]
/-- Coefficient $a = 12 L^2 + 10 L + 4 + D^2$ in the sum-of-squared-norms bound. -/
def altNormBoundA (L D : ℝ) : ℝ := 12 * L ^ 2 + 10 * L + 4 + D ^ 2
/-- Definitional unfolding of `altNormBoundA`. -/
lemma altNormBoundA_def (L D : ℝ) : altNormBoundA L D = 12 * L ^ 2 + 10 * L + 4 + D ^ 2 := rfl
/-- Constant term $b$ in the sum-of-squared-norms bound with the sharp $432 L^6$ constant. -/
def altNormBoundB (L D J σ : ℝ) : ℝ :=
  (12 * L ^ 2 + 10 * L + 8) * (J ^ 2 + σ ^ 2) + 432 * L ^ 6 + 24 * J ^ 2 + D ^ 2 + 2 * D ^ 4
/-- Definitional unfolding of `altNormBoundB`. -/
lemma altNormBoundB_def (L D J σ : ℝ) : altNormBoundB L D J σ =
    (12 * L ^ 2 + 10 * L + 8) * (J ^ 2 + σ ^ 2) + 432 * L ^ 6 + 24 * J ^ 2 + D ^ 2 + 2 * D ^ 4 :=
  rfl
/-- Nonnegativity of `altNormBoundA` for $L \ge 0$. -/
lemma altNormBoundA_nonneg {L : ℝ} (hL : 0 ≤ L) (D : ℝ) : 0 ≤ altNormBoundA L D := by
  unfold altNormBoundA; positivity
/-- Nonnegativity of `altNormBoundB` for $L \ge 0$. -/
lemma altNormBoundB_nonneg {L : ℝ} (hL : 0 ≤ L) (D J σ : ℝ) : 0 ≤ altNormBoundB L D J σ := by
  unfold altNormBoundB; positivity
section SquaredNormTheorems
variable [InnerProductSpace ℝ E] {K : ℕ}
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma sum_Icc_two_eq_sum_Icc_one_shift (f : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.Icc 2 T, f t) = ∑ s ∈ Finset.Icc 1 (T - 1), f (s + 1) :=
  Finset.sum_bij (fun t _ ↦ t - 1)
    (fun _ ht ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)
    (fun _ ha _ hb _ ↦ by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
    (fun s hs ↦ ⟨s + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega,
      by have := (Finset.mem_Icc.mp hs).1; have := (Finset.mem_Icc.mp hs).2; omega⟩,
      Nat.add_sub_cancel s 1⟩)
    (fun t ht ↦ by have := (Finset.mem_Icc.mp ht).1; rw [Nat.sub_add_cancel (by omega : 1 ≤ t)])
/-- Exact deterministic telescoping bound for the weighted sum of squared operator norms. -/
theorem sum_sq_norm_telescoping_le (hK : 0 < K) (x1 : E) (η γ : ℕ → ℝ) (A : Fin K → E → E)
    {L : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (V U : ℕ → Fin K → E) (xStar : E)
    {T : ℕ} (hT : 2 ≤ T) (hinit : ∀ k : Fin K, V 0 k + U 0 k = 0)
    (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η) (hη12 : η 1 = η 2)
    (hγ_anti : Antitone γ) (hγ12 : γ 1 = γ 2) (hηγ : ∀ t, η t ≤ γ t)
    (hV : ∀ s ∈ Finset.Icc 1 T, ∀ k : Fin K,
      V s k = A k (odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) s))
    (hmono : ∀ t ∈ Finset.Icc 1 T,
      0 ≤ ⟪nodeAvgVec (V t), odaMidpointX x1 γ η (fun r j ↦ V r j + U r j) t - xStar⟫) :
    (∑ t ∈ Finset.Icc 1 T, γ t * ‖nodeAvgVec (V t)‖ ^ 2) ≤
      ‖odaPrimalX x1 η (fun r j ↦ V r j + U r j) 1 - xStar‖ ^ 2 / η (T + 1) +
        6 * L ^ 2 * (∑ t ∈ Finset.Icc 2 T,
          γ t ^ 3 * ‖nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)‖ ^ 2) +
        3 * (∑ t ∈ Finset.Icc 1 (T - 1),
          γ (t + 1) * ‖nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η (fun r j ↦ V r j + U r j) t)) -
            nodeAvgVec (fun k ↦ A k (odaPrimalX x1 η (fun r j ↦ V r j + U r j) (t + 1)))‖ ^ 2) -
        (∑ t ∈ Finset.Icc 1 T,
          ‖odaPrimalX x1 η (fun r j ↦ V r j + U r j) t -
            odaPrimalX x1 η (fun r j ↦ V r j + U r j) (t + 1)‖ ^ 2 / (2 * η t)) +
        (∑ t ∈ Finset.Icc 1 T, 2 * η t * ‖nodeAvgVec (fun k ↦ V t k + U t k)‖ ^ 2) +
        5 * L * (∑ t ∈ Finset.Icc 2 T, γ t ^ 2 * ‖nodeAvgVec (U (t - 1))‖ ^ 2) -
        2 * altMartingaleCross x1 γ η A V U xStar T := by
  let Vhat : ℕ → Fin K → E := fun r j ↦ V r j + U r j
  let X := odaPrimalX x1 η Vhat; let Xh := odaMidpointX x1 γ η Vhat
  have hT1 : 1 ≤ T := le_trans (by decide) hT; have hVhat0 : Vhat 0 = 0 := funext hinit
  have hγ_pos : ∀ t, 0 ≤ γ t := fun t ↦ le_trans (hη_pos t).le (hηγ t)
  have hstep1 := oda_step_one_inner_eq x1 η γ Vhat xStar hVhat0 hη12 (hη_pos 2).ne'
  rw [show ⟪nodeAvgVec (Vhat 1), Xh 1 - xStar⟫ = ⟪nodeAvgVec (V 1), Xh 1 - xStar⟫ +
      ⟪nodeAvgVec (U 1), Xh 1 - xStar⟫ by
    change ⟪nodeAvgVec (fun k ↦ V 1 k + U 1 k), _⟫ = _
    rw [nodeAvgVec_add, inner_add_left]] at hstep1
  have hX12 : ‖X 1 - X 2‖ ^ 2 / (2 * η 1) = (η 1 / 2) * ‖nodeAvgVec (Vhat 1)‖ ^ 2 := by
    have hdiff : X 1 - X 2 = η 2 • nodeAvgVec (Vhat 1) := by
      dsimp only [X]; rw [odaPrimalX_one, odaPrimalX_def, odaDualY_def,
        show Finset.Icc 1 (2 - 1) = {1} from rfl, Finset.sum_singleton, avgFeedback_eq_nodeAvgVec,
        smul_neg]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← hη12]; field_simp [(hη_pos 1).ne']
  have hsum := alt_quasi_descent_sum_ge2 hK x1 η γ A hL V U xStar T hη_pos hη_anti hηγ hV
  have hmono_ge2 := Finset.sum_nonneg (s := Finset.Icc 2 T) fun t ht ↦ hmono t
    (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩)
  have hmin_le : (∑ t ∈ Finset.Icc 2 T,
        min (η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 - ‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) 0) ≤
      (∑ t ∈ Finset.Icc 2 T, η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) -
        ∑ t ∈ Finset.Icc 2 T, ‖X t - X (t + 1)‖ ^ 2 / (2 * η t) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun t _ ↦ min_le_left _ 0
  have h2η : (∑ t ∈ Finset.Icc 2 T, 2 * η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) =
      2 * ∑ t ∈ Finset.Icc 2 T, η t * ‖nodeAvgVec (Vhat t)‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hV_sum_le : (∑ t ∈ Finset.Icc 1 T, γ t * ‖nodeAvgVec (V t)‖ ^ 2) ≤
      (∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V t)‖ ^ 2) +
        ∑ t ∈ Finset.Icc 2 T, γ t * ‖nodeAvgVec (V (t - 1))‖ ^ 2 := by
    rw [sum_Icc_one_eq_add_Icc_two (fun t ↦ γ t * ‖nodeAvgVec (V t)‖ ^ 2) hT1]
    have h2 := Finset.single_le_sum (f := fun t ↦ γ t * ‖nodeAvgVec (V (t - 1))‖ ^ 2)
      (fun t _ ↦ mul_nonneg (hγ_pos t) (sq_nonneg _)) (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
    rw [← hγ12] at h2; linarith
  have hdiff_prim := sum_gamma_norm_sub_sq_le_primal hK x1 η γ A hL Vhat V T hVhat0 hγ_pos
    hγ_anti hV
  have hre : (∑ t ∈ Finset.Icc 2 T,
        γ t * ‖nodeAvgVec (fun k ↦ A k (X t)) - nodeAvgVec (fun k ↦ A k (X (t - 1)))‖ ^ 2) =
      ∑ s ∈ Finset.Icc 1 (T - 1),
        γ (s + 1) * ‖nodeAvgVec (fun k ↦ A k (X s)) - nodeAvgVec (fun k ↦ A k (X (s + 1)))‖ ^ 2 :=
    (sum_Icc_two_eq_sum_Icc_one_shift _ T).trans <|
      Finset.sum_congr rfl fun s _ ↦ by rw [Nat.add_sub_cancel, norm_sub_rev]
  have hsplit_U := sum_Icc_one_eq_add_Icc_two (fun t ↦ ⟪nodeAvgVec (U t), Xh t - xStar⟫) hT1
  have hsplit_diff := sum_Icc_one_eq_add_Icc_two (fun t ↦ ‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) hT1
  have hsplit_η := sum_Icc_one_eq_add_Icc_two (fun t ↦ 2 * η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) hT1
  have htele := sum_energy_telescope_le X η xStar hT1 (hη_pos (T + 1))
  have h1_nn : 0 ≤ η 1 * ‖nodeAvgVec (Vhat 1)‖ ^ 2 := mul_nonneg (hη_pos 1).le (sq_nonneg _)
  have hmono1 := hmono 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)
  have hdiv2 : 2 * (‖X 1 - xStar‖ ^ 2 / (2 * η (T + 1))) = ‖X 1 - xStar‖ ^ 2 / η (T + 1) := by ring
  rw [altMartingaleCross_def]; dsimp only [Vhat, X, Xh] at *; linarith
/-- Threshold-splitting bound $432 L^6 + 24 J^2$ for consecutive primal operator differences. -/
theorem sum_diff_threshold_split_le (Vhat : ℕ → Fin K → E) (X : ℕ → E) (γ d : ℕ → ℝ)
    {L J : ℝ} (hL : 0 < L) (hγ_le : ∀ t, γ t ≤ 1)
    (hd_nonneg : ∀ t, 0 ≤ d t) (hd_lip : ∀ t, d t ≤ L ^ 2 * ‖X t - X (t + 1)‖ ^ 2)
    (hd_bdd : ∀ t, d t ≤ 4 * J ^ 2) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T,
      (3 * γ (t + 1) * d t - ‖X t - X (t + 1)‖ ^ 2 / (4 * altEta Vhat X t))) ≤
      432 * L ^ 6 + 24 * J ^ 2 := by
  have hterm : ∀ (t : ℕ) {M : ℕ → ℝ}, (∀ s, d s ≤ M s) →
      3 * γ (t + 1) * d t - ‖X t - X (t + 1)‖ ^ 2 / (4 * altEta Vhat X t) ≤ 3 * M t :=
    fun t _ hM ↦ by
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hγ_le (t + 1)) (by norm_num : (0 : ℝ) ≤ 3))
        (hM t) (hd_nonneg t) (by norm_num)
      have := div_nonneg (sq_nonneg ‖X t - X (t + 1)‖)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (altEta_pos Vhat X t).le)
      linarith
  induction T with
  | zero => rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty]; positivity
  | succ n ih =>
    by_cases h_eta : altEta Vhat X (n + 1) < 1 / (12 * L ^ 2)
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
      have hinv : 12 * L ^ 2 ≤ 1 / altEta Vhat X (n + 1) :=
        (le_div_iff₀ (altEta_pos Vhat X (n + 1))).mpr <| by
          have := (lt_div_iff₀ (by positivity : 0 < 12 * L ^ 2)).mp h_eta; linarith
      have h1 : 3 * γ (n + 2) * d (n + 1) ≤ 3 * L ^ 2 * ‖X (n + 1) - X (n + 2)‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hγ_le (n + 2))
          (by norm_num : (0 : ℝ) ≤ 3)) (hd_nonneg (n + 1)); linarith [hd_lip (n + 1)]
      have h2 : 3 * L ^ 2 * ‖X (n + 1) - X (n + 2)‖ ^ 2 ≤
          ((1 / altEta Vhat X (n + 1)) / 4) * ‖X (n + 1) - X (n + 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith [show ‖X (n + 1) - X (n + 2)‖ ^ 2 / (4 * altEta Vhat X (n + 1)) =
        ((1 / altEta Vhat X (n + 1)) / 4) * ‖X (n + 1) - X (n + 2)‖ ^ 2 by ring]
    · push Not at h_eta
      have hmu_le : cumDiffSq X (n - 1) ≤ 144 * L ^ 4 := by
        have hsqrt : Real.sqrt (1 + cumFeedbackSq Vhat (n - 1) + cumDiffSq X (n - 1)) ≤
            12 * L ^ 2 := by
          rw [show n - 1 = (n + 1) - 2 by omega, ← one_div_altEta,
            one_div_le (altEta_pos Vhat X (n + 1)) (by positivity)]; exact h_eta
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        rw [Real.sq_sqrt (by
          linarith [cumFeedbackSq_nonneg Vhat (n - 1), cumDiffSq_nonneg X (n - 1)]),
          show (12 * L ^ 2) ^ 2 = 144 * L ^ 4 by ring] at hsq
        linarith [cumFeedbackSq_nonneg Vhat (n - 1)]
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
        linarith [hterm 1 (M := fun _ ↦ 4 * J ^ 2) hd_bdd,
          show (0 : ℝ) ≤ 432 * L ^ 6 + 12 * J ^ 2 by positivity]
      · have hns : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        nth_rw 1 [← hns]; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hns]
        have hpre : (∑ t ∈ Finset.Icc 1 (n - 1),
            (3 * γ (t + 1) * d t - ‖X t - X (t + 1)‖ ^ 2 / (4 * altEta Vhat X t))) ≤
            432 * L ^ 6 := by
          refine (Finset.sum_le_sum fun t _ ↦
            hterm t (M := fun s ↦ L ^ 2 * ‖X s - X (s + 1)‖ ^ 2) hd_lip).trans ?_
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum, ← cumDiffSq_def]
          exact (mul_le_mul_of_nonneg_left hmu_le (by positivity : 0 ≤ 3 * L ^ 2)).trans_eq
            (by ring)
        linarith [hterm n (M := fun _ ↦ 4 * J ^ 2) hd_bdd,
          hterm (n + 1) (M := fun _ ↦ 4 * J ^ 2) hd_bdd]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Closed-loop QODA counterexample on $\mathbb{R}$ ($L = 2, J = 30, x_1 = 15$) refuting the
printed threshold bound $\eta_t \ge \frac{1}{12 L^2} \implies 3 L^2 \mu_{t-2} \le 432 L^4$. -/
theorem threshold_mu_bound_printed_counterexample :
    ∃ (A : ℝ → ℝ) (x1 : ℝ) (Vhat : ℕ → Fin 1 → ℝ),
      IsMonotoneOperator A ∧ IsLipschitzOperator 2 A ∧ IsVISolution A 0 ∧
      (∀ x : ℝ, ‖A x‖ ≤ 30) ∧ Vhat 0 = 0 ∧
      (∀ t ∈ Finset.Icc 1 3,
        Vhat t 0 = A (odaMidpointX x1 (altGamma Vhat (1 / 4))
          (altEta Vhat (altPrimalX x1 Vhat)) Vhat t)) ∧
      1 / (12 * (2 : ℝ) ^ 2) ≤ altEta Vhat (altPrimalX x1 Vhat) 3 ∧
      144 * (2 : ℝ) ^ 2 < cumDiffSq (altPrimalX x1 Vhat) (3 - 2) ∧
      432 * (2 : ℝ) ^ 4 < 3 * (2 : ℝ) ^ 2 * cumDiffSq (altPrimalX x1 Vhat) (3 - 2) := by
  let A : ℝ → ℝ := fun x ↦ max (-30) (min 30 (2 * x))
  have hA_mono : IsMonotoneOperator A := fun x y ↦ by
    dsimp only [A]; rw [RCLike.inner_apply, conj_trivial]
    have hle : ∀ u v : ℝ, u ≤ v → max (-30 : ℝ) (min 30 (2 * u)) ≤ max (-30 : ℝ) (min 30 (2 * v)) :=
      fun _ _ huv ↦ max_le_max_left _ (min_le_min_left _ (by linarith))
    rcases le_total x y with h | h <;> nlinarith [hle _ _ h]
  have hA_lip : IsLipschitzOperator 2 A := ⟨by norm_num, fun x y ↦ by
    dsimp only [A]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by grind, by grind⟩ : |max (-30 : ℝ) (min 30 (2 * x)) -
      max (-30 : ℝ) (min 30 (2 * y))| ≤ |2 * x - 2 * y|).trans_eq <| by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]⟩
  let Vhat : ℕ → Fin 1 → ℝ :=
    fun t _ ↦ if t = 1 then 30 else if t = 2 then -30 else if t = 3 then 30 else 0
  have hX2 : altPrimalX 15 Vhat 2 = -15 := by
    rw [altPrimalX_eq_odaPrimalX, odaPrimalX_def, altEta_two, odaDualY_def,
      show Finset.Icc 1 (2 - 1) = {1} from rfl, Finset.sum_singleton, avgFeedback_def]
    simp [Vhat]; norm_num
  have hlam1 : cumFeedbackSq Vhat 1 = 900 := by
    rw [cumFeedbackSq_def, Finset.Icc_self, Finset.sum_singleton, nodeAvgVec_def]
    simp [Vhat]; norm_num
  have hmu1 : cumDiffSq (altPrimalX 15 Vhat) 1 = 900 := by
    rw [cumDiffSq_def, Finset.Icc_self, Finset.sum_singleton, altPrimalX_one, hX2,
      Real.norm_eq_abs]; norm_num
  have hmid3 : odaMidpointX 15 (altGamma Vhat (1 / 4)) (altEta Vhat (altPrimalX 15 Vhat)) Vhat 3 =
      15 + 30 * altGamma Vhat (1 / 4) 3 := by
    rw [odaMidpointX_def, odaPrimalX_def, odaDualY_def,
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide),
      show (3 : ℕ) - 1 = 2 from rfl]
    simp_rw [avgFeedback_def]; simp [Vhat]; ring
  refine ⟨A, 15, Vhat, hA_mono, hA_lip,
    (fun _ ↦ by dsimp only [A]; rw [RCLike.inner_apply, conj_trivial]; norm_num),
    (fun _ ↦ by dsimp only [A]; rw [Real.norm_eq_abs, abs_le]
                exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩),
    by ext k; simp [Vhat], ?_, ?_, by rw [show 3 - 2 = 1 from rfl, hmu1]; norm_num,
    by rw [show 3 - 2 = 1 from rfl, hmu1]; norm_num⟩
  · intro t ht; have := (Finset.mem_Icc.mp ht).1; have := (Finset.mem_Icc.mp ht).2
    interval_cases t
    · rw [odaMidpointX_one_of_zero 15 _ _ fun k ↦ by fin_cases k; simp [Vhat]]
      simp only [Vhat, A, ↓reduceIte]; norm_num
    · rw [odaMidpointX_def, ← altPrimalX_eq_odaPrimalX, hX2, altGamma_two, avgFeedback_def]
      simp only [Vhat, A, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte]
      norm_num
    · rw [hmid3]; have := altGamma_pos Vhat (1 / 4) 3; simp only [Vhat, A, ↓reduceIte]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]; norm_num
  · rw [altEta_def, show 3 - 2 = 1 from rfl, hlam1, hmu1]
    have hsq : Real.sqrt (1 + 900 + 900) ≤ 48 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
/-- Deterministic pathwise sum-of-squared-norms bound with the sharp $432 L^6$ constant and
explicit martingale remainder $-2 \cdot \mathrm{altMartingaleCross}$. -/
theorem sum_sq_norm_alt_pathwise_le (hK : 0 < K) (x1 : E) {qHat L D J σ : ℝ}
    (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4) (A : Fin K → E → E)
    (hL : ∀ k : Fin K, IsLipschitzOperator L (A k)) (hAbdd : ∀ k : Fin K, ∀ x : E, ‖A k x‖ ≤ J)
    (V U : ℕ → Fin K → E) (xStar : E) {T : ℕ} (hT : 2 ≤ T)
    (hinit : ∀ k : Fin K, V 0 k + U 0 k = 0) (hD : ‖x1 - xStar‖ ^ 2 ≤ D ^ 2)
    (hstep : ∀ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (fun k ↦ V t k + U t k)‖ ^ 2 ≤ 2 * (J ^ 2 + σ ^ 2))
    (hV : ∀ s ∈ Finset.Icc 1 T, ∀ k : Fin K,
      V s k = A k (odaMidpointX x1 (altGamma (fun r j ↦ V r j + U r j) qHat)
        (altEta (fun r j ↦ V r j + U r j) (altPrimalX x1 (fun r j ↦ V r j + U r j)))
        (fun r j ↦ V r j + U r j) s))
    (hmono : ∀ t ∈ Finset.Icc 1 T,
      0 ≤ ⟪nodeAvgVec (V t), odaMidpointX x1 (altGamma (fun r j ↦ V r j + U r j) qHat)
        (altEta (fun r j ↦ V r j + U r j) (altPrimalX x1 (fun r j ↦ V r j + U r j)))
        (fun r j ↦ V r j + U r j) t - xStar⟫) :
    (∑ t ∈ Finset.Icc 1 T,
        altGamma (fun r j ↦ V r j + U r j) qHat t * ‖nodeAvgVec (V t)‖ ^ 2) +
      (∑ t ∈ Finset.Icc 1 T,
        ‖altPrimalX x1 (fun r j ↦ V r j + U r j) t -
          altPrimalX x1 (fun r j ↦ V r j + U r j) (t + 1)‖ ^ 2 /
          (8 * altEta (fun r j ↦ V r j + U r j) (altPrimalX x1 (fun r j ↦ V r j + U r j)) t)) ≤
      altNormBoundA L D * Real.sqrt (cumFeedbackSq (fun r j ↦ V r j + U r j) (T - 1)) +
        altNormBoundB L D J σ +
        5 * L * (∑ t ∈ Finset.Icc 2 T,
          altGamma (fun r j ↦ V r j + U r j) qHat t ^ 2 *
            (‖nodeAvgVec (U (t - 1))‖ ^ 2 -
              ‖nodeAvgVec (fun k ↦ V (t - 1) k + U (t - 1) k)‖ ^ 2)) -
        2 * altMartingaleCross x1 (altGamma (fun r j ↦ V r j + U r j) qHat)
          (altEta (fun r j ↦ V r j + U r j) (altPrimalX x1 (fun r j ↦ V r j + U r j)))
          A V U xStar T := by
  let Vhat : ℕ → Fin K → E := fun r j ↦ V r j + U r j
  let X := altPrimalX x1 Vhat; let η := altEta Vhat X; let γ := altGamma Vhat qHat
  have hL_pos : 0 < L := (hL ⟨0, hK⟩).pos; have hq_half : qHat ≤ 1 / 2 := by linarith
  have htele := sum_sq_norm_telescoping_le hK x1 η γ A hL V U xStar hT hinit
    (altEta_pos Vhat X) (altEta_antitone Vhat X) (altEta_one_eq_two Vhat X)
    (altGamma_antitone Vhat hq_half) (altGamma_one_eq_two Vhat qHat)
    (altEta_le_altGamma Vhat X hq0) hV hmono
  rw [show odaPrimalX x1 η (fun r j ↦ V r j + U r j) = X from
    funext fun t ↦ (altPrimalX_eq_odaPrimalX x1 Vhat t).symm] at htele
  let d : ℕ → ℝ := fun t ↦
    ‖nodeAvgVec (fun k ↦ A k (X t)) - nodeAvgVec (fun k ↦ A k (X (t + 1)))‖ ^ 2
  have hsplit := sum_diff_threshold_split_le Vhat X γ d (J := J) hL_pos
    (altGamma_le_one Vhat hq_half) (fun _ ↦ sq_nonneg _)
    (fun t ↦ norm_nodeAvgVec_op_sub_sq_le hK A hL (X t) (X (t + 1)))
    (fun t ↦ by
      have h2J : ‖nodeAvgVec (fun k ↦ A k (X t)) - nodeAvgVec (fun k ↦ A k (X (t + 1)))‖ ≤
          2 * J := (norm_sub_le _ _).trans <| by
        linarith [norm_nodeAvgVec_le_of_forall_le hK fun k ↦ hAbdd k (X t),
          norm_nodeAvgVec_le_of_forall_le hK fun k ↦ hAbdd k (X (t + 1))]
      exact (pow_le_pow_left₀ (norm_nonneg _) h2J 2).trans_eq (by ring)) (T - 1)
  rw [Finset.sum_sub_distrib, show (∑ t ∈ Finset.Icc 1 (T - 1), 3 * γ (t + 1) * d t) =
      3 * ∑ t ∈ Finset.Icc 1 (T - 1), γ (t + 1) * d t by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsplit
  have hdiff_sub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc 1 (T - 1))
    (t := Finset.Icc 1 T) (f := fun t ↦ ‖X t - X (t + 1)‖ ^ 2 / (4 * η t))
    (Finset.Icc_subset_Icc_right (Nat.sub_le T 1)) fun t _ _ ↦
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (altEta_pos Vhat X t).le)
  have hJσ : 0 ≤ J ^ 2 + σ ^ 2 := by positivity
  have hsqrt_T1 : cumFeedbackSq Vhat (T - 1) ^ (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) =
      2 * Real.sqrt (cumFeedbackSq Vhat (T - 1)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  have hstep1 := fun t ht ↦ hstep t (Finset.Icc_subset_Icc_right (Nat.sub_le T 1) ht)
  have hada1 := sum_div_cumFeedbackSq_shift_le Vhat (T - 1) 1 (r := 1 / 2) (by norm_num)
    (by norm_num) hJσ hstep1
  rw [hsqrt_T1] at hada1
  have hγ2_sum : (∑ t ∈ Finset.Icc 2 T, γ t ^ 2 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2) ≤
      2 * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + 2 * (J ^ 2 + σ ^ 2) := by
    rw [sum_Icc_two_eq_sum_Icc_one_shift]
    have hle1 := Finset.sum_le_sum (s := Finset.Icc 1 (T - 1)) fun s _ ↦ (by
      have hγsq := altGamma_sq_le_inv_sqrt_cumFeedbackSq Vhat hq (s + 1)
      rw [show s + 1 - 2 = s - 1 by omega, Real.sqrt_eq_rpow] at hγsq
      exact (mul_le_mul_of_nonneg_right hγsq (sq_nonneg _)).trans_eq (by ring) :
      γ (s + 1) ^ 2 * ‖nodeAvgVec (Vhat s)‖ ^ 2 ≤
        ‖nodeAvgVec (Vhat s)‖ ^ 2 / (1 + cumFeedbackSq Vhat (s - 1)) ^ (1 / 2 : ℝ))
    simp only [Nat.add_sub_cancel]; linarith [hle1.trans hada1]
  have hγ3_le := Finset.sum_le_sum (s := Finset.Icc 2 T) fun t _ ↦ mul_le_mul_of_nonneg_right
    (by nlinarith [altGamma_le_one Vhat hq_half t, (altGamma_pos Vhat qHat t).le, sq_nonneg (γ t)] :
      γ t ^ 3 ≤ γ t ^ 2) (sq_nonneg ‖nodeAvgVec (Vhat (t - 1))‖)
  have hη_sum : (∑ t ∈ Finset.Icc 1 T, 2 * η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) ≤
      4 * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + 8 * (J ^ 2 + σ ^ 2) := by
    let f : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (1 + cumFeedbackSq Vhat k)
    have hf0 : ∀ k, 0 ≤ f k := fun k ↦
      one_div_nonneg.mpr (Real.sqrt_nonneg _)
    have hf_anti : Antitone f := fun a _ hab ↦
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [cumFeedbackSq_nonneg Vhat a]))
        (Real.sqrt_le_sqrt (by linarith [cumFeedbackSq_mono Vhat hab]))
    have htele2 : ∀ {N : ℕ}, 1 ≤ N →
        (∑ t ∈ Finset.Icc 1 N, (f (t - 2) - f t)) + f (N - 1) = 2 * f 0 - f N := by
      intro N hN; induction N, hN using Nat.le_induction with
      | base => simp; ring
      | succ m hm ihm =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
          show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m from rfl]; linarith
    conv_lhs => rw [show T = (T - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T - 1 + 1), show T - 1 + 1 = T by omega]
    have hpre : (∑ t ∈ Finset.Icc 1 (T - 1), 2 * η t * ‖nodeAvgVec (Vhat t)‖ ^ 2) ≤
        2 * (∑ t ∈ Finset.Icc 1 (T - 1), ‖nodeAvgVec (Vhat t)‖ ^ 2 /
          (1 + cumFeedbackSq Vhat t) ^ (1 / 2 : ℝ)) +
          4 * (J ^ 2 + σ ^ 2) * ∑ t ∈ Finset.Icc 1 (T - 1), (f (t - 2) - f t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hle := altEta_le_inv_sqrt_cumFeedbackSq Vhat X t
      have hm1 := mul_le_mul_of_nonneg_right (hstep1 t ht)
        (sub_nonneg.mpr (hf_anti (Nat.sub_le t 2)))
      have hm2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖nodeAvgVec (Vhat t)‖)
      rw [← Real.sqrt_eq_rpow, div_eq_mul_one_div]; dsimp only [f, η, Vhat] at hm1 hm2 ⊢; linarith
    have hlast : 2 * η T * ‖nodeAvgVec (Vhat T)‖ ^ 2 ≤ 4 * (J ^ 2 + σ ^ 2) * f (T - 2) := by
      have hle := altEta_le_inv_sqrt_cumFeedbackSq Vhat X T
      have hT_bdd := hstep T (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hm1 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖nodeAvgVec (Vhat T)‖)
      have hm2 := mul_le_mul_of_nonneg_left hT_bdd (hf0 (T - 2))
      dsimp only [f, η, Vhat] at hm1 hm2 ⊢; linarith
    have hada0 := adagrad_power_sum_le (T - 1) zero_le_one (q := 1 / 2) (by norm_num) (by norm_num)
      (fun t ↦ ‖nodeAvgVec (Vhat t)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    simp only [← cumFeedbackSq_def, one_div_mul_eq_div, hsqrt_T1] at hada0
    have hsh := htele2 (N := T - 1) (by omega)
    rw [show T - 1 - 1 = T - 2 by omega, show f 0 = 1 by simp [f]] at hsh
    have hsh_le : (∑ t ∈ Finset.Icc 1 (T - 1), (f (t - 2) - f t)) + f (T - 2) ≤ 2 := by
      linarith [hf0 (T - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hsh_le (by positivity : 0 ≤ 4 * (J ^ 2 + σ ^ 2))]
  have hf4 := inv_altEta_sub_sum_diff_sq_le_sqrt Vhat X T (a := D ^ 2) (b := 1 / 8)
    (sq_nonneg D) (by norm_num)
  have hD_div : ‖X 1 - xStar‖ ^ 2 / η (T + 1) ≤ D ^ 2 / η (T + 1) := by
    dsimp only [X]; rw [altPrimalX_one]; exact div_le_div_of_nonneg_right hD (altEta_pos _ _ _).le
  have hdiff_split : (∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / (2 * η t)) =
      (∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / (4 * η t)) +
        (∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / (8 * η t)) +
        (1 / 8) * ∑ t ∈ Finset.Icc 1 T, ‖X t - X (t + 1)‖ ^ 2 / η t := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnoise_rw : 5 * L * (∑ t ∈ Finset.Icc 2 T, γ t ^ 2 * ‖nodeAvgVec (U (t - 1))‖ ^ 2) =
      5 * L * (∑ t ∈ Finset.Icc 2 T, γ t ^ 2 * ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2) +
        5 * L * ∑ t ∈ Finset.Icc 2 T,
          γ t ^ 2 * (‖nodeAvgVec (U (t - 1))‖ ^ 2 - ‖nodeAvgVec (Vhat (t - 1))‖ ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6L2 := mul_le_mul_of_nonneg_left (hγ3_le.trans hγ2_sum) (by positivity : 0 ≤ 6 * L ^ 2)
  have h5L := mul_le_mul_of_nonneg_left hγ2_sum (by positivity : 0 ≤ 5 * L)
  have halg : 6 * L ^ 2 * (2 * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + 2 * (J ^ 2 + σ ^ 2)) +
      5 * L * (2 * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + 2 * (J ^ 2 + σ ^ 2)) +
      (4 * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + 8 * (J ^ 2 + σ ^ 2)) =
      (12 * L ^ 2 + 10 * L + 4) * Real.sqrt (cumFeedbackSq Vhat (T - 1)) +
        (12 * L ^ 2 + 10 * L + 8) * (J ^ 2 + σ ^ 2) := by ring
  rw [altNormBoundA_def, altNormBoundB_def, add_mul (12 * L ^ 2 + 10 * L + 4)]
  rw [show (D ^ 2) ^ 2 / (4 * (1 / 8 : ℝ)) = 2 * D ^ 4 by ring] at hf4
  dsimp only [Vhat, X, η, γ, d] at *; linarith [sq_nonneg D]
/-- Unweighted sum of squared operator norms bound $\mathcal{O}(T^{1 - \hat{q}})$. -/
theorem sum_expected_sq_norm_alt_le (Vhat V : ℕ → Fin K → E) {qHat L D J σ : ℝ} (T : ℕ)
    (hq : qHat ≤ 1 / 2) (hlam : cumFeedbackSq Vhat T ≤ 2 * (T : ℝ) * (J ^ 2 + σ ^ 2))
    (hsum : (∑ t ∈ Finset.Icc 1 T, altGamma Vhat qHat t * ‖nodeAvgVec (V t)‖ ^ 2) ≤
      altNormBoundA L D * Real.sqrt (cumFeedbackSq Vhat (T - 1)) + altNormBoundB L D J σ)
    (hA : 0 ≤ altNormBoundA L D) :
    (∑ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (V t)‖ ^ 2) ≤
      (altNormBoundA L D * Real.sqrt (2 * (T : ℝ) * (J ^ 2 + σ ^ 2)) +
        altNormBoundB L D J σ) * (1 + 2 * (T : ℝ) * (J ^ 2 + σ ^ 2)) ^ (1 / 2 - qHat) := by
  let B := 1 + 2 * (T : ℝ) * (J ^ 2 + σ ^ 2)
  have hlam_T1 := (cumFeedbackSq_mono Vhat (Nat.sub_le T 1)).trans hlam
  have hB_pos : 0 < B := by dsimp only [B]; linarith [cumFeedbackSq_nonneg Vhat T]
  have hsum1 : (∑ t ∈ Finset.Icc 1 T, ‖nodeAvgVec (V t)‖ ^ 2) ≤
      B ^ (1 / 2 - qHat) * ∑ t ∈ Finset.Icc 1 T, altGamma Vhat qHat t * ‖nodeAvgVec (V t)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have hlam_t :=
      (cumFeedbackSq_mono Vhat ((Nat.sub_le t 2).trans (Finset.mem_Icc.mp ht).2)).trans hlam
    have hpos : 0 < 1 + cumFeedbackSq Vhat (t - 2) := by
      linarith [cumFeedbackSq_nonneg Vhat (t - 2)]
    have h1 : 1 ≤ B ^ (1 / 2 - qHat) * (1 / (1 + cumFeedbackSq Vhat (t - 2)) ^ (1 / 2 - qHat)) := by
      rw [mul_one_div, one_le_div (Real.rpow_pos_of_pos hpos _)]
      exact Real.rpow_le_rpow hpos.le (by dsimp only [B]; linarith) (sub_nonneg.mpr hq)
    rw [altGamma_def]; linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖nodeAvgVec (V t)‖)]
  have hsqrtB : Real.sqrt (cumFeedbackSq Vhat (T - 1)) ≤
      Real.sqrt (2 * (T : ℝ) * (J ^ 2 + σ ^ 2)) := Real.sqrt_le_sqrt hlam_T1
  have h2 := mul_le_mul_of_nonneg_right
    (hsum.trans <| add_le_add (mul_le_mul_of_nonneg_left hsqrtB hA) le_rfl)
    (Real.rpow_pos_of_pos hB_pos (1 / 2 - qHat)).le
  rw [mul_comm] at hsum1; dsimp only [B] at hsum1 h2; exact hsum1.trans h2
section MartingaleVanishing
private lemma runPrefix_trans {B : ℕ → Type*} {r s T : ℕ} (hrs : r ≤ s) (hsT : s ≤ T)
    (ω : RunHistory B T) : runPrefix hrs (runPrefix hsT ω) = runPrefix (hrs.trans hsT) ω := by
  induction T with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hsT
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero (hrs.trans hsT); rfl
  | succ t ih =>
    by_cases hEq : s = t + 1
    · subst hEq; rw [runPrefix_rfl]
    · have hst : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hsT hEq)
      rw [runPrefix_succ_of_le hst, runPrefix_succ_of_le (hrs.trans hst), ih hst ω.1]
private lemma runStep_runPrefix {B : ℕ → Type*} {s m T : ℕ} (hsm : s < m) (hm : m ≤ T)
    (ω : RunHistory B T) : runStep hsm (runPrefix hm ω) = runStep (lt_of_lt_of_le hsm hm) ω :=
  congrArg Prod.snd (runPrefix_trans (Nat.succ_le_of_lt hsm) hm ω)
private lemma stronglyMeasurable_nodeAvgVec {α : Type*} [MeasurableSpace α] {f : α → Fin K → E}
    (hf : ∀ k, StronglyMeasurable fun x ↦ f x k) :
    StronglyMeasurable fun x ↦ nodeAvgVec (f x) := by
  simp_rw [nodeAvgVec_def]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hf k).const_smul _
private lemma integrable_inner_of_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {w u : α → E} {Cw Cu : ℝ} (hCw : 0 ≤ Cw)
    (hwm : AEStronglyMeasurable w μ) (hum : AEStronglyMeasurable u μ)
    (hwb : ∀ ω, ‖w ω‖ ≤ Cw) (hub : ∀ ω, ‖u ω‖ ≤ Cu) : Integrable (fun ω ↦ ⟪w ω, u ω⟫) μ :=
  Integrable.mono' (integrable_const (Cw * Cu))
    (continuous_inner.comp_aestronglyMeasurable (hwm.prodMk hum))
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (w ω) (u ω)).trans
        (mul_le_mul (hwb ω) (hub ω) (norm_nonneg _) hCw))
variable [CompleteSpace E]
private lemma adapted_inner_integrable_and_zero {B : ℕ → Type*} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)] {s T : ℕ} (hlt : s < T)
    {f : RunHistory B T → ℝ} {w : RunHistory B s → E} {u : RunHistory B s → B s → E}
    {Cw Cu : ℝ} (hCw : 0 ≤ Cw) (hw_sm : StronglyMeasurable w)
    (hu_sm : StronglyMeasurable fun hb : RunHistory B s × B s ↦ u hb.1 hb.2)
    (hw_bdd : ∀ h, ‖w h‖ ≤ Cw) (hu_bdd : ∀ h b, ‖u h b‖ ≤ Cu)
    (hu_int : ∀ h : RunHistory B s, Integrable (u h) (ν s))
    (hu_zero : ∀ h : RunHistory B s, (∫ b : B s, u h b ∂ν s) = 0)
    (hfac : ∀ ω : RunHistory B T, f ω = ⟪w (runPrefix (Nat.le_of_lt hlt) ω),
        u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)⟫) :
    Integrable f (runHistoryMeasure ν T) ∧ (∫ ω, f ω ∂runHistoryMeasure ν T) = 0 := by
  rw [show f = fun ω ↦ ⟪w (runPrefix (Nat.le_of_lt hlt) ω),
      u (runPrefix (Nat.le_of_lt hlt) ω) (runStep hlt ω)⟫ from funext hfac]
  have hp := measurable_runPrefix (B := B) (Nat.le_of_lt hlt)
  refine ⟨integrable_inner_of_bounded (runHistoryMeasure ν T) hCw
      (hw_sm.comp_measurable hp).aestronglyMeasurable
      (hu_sm.comp_measurable (hp.prodMk (measurable_runStep hlt))).aestronglyMeasurable
      (fun _ ↦ hw_bdd _) (fun _ ↦ hu_bdd _ _),
    integral_inner_adapted_eq_zero ν hlt w u
      (integrable_inner_of_bounded (runHistoryMeasure ν (s + 1)) hCw
        (hw_sm.comp_measurable measurable_fst).aestronglyMeasurable
        hu_sm.aestronglyMeasurable (fun hb ↦ hw_bdd hb.1) (fun hb ↦ hu_bdd hb.1 hb.2))
      hu_int hu_zero⟩
/-- Zero-expectation theorem for `altMartingaleCross` on `RunHistory B (T + 1)`. -/
theorem integral_altMartingaleCross_eq_zero {B : ℕ → Type*} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)] {T : ℕ} (hK : 0 < K)
    (x1 p : E) (A : Fin K → E → E) {L J C : ℝ} (hL : ∀ k : Fin K, IsLipschitzOperator L (A k))
    (hAbdd : ∀ k : Fin K, ∀ x : E, ‖A k x‖ ≤ J) (hC : 0 ≤ C)
    (ηP γP : ∀ t, RunHistory B (t - 1) → ℝ) (VP : ∀ t, RunHistory B t → Fin K → E)
    (UP : ∀ t, RunHistory B t → B t → Fin K → E)
    (hη_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable (ηP t))
    (hγ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable (γP t))
    (hη_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ h, |ηP t h| ≤ 1)
    (hγ_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ h, |γP t h| ≤ 1)
    (hV_meas : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K, StronglyMeasurable fun h ↦ VP t h k)
    (hU_meas : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      StronglyMeasurable fun hb : RunHistory B t × B t ↦ UP t hb.1 hb.2 k)
    (hV_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ h k, ‖VP t h k‖ ≤ J)
    (hU_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ h b k, ‖UP t h b k‖ ≤ C)
    (hU_int : ∀ t ∈ Finset.Icc 1 T, ∀ h : RunHistory B t,
      Integrable (fun b : B t ↦ nodeAvgVec (UP t h b)) (ν t))
    (hU_zero : ∀ t ∈ Finset.Icc 1 T, ∀ h : RunHistory B t,
      (∫ b : B t, nodeAvgVec (UP t h b) ∂ν t) = 0)
    (hV_zero : ∀ h : RunHistory B 0, ∀ k : Fin K, VP 0 h k = 0)
    (hU_zero0 : ∀ h : RunHistory B 0, ∀ b : B 0, ∀ k : Fin K, UP 0 h b k = 0) :
    let μ := runHistoryMeasure ν (T + 1)
    let η := fun ω t ↦ if ht : t - 1 ≤ T + 1 then ηP t (runPrefix ht ω) else 0
    let γ := fun ω t ↦ if ht : t - 1 ≤ T + 1 then γP t (runPrefix ht ω) else 0
    let V := fun ω t ↦ if ht : t ≤ T + 1 then VP t (runPrefix ht ω) else 0
    let U := fun ω t ↦
      if ht : t < T + 1 then UP t (runPrefix (Nat.le_of_lt ht) ω) (runStep ht ω) else 0
    (∫ ω : RunHistory B (T + 1),
      altMartingaleCross x1 (γ ω) (η ω) A (V ω) (U ω) p T ∂μ) = 0 := by
  intro μ η γ V U; have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hAbdd ⟨0, hK⟩ x1)
  have hsmul : ∀ {c : ℝ} {v : E} {M : ℝ}, |c| ≤ 1 → ‖v‖ ≤ M → ‖c • v‖ ≤ M := by
    intro c v M hc hv; rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg v]
  have hVbar : ∀ t ≤ T, (StronglyMeasurable fun h : RunHistory B t ↦ nodeAvgVec (VP t h)) ∧
      ∀ h, ‖nodeAvgVec (VP t h)‖ ≤ J := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp_rw [show ∀ h, nodeAvgVec (VP 0 h) = 0 from fun h ↦ by
        rw [show VP 0 h = 0 from funext (hV_zero h), nodeAvgVec_zero]]
      exact ⟨stronglyMeasurable_const, fun _ ↦ by rw [norm_zero]; exact hJ0⟩
    · have htI := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht0, ht⟩
      exact ⟨stronglyMeasurable_nodeAvgVec (hV_meas t htI),
        fun h ↦ norm_nodeAvgVec_le_of_forall_le hK (hV_bdd t htI h)⟩
  have hUbar : ∀ t ≤ T,
      (StronglyMeasurable fun hb : RunHistory B t × B t ↦ nodeAvgVec (UP t hb.1 hb.2)) ∧
      ∀ h b, ‖nodeAvgVec (UP t h b)‖ ≤ C := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp_rw [show ∀ h b, nodeAvgVec (UP 0 h b) = 0 from fun h b ↦ by
        rw [show UP 0 h b = 0 from funext (hU_zero0 h b), nodeAvgVec_zero]]
      exact ⟨stronglyMeasurable_const, fun _ _ ↦ by rw [norm_zero]; exact hC⟩
    · have htI := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht0, ht⟩
      exact ⟨stronglyMeasurable_nodeAvgVec (hU_meas t htI),
        fun h b ↦ norm_nodeAvgVec_le_of_forall_le hK (hU_bdd t htI h b)⟩
  let VhatP : ∀ s m : ℕ, s < m → RunHistory B m → E := fun s _ hsm h ↦
    nodeAvgVec (VP s (runPrefix (Nat.le_of_lt hsm) h)) +
      nodeAvgVec (UP s (runPrefix (Nat.le_of_lt hsm) h) (runStep hsm h))
  have hVhatP_sm : ∀ s m (hsm : s < m), s ≤ T → StronglyMeasurable (VhatP s m hsm) :=
    fun s m hsm hsT ↦ ((hVbar s hsT).1.comp_measurable (measurable_runPrefix _)).add <|
      (hUbar s hsT).1.comp_measurable ((measurable_runPrefix _).prodMk (measurable_runStep hsm))
  have hVhatP_bdd : ∀ s m (hsm : s < m), s ≤ T → ∀ h, ‖VhatP s m hsm h‖ ≤ J + C :=
    fun s m hsm hsT _ ↦
      (norm_add_le _ _).trans (add_le_add ((hVbar s hsT).2 _) ((hUbar s hsT).2 _ _))
  have hVhat_eq : ∀ s m (hsm : s < m) (hm : m ≤ T + 1) (ω : RunHistory B (T + 1)),
      nodeAvgVec (fun k ↦ V ω s k + U ω s k) = VhatP s m hsm (runPrefix hm ω) := fun s m hsm hm ω ↦
    by have hs1 : s < T + 1 := lt_of_lt_of_le hsm hm; have hsle : s ≤ T + 1 := Nat.le_of_lt hs1
       rw [nodeAvgVec_add]
       simp only [V, U, hs1, hsle, ↓reduceDIte, VhatP, runPrefix_trans, runStep_runPrefix]
  have hsum_zero : ∀ {s : Finset ℕ} (f : ℕ → RunHistory B (T + 1) → ℝ),
      (∀ t ∈ s, Integrable (f t) μ ∧ (∫ ω, f t ω ∂μ) = 0) →
      Integrable (fun ω ↦ ∑ t ∈ s, f t ω) μ ∧ (∫ ω, (∑ t ∈ s, f t ω) ∂μ) = 0 := fun _ hf ↦
    ⟨integrable_finsetSum _ fun t ht ↦ (hf t ht).1, by
      rw [integral_finsetSum _ fun t ht ↦ (hf t ht).1]
      exact Finset.sum_eq_zero fun t ht ↦ (hf t ht).2⟩
  let f1 : ℕ → RunHistory B (T + 1) → ℝ := fun t ω ↦
    ⟪nodeAvgVec (U ω t), odaMidpointX x1 (γ ω) (η ω) (fun r j ↦ V ω r j + U ω r j) t - p⟫
  let f2 : ℕ → RunHistory B (T + 1) → ℝ := fun t ω ↦
    γ ω t * ⟪nodeAvgVec (U ω t), nodeAvgVec (fun k ↦ V ω (t - 1) k + U ω (t - 1) k)⟫
  let f3 : ℕ → RunHistory B (T + 1) → ℝ := fun t ω ↦
    γ ω t * ⟪nodeAvgVec (fun k ↦ A k (odaSurrogateHalfX x1 (η ω) (γ ω) (V ω) (U ω) t)),
      nodeAvgVec (U ω (t - 1))⟫
  obtain ⟨hi1, hz1⟩ := hsum_zero (s := Finset.Icc 1 T) f1 fun t ht ↦ by
    have ht1 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
    have hlt : t < T + 1 := Nat.lt_succ_of_le htT; have hlt1 : t - 1 < t := by omega
    let S : RunHistory B t → E := fun h ↦ ∑ s ∈ (Finset.Icc 1 (t - 1)).attach,
      VhatP s.1 t (by have := (Finset.mem_Icc.mp s.2).2; omega) h
    let w : RunHistory B t → E := fun h ↦
      x1 - ηP t (runPrefix (Nat.sub_le t 1) h) • S h -
        γP t (runPrefix (Nat.sub_le t 1) h) • VhatP (t - 1) t hlt1 h - p
    refine adapted_inner_integrable_and_zero ν hlt (w := w)
      (Cw := ‖x1‖ + (t : ℝ) * (J + C) + ‖p‖) (Cu := C) (by positivity)
      (((stronglyMeasurable_const.sub
        (((hη_meas t ht).comp_measurable (measurable_runPrefix _)).smul
        (Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
          hVhatP_sm s.1 t _ (by have := (Finset.mem_Icc.mp s.2).2; omega)))).sub
        (((hγ_meas t ht).comp_measurable (measurable_runPrefix _)).smul
          (hVhatP_sm (t - 1) t hlt1 (by omega)))).sub stronglyMeasurable_const)
      (hUbar t htT).1 (fun h ↦ ?_) (hUbar t htT).2 (hU_int t ht) (hU_zero t ht) (fun ω ↦ ?_)
    · have hS : ‖S h‖ ≤ ((t - 1 : ℕ) : ℝ) * (J + C) := (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun s _ ↦ hVhatP_bdd s.1 t _
          (by have := (Finset.mem_Icc.mp s.2).2; omega) h).trans <| by
          simp only [Finset.sum_const, Finset.card_attach, Nat.card_Icc, add_tsub_cancel_right,
            nsmul_eq_mul, le_refl]
      let hp1 := runPrefix (Nat.sub_le t 1) h
      have := hsmul (hη_bdd t ht hp1) hS
      have := hsmul (hγ_bdd t ht hp1) (hVhatP_bdd (t - 1) t hlt1 (by omega) h)
      have : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by rw [Nat.cast_sub ht1, Nat.cast_one]; ring
      let a := ηP t hp1 • S h; let b := γP t hp1 • VhatP (t - 1) t hlt1 h
      have := norm_sub_le (x1 - a - b) p; have := norm_sub_le (x1 - a) b; have := norm_sub_le x1 a
      nlinarith
    · dsimp only [f1]; rw [real_inner_comm]; have hle : t - 1 ≤ T + 1 := by omega
      simp only [U, hlt, ↓reduceDIte]; congr 1
      rw [odaMidpointX_def, odaPrimalX_def, odaDualY_def, smul_neg, ← sub_eq_add_neg]
      simp_rw [avgFeedback_eq_nodeAvgVec]; dsimp only [w, S]
      have hsum_eq : (∑ s ∈ Finset.Icc 1 (t - 1), nodeAvgVec (fun k ↦ V ω s k + U ω s k)) =
          ∑ s ∈ (Finset.Icc 1 (t - 1)).attach,
            VhatP s.1 t (by have := (Finset.mem_Icc.mp s.2).2; omega)
              (runPrefix (Nat.le_of_lt hlt) ω) := by
        rw [← Finset.sum_attach (Finset.Icc 1 (t - 1))]
        exact Finset.sum_congr rfl fun s _ ↦ hVhat_eq s.1 t _ (Nat.le_of_lt hlt) ω
      simp only [η, γ, hle, ↓reduceDIte, runPrefix_trans]
      rw [hsum_eq, hVhat_eq (t - 1) t hlt1 (Nat.le_of_lt hlt) ω]
  obtain ⟨hi2, hz2⟩ := hsum_zero (s := Finset.Icc 2 T) f2 fun t ht ↦ by
    have ht2 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
    have htI : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, htT⟩
    have hlt : t < T + 1 := Nat.lt_succ_of_le htT; have hlt1 : t - 1 < t := by omega
    refine adapted_inner_integrable_and_zero ν hlt
      (w := fun h ↦ γP t (runPrefix (Nat.sub_le t 1) h) • VhatP (t - 1) t hlt1 h)
      (Cw := J + C) (Cu := C) (by positivity)
      (((hγ_meas t htI).comp_measurable (measurable_runPrefix _)).smul
        (hVhatP_sm (t - 1) t hlt1 (by omega)))
      (hUbar t htT).1 (fun h ↦ hsmul (hγ_bdd t htI _) (hVhatP_bdd (t - 1) t hlt1 (by omega) h))
      (hUbar t htT).2 (hU_int t htI) (hU_zero t htI) fun ω ↦ by
        dsimp only [f2]; rw [real_inner_comm, ← real_inner_smul_left]
        have hle : t - 1 ≤ T + 1 := by omega
        rw [hVhat_eq (t - 1) t hlt1 (Nat.le_of_lt hlt) ω]
        simp only [U, γ, hlt, hle, ↓reduceDIte, runPrefix_trans]
  obtain ⟨hi3, hz3⟩ := hsum_zero (s := Finset.Icc 2 T) f3 fun t ht ↦ by
    have ht2 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
    have htI : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, htT⟩
    have ht1I : t - 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hlt : t - 1 < T + 1 := by omega
    let xTilde : RunHistory B (t - 1) → E := fun h ↦
      x1 - ηP t h • (∑ s ∈ (Finset.Icc 1 (t - 2)).attach,
        VhatP s.1 (t - 1) (by have := (Finset.mem_Icc.mp s.2).2; omega) h) -
        (γP t h + ηP t h) • nodeAvgVec (VP (t - 1) h)
    have hxTilde_sm : StronglyMeasurable xTilde :=
      (stronglyMeasurable_const.sub ((hη_meas t htI).smul
        (Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
          hVhatP_sm s.1 (t - 1) _ (by have := (Finset.mem_Icc.mp s.2).2; omega)))).sub
        (((hγ_meas t htI).add (hη_meas t htI)).smul (hVbar (t - 1) (by omega)).1)
    refine adapted_inner_integrable_and_zero ν hlt
      (w := fun h ↦ γP t h • nodeAvgVec (fun k ↦ A k (xTilde h))) (Cw := J) (Cu := C) hJ0
      ((hγ_meas t htI).smul <| stronglyMeasurable_nodeAvgVec fun k ↦
        ((isLipschitzOperator_iff_lipschitzWith L (A k)).mp (hL k)).2.continuous
          |>.comp_stronglyMeasurable hxTilde_sm)
      (hUbar (t - 1) (by omega)).1
      (fun h ↦ hsmul (hγ_bdd t htI _)
        (norm_nodeAvgVec_le_of_forall_le hK fun k ↦ hAbdd k (xTilde h)))
      (hUbar (t - 1) (by omega)).2 (hU_int (t - 1) ht1I) (hU_zero (t - 1) ht1I) fun ω ↦ by
        dsimp only [f3]; rw [← real_inner_smul_left]; have hle : t - 1 ≤ T + 1 := Nat.le_of_lt hlt
        have hx_eq : odaSurrogateHalfX x1 (η ω) (γ ω) (V ω) (U ω) t = xTilde (runPrefix hle ω) := by
          rw [odaSurrogateHalfX_eq x1 (η ω) (γ ω) (V ω) (U ω) ht2]
          simp only [η, γ, V, hle, ↓reduceDIte, xTilde]; congr 2; congr 1
          rw [← Finset.sum_attach (Finset.Icc 1 (t - 2))]
          exact Finset.sum_congr rfl fun s _ ↦ hVhat_eq s.1 (t - 1) _ hle ω
        rw [hx_eq]; simp only [U, γ, hlt, hle, ↓reduceDIte]
  simp_rw [altMartingaleCross_def]
  have hi12 : Integrable (fun ω ↦ (∑ t ∈ Finset.Icc 1 T, f1 t ω) +
      ∑ t ∈ Finset.Icc 2 T, f2 t ω) μ := hi1.add hi2
  change (∫ ω, (((∑ t ∈ Finset.Icc 1 T, f1 t ω) + ∑ t ∈ Finset.Icc 2 T, f2 t ω) +
      ∑ t ∈ Finset.Icc 2 T, f3 t ω) ∂μ) = 0
  rw [integral_add hi12 hi3, integral_add hi1 hi2, hz1, hz2, hz3, add_zero, add_zero]
end MartingaleVanishing
end SquaredNormTheorems
end SumOfSquaredNorms
end Papers.arxiv_2505_14371
