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

public import Papers.arxiv_2505_14371.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# QODA Recursion, Template Inequality, and Deterministic Step-Size Helpers

Formalization of the Quantized Optimistic Dual Averaging (QODA) recursion, general adaptive
step-size schedule, template inequality, numerical sum-of-fractions inequalities, martingale-noise
orthogonality bounds, and multi-stage parameter aggregation for `arXiv:2505.14371v1` (*Layer-wise
Quantization for Quantized Optimistic Dual Averaging*):

1. **QODA recursion and general adaptive step-size schedule**: node-averaged dual feedback
   (`avgFeedback`), $K$-node Optimistic Dual Averaging sequences (`odaDualY`, `odaPrimalX`,
   `odaMidpointX`), step difference identity (`avgFeedback_eq_odaPrimalX_sub`), ergodic average
   iterate (`ergodicMidpoint`), and adaptive learning-rate schedules (`generalStepsize`,
   `generalAvgStepsize`) with positivity, upper bound $\le 1$, and antitone monotonicity.
2. **Template inequality and multi-node factor counterexample**: one-step and $T$-step template
   inequalities in exact averaged-feedback form (`prop_template_B_avgFeedback`), repaired node-wise
   form with factor $\eta_t / (2 K)$ (`prop_template_B_nodewise`,
   `prop_template_B_nodewise_zero_init`), single-node $K = 1$ specialization
   (`prop_template_B_single_node`), and a concrete counterexample for $K = 2$, $T = 1$ on
   $\mathbb{R}$ with $A(x) = x - 1/2$ showing that the printed $\eta_t / (2 K^2)$ coefficient is
   strictly smaller than the left-hand side when $K \ge 2$
   (`prop_template_B_printed_counterexample`).
3. **Numerical and martingale-difference lemmas**: two-sided numerical sum-of-fractions inequality
   (`lem_sum_of_fractions`, `sqrt_sum_le_sum_div_sqrt`, `sum_div_sqrt_le_two_mul_sqrt_sum`,
   `sum_div_sqrt_one_add_le`, `sum_generalStepsize_succ_mul_diff_le`) and zero-mean
   martingale-difference inner-product bounds (`lem_sum_of_noise_fixed`, `lem_sum_of_noise_sup`).
4. **Multi-stage aggregation and gap/cocoercive building blocks**: multi-stage average expected
   code-length (`avgExpectedCodeLength`), average square-root quantization variance
   (`avgSqrtQuantVar`), average quantization variance (`avgQuantVar`), Jensen's inequality
   $(\widehat{\varepsilon_Q})^2 \le \overline{\varepsilon_Q}$ (`sq_avgSqrtQuantVar_le_avgQuantVar`),
   monotonicity-to-ergodic-average inequality (`monotone_inner_ergodicMidpoint_le`), template-to-gap
   reduction (`restrictedGap_ergodicMidpoint_le_of_template`), Lipschitz feedback difference bound
   (`feedback_diff_sq_le_of_isLipschitzOperator`), and cocoercive energy-step inequalities
   (`inq1_cocoercive_relative_noise`, `cocoercive_energy_step_le`, `inq2_cocoercive_relative_noise`,
   `expected_inv_stepsize_le_of_self_bound`).

## Main declarations

- **QODA recursion and adaptive step-size schedule**:
  `Papers.arxiv_2505_14371.avgFeedback`, `Papers.arxiv_2505_14371.odaDualY`,
  `Papers.arxiv_2505_14371.odaPrimalX`, `Papers.arxiv_2505_14371.odaMidpointX`,
  `Papers.arxiv_2505_14371.avgFeedback_eq_odaPrimalX_sub`,
  `Papers.arxiv_2505_14371.ergodicMidpoint`, `Papers.arxiv_2505_14371.generalStepsize`,
  `Papers.arxiv_2505_14371.generalAvgStepsize`, `Papers.arxiv_2505_14371.generalStepsize_pos`,
  `Papers.arxiv_2505_14371.generalStepsize_le_one`,
  `Papers.arxiv_2505_14371.generalStepsize_antitone`.
- **Template inequality and multi-node counterexample**:
  `Papers.arxiv_2505_14371.prop_template_B_avgFeedback`,
  `Papers.arxiv_2505_14371.prop_template_B_nodewise`,
  `Papers.arxiv_2505_14371.prop_template_B_nodewise_zero_init`,
  `Papers.arxiv_2505_14371.prop_template_B_single_node`,
  `Papers.arxiv_2505_14371.prop_template_B_printed_counterexample`.
- **Sum-of-fractions and martingale noise bounds**:
  `Papers.arxiv_2505_14371.sqrt_sum_le_sum_div_sqrt`,
  `Papers.arxiv_2505_14371.sum_div_sqrt_le_two_mul_sqrt_sum`,
  `Papers.arxiv_2505_14371.lem_sum_of_fractions`,
  `Papers.arxiv_2505_14371.sum_div_sqrt_one_add_le`,
  `Papers.arxiv_2505_14371.sum_generalStepsize_succ_mul_diff_le`,
  `Papers.arxiv_2505_14371.lem_sum_of_noise_fixed`,
  `Papers.arxiv_2505_14371.lem_sum_of_noise_sup`.
- **Multi-stage aggregation and deterministic gap/cocoercive helpers**:
  `Papers.arxiv_2505_14371.avgExpectedCodeLength`, `Papers.arxiv_2505_14371.avgSqrtQuantVar`,
  `Papers.arxiv_2505_14371.avgQuantVar`,
  `Papers.arxiv_2505_14371.sq_avgSqrtQuantVar_le_avgQuantVar`,
  `Papers.arxiv_2505_14371.monotone_inner_ergodicMidpoint_le`,
  `Papers.arxiv_2505_14371.restrictedGap_ergodicMidpoint_le_of_template`,
  `Papers.arxiv_2505_14371.feedback_diff_sq_le_of_isLipschitzOperator`,
  `Papers.arxiv_2505_14371.IsCocoerciveOperator.mul_norm_sq_le_inner_of_isVISolution`,
  `Papers.arxiv_2505_14371.inq1_cocoercive_relative_noise`,
  `Papers.arxiv_2505_14371.cocoercive_energy_step_le`,
  `Papers.arxiv_2505_14371.inq2_cocoercive_relative_noise`,
  `Papers.arxiv_2505_14371.expected_inv_stepsize_le_of_self_bound`.

## Source correspondence

- `algorithm.tex`: `\label{sec:opt_dual_avg}`,
  `\label{eq:general_stepsize}`.
- `guarantees.tex`: `\label{sec:algorithm_complexity}`.
- `appendix.tex`: `\label{prop:template_B}`, `\label{eq:Inq2}`.

## Formalization Notes

- In `arXiv:2505.14371v1`, `appendix.tex`, `\label{prop:template_B}` (lines 350 and 414-427),
  applying Young's inequality $x_k y \le \frac{\eta_t}{2 K^2} x_k^2 + \frac{K^2}{2 \eta_t} y^2$
  with $y = \|X_{t+1/2} - X_{t+1}\| / K$ and summing over $k = 1, \ldots, K$ yields $K$ times
  $\|X_{t+1/2} - X_{t+1}\|^2 / (2 \eta_t)$ rather than $\|X_{t+1/2} - X_{t+1}\|^2 / (2 \eta_t)$.
  Keeping the averaged feedback gives `prop_template_B_avgFeedback`, bounded node-wise with factor
  $\frac{\eta_t}{2 K}$ (`prop_template_B_nodewise`), which equals $\frac{\eta_t}{2 K^2}$ when
  $K = 1$ (`prop_template_B_single_node`). For $K = 2$, $T = 1$ on $\mathbb{R}$ with the monotone
  $1$-Lipschitz $1$-cocoercive operator $A(x) = x - 1/2$ and noiseless feedback $U = 0$,
  `prop_template_B_printed_counterexample` shows the printed $\frac{\eta_t}{2 K^2}$ right-hand side
  is strictly smaller than the left-hand side.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open MeasureTheory

namespace Papers.arxiv_2505_14371

/-! ### 1. QODA Recursion and General Adaptive Step-Size Schedule -/

section QODARecursion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Node-averaged dual feedback $\frac{1}{K} \sum_{k=1}^K \hat{V}_{k, t+1/2}$ at step $t$, where
index $t = 0$ corresponds to initialization $\hat{V}_{k, 1/2}$ and
$t \ge 1$ corresponds to $\hat{V}_{k, t+1/2}$. -/
def avgFeedback {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) : E :=
  (1 / (K : ℝ)) • ∑ k : Fin K, Vhat t k

/-- Definitional unfolding of `avgFeedback`. -/
lemma avgFeedback_def {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) :
    avgFeedback Vhat t = (1 / (K : ℝ)) • ∑ k : Fin K, Vhat t k := rfl

/-- Pointwise evaluation of `avgFeedback`. -/
@[simp, grind =]
lemma avgFeedback_apply {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) :
    avgFeedback Vhat t = (1 / (K : ℝ)) • ∑ k : Fin K, Vhat t k := rfl

/-- If every node feedback vanishes at step $t$, then `avgFeedback Vhat t = 0`. -/
lemma avgFeedback_eq_zero_of_forall_zero {K : ℕ} {Vhat : ℕ → Fin K → E} {t : ℕ}
    (h0 : ∀ k : Fin K, Vhat t k = 0) : avgFeedback Vhat t = 0 := by simp [avgFeedback, h0]

/-- Difference of node-averaged feedback vectors across steps $t$ and $s$. -/
lemma avgFeedback_sub {K : ℕ} (Vhat : ℕ → Fin K → E) (t s : ℕ) :
    avgFeedback Vhat t - avgFeedback Vhat s =
      (1 / (K : ℝ)) • ∑ k : Fin K, (Vhat t k - Vhat s k) := by
  simp only [avgFeedback_apply, ← smul_sub, Finset.sum_sub_distrib]

/-- Elementary finite-sum Cauchy–Schwarz inequality $(\sum_{k \in s} a_k)^2 \le |s| \sum_{k \in s}
a_k^2$. -/
private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (a i - a j)
  have hexpand : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    have hterm : ∀ i : ι, (∑ j ∈ s, (a i - a j) ^ 2) =
        (s.card : ℝ) * a i ^ 2 - 2 * (a i * ∑ j ∈ s, a j) + ∑ j ∈ s, a j ^ 2 := fun i ↦ by
      have h1 : ∀ j : ι, (a i - a j) ^ 2 = (a i ^ 2 - 2 * (a i * a j)) + a j ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
  linarith

omit [NormedSpace ℝ E] in
/-- Squared norm of a sum of $K$ vectors is at most $K \sum_{k=1}^K \|v_k\|^2$. -/
lemma norm_sum_sq_le_card_mul_sum_norm_sq {K : ℕ} (v : Fin K → E) :
    ‖∑ k : Fin K, v k‖ ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, ‖v k‖ ^ 2 := by
  have htri : ‖∑ k : Fin K, v k‖ ≤ ∑ k : Fin K, ‖v k‖ := norm_sum_le Finset.univ v
  have hsq : ‖∑ k : Fin K, v k‖ ^ 2 ≤ (∑ k : Fin K, ‖v k‖) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k))]; exact htri)
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin K)) (fun k ↦ ‖v k‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  exact le_trans hsq hcs

/-- Node-wise upper bound on the squared norm of `avgFeedback Vhat t - avgFeedback Vhat s`:
$\|\text{avgFeedback } \hat{V}\ t - \text{avgFeedback } \hat{V}\ s\|^2 \le
\frac{1}{K} \sum_{k=1}^K \|\hat{V}_{k, t} - \hat{V}_{k, s}\|^2$. -/
lemma norm_avgFeedback_sub_sq_le {K : ℕ} (Vhat : ℕ → Fin K → E) (t s : ℕ) :
    ‖avgFeedback Vhat t - avgFeedback Vhat s‖ ^ 2 ≤
      (1 / (K : ℝ)) * ∑ k : Fin K, ‖Vhat t k - Vhat s k‖ ^ 2 := by
  by_cases hK : K = 0
  · subst hK; simp [avgFeedback]
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [avgFeedback_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hK_pos), mul_pow]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (fun k : Fin K ↦ Vhat t k - Vhat s k)
    calc (1 / (K : ℝ)) ^ 2 * ‖∑ k : Fin K, (Vhat t k - Vhat s k)‖ ^ 2
        ≤ (1 / (K : ℝ)) ^ 2 * ((K : ℝ) * ∑ k : Fin K, ‖Vhat t k - Vhat s k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (1 / (K : ℝ)) * ∑ k : Fin K, ‖Vhat t k - Vhat s k‖ ^ 2 := by field_simp [hK_pos.ne']

/-- For a single node ($K = 1$), the squared norm of `avgFeedback Vhat t - avgFeedback Vhat s`
equals $\sum_{k \in \mathrm{Fin}\ 1} \|\hat{V}_{k, t} - \hat{V}_{k, s}\|^2$. -/
lemma norm_avgFeedback_sub_sq_eq_of_one (Vhat : ℕ → Fin 1 → E) (t s : ℕ) :
    ‖avgFeedback Vhat t - avgFeedback Vhat s‖ ^ 2 = ∑ k : Fin 1, ‖Vhat t k - Vhat s k‖ ^ 2 := by
  simp [avgFeedback]

/-- Dual accumulator sequence $Y_t = -\sum_{s=1}^{t-1} \frac{1}{K} \sum_{k=1}^K \hat{V}_{k, s+1/2}$
of Optimistic Dual Averaging, satisfying $Y_1 = 0$ and
$Y_{t+1} = Y_t - \frac{1}{K} \sum_{k=1}^K \hat{V}_{k, t+1/2}$ for all $t \ge 1$. -/
def odaDualY {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) : E :=
  -∑ s ∈ Finset.Icc 1 (t - 1), avgFeedback Vhat s

/-- Definitional unfolding of `odaDualY`. -/
lemma odaDualY_def {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) :
    odaDualY Vhat t = -∑ s ∈ Finset.Icc 1 (t - 1), avgFeedback Vhat s := rfl

/-- At $t = 0$, `odaDualY Vhat 0 = 0`. -/
@[simp, grind =]
lemma odaDualY_zero {K : ℕ} (Vhat : ℕ → Fin K → E) : odaDualY Vhat 0 = 0 := by simp [odaDualY]

/-- Initialization $Y_1 = 0$. -/
@[simp, grind =]
lemma odaDualY_one {K : ℕ} (Vhat : ℕ → Fin K → E) : odaDualY Vhat 1 = 0 := by simp [odaDualY]

/-- Helper splitting `Finset.Icc 1 t` at $t \ge 1$. -/
private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) {t : ℕ} (ht : 1 ≤ t) :
    (∑ s ∈ Finset.Icc 1 t, f s) = (∑ s ∈ Finset.Icc 1 (t - 1), f s) + f t := by
  have hIcc : Finset.Icc 1 t = Insert.insert t (Finset.Icc 1 (t - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

/-- Dual recursion $Y_{t+1} = Y_t - \frac{1}{K} \sum_{k=1}^K \hat{V}_{k, t+1/2}$ for $t \ge 1$. -/
theorem odaDualY_succ {K : ℕ} (Vhat : ℕ → Fin K → E) {t : ℕ} (ht : 1 ≤ t) :
    odaDualY Vhat (t + 1) = odaDualY Vhat t - avgFeedback Vhat t := by
  simp only [odaDualY_def, Nat.add_sub_cancel]
  rw [sum_Icc_one_succ (avgFeedback Vhat) ht, neg_add_rev, sub_eq_add_neg, add_comm]

/-- Primal sequence $X_t = X_1 + \eta_t Y_t$ of Optimistic Dual Averaging. -/
def odaPrimalX {K : ℕ} (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) : E :=
  X1 + η t • odaDualY Vhat t

/-- Definitional unfolding of `odaPrimalX`. -/
lemma odaPrimalX_def {K : ℕ} (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    odaPrimalX X1 η Vhat t = X1 + η t • odaDualY Vhat t := rfl

/-- Initialization $X_1 = X_1$. -/
@[simp, grind =]
lemma odaPrimalX_one {K : ℕ} (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) :
    odaPrimalX X1 η Vhat 1 = X1 := by simp [odaPrimalX]

/-- For $\eta_t \ne 0$, $(1 / \eta_t) (X_t - X_1) = Y_t$. -/
lemma one_div_smul_odaPrimalX_sub {K : ℕ} (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    {t : ℕ} (hη : η t ≠ 0) :
    (1 / η t) • (odaPrimalX X1 η Vhat t - X1) = odaDualY Vhat t := by
  rw [odaPrimalX_def, add_sub_cancel_left, smul_smul, one_div_mul_cancel hη, one_smul]

/-- Fundamental ODA step difference identity:
for $t \ge 1$ with $\eta_t \ne 0$ and $\eta_{t+1} \ne 0$,
$\frac{1}{\eta_t} (X_t - X_1) - \frac{1}{\eta_{t+1}} (X_{t+1} - X_1) =
\frac{1}{K} \sum_{k=1}^K \hat{V}_{k, t+1/2}$. -/
theorem avgFeedback_eq_odaPrimalX_sub {K : ℕ} (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    {t : ℕ} (ht : 1 ≤ t) (hηt : η t ≠ 0) (hηt1 : η (t + 1) ≠ 0) :
    (1 / η t) • (odaPrimalX X1 η Vhat t - X1) -
      (1 / η (t + 1)) • (odaPrimalX X1 η Vhat (t + 1) - X1) = avgFeedback Vhat t := by
  rw [one_div_smul_odaPrimalX_sub X1 η Vhat hηt,
    one_div_smul_odaPrimalX_sub X1 η Vhat hηt1, odaDualY_succ Vhat ht, sub_sub_cancel]

/-- Optimistic midpoint sequence $X_{t+1/2} = X_t - \gamma_t \frac{1}{K} \sum_{k=1}^K
\hat{V}_{k, t-1/2}$ of Optimistic Dual Averaging. -/
def odaMidpointX {K : ℕ} (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) : E :=
  odaPrimalX X1 η Vhat t - γ t • avgFeedback Vhat (t - 1)

/-- Definitional unfolding of `odaMidpointX`. -/
lemma odaMidpointX_def {K : ℕ} (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    odaMidpointX X1 γ η Vhat t = odaPrimalX X1 η Vhat t - γ t • avgFeedback Vhat (t - 1) := rfl

/-- Rearranged midpoint step $X_t - X_{t+1/2} = \gamma_t \frac{1}{K} \sum_{k=1}^K
\hat{V}_{k, t-1/2}$. -/
lemma odaPrimalX_sub_odaMidpointX {K : ℕ} (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    (t : ℕ) :
    odaPrimalX X1 η Vhat t - odaMidpointX X1 γ η Vhat t = γ t • avgFeedback Vhat (t - 1) :=
  sub_sub_cancel _ _

/-- Under the initialization $\hat{V}_{k, 1/2} = 0$ for all $k \in \mathrm{Fin}\ K$, the first
optimistic midpoint satisfies $X_{3/2} = X_1$. -/
lemma odaMidpointX_one_of_zero {K : ℕ} (X1 : E) (γ η : ℕ → ℝ) {Vhat : ℕ → Fin K → E}
    (h0 : ∀ k : Fin K, Vhat 0 k = 0) : odaMidpointX X1 γ η Vhat 1 = X1 := by
  rw [odaMidpointX_def, odaPrimalX_one, Nat.sub_self,
    avgFeedback_eq_zero_of_forall_zero h0, smul_zero, sub_zero]

/-- Ergodic average midpoint iterate $\overline{X}_{T+1/2} = \frac{1}{T} \sum_{t=1}^T X_{t+1/2}$. -/
def ergodicMidpoint (Xhalf : ℕ → E) (T : ℕ) : E :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, Xhalf t

/-- Definitional unfolding of `ergodicMidpoint`. -/
lemma ergodicMidpoint_def (Xhalf : ℕ → E) (T : ℕ) :
    ergodicMidpoint Xhalf T = (1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, Xhalf t := rfl

/-- General adaptive learning-rate schedule:
$\eta_t = \gamma_t = \left(1 + \sum_{s=1}^{t-1} \sum_{k=1}^K \frac{\|\hat{V}_{k, s+1/2} -
\hat{V}_{k, s-1/2}\|^2}{K^2}\right)^{-1/2}$. -/
def generalStepsize (K : ℕ) (Vhat : ℕ → Fin K → E) (t : ℕ) : ℝ :=
  (1 + ∑ s ∈ Finset.Icc 1 (t - 1),
    (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))

omit [NormedSpace ℝ E] in
/-- Definitional unfolding of `generalStepsize`. -/
lemma generalStepsize_def (K : ℕ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    generalStepsize K Vhat t =
      (1 + ∑ s ∈ Finset.Icc 1 (t - 1),
        (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

/-- Averaged-feedback adaptive learning-rate schedule:
$\left(1 + \sum_{s=1}^{t-1} \|\text{avgFeedback } \hat{V}\ s - \text{avgFeedback } \hat{V}\
(s - 1)\|^2\right)^{-1/2}$. -/
def generalAvgStepsize {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) : ℝ :=
  (1 + ∑ s ∈ Finset.Icc 1 (t - 1),
    ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `generalAvgStepsize`. -/
lemma generalAvgStepsize_def {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) :
    generalAvgStepsize Vhat t =
      (1 + ∑ s ∈ Finset.Icc 1 (t - 1),
        ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

omit [NormedSpace ℝ E] in
/-- At $t = 1$, `generalStepsize K Vhat 1 = 1`. -/
@[simp, grind =]
lemma generalStepsize_one (K : ℕ) (Vhat : ℕ → Fin K → E) : generalStepsize K Vhat 1 = 1 := by
  simp [generalStepsize]

/-- At $t = 1$, `generalAvgStepsize Vhat 1 = 1`. -/
@[simp, grind =]
lemma generalAvgStepsize_one {K : ℕ} (Vhat : ℕ → Fin K → E) : generalAvgStepsize Vhat 1 = 1 := by
  simp [generalAvgStepsize]

omit [NormedSpace ℝ E] in
/-- Strict positivity of `generalStepsize`: $0 < \eta_t$ for all $t \in \mathbb{N}$. -/
theorem generalStepsize_pos (K : ℕ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    0 < generalStepsize K Vhat t := by
  rw [generalStepsize_def]; apply Real.rpow_pos_of_pos
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 (t - 1),
      (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  linarith

/-- Strict positivity of `generalAvgStepsize`: $0 < \eta_t$ for all $t \in \mathbb{N}$. -/
theorem generalAvgStepsize_pos {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) :
    0 < generalAvgStepsize Vhat t := by
  rw [generalAvgStepsize_def]; apply Real.rpow_pos_of_pos
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 (t - 1), ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Helper expressing $a^{-(1/2)}$ as $1 / \sqrt{a}$ for $a \ge 0$. -/
private lemma rpow_neg_half_eq_one_div_sqrt {a : ℝ} (ha : 0 ≤ a) :
    a ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt a := by
  rw [Real.rpow_neg ha, ← Real.sqrt_eq_rpow, one_div]

omit [NormedSpace ℝ E] in
/-- Expressing `generalStepsize K Vhat t` as $1 / \sqrt{1 + \cdots}$. -/
lemma generalStepsize_eq_one_div_sqrt (K : ℕ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    generalStepsize K Vhat t =
      1 / Real.sqrt (1 + ∑ s ∈ Finset.Icc 1 (t - 1),
        (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2) := by
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 (t - 1),
      (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  rw [generalStepsize_def, rpow_neg_half_eq_one_div_sqrt (by linarith)]

omit [NormedSpace ℝ E] in
/-- Expressing `1 / generalStepsize K Vhat (T + 1)` as a square root. -/
lemma one_div_generalStepsize_succ (K : ℕ) (Vhat : ℕ → Fin K → E) (T : ℕ) :
    1 / generalStepsize K Vhat (T + 1) =
      Real.sqrt (1 + ∑ s ∈ Finset.Icc 1 T,
        (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2) := by
  rw [generalStepsize_eq_one_div_sqrt, Nat.add_sub_cancel, one_div_one_div]

omit [NormedSpace ℝ E] in
/-- Expressing `(1 / generalStepsize K Vhat (T + 1)) ^ 2`. -/
lemma sq_one_div_generalStepsize_succ (K : ℕ) (Vhat : ℕ → Fin K → E) (T : ℕ) :
    (1 / generalStepsize K Vhat (T + 1)) ^ 2 =
      1 + ∑ s ∈ Finset.Icc 1 T, (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 := by
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 T,
      (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  rw [one_div_generalStepsize_succ, Real.sq_sqrt (by linarith)]

omit [NormedSpace ℝ E] in
/-- Upper bound `generalStepsize K Vhat t ≤ 1`. -/
theorem generalStepsize_le_one (K : ℕ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    generalStepsize K Vhat t ≤ 1 := by
  rw [generalStepsize_eq_one_div_sqrt]
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 (t - 1),
      (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith)) (Real.sqrt_nonneg _)

/-- Upper bound `generalAvgStepsize Vhat t ≤ 1`. -/
theorem generalAvgStepsize_le_one {K : ℕ} (Vhat : ℕ → Fin K → E) (t : ℕ) :
    generalAvgStepsize Vhat t ≤ 1 := by
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 (t - 1), ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [generalAvgStepsize_def, rpow_neg_half_eq_one_div_sqrt (by linarith)]
  exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith)) (Real.sqrt_nonneg _)

omit [NormedSpace ℝ E] in
/-- Antitone (non-increasing) property of `generalStepsize K Vhat`:
if $t_1 \le t_2$, then $\eta_{t_2} \le \eta_{t_1}$. -/
theorem generalStepsize_antitone (K : ℕ) (Vhat : ℕ → Fin K → E) :
    Antitone (generalStepsize K Vhat) := fun t₁ t₂ hle ↦ by
  rw [generalStepsize_eq_one_div_sqrt, generalStepsize_eq_one_div_sqrt]
  have hsub : Finset.Icc 1 (t₁ - 1) ⊆ Finset.Icc 1 (t₂ - 1) :=
    Finset.Icc_subset_Icc_right (Nat.sub_le_sub_right hle 1)
  have hsum_le : (∑ s ∈ Finset.Icc 1 (t₁ - 1),
      (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2) ≤
    ∑ s ∈ Finset.Icc 1 (t₂ - 1), (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hsum1 : 0 ≤ ∑ s ∈ Finset.Icc 1 (t₁ - 1),
      (∑ k : Fin K, ‖Vhat s k - Vhat (s - 1) k‖ ^ 2) / (K : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- Antitone (non-increasing) property of `generalAvgStepsize Vhat`:
if $t_1 \le t_2$, then $\eta_{t_2} \le \eta_{t_1}$. -/
theorem generalAvgStepsize_antitone {K : ℕ} (Vhat : ℕ → Fin K → E) :
    Antitone (generalAvgStepsize Vhat) := fun t₁ t₂ hle ↦ by
  have hsum1 : 0 ≤ ∑ s ∈ Finset.Icc 1 (t₁ - 1),
      ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum2 : 0 ≤ ∑ s ∈ Finset.Icc 1 (t₂ - 1),
      ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [generalAvgStepsize_def, generalAvgStepsize_def,
    rpow_neg_half_eq_one_div_sqrt (by linarith), rpow_neg_half_eq_one_div_sqrt (by linarith)]
  have hsub : Finset.Icc 1 (t₁ - 1) ⊆ Finset.Icc 1 (t₂ - 1) :=
    Finset.Icc_subset_Icc_right (Nat.sub_le_sub_right hle 1)
  have hsum_le : (∑ s ∈ Finset.Icc 1 (t₁ - 1),
      ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) ≤
    ∑ s ∈ Finset.Icc 1 (t₂ - 1), ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))

end QODARecursion

/-! ### 2. Template Inequality and Multi-Node Counterexample -/

section TemplateInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point polarization identity in a real inner product space:
$2 \langle a - b, b - c \rangle = \|a - c\|^2 - \|a - b\|^2 - \|b - c\|^2$. -/
lemma two_mul_inner_sub_eq_norm_sq (a b c : E) :
    2 * ⟪a - b, b - c⟫ = ‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2 := by
  have h : a - c = (a - b) + (b - c) := by abel
  rw [h, norm_add_sq_real]; ring

/-- Inner-product Young inequality in a real inner product space:
for $\eta > 0$, $\langle u, v \rangle - \frac{1}{2 \eta} \|v\|^2 \le \frac{\eta}{2} \|u\|^2$. -/
lemma inner_sub_norm_sq_div_two_le {η : ℝ} (hη : 0 < η) (u v : E) :
    ⟪u, v⟫ - ‖v‖ ^ 2 / (2 * η) ≤ (η / 2) * ‖u‖ ^ 2 := by
  have hpos : 0 < 2 * η := mul_pos zero_lt_two hη
  have hsq : 0 ≤ ‖η • u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
    inner_smul_left, RCLike.conj_to_real] at hsq
  have hdiv : 0 ≤ ((η * ‖u‖) ^ 2 - 2 * (η * ⟪u, v⟫) + ‖v‖ ^ 2) / (2 * η) :=
    div_nonneg hsq hpos.le
  have hrew : ((η * ‖u‖) ^ 2 - 2 * (η * ⟪u, v⟫) + ‖v‖ ^ 2) / (2 * η) =
      (η / 2) * ‖u‖ ^ 2 - (⟪u, v⟫ - ‖v‖ ^ 2 / (2 * η)) := by field_simp [hη.ne']; ring
  linarith

/-- One-step QODA template inequality: for $t \ge 1$ with
$0 < \eta_{t+1} \le \eta_t$ and $\gamma_t = \eta_t$, every test point $p \in E$ satisfies
$\langle \text{avgFeedback } \hat{V}\ t, X_{t+1/2} - p \rangle \le
\frac{\|X_t - p\|^2}{2 \eta_t} - \frac{\|X_{t+1} - p\|^2}{2 \eta_{t+1}} +
\left(\frac{1}{2 \eta_{t+1}} - \frac{1}{2 \eta_t}\right) \|X_1 - p\|^2 +
\frac{\eta_t}{2} \|\text{avgFeedback } \hat{V}\ t - \text{avgFeedback } \hat{V}\ (t - 1)\|^2 -
\frac{\|X_t - X_{t+1/2}\|^2}{2 \eta_t}$. -/
theorem oda_one_step_template_avgFeedback {K : ℕ} (X1 : E) (γ η : ℕ → ℝ)
    (Vhat : ℕ → Fin K → E) {t : ℕ} (ht : 1 ≤ t) (hηt1 : 0 < η (t + 1))
    (hmono : η (t + 1) ≤ η t) (hγη : γ t = η t) (p : E) :
    ⟪avgFeedback Vhat t, odaMidpointX X1 γ η Vhat t - p⟫ ≤
      ‖odaPrimalX X1 η Vhat t - p‖ ^ 2 / (2 * η t) -
        ‖odaPrimalX X1 η Vhat (t + 1) - p‖ ^ 2 / (2 * η (t + 1)) +
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X1 - p‖ ^ 2 +
        (η t / 2) * ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2 -
        ‖odaPrimalX X1 η Vhat t - odaMidpointX X1 γ η Vhat t‖ ^ 2 / (2 * η t) := by
  have hηt : 0 < η t := lt_of_lt_of_le hηt1 hmono
  let Xt := odaPrimalX X1 η Vhat t
  let Xt1 := odaPrimalX X1 η Vhat (t + 1)
  let Xh := odaMidpointX X1 γ η Vhat t
  let Vt := avgFeedback Vhat t
  let Vt_prev := avgFeedback Vhat (t - 1)
  have hsplit : ⟪Vt, Xh - p⟫ = ⟪Vt, Xh - Xt1⟫ + ⟪Vt, Xt1 - p⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hB_vec : Vt = (1 / η t) • (Xt - Xt1) + (1 / η (t + 1) - 1 / η t) • (X1 - Xt1) := by
    have hstep := avgFeedback_eq_odaPrimalX_sub X1 η Vhat ht hηt.ne' hηt1.ne'
    calc Vt = (1 / η t) • (Xt - X1) - (1 / η (t + 1)) • (Xt1 - X1) := hstep.symm
      _ = (1 / η t) • ((Xt - Xt1) - (X1 - Xt1)) - (1 / η (t + 1)) • (-(X1 - Xt1)) := by
          congr 2 <;> abel
      _ = (1 / η t) • (Xt - Xt1) + (1 / η (t + 1) - 1 / η t) • (X1 - Xt1) := by
          rw [smul_sub, smul_neg, sub_neg_eq_add, sub_smul]; abel
  have hpol1 := two_mul_inner_sub_eq_norm_sq Xt Xt1 p
  have hpol2 := two_mul_inner_sub_eq_norm_sq X1 Xt1 p
  have hB : ⟪Vt, Xt1 - p⟫ =
      ‖Xt - p‖ ^ 2 / (2 * η t) - ‖Xt1 - p‖ ^ 2 / (2 * η (t + 1)) +
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X1 - p‖ ^ 2 - ‖Xt - Xt1‖ ^ 2 / (2 * η t) -
        (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X1 - Xt1‖ ^ 2 := by
    have hinner : ⟪Vt, Xt1 - p⟫ =
        (1 / η t) * ⟪Xt - Xt1, Xt1 - p⟫ + (1 / η (t + 1) - 1 / η t) * ⟪X1 - Xt1, Xt1 - p⟫ := by
      conv_lhs => rw [hB_vec]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
    have hp1 : ⟪Xt - Xt1, Xt1 - p⟫ = (‖Xt - p‖ ^ 2 - ‖Xt - Xt1‖ ^ 2 - ‖Xt1 - p‖ ^ 2) / 2 := by
      linarith
    have hp2 : ⟪X1 - Xt1, Xt1 - p⟫ = (‖X1 - p‖ ^ 2 - ‖X1 - Xt1‖ ^ 2 - ‖Xt1 - p‖ ^ 2) / 2 := by
      linarith
    rw [hinner, hp1, hp2]; field_simp [hηt.ne', hηt1.ne']; ring
  have hdrop1 : 0 ≤ (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X1 - Xt1‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos zero_lt_two hηt1)
      (mul_le_mul_of_nonneg_left hmono zero_le_two))) (sq_nonneg _)
  have hprev : ⟪Vt_prev, Xh - Xt1⟫ =
      (‖Xt - Xt1‖ ^ 2 - ‖Xt - Xh‖ ^ 2 - ‖Xh - Xt1‖ ^ 2) / (2 * η t) := by
    have hmid : Xt - Xh = η t • Vt_prev := by
      change odaPrimalX X1 η Vhat t - odaMidpointX X1 γ η Vhat t = η t • avgFeedback Vhat (t - 1)
      rw [← hγη]; exact odaPrimalX_sub_odaMidpointX X1 γ η Vhat t
    have hpol3 := two_mul_inner_sub_eq_norm_sq Xt Xh Xt1
    have hinner3 : 2 * ⟪Xt - Xh, Xh - Xt1⟫ = 2 * (η t * ⟪Vt_prev, Xh - Xt1⟫) := by
      rw [hmid, inner_smul_left, RCLike.conj_to_real]
    rw [hinner3] at hpol3
    rw [eq_div_iff (mul_ne_zero two_ne_zero hηt.ne')]; linarith
  have hA : ⟪Vt, Xh - Xt1⟫ = ⟪Vt - Vt_prev, Xh - Xt1⟫ + ⟪Vt_prev, Xh - Xt1⟫ := by
    rw [← inner_add_left, sub_add_cancel]
  have hyoung := inner_sub_norm_sq_div_two_le hηt (Vt - Vt_prev) (Xh - Xt1)
  have hdiv_sub : (‖Xt - Xt1‖ ^ 2 - ‖Xt - Xh‖ ^ 2 - ‖Xh - Xt1‖ ^ 2) / (2 * η t) =
      ‖Xt - Xt1‖ ^ 2 / (2 * η t) - ‖Xt - Xh‖ ^ 2 / (2 * η t) - ‖Xh - Xt1‖ ^ 2 / (2 * η t) := by ring
  rw [hdiv_sub] at hprev
  dsimp [Xt, Xt1, Xh, Vt, Vt_prev] at *
  linarith

/-- Helper telescoping sum over `Finset.Icc 1 T`:
$\sum_{t=1}^T (f(t) - f(t+1)) = f(1) - f(T+1)$ for $T \ge 1$. -/
private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, (f t - f (t + 1))) = f 1 - f (T + 1) := by
  induction T with
  | zero => omega
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · rw [sum_Icc_one_succ (fun t ↦ f t - f (t + 1)) (by omega), Nat.add_sub_cancel, ih hn]; ring
    · have hn0 : n = 0 := by omega
      subst hn0; simp

/-- Exact averaged-feedback $T$-step Template Inequality:
for $T \ge 1$ and any non-increasing positive step-size schedule $\gamma_t = \eta_t > 0$
($0 < \eta_{t+1} \le \eta_t$ for $1 \le t \le T$), every $p \in E$ satisfies
$\sum_{t=1}^T \langle \text{avgFeedback } \hat{V}\ t, X_{t+1/2} - p \rangle \le
\frac{\|X_1 - p\|^2}{2 \eta_{T+1}} + \sum_{t=1}^T \frac{\eta_t}{2}
\|\text{avgFeedback } \hat{V}\ t - \text{avgFeedback } \hat{V}\ (t - 1)\|^2 -
\sum_{t=1}^T \frac{\|X_t - X_{t+1/2}\|^2}{2 \eta_t}$. -/
theorem prop_template_B_avgFeedback {K : ℕ} (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    {T : ℕ} (hT : 1 ≤ T) (hη_pos : ∀ t ∈ Finset.Icc 1 T, 0 < η (t + 1))
    (hη_mono : ∀ t ∈ Finset.Icc 1 T, η (t + 1) ≤ η t)
    (hγη : ∀ t ∈ Finset.Icc 1 T, γ t = η t) (p : E) :
    (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX X1 γ η Vhat t - p⟫) ≤
      ‖X1 - p‖ ^ 2 / (2 * η (T + 1)) +
        (∑ t ∈ Finset.Icc 1 T,
          (η t / 2) * ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2) -
        ∑ t ∈ Finset.Icc 1 T,
          ‖odaPrimalX X1 η Vhat t - odaMidpointX X1 γ η Vhat t‖ ^ 2 / (2 * η t) := by
  have hsum_step :
      (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX X1 γ η Vhat t - p⟫) ≤
      ∑ t ∈ Finset.Icc 1 T,
        (((‖odaPrimalX X1 η Vhat t - p‖ ^ 2 / (2 * η t) -
          ‖odaPrimalX X1 η Vhat (t + 1) - p‖ ^ 2 / (2 * η (t + 1))) +
          (1 / (2 * η (t + 1)) - 1 / (2 * η t)) * ‖X1 - p‖ ^ 2) +
          ((η t / 2) * ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2 -
          ‖odaPrimalX X1 η Vhat t - odaMidpointX X1 γ η Vhat t‖ ^ 2 / (2 * η t))) :=
    Finset.sum_le_sum fun t ht ↦ by
      have hstep := oda_one_step_template_avgFeedback X1 γ η Vhat (Finset.mem_Icc.mp ht).1
        (hη_pos t ht) (hη_mono t ht) (hγη t ht) p
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_step
  have htele1 := sum_Icc_sub_succ (fun t ↦ ‖odaPrimalX X1 η Vhat t - p‖ ^ 2 / (2 * η t)) hT
  have htele2 := sum_Icc_sub_succ (fun t ↦ -(1 / (2 * η t) * ‖X1 - p‖ ^ 2)) hT
  rw [htele1, odaPrimalX_one, Finset.sum_sub_distrib] at hsum_step
  have htele2' : (∑ x ∈ Finset.Icc 1 T, (1 / (2 * η (x + 1)) - 1 / (2 * η x)) * ‖X1 - p‖ ^ 2) =
      ‖X1 - p‖ ^ 2 / (2 * η (T + 1)) - ‖X1 - p‖ ^ 2 / (2 * η 1) := by
    have hrew : ∀ x : ℕ, (1 / (2 * η (x + 1)) - 1 / (2 * η x)) * ‖X1 - p‖ ^ 2 =
        (-(1 / (2 * η x) * ‖X1 - p‖ ^ 2)) - (-(1 / (2 * η (x + 1)) * ‖X1 - p‖ ^ 2)) :=
      fun _ ↦ by ring
    simp_rw [hrew, htele2]; ring
  rw [htele2'] at hsum_step
  have hηT1 : 0 < η (T + 1) := hη_pos T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
  linarith [div_nonneg (sq_nonneg ‖odaPrimalX X1 η Vhat (T + 1) - p‖) (mul_pos zero_lt_two hηT1).le]

/-- Repaired node-wise $T$-step Template Inequality:
for $T \ge 1$ and $0 < \eta_{t+1} \le \eta_t$ with $\gamma_t = \eta_t$, every $p \in E$ satisfies
$\sum_{t=1}^T \langle \text{avgFeedback } \hat{V}\ t, X_{t+1/2} - p \rangle \le
\frac{\|X_1 - p\|^2}{2 \eta_{T+1}} + \sum_{t=1}^T \frac{\eta_t}{2 K} \sum_{k=1}^K
\|\hat{V}_{k, t+1/2} - \hat{V}_{k, t-1/2}\|^2 -
\sum_{t=1}^T \frac{\|X_t - X_{t+1/2}\|^2}{2 \eta_t}$. -/
theorem prop_template_B_nodewise {K : ℕ} (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    {T : ℕ} (hT : 1 ≤ T) (hη_pos : ∀ t ∈ Finset.Icc 1 T, 0 < η (t + 1))
    (hη_mono : ∀ t ∈ Finset.Icc 1 T, η (t + 1) ≤ η t)
    (hγη : ∀ t ∈ Finset.Icc 1 T, γ t = η t) (p : E) :
    (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX X1 γ η Vhat t - p⟫) ≤
      ‖X1 - p‖ ^ 2 / (2 * η (T + 1)) +
        (∑ t ∈ Finset.Icc 1 T,
          (η t / (2 * (K : ℝ))) * ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) -
        ∑ t ∈ Finset.Icc 1 T,
          ‖odaPrimalX X1 η Vhat t - odaMidpointX X1 γ η Vhat t‖ ^ 2 / (2 * η t) := by
  have h1 := prop_template_B_avgFeedback X1 γ η Vhat hT hη_pos hη_mono hγη p
  have h2 : (∑ t ∈ Finset.Icc 1 T,
      (η t / 2) * ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 T,
        (η t / (2 * (K : ℝ))) * ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2 :=
    Finset.sum_le_sum fun t ht ↦ by
      have hηt : 0 < η t := lt_of_lt_of_le (hη_pos t ht) (hη_mono t ht)
      have hcs := norm_avgFeedback_sub_sq_le Vhat t (t - 1)
      calc (η t / 2) * ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2
          ≤ (η t / 2) * ((1 / (K : ℝ)) * ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (half_pos hηt).le
        _ = (η t / (2 * (K : ℝ))) * ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2 := by ring
  linarith

/-- Specialization of `prop_template_B_nodewise` under zero initialization $X_1 = 0$, where
$\|X_1 - p\|^2 = \|p\|^2$. -/
theorem prop_template_B_nodewise_zero_init {K : ℕ} (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    {T : ℕ} (hT : 1 ≤ T) (hη_pos : ∀ t ∈ Finset.Icc 1 T, 0 < η (t + 1))
    (hη_mono : ∀ t ∈ Finset.Icc 1 T, η (t + 1) ≤ η t)
    (hγη : ∀ t ∈ Finset.Icc 1 T, γ t = η t) (p : E) :
    (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX 0 γ η Vhat t - p⟫) ≤
      ‖p‖ ^ 2 / (2 * η (T + 1)) +
        (∑ t ∈ Finset.Icc 1 T,
          (η t / (2 * (K : ℝ))) * ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) -
        ∑ t ∈ Finset.Icc 1 T,
          ‖odaPrimalX 0 η Vhat t - odaMidpointX 0 γ η Vhat t‖ ^ 2 / (2 * η t) := by
  simpa [norm_neg] using prop_template_B_nodewise (0 : E) γ η Vhat hT hη_pos hη_mono hγη p

/-- Single-node ($K = 1$) specialization of the Template Inequality, where
$\frac{\eta_t}{2 K^2} = \frac{\eta_t}{2 K} = \frac{\eta_t}{2}$ and the printed formula holds
literally. -/
theorem prop_template_B_single_node (γ η : ℕ → ℝ) (Vhat : ℕ → Fin 1 → E)
    {T : ℕ} (hT : 1 ≤ T) (hη_pos : ∀ t ∈ Finset.Icc 1 T, 0 < η (t + 1))
    (hη_mono : ∀ t ∈ Finset.Icc 1 T, η (t + 1) ≤ η t)
    (hγη : ∀ t ∈ Finset.Icc 1 T, γ t = η t) (p : E) :
    (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX 0 γ η Vhat t - p⟫) ≤
      ‖p‖ ^ 2 / (2 * η (T + 1)) +
        (∑ t ∈ Finset.Icc 1 T,
          (η t / (2 * (1 : ℝ) ^ 2)) * ∑ k : Fin 1, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) -
        ∑ t ∈ Finset.Icc 1 T,
          ‖odaPrimalX 0 η Vhat t - odaMidpointX 0 γ η Vhat t‖ ^ 2 / (2 * η t) := by
  simpa using prop_template_B_nodewise_zero_init γ η Vhat hT hη_pos hη_mono hγη p

/-- Concrete counterexample on $E = \mathbb{R}$ with $K = 2$, $T = 1$, $X_1 = 0$, the monotone
$1$-Lipschitz $1$-cocoercive operator $A(x) = x - 1/2$ (with VI solution $x^\star = 1/2$),
noiseless feedback $\hat{V}_{k, 1/2} = 0$, $\hat{V}_{k, 3/2} = A(X_{3/2})$, adaptive step-size
schedule `η = generalStepsize 2 Vhat`, and test point $p = 1/4$, showing that the printed
$\frac{\eta_t}{2 K^2}$ template right-hand side is strictly smaller than the left-hand side. -/
theorem prop_template_B_printed_counterexample :
    ∃ (A : ℝ → ℝ) (xStar : ℝ) (Vhat : ℕ → Fin 2 → ℝ) (p : ℝ),
      IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsCocoerciveOperator 1 A ∧
      IsVISolution A xStar ∧ (∀ k : Fin 2, Vhat 0 k = 0) ∧
      let η := generalStepsize 2 Vhat
      (∀ k : Fin 2, Vhat 1 k = A (odaMidpointX (0 : ℝ) η η Vhat 1)) ∧
      (‖p‖ ^ 2 / (2 * η (1 + 1)) +
        (∑ t ∈ Finset.Icc 1 1,
          (η t / (2 * (2 : ℝ) ^ 2)) * ∑ k : Fin 2, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) -
        ∑ t ∈ Finset.Icc 1 1,
          ‖odaPrimalX (0 : ℝ) η Vhat t - odaMidpointX (0 : ℝ) η η Vhat t‖ ^ 2 / (2 * η t)) <
      (∑ t ∈ Finset.Icc 1 1, ⟪avgFeedback Vhat t, odaMidpointX (0 : ℝ) η η Vhat t - p⟫) := by
  let A : ℝ → ℝ := fun x ↦ x - 1 / 2
  let Vhat : ℕ → Fin 2 → ℝ := fun t _ ↦ if t = 0 then 0 else -1 / 2
  let η : ℕ → ℝ := generalStepsize 2 Vhat
  have hmono : IsMonotoneOperator A := by
    rw [isMonotoneOperator_iff]
    intro x y
    simp only [A, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x - y)]
  have hlip : IsLipschitzOperator 1 A := by
    rw [isLipschitzOperator_iff]
    refine ⟨zero_lt_one, fun x y ↦ ?_⟩
    have hsub : A x - A y = x - y := by dsimp [A]; ring
    rw [hsub, one_mul]
  have hcoco : IsCocoerciveOperator 1 A := by
    rw [isCocoerciveOperator_iff]
    refine ⟨zero_lt_one, fun x y ↦ ?_⟩
    have hsub : A x - A y = x - y := by dsimp [A]; ring
    rw [hsub, one_mul, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith
  have hsol : IsVISolution A (1 / 2) :=
    (isVISolution_iff_eq_zero A (1 / 2)).mpr (by dsimp [A]; ring)
  have hXh1 : odaMidpointX (0 : ℝ) η η Vhat 1 = 0 := odaMidpointX_one_of_zero 0 η η (fun _ ↦ rfl)
  refine ⟨A, 1 / 2, Vhat, 1 / 4, hmono, hlip, hcoco, hsol, fun _ ↦ rfl, ?_⟩
  refine ⟨fun k ↦ by rw [hXh1]; dsimp [Vhat, A]; norm_num, ?_⟩
  change (‖(1 / 4 : ℝ)‖ ^ 2 / (2 * η (1 + 1)) +
      (∑ t ∈ Finset.Icc 1 1,
        (η t / (2 * (2 : ℝ) ^ 2)) * ∑ k : Fin 2, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) -
      ∑ t ∈ Finset.Icc 1 1,
        ‖odaPrimalX (0 : ℝ) η Vhat t - odaMidpointX (0 : ℝ) η η Vhat t‖ ^ 2 / (2 * η t)) <
    (∑ t ∈ Finset.Icc 1 1, ⟪avgFeedback Vhat t, odaMidpointX (0 : ℝ) η η Vhat t - (1 / 4 : ℝ)⟫)
  have hη1 : η 1 = 1 := generalStepsize_one 2 Vhat
  have hη2 : η 2 = 1 / Real.sqrt (9 / 8 : ℝ) := by
    dsimp [η]; rw [generalStepsize_eq_one_div_sqrt]
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := rfl
    rw [hIcc, Finset.sum_singleton, Fin.sum_univ_two]; dsimp [Vhat]; norm_num
  have havg1 : avgFeedback Vhat 1 = -1 / 2 := by
    rw [avgFeedback_def, Fin.sum_univ_two]; dsimp [Vhat]; norm_num
  have hX1 : odaPrimalX (0 : ℝ) η Vhat 1 = 0 := odaPrimalX_one 0 η Vhat
  have hLHS : (∑ t ∈ Finset.Icc 1 1,
      ⟪avgFeedback Vhat t, odaMidpointX (0 : ℝ) η η Vhat t - (1 / 4 : ℝ)⟫) = 1 / 8 := by
    rw [Finset.Icc_self, Finset.sum_singleton, havg1, hXh1]
    simp only [RCLike.inner_apply, conj_trivial]; norm_num
  have hη2_pos : 0 < η 2 := generalStepsize_pos 2 Vhat 2
  have hRHS : ‖(1 / 4 : ℝ)‖ ^ 2 / (2 * η (1 + 1)) +
      (∑ t ∈ Finset.Icc 1 1,
        (η t / (2 * (2 : ℝ) ^ 2)) * ∑ k : Fin 2, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) -
      (∑ t ∈ Finset.Icc 1 1,
        ‖odaPrimalX (0 : ℝ) η Vhat t - odaMidpointX (0 : ℝ) η η Vhat t‖ ^ 2 / (2 * η t)) =
      (1 / 32) * (1 / η 2) + 1 / 16 := by
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
      Fin.sum_univ_two, hX1, hXh1, hη1]
    dsimp [Vhat]; norm_num; ring
  rw [hLHS, hRHS, hη2, one_div_one_div]
  have hsqrt_lt : Real.sqrt (9 / 8 : ℝ) < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    conv_rhs => rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end TemplateInequality

/-! ### 3. Sum-of-Fractions Inequality and Martingale-Difference Noise Bounds -/

section SumOfFractionsAndNoise

/-- Elementary inequality $\frac{a - b}{\sqrt{a}} \le 2 (\sqrt{a} - \sqrt{b})$ for
$0 \le b \le a$. -/
lemma div_sqrt_le_two_mul_sub_sqrt {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (a - b) / Real.sqrt a ≤ 2 * (Real.sqrt a - Real.sqrt b) := by
  have ha : 0 ≤ a := le_trans hb hba
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [le_antisymm hba hb]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr ha_pos)]
    have hdiff : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      calc a - b = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
        _ = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by ring
    have hle1 : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    calc a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := hdiff
      _ ≤ (Real.sqrt a - Real.sqrt b) * (2 * Real.sqrt a) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle1)
      _ = 2 * (Real.sqrt a - Real.sqrt b) * Real.sqrt a := by ring

/-- Lower bound of the numerical sum-of-fractions inequality: for non-negative numbers
$\alpha_1, \ldots, \alpha_T \ge 0$,
$\sqrt{\sum_{t=1}^T \alpha_t} \le \sum_{t=1}^T \frac{\alpha_t}{\sqrt{\sum_{i=1}^t \alpha_i}}$. -/
theorem sqrt_sum_le_sum_div_sqrt (α : ℕ → ℝ) (T : ℕ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t) :
    Real.sqrt (∑ t ∈ Finset.Icc 1 T, α t) ≤
      ∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i) := by
  let ST := ∑ t ∈ Finset.Icc 1 T, α t
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      α t / Real.sqrt ST ≤ α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hα t ht) with h0 | hpos
    · simp [← h0]
    · have ht_bounds := Finset.mem_Icc.mp ht
      have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc_right ht_bounds.2
      have hSt_le : (∑ i ∈ Finset.Icc 1 t, α i) ≤ ST :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hα i hi
      have hα_le_St : α t ≤ ∑ i ∈ Finset.Icc 1 t, α i :=
        Finset.single_le_sum (fun i hi ↦ hα i (hsub hi)) (Finset.mem_Icc.mpr ⟨ht_bounds.1, le_rfl⟩)
      exact div_le_div_of_nonneg_left hpos.le
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hpos hα_le_St)) (Real.sqrt_le_sqrt hSt_le)
  calc Real.sqrt ST = ST / Real.sqrt ST := (Real.div_sqrt).symm
    _ = ∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt ST := by dsimp [ST]; rw [Finset.sum_div]
    _ ≤ ∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i) := Finset.sum_le_sum hterm

/-- Upper bound of the numerical sum-of-fractions inequality: for non-negative numbers
$\alpha_1, \ldots, \alpha_T \ge 0$,
$\sum_{t=1}^T \frac{\alpha_t}{\sqrt{\sum_{i=1}^t \alpha_i}} \le 2 \sqrt{\sum_{t=1}^T \alpha_t}$. -/
theorem sum_div_sqrt_le_two_mul_sqrt_sum (α : ℕ → ℝ) (T : ℕ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t) :
    (∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i)) ≤
      2 * Real.sqrt (∑ t ∈ Finset.Icc 1 T, α t) := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hα_n : ∀ t ∈ Finset.Icc 1 n, 0 ≤ α t := fun t ht ↦
      hα t (Finset.Icc_subset_Icc_right (Nat.le_succ n) ht)
    have hα_succ : 0 ≤ α (n + 1) := hα (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [sum_Icc_one_succ (fun t ↦ α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i)) (by omega),
      sum_Icc_one_succ α (by omega), Nat.add_sub_cancel]
    have hstep := div_sqrt_le_two_mul_sub_sqrt (Finset.sum_nonneg hα_n)
      (le_add_of_nonneg_right hα_succ)
    rw [add_sub_cancel_left] at hstep; linarith [ih hα_n]

/-- Two-sided numerical sum-of-fractions inequality: for all non-negative numbers
$\alpha_1, \ldots, \alpha_T \ge 0$,
$\sqrt{\sum_{t=1}^T \alpha_t} \le \sum_{t=1}^T \frac{\alpha_t}{\sqrt{\sum_{i=1}^t \alpha_i}} \le
2 \sqrt{\sum_{t=1}^T \alpha_t}$. -/
theorem lem_sum_of_fractions (α : ℕ → ℝ) (T : ℕ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t) :
    Real.sqrt (∑ t ∈ Finset.Icc 1 T, α t) ≤
        (∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i)) ∧
      (∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (∑ i ∈ Finset.Icc 1 t, α i)) ≤
        2 * Real.sqrt (∑ t ∈ Finset.Icc 1 T, α t) :=
  ⟨sqrt_sum_le_sum_div_sqrt α T hα, sum_div_sqrt_le_two_mul_sqrt_sum α T hα⟩

/-- Stabilized denominator corollary of the sum-of-fractions inequality: for non-negative
$\alpha_1, \ldots, \alpha_T \ge 0$,
$\sum_{t=1}^T \frac{\alpha_t}{\sqrt{1 + \sum_{i=1}^t \alpha_i}} \le
2 \sqrt{\sum_{t=1}^T \alpha_t} \le 2 \sqrt{1 + \sum_{t=1}^T \alpha_t}$. -/
theorem sum_div_sqrt_one_add_le (α : ℕ → ℝ) (T : ℕ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t) :
    (∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (1 + ∑ i ∈ Finset.Icc 1 t, α i)) ≤
      2 * Real.sqrt (∑ t ∈ Finset.Icc 1 T, α t) := by
  refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_) (sum_div_sqrt_le_two_mul_sqrt_sum α T hα)
  rcases eq_or_lt_of_le (hα t ht) with h0 | hpos
  · simp [← h0]
  · have ht_bounds := Finset.mem_Icc.mp ht
    have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc_right ht_bounds.2
    have hα_le_St : α t ≤ ∑ i ∈ Finset.Icc 1 t, α i :=
      Finset.single_le_sum (fun i hi ↦ hα i (hsub hi)) (Finset.mem_Icc.mpr ⟨ht_bounds.1, le_rfl⟩)
    exact div_le_div_of_nonneg_left hpos.le
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hpos hα_le_St)) (Real.sqrt_le_sqrt (by linarith))

/-- Deterministic step-size weighted difference bound for `η = generalStepsize K Vhat`:
$\sum_{t=1}^T \frac{\eta_{t+1}}{2 K^2} \sum_{k=1}^K \|\hat{V}_{k, t+1/2} -
\hat{V}_{k, t-1/2}\|^2 \le \frac{1}{\eta_{T+1}}$. -/
theorem sum_generalStepsize_succ_mul_diff_le {E : Type*} [NormedAddCommGroup E]
    (K : ℕ) (Vhat : ℕ → Fin K → E) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T,
      (generalStepsize K Vhat (t + 1) / (2 * (K : ℝ) ^ 2)) *
        ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) ≤
      1 / generalStepsize K Vhat (T + 1) := by
  let α : ℕ → ℝ := fun t ↦ (∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) / (K : ℝ) ^ 2
  have hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t := fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hrew : (∑ t ∈ Finset.Icc 1 T,
      (generalStepsize K Vhat (t + 1) / (2 * (K : ℝ) ^ 2)) *
        ∑ k : Fin K, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2) =
      (1 / 2) * ∑ t ∈ Finset.Icc 1 T, α t / Real.sqrt (1 + ∑ i ∈ Finset.Icc 1 t, α i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [generalStepsize_eq_one_div_sqrt, Nat.add_sub_cancel]; dsimp [α]; ring
  rw [hrew, one_div_generalStepsize_succ]
  have h1 := sum_div_sqrt_one_add_le α T hα
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 T, α t := Finset.sum_nonneg hα
  have h2 : Real.sqrt (∑ t ∈ Finset.Icc 1 T, α t) ≤ Real.sqrt (1 + ∑ t ∈ Finset.Icc 1 T, α t) :=
    Real.sqrt_le_sqrt (by linarith)
  dsimp [α] at h1 h2; linarith

section MartingaleNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Integrability of a finite sum of real-valued integrable functions. -/
private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Bochner integral of a finite sum of real-valued integrable functions. -/
private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_real μ s hfs), ih hfs]

variable [IsProbabilityMeasure μ]

/-- Cauchy–Schwarz / Jensen inequality for Bochner integrals on a probability space:
$(\int \omega, f(\omega) \partial\mu)^2 \le \int \omega, f(\omega)^2 \partial\mu$. -/
lemma sq_integral_le_integral_sq {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (f ω - m)
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by ext ω; ring
  have hint_sub : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hnonneg; linarith

/-- Square-root Jensen inequality on a probability space:
$\int \omega, \sqrt{g(\omega)} \partial\mu \le \sqrt{\int \omega, g(\omega) \partial\mu}$ for
non-negative integrable $g$. -/
lemma integral_sqrt_le_sqrt_integral {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_sqrt : Integrable (fun ω ↦ Real.sqrt (g ω)) μ) (hg : Integrable g μ) :
    (∫ ω, Real.sqrt (g ω) ∂μ) ≤ Real.sqrt (∫ ω, g ω ∂μ) := by
  have hsq : (fun ω ↦ Real.sqrt (g ω) ^ 2) = g := funext fun ω ↦ Real.sq_sqrt (hg_nonneg ω)
  have h1 := sq_integral_le_integral_sq μ hg_sqrt (by rwa [hsq]); rw [hsq] at h1
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (integral_nonneg fun ω ↦ Real.sqrt_nonneg (g ω))] at h2

omit [IsProbabilityMeasure μ] in
/-- Fixed-point zero-mean noise inner-product identity and bound: for any sequence of zero-mean
integrable random vectors $z_1, \ldots, z_T : \Omega \to E$ and any $x$ where
$0 \le h(x) - h(x_0) \le D^2 / 2$,
$\mathbb{E}[\langle \sum_{t=1}^T z_t, x \rangle] = 0 \le
\frac{D^2}{2} \sqrt{\sum_{t=1}^T \mathbb{E}[\|z_t\|^2]}$. -/
theorem lem_sum_of_noise_fixed [CompleteSpace E] {h : E → ℝ} {x0 x : E} {D : ℝ}
    (hmin : h x0 ≤ h x) (hD : h x - h x0 ≤ D ^ 2 / 2) (z : ℕ → Ω → E) (T : ℕ)
    (hint : ∀ t ∈ Finset.Icc 1 T, Integrable (z t) μ)
    (hmean : ∀ t ∈ Finset.Icc 1 T, ∫ ω, z t ω ∂μ = 0) :
    (∫ ω, ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x⟫ ∂μ) = 0 ∧
      (∫ ω, ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x⟫ ∂μ) ≤
        (D ^ 2 / 2) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖z t ω‖ ^ 2 ∂μ) := by
  have hzero : (∫ ω, ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x⟫ ∂μ) = 0 := by
    have hfun : (fun ω ↦ ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x⟫) =
        fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ⟪x, z t ω⟫ := by ext ω; rw [real_inner_comm, inner_sum]
    have hint_x : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ⟪x, z t ω⟫) μ :=
      fun t ht ↦ (innerSL ℝ x).integrable_comp (hint t ht)
    rw [hfun, integral_finset_sum_real μ _ hint_x]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    change (∫ ω, innerSL ℝ x (z t ω) ∂μ) = 0
    rw [(innerSL ℝ x).integral_comp_comm (hint t ht), hmean t ht, map_zero]
  refine ⟨hzero, ?_⟩
  rw [hzero]; exact mul_nonneg (le_trans (sub_nonneg.mpr hmin) hD) (Real.sqrt_nonneg _)

omit [IsProbabilityMeasure μ] in
/-- Pairwise orthogonal variance identity for a finite sum of random vectors:
if $\mathbb{E}[\langle z_s, z_t \rangle] = 0$ for all $s \ne t$, then
$\mathbb{E}[\|\sum_{t=1}^T z_t\|^2] = \sum_{t=1}^T \mathbb{E}[\|z_t\|^2]$. -/
lemma integral_norm_sum_sq_of_pairwise_orthogonal (z : ℕ → Ω → E) (T : ℕ)
    (hint_inner : ∀ s ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ⟪z s ω, z t ω⟫) μ)
    (horth : ∀ s ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc 1 T, s ≠ t → (∫ ω, ⟪z s ω, z t ω⟫ ∂μ) = 0) :
    (∫ ω, ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ^ 2 ∂μ) = ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖z t ω‖ ^ 2 ∂μ := by
  have hexp : (fun ω ↦ ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ^ 2) =
      fun ω ↦ ∑ s ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Icc 1 T, ⟪z s ω, z t ω⟫ := by
    ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun s _ ↦ inner_sum _ _ _
  rw [hexp, integral_finset_sum_real μ _ (fun s hs ↦
    integrable_finset_sum_real μ _ (fun t ht ↦ hint_inner s hs t ht))]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_finset_sum_real μ _ (fun t ht ↦ hint_inner s hs t ht), Finset.sum_eq_single s]
  · simp_rw [real_inner_self_eq_norm_sq]
  · intro t ht hts; exact horth s hs t ht hts.symm
  · intro hs_not; exact (hs_not hs).elim

/-- Supremum martingale-difference inequality: for pairwise orthogonal square-integrable random
vectors $z_1, \ldots, z_T : \Omega \to E$ and a nonempty bounded domain $\mathcal{X} \subseteq E$
with $\|x - X_1\| \le D$ for all $x \in \mathcal{X}$ ($D \ge 0$),
$\mathbb{E}[\sup_{x \in \mathcal{X}} \langle \sum_{t=1}^T z_t, x - X_1 \rangle] \le
D \sqrt{\sum_{t=1}^T \mathbb{E}[\|z_t\|^2]}$. -/
theorem lem_sum_of_noise_sup {Xcal : Set E} (hX_ne : Xcal.Nonempty) (X1 : E) {D : ℝ}
    (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ Xcal, ‖x - X1‖ ≤ D) (z : ℕ → Ω → E) (T : ℕ)
    (hint_sup : Integrable
      (fun ω ↦ sSup ((fun x ↦ ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x - X1⟫) '' Xcal)) μ)
    (hint_norm : Integrable (fun ω ↦ ‖∑ t ∈ Finset.Icc 1 T, z t ω‖) μ)
    (hint_inner : ∀ s ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ⟪z s ω, z t ω⟫) μ)
    (horth : ∀ s ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc 1 T, s ≠ t → (∫ ω, ⟪z s ω, z t ω⟫ ∂μ) = 0) :
    (∫ ω, sSup ((fun x ↦ ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x - X1⟫) '' Xcal) ∂μ) ≤
      D * Real.sqrt (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖z t ω‖ ^ 2 ∂μ) := by
  have hpt : ∀ ω : Ω, sSup ((fun x ↦ ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x - X1⟫) '' Xcal) ≤
      D * ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ := fun ω ↦ by
    refine csSup_le (hX_ne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
    calc ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x - X1⟫
        ≤ ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ * ‖x - X1‖ := real_inner_le_norm _ _
      _ ≤ ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ * D := mul_le_mul_of_nonneg_left (hD x hx) (norm_nonneg _)
      _ = D * ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ := mul_comm _ _
  have hint_sq : Integrable (fun ω ↦ ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ^ 2) μ := by
    have hexp : (fun ω ↦ ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ^ 2) =
        fun ω ↦ ∑ s ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Icc 1 T, ⟪z s ω, z t ω⟫ := by
      ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun s _ ↦ inner_sum _ _ _
    rw [hexp]
    exact integrable_finset_sum_real μ _ fun s hs ↦
      integrable_finset_sum_real μ _ fun t ht ↦ hint_inner s hs t ht
  have h1 : (∫ ω, sSup ((fun x ↦ ⟪∑ t ∈ Finset.Icc 1 T, z t ω, x - X1⟫) '' Xcal) ∂μ) ≤
      D * ∫ ω, ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ∂μ := by
    rw [← integral_const_mul]; exact integral_mono hint_sup (hint_norm.const_mul D) hpt
  have h2 : (∫ ω, ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ∂μ) ≤
      Real.sqrt (∫ ω, ‖∑ t ∈ Finset.Icc 1 T, z t ω‖ ^ 2 ∂μ) := by
    have hsqrt := Real.sqrt_le_sqrt (sq_integral_le_integral_sq μ hint_norm hint_sq)
    rwa [Real.sqrt_sq (integral_nonneg fun ω ↦ norm_nonneg _)] at hsqrt
  rw [← integral_norm_sum_sq_of_pairwise_orthogonal μ z T hint_inner horth]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hD_nonneg)

end MartingaleNoise

end SumOfFractionsAndNoise

/-! ### 4. Multi-Stage Aggregation and Deterministic Gap/Cocoercive Helpers -/

section MultiStageAndGapHelpers

/-- Multi-stage average expected code-length bound:
$\overline{N_Q} = \frac{1}{T} \sum_{m=1}^M \sum_{j=1}^{J^m} T_{m, j} N_{Q, m, j}$. -/
def avgExpectedCodeLength {M : ℕ} (J : Fin M → ℕ) (T : ℝ)
    (Tmj NQ : ∀ m : Fin M, Fin (J m) → ℝ) : ℝ :=
  (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m), Tmj m j * NQ m j

/-- Definitional unfolding of `avgExpectedCodeLength`. -/
lemma avgExpectedCodeLength_def {M : ℕ} (J : Fin M → ℕ) (T : ℝ)
    (Tmj NQ : ∀ m : Fin M, Fin (J m) → ℝ) :
    avgExpectedCodeLength J T Tmj NQ = (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m), Tmj m j * NQ m j :=
  rfl

/-- Multi-stage average square-root quantization variance bound:
$\widehat{\varepsilon_Q} = \frac{1}{T} \sum_{m=1}^M \sum_{j=1}^{J^m} T_{m, j}
\sqrt{\varepsilon_{Q, m, j}}$. -/
def avgSqrtQuantVar {M : ℕ} (J : Fin M → ℕ) (T : ℝ)
    (Tmj εQ : ∀ m : Fin M, Fin (J m) → ℝ) : ℝ :=
  (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m), Tmj m j * Real.sqrt (εQ m j)

/-- Definitional unfolding of `avgSqrtQuantVar`. -/
lemma avgSqrtQuantVar_def {M : ℕ} (J : Fin M → ℕ) (T : ℝ)
    (Tmj εQ : ∀ m : Fin M, Fin (J m) → ℝ) :
    avgSqrtQuantVar J T Tmj εQ =
      (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m), Tmj m j * Real.sqrt (εQ m j) := rfl

/-- Multi-stage average quantization variance bound:
$\overline{\varepsilon_Q} = \frac{1}{T} \sum_{m=1}^M \sum_{j=1}^{J^m} T_{m, j}
\varepsilon_{Q, m, j}$. -/
def avgQuantVar {M : ℕ} (J : Fin M → ℕ) (T : ℝ)
    (Tmj εQ : ∀ m : Fin M, Fin (J m) → ℝ) : ℝ :=
  (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m), Tmj m j * εQ m j

/-- Definitional unfolding of `avgQuantVar`. -/
lemma avgQuantVar_def {M : ℕ} (J : Fin M → ℕ) (T : ℝ)
    (Tmj εQ : ∀ m : Fin M, Fin (J m) → ℝ) :
    avgQuantVar J T Tmj εQ = (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m), Tmj m j * εQ m j := rfl

/-- Cauchy–Schwarz / Jensen relation $(\widehat{\varepsilon_Q})^2 \le \overline{\varepsilon_Q}$
when $\sum_{m=1}^M \sum_{j=1}^{J^m} T_{m, j} = T > 0$. -/
theorem sq_avgSqrtQuantVar_le_avgQuantVar {M : ℕ} (J : Fin M → ℕ) {T : ℝ}
    (Tmj εQ : ∀ m : Fin M, Fin (J m) → ℝ) (hT : 0 < T)
    (hTmj : ∀ m : Fin M, ∀ j : Fin (J m), 0 ≤ Tmj m j)
    (hεQ : ∀ m : Fin M, ∀ j : Fin (J m), 0 ≤ εQ m j)
    (hsumT : (∑ m : Fin M, ∑ j : Fin (J m), Tmj m j) = T) :
    avgSqrtQuantVar J T Tmj εQ ^ 2 ≤ avgQuantVar J T Tmj εQ := by
  let μ := avgSqrtQuantVar J T Tmj εQ
  have hnonneg : 0 ≤ (1 / T) * ∑ m : Fin M, ∑ j : Fin (J m),
      Tmj m j * (Real.sqrt (εQ m j) - μ) ^ 2 :=
    mul_nonneg (one_div_pos.mpr hT).le (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hTmj m j) (sq_nonneg _))
  have hterm : ∀ m : Fin M, ∀ j : Fin (J m),
      Tmj m j * (Real.sqrt (εQ m j) - μ) ^ 2 =
        (Tmj m j * εQ m j - 2 * μ * (Tmj m j * Real.sqrt (εQ m j))) + μ ^ 2 * Tmj m j :=
    fun m j ↦ by
      have hsq : Real.sqrt (εQ m j) ^ 2 = εQ m j := Real.sq_sqrt (hεQ m j)
      calc Tmj m j * (Real.sqrt (εQ m j) - μ) ^ 2
          = Tmj m j * (Real.sqrt (εQ m j) ^ 2 - 2 * μ * Real.sqrt (εQ m j) + μ ^ 2) := by ring
        _ = (Tmj m j * εQ m j - 2 * μ * (Tmj m j * Real.sqrt (εQ m j))) + μ ^ 2 * Tmj m j := by
            rw [hsq]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsumT] at hnonneg
  have hrew : (1 / T) * ((∑ x : Fin M, ∑ x_1 : Fin (J x), Tmj x x_1 * εQ x x_1 -
      2 * μ * ∑ x : Fin M, ∑ x_1 : Fin (J x), Tmj x x_1 * Real.sqrt (εQ x x_1)) + μ ^ 2 * T) =
      avgQuantVar J T Tmj εQ - 2 * μ * μ + μ ^ 2 := by
    dsimp [avgQuantVar, μ, avgSqrtQuantVar]; field_simp [hT.ne']
  linarith

section DeterministicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity-to-ergodic-average inequality: under `IsMonotoneOperator A`, for any $T \ge 1$ and
$p \in E$, $T \cdot \langle A(p), \overline{X}_{T+1/2} - p \rangle \le
\sum_{t=1}^T \langle A(X_{t+1/2}), X_{t+1/2} - p \rangle$. -/
theorem monotone_inner_ergodicMidpoint_le {A : E → E} (hmono : IsMonotoneOperator A)
    (Xhalf : ℕ → E) {T : ℕ} (hT : 1 ≤ T) (p : E) :
    (T : ℝ) * ⟪A p, ergodicMidpoint Xhalf T - p⟫ ≤
      ∑ t ∈ Finset.Icc 1 T, ⟪A (Xhalf t), Xhalf t - p⟫ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : (T : ℝ) * ⟪A p, ergodicMidpoint Xhalf T - p⟫ =
      ∑ t ∈ Finset.Icc 1 T, ⟪A p, Xhalf t - p⟫ := by
    have hcard : (Finset.Icc 1 T).card = T := by simp [Nat.card_Icc]
    have hvec : (T : ℝ) • (ergodicMidpoint Xhalf T - p) = ∑ t ∈ Finset.Icc 1 T, (Xhalf t - p) := by
      rw [ergodicMidpoint_def, smul_sub, smul_smul, mul_one_div_cancel hT_pos.ne',
        one_smul, Finset.sum_sub_distrib, Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul ℝ]
    rw [← inner_smul_right, hvec, inner_sum]
  rw [hsum_eq]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hm := hmono (Xhalf t) p
  rw [inner_sub_left] at hm; linarith

/-- Restricted gap decomposition from the template inequality: under `IsMonotoneOperator A`, if the
template inequality holds and $\|X_1 - p\| \le D$ ($D \ge 0$) for all $p \in \mathcal{X}$
($\mathcal{X}$ nonempty), then $\mathrm{GAP}_{\mathcal{X}}(\overline{X}_{T+1/2}) \le
\frac{1}{T} (S_1 + S_2 + S_3)$. -/
theorem restrictedGap_ergodicMidpoint_le_of_template {A : E → E} {Xcal : Set E}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A)
    {K : ℕ} (X1 : E) (η : ℕ → ℝ) (Vhat U : ℕ → Fin K → E) {T : ℕ} (hT : 1 ≤ T)
    {D S2 : ℝ} (hηT1 : 0 < η (T + 1)) (hD_nonneg : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hdecomp : ∀ t ∈ Finset.Icc 1 T,
      avgFeedback Vhat t = A (odaMidpointX X1 η η Vhat t) + avgFeedback U t)
    (htempl : ∀ p ∈ Xcal,
      (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX X1 η η Vhat t - p⟫) ≤
        ‖X1 - p‖ ^ 2 / (2 * η (T + 1)) + S2)
    (hbdd_noise : BddAbove ((fun p ↦ ∑ t ∈ Finset.Icc 1 T,
      ⟪avgFeedback U t, p - odaMidpointX X1 η η Vhat t⟫) '' Xcal)) :
    restrictedGap A Xcal (ergodicMidpoint (odaMidpointX X1 η η Vhat) T) ≤
      (1 / (T : ℝ)) * (D ^ 2 / (2 * η (T + 1)) + S2 +
        sSup ((fun p ↦ ∑ t ∈ Finset.Icc 1 T,
          ⟪avgFeedback U t, p - odaMidpointX X1 η η Vhat t⟫) '' Xcal)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  refine restrictedGap_le_of_forall_le hX_ne fun p hp ↦ ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hT_pos]
  have hm := monotone_inner_ergodicMidpoint_le hmono (odaMidpointX X1 η η Vhat) hT p
  have hid : (∑ t ∈ Finset.Icc 1 T,
      ⟪A (odaMidpointX X1 η η Vhat t), odaMidpointX X1 η η Vhat t - p⟫) =
      (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback Vhat t, odaMidpointX X1 η η Vhat t - p⟫) +
        ∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback U t, p - odaMidpointX X1 η η Vhat t⟫ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : p - odaMidpointX X1 η η Vhat t = -(odaMidpointX X1 η η Vhat t - p) := by abel
    rw [hdecomp t ht, inner_add_left, hsub, inner_neg_right]; ring
  have hDsq : ‖X1 - p‖ ^ 2 ≤ D ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hD_nonneg]; exact hD p hp)
  have h1 : ‖X1 - p‖ ^ 2 / (2 * η (T + 1)) ≤ D ^ 2 / (2 * η (T + 1)) :=
    div_le_div_of_nonneg_right hDsq (mul_pos zero_lt_two hηT1).le
  have h2 := htempl p hp
  have h3 : (∑ t ∈ Finset.Icc 1 T, ⟪avgFeedback U t, p - odaMidpointX X1 η η Vhat t⟫) ≤
      sSup ((fun q ↦ ∑ t ∈ Finset.Icc 1 T,
        ⟪avgFeedback U t, q - odaMidpointX X1 η η Vhat t⟫) '' Xcal) :=
    le_csSup hbdd_noise ⟨p, hp, rfl⟩
  linarith

/-- Step feedback difference bound under $L$-Lipschitz continuity: for $\hat{V}_x = A(x) + u$ and
$\hat{V}_y = A(y) + v$, $\|(A(x) + u) - (A(y) + v)\|^2 \le 2 L^2 \|x - y\|^2 + 2 \|u - v\|^2$. -/
theorem feedback_diff_sq_le_of_isLipschitzOperator {A : E → E} {L : ℝ}
    (hL : IsLipschitzOperator L A) (x y u v : E) :
    ‖(A x + u) - (A y + v)‖ ^ 2 ≤ 2 * L ^ 2 * ‖x - y‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := by
  have hpara : ‖(A x + u) - (A y + v)‖ ^ 2 ≤ 2 * ‖A x - A y‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := by
    have h0 : 0 ≤ ‖(A x - A y) - (u - v)‖ ^ 2 := sq_nonneg _
    have hrew : (A x + u) - (A y + v) = (A x - A y) + (u - v) := by abel
    rw [hrew, norm_add_sq_real]; rw [norm_sub_sq_real] at h0; linarith
  have hlip := hL.norm_sub_sq_le x y
  linarith

/-- For a $\beta$-cocoercive operator $A$ and a VI solution $x^\star$,
$\beta \|A(x)\|^2 \le \langle A(x), x - x^\star \rangle$ for all $x \in E$. -/
lemma IsCocoerciveOperator.mul_norm_sq_le_inner_of_isVISolution {β : ℝ} {A : E → E} {xStar : E}
    (hβ : IsCocoerciveOperator β A) (hsol : IsVISolution A xStar) (x : E) :
    β * ‖A x‖ ^ 2 ≤ ⟪A x, x - xStar⟫ := by
  have h0 : A xStar = 0 := (isVISolution_iff_eq_zero A xStar).mp hsol
  simpa [h0] using hβ.2 x xStar

/-- Cocoercive relative-noise sum inequality: under $\beta$-cocoercivity and relative noise with
factor $\sigma_R \ge 0$, if $e_V(t) \le (2 \sigma_R + 2) e_A(t)$ for $1 \le t \le T$ and
$\sum_{t=1}^T \beta e_A(t) \le \text{rhs}$, then
$\frac{\beta}{2 \sigma_R + 2} \sum_{t=1}^T e_V(t) \le \text{rhs}$. -/
theorem inq1_cocoercive_relative_noise {β σR rhs : ℝ} {T : ℕ}
    (hβ : 0 < β) (hσR : 0 ≤ σR) (eA eV : ℕ → ℝ)
    (hrel_step : ∀ t ∈ Finset.Icc 1 T, eV t ≤ (2 * σR + 2) * eA t)
    (htempl : (∑ t ∈ Finset.Icc 1 T, β * eA t) ≤ rhs) :
    (β / (2 * σR + 2)) * (∑ t ∈ Finset.Icc 1 T, eV t) ≤ rhs := by
  have hdenom : 0 < 2 * σR + 2 := by linarith
  have h1 : (β / (2 * σR + 2)) * (∑ t ∈ Finset.Icc 1 T, eV t) ≤
      ∑ t ∈ Finset.Icc 1 T, β * eA t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hstep := mul_le_mul_of_nonneg_left (hrel_step t ht) (div_pos hβ hdenom).le
    have hrew : (β / (2 * σR + 2)) * ((2 * σR + 2) * eA t) = β * eA t := by field_simp [hdenom.ne']
    linarith
  exact le_trans h1 htempl

/-- Pointwise cocoercive energy step: for a $\beta$-cocoercive operator $A$ and
$0 < \eta_t \le \eta_0$,
$\frac{1}{2} \min(\beta, \frac{\beta^2}{2 \eta_0}) \|A(X_t)\|^2 \le
\beta \|A(X_{t+1/2})\|^2 + \frac{\|X_t - X_{t+1/2}\|^2}{2 \eta_t}$. -/
theorem cocoercive_energy_step_le {β ηt η0 : ℝ} {A : E → E}
    (hβ : IsCocoerciveOperator β A) (hηt : 0 < ηt) (hη_le : ηt ≤ η0) (xt xhalf : E) :
    (1 / 2) * min β (β ^ 2 / (2 * η0)) * ‖A xt‖ ^ 2 ≤
      β * ‖A xhalf‖ ^ 2 + ‖xt - xhalf‖ ^ 2 / (2 * ηt) := by
  have hη0 : 0 < η0 := lt_of_lt_of_le hηt hη_le
  have hcoco := hβ.mul_sq_norm_sub_sq_le xt xhalf
  have hstep1 : (β ^ 2 / (2 * η0)) * ‖A xt - A xhalf‖ ^ 2 ≤ ‖xt - xhalf‖ ^ 2 / (2 * ηt) := by
    have h1 : (β ^ 2 / (2 * η0)) * ‖A xt - A xhalf‖ ^ 2 ≤
        (β ^ 2 / (2 * ηt)) * ‖A xt - A xhalf‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg β) (mul_pos zero_lt_two hηt)
        (mul_le_mul_of_nonneg_left hη_le zero_le_two)) (sq_nonneg _)
    have h2 : (β ^ 2 / (2 * ηt)) * ‖A xt - A xhalf‖ ^ 2 ≤ ‖xt - xhalf‖ ^ 2 / (2 * ηt) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcoco (mul_pos zero_lt_two hηt).le
    exact le_trans h1 h2
  let c := min β (β ^ 2 / (2 * η0))
  have hc_pos : 0 < c := lt_min hβ.pos (div_pos (sq_pos_of_pos hβ.pos) (mul_pos zero_lt_two hη0))
  have hc1 : c * ‖A xhalf‖ ^ 2 ≤ β * ‖A xhalf‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hc2 : c * ‖A xt - A xhalf‖ ^ 2 ≤ (β ^ 2 / (2 * η0)) * ‖A xt - A xhalf‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hpara : ‖A xt‖ ^ 2 ≤ 2 * (‖A xhalf‖ ^ 2 + ‖A xt - A xhalf‖ ^ 2) := by
    have h0 : 0 ≤ ‖A xhalf - (A xt - A xhalf)‖ ^ 2 := sq_nonneg _
    have hadd : A xt = A xhalf + (A xt - A xhalf) := by abel
    conv_lhs => rw [hadd, norm_add_sq_real]
    rw [norm_sub_sq_real] at h0; linarith
  have h3 : (1 / 2) * c * ‖A xt‖ ^ 2 ≤ c * ‖A xhalf‖ ^ 2 + c * ‖A xt - A xhalf‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hpara
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hc_pos.le)
    linarith
  dsimp [c] at h3 hc1 hc2; linarith

/-- Primal-iterate cocoercive relative-noise sum inequality: under $\beta > 0$, $\sigma_R \ge 0$,
and $\eta_0 > 0$, if $e_V(t) \le (2 \sigma_R + 2) e_A(t)$ for $1 \le t \le T$ and
$\frac{1}{2} \min(\beta, \frac{\beta^2}{2 \eta_0}) \sum_{t=1}^T e_A(t) \le \text{rhs}$, then
$\frac{1}{4 + 4 \sigma_R} \min(\beta, \frac{\beta^2}{2 \eta_0}) \sum_{t=1}^T e_V(t) \le
\text{rhs}$. -/
theorem inq2_cocoercive_relative_noise {β σR η0 rhs : ℝ} {T : ℕ}
    (hβ : 0 < β) (hσR : 0 ≤ σR) (hη0 : 0 < η0) (eAt eVt : ℕ → ℝ)
    (hrel_step : ∀ t ∈ Finset.Icc 1 T, eVt t ≤ (2 * σR + 2) * eAt t)
    (henergy : (1 / 2) * min β (β ^ 2 / (2 * η0)) * (∑ t ∈ Finset.Icc 1 T, eAt t) ≤ rhs) :
    (1 / (4 + 4 * σR)) * min β (β ^ 2 / (2 * η0)) * (∑ t ∈ Finset.Icc 1 T, eVt t) ≤ rhs := by
  let c := min β (β ^ 2 / (2 * η0))
  have hc_pos : 0 < c := lt_min hβ (div_pos (sq_pos_of_pos hβ) (mul_pos zero_lt_two hη0))
  have hdenom : 0 < 4 + 4 * σR := by linarith
  have hsum_le : (∑ t ∈ Finset.Icc 1 T, eVt t) ≤ (2 * σR + 2) * ∑ t ∈ Finset.Icc 1 T, eAt t := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hrel_step
  have h1 : (1 / (4 + 4 * σR)) * c * (∑ t ∈ Finset.Icc 1 T, eVt t) ≤
      (1 / (4 + 4 * σR)) * c * ((2 * σR + 2) * ∑ t ∈ Finset.Icc 1 T, eAt t) :=
    mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (one_div_pos.mpr hdenom).le hc_pos.le)
  have h2 : (1 / (4 + 4 * σR)) * c * ((2 * σR + 2) * ∑ t ∈ Finset.Icc 1 T, eAt t) =
      (1 / 2) * c * (∑ t ∈ Finset.Icc 1 T, eAt t) := by
    have h4 : 4 + 4 * σR = 2 * (2 * σR + 2) := by ring
    have h2pos : 2 * σR + 2 ≠ 0 := by linarith
    rw [h4]; field_simp [h2pos]
  dsimp [c] at h1 h2; linarith

/-- Self-bounding inequality for a positive square-integrable random variable $Z : \Omega \to
\mathbb{R}$ on a probability space: if $\mathbb{E}[Z] > 0$ and
$c \cdot \mathbb{E}[Z^2] \le M \cdot \mathbb{E}[Z]$ with $c > 0$, then
$\mathbb{E}[Z] \le M / c$. -/
theorem expected_inv_stepsize_le_of_self_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (heZ_pos : 0 < ∫ ω, Z ω ∂μ)
    (hbound : c * (∫ ω, Z ω ^ 2 ∂μ) ≤ M * (∫ ω, Z ω ∂μ)) :
    (∫ ω, Z ω ∂μ) ≤ M / c := by
  rw [le_div_iff₀ hc]
  have hjensen := sq_integral_le_integral_sq μ hZ hZ2
  have h1 : c * (∫ ω, Z ω ∂μ) ^ 2 ≤ M * (∫ ω, Z ω ∂μ) :=
    le_trans (mul_le_mul_of_nonneg_left hjensen hc.le) hbound
  exact le_of_mul_le_mul_left
    (by linarith : (∫ ω, Z ω ∂μ) * ((∫ ω, Z ω ∂μ) * c) ≤ (∫ ω, Z ω ∂μ) * M) heZ_pos

end DeterministicHelpers

end MultiStageAndGapHelpers

end Papers.arxiv_2505_14371
