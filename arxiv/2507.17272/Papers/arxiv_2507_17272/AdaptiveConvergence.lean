module

public import Papers.arxiv_2507_17272.ProblemAndOracle
public import Papers.arxiv_2507_17272.StarConvexExamples

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Iteration-Complexity of Frank–Wolfe with Adaptive and Diminishing Stepsizes under Star-Convexity

This module formalizes the Lipschitz-based adaptive backtracking stepsize,
the known-Lipschitz stepsize, the deterministic diminishing stepsize, and Subsection 5.2
(`Iteration-complexity for Lipschitz-based and
diminishing stepsizes`) of R. Díaz Millán, O. P. Ferreira, and J. Ugon, *"Frank–Wolfe algorithm for
star-convex functions"* (`arXiv:2507.17272v1`), in Lean with standard axioms:

1. **Adaptive quadratic-model stepsize and backtracking (`adaptiveTrialStepsize`,
   `adaptiveBacktrackIndex`, `adaptiveStepsize`, `IsAdaptiveFWTrajectoryOn`)**: closed-form
   minimization of `-|ω(x)| λ + (2^j L_k / 2) ‖p(x) - x‖^2 λ^2` over `λ ∈ (0, 1]`, finite
   termination of backtracking once `L ≤ 2^j L_k`, and inductive feasibility of iterates.
2. **Properties of the adaptive Lipschitz estimates and stepsizes (`adaptiveStepsize_le_quad_model`,
   `apply_fwStep_adaptive_le_half`, `IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max`,
   `adaptiveStepsize_ge_min`)**: quadratic model upper bound for any `β_k ∈ (0, 1]`, sufficient
   decrease `f(x_{k+1}) ≤ f(x_k) - (1 / 2) |ω(x_k)| λ_k`, uniform upper bound
   `L_k ≤ max L₀ L ≤ L + L₀` (together with a counterexample showing both `2^{j_k} L_k ≥ 2 L₀`
   and `L₀ ≤ L_k` fail when `L < L₀`), and uniform stepsize lower bound
   `λ_k ≥ min 1 (|ω(x_k)| / (2 (L + L₀) diam(C)^2))`.
3. **Known-Lipschitz and diminishing one-step bounds (`knownLipschitz_one_step_bound`,
   `diminishing_one_step_bound`)**: quadratic majorization bounds for the known-Lipschitz rule and
   the open-loop diminishing rule `β_k = 2 / (k + 2)`.
4. **`O(1 / k)` primal and minimum dual-gap convergence rates (`adaptive_fw_complexity`,
   `diminishing_fw_complexity`, `knownLipschitz_fw_complexity`)**: under star-convexity of `f` on
   compact convex `C`, both the primal suboptimality `f(x_k) - f*` (for `k ≥ 1`) and the minimum
   dual gap `min_{ℓ ∈ {⌊k / 2⌋ + 2, ..., k}} |ω(x_ℓ)|` (for `k ≥ 3`) decay at rate `O(1 / k)`,
   verified on concrete non-convex star-convex trajectories (`exists_nonconvex_adaptive_fw_rate`,
   `exists_nonconvex_diminishing_fw_rate`, `exists_nonconvex_knownLipschitz_fw_rate`).

## Main declarations

* **Adaptive trial stepsize and backtracking**: `Papers.arxiv_2507_17272.adaptiveTrialStepsize`,
  `Papers.arxiv_2507_17272.adaptiveTrialStepsize_pos`,
  `Papers.arxiv_2507_17272.adaptiveTrialStepsize_le_one`,
  `Papers.arxiv_2507_17272.adaptiveTrialStepsize_minimizes_quad`,
  `Papers.arxiv_2507_17272.adaptiveTestPred`,
  `Papers.arxiv_2507_17272.adaptive_test_of_le`,
  `Papers.arxiv_2507_17272.exists_adaptiveTestPred`,
  `Papers.arxiv_2507_17272.adaptiveBacktrackIndex`,
  `Papers.arxiv_2507_17272.adaptiveBacktrackIndex_spec`,
  `Papers.arxiv_2507_17272.adaptiveStepsize`,
  `Papers.arxiv_2507_17272.adaptiveNextLipschitz`,
  `Papers.arxiv_2507_17272.adaptiveTrajectorySeq`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.mem_of_convex`.
* **Adaptive Lipschitz sequence and stepsize bounds**:
  `Papers.arxiv_2507_17272.adaptiveStepsize_le_quad_model`,
  `Papers.arxiv_2507_17272.apply_fwStep_adaptive_le_half`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_pos`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_add`,
  `Papers.arxiv_2507_17272.adaptiveStepsize_ge_min`,
  `Papers.arxiv_2507_17272.exists_counterexample_adaptiveLipschitzSeq_lt_init`.
* **Known-Lipschitz and diminishing stepsize bounds**:
  `Papers.arxiv_2507_17272.knownLipschitzStepsize`,
  `Papers.arxiv_2507_17272.knownLipschitz_one_step_bound`,
  `Papers.arxiv_2507_17272.diminishing_one_step_bound`.
* **`O(1 / k)` iteration-complexity theorems and non-vacuity**:
  `Papers.arxiv_2507_17272.adaptive_fw_suboptimality_rate`,
  `Papers.arxiv_2507_17272.adaptive_fw_min_dual_gap_rate`,
  `Papers.arxiv_2507_17272.adaptive_fw_complexity`,
  `Papers.arxiv_2507_17272.diminishing_fw_suboptimality_rate_sharp`,
  `Papers.arxiv_2507_17272.diminishing_fw_suboptimality_rate`,
  `Papers.arxiv_2507_17272.diminishing_fw_min_dual_gap_rate`,
  `Papers.arxiv_2507_17272.diminishing_fw_complexity`,
  `Papers.arxiv_2507_17272.knownLipschitz_fw_suboptimality_rate`,
  `Papers.arxiv_2507_17272.knownLipschitz_fw_min_dual_gap_rate`,
  `Papers.arxiv_2507_17272.knownLipschitz_fw_complexity`,
  `Papers.arxiv_2507_17272.exists_nonconvex_adaptive_fw_rate`,
  `Papers.arxiv_2507_17272.exists_nonconvex_diminishing_fw_rate`,
  `Papers.arxiv_2507_17272.exists_nonconvex_knownLipschitz_fw_rate`.

## Source correspondence

Read against `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`):

* `\label{ls:adaptive}` and `\eqref{deq:fixed.steps}`–`\eqref{deq:iterations}` (Section 5,
  lines 385–406 & 426): `Papers.arxiv_2507_17272.adaptiveTrialStepsize`,
  `Papers.arxiv_2507_17272.adaptiveTrialStepsize_minimizes_quad`,
  `Papers.arxiv_2507_17272.adaptiveTestPred`,
  `Papers.arxiv_2507_17272.adaptiveBacktrackIndex`,
  `Papers.arxiv_2507_17272.adaptiveStepsize`,
  `Papers.arxiv_2507_17272.adaptiveNextLipschitz`,
  `Papers.arxiv_2507_17272.adaptiveTrajectorySeq`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn`.
* `\label{re:lips}` and `\eqref{eq:adaptive}` (Remark 5.1, lines 407–418):
  `Papers.arxiv_2507_17272.knownLipschitzStepsize`.
* `\label{ls:diminish}` (Section 5, lines 420–425): `TauCeti.frankWolfeStepSize` and
  `Papers.arxiv_2507_17272.diminishing_one_step_bound`.
* `\label{dpr:mainDf}` and `\eqref{eq:TestLineSeachC2}`–`\eqref{eq:TestLineSeachC2b}`
  (Proposition 5.3, lines 553–571): `Papers.arxiv_2507_17272.adaptive_test_of_le`,
  `Papers.arxiv_2507_17272.adaptiveStepsize_le_quad_model`,
  `Papers.arxiv_2507_17272.apply_fwStep_adaptive_le_half`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max`,
  `Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_add`,
  `Papers.arxiv_2507_17272.adaptiveStepsize_ge_min`,
  `Papers.arxiv_2507_17272.exists_counterexample_adaptiveLipschitzSeq_lt_init`.
* `\label{l:icb}` and `\eqref{brasil}` (Lemma 5.4, lines 573–579):
  `Papers.arxiv_2507_17272.knownLipschitz_one_step_bound`,
  `Papers.arxiv_2507_17272.diminishing_one_step_bound`.
* `\label{th:fcr}` and `\eqref{eq;ascfa}`–`\eqref{eq:fiicb}` (Theorem 5.5, lines 581–619):
  `Papers.arxiv_2507_17272.adaptive_fw_suboptimality_rate`,
  `Papers.arxiv_2507_17272.adaptive_fw_min_dual_gap_rate`,
  `Papers.arxiv_2507_17272.adaptive_fw_complexity`,
  `Papers.arxiv_2507_17272.diminishing_fw_suboptimality_rate_sharp`,
  `Papers.arxiv_2507_17272.diminishing_fw_suboptimality_rate`,
  `Papers.arxiv_2507_17272.diminishing_fw_min_dual_gap_rate`,
  `Papers.arxiv_2507_17272.diminishing_fw_complexity`,
  `Papers.arxiv_2507_17272.knownLipschitz_fw_suboptimality_rate`,
  `Papers.arxiv_2507_17272.knownLipschitz_fw_min_dual_gap_rate`,
  `Papers.arxiv_2507_17272.knownLipschitz_fw_complexity`,
  `Papers.arxiv_2507_17272.exists_nonconvex_adaptive_fw_rate`,
  `Papers.arxiv_2507_17272.exists_nonconvex_diminishing_fw_rate`,
  `Papers.arxiv_2507_17272.exists_nonconvex_knownLipschitz_fw_rate`.

## Formalization Notes

One statement discrepancy in Proposition 5.3 (`\label{dpr:mainDf}`, lines 555–567) of
`0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`) is documented with a counterexample and
repaired statement:

1. **Lower bound `L_0 \le L_k` (and `2^{j_k} L_k \ge 2 L_0`) when `L_0 > L` in Proposition 5.3
   (`\label{dpr:mainDf}`, lines 556 and 567)**: under the update `L_{k+1} := 2^{j_k - 1} L_k`
   (`\eqref{deq:iterations}`, line 403), if `L_0 > L` then `j = 0` already passes
   `\eqref{deq:tests}`
   at `k = 0`, so `j_0 = 0`, `2^{j_0} L_0 = L_0 < 2 L_0`, and `L_1 = L_0 / 2 < L_0`
   (`Papers.arxiv_2507_17272.exists_counterexample_adaptiveLipschitzSeq_lt_init`). The upper
   bound `0 < L_k \le \max\{L_0, L\} \le L + L_0` holds unconditionally for all `k \in \mathbb{N}`
   (`Papers.arxiv_2507_17272.IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max`) and is the sole
   estimate on `L_k` required for Proposition 5.3's stepsize lower bound and Theorem 5.5.
-/

public section

noncomputable section

open Filter Set BigOperators
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2507_17272

/-! ### Adaptive quadratic-model trial stepsize and backtracking -/

section AdaptiveBacktracking

/-- Closed-form trial stepsize
`λ_j = min 1 (|oracleGap f p x| / (2 ^ j * Lk * ‖fwDirection p x‖ ^ 2))`
minimizing `-|oracleGap f p x| * λ + (2 ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * λ ^ 2` over
`λ ∈ (0, 1]`. -/
def adaptiveTrialStepsize {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  min 1 (|oracleGap f p x| / ((2 : ℝ) ^ j * Lk * ‖fwDirection p x‖ ^ 2))

/-- Defining formula for `adaptiveTrialStepsize`. -/
theorem adaptiveTrialStepsize_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    adaptiveTrialStepsize f p Lk x j =
      min 1 (|oracleGap f p x| / ((2 : ℝ) ^ j * Lk * ‖fwDirection p x‖ ^ 2)) :=
  (rfl)

/-- Strict positivity `0 < adaptiveTrialStepsize f p Lk x j` when `0 < Lk` and
`oracleGap f p x < 0`. -/
theorem adaptiveTrialStepsize_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lk : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hLk : 0 < Lk) (hgap : oracleGap f p x < 0) (j : ℕ) :
    0 < adaptiveTrialStepsize f p Lk x j := by
  have habs_pos : 0 < |oracleGap f p x| := abs_pos.2 hgap.ne
  have hd_pos : 0 < ‖fwDirection p x‖ := norm_fwDirection_pos_of_oracleGap_lt_zero hgap
  rw [adaptiveTrialStepsize_def]
  exact lt_min zero_lt_one (by positivity)

/-- Upper bound `adaptiveTrialStepsize f p Lk x j ≤ 1`. -/
theorem adaptiveTrialStepsize_le_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    adaptiveTrialStepsize f p Lk x j ≤ 1 :=
  min_le_left _ _

/-- Interval membership `adaptiveTrialStepsize f p Lk x j ∈ Set.Ioc 0 1` when `0 < Lk` and
`oracleGap f p x < 0`. -/
theorem adaptiveTrialStepsize_mem_Ioc {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lk : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hLk : 0 < Lk) (hgap : oracleGap f p x < 0) (j : ℕ) :
    adaptiveTrialStepsize f p Lk x j ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨adaptiveTrialStepsize_pos hLk hgap j, adaptiveTrialStepsize_le_one f p Lk x j⟩

/-- Closed-interval membership `adaptiveTrialStepsize f p Lk x j ∈ Set.Icc 0 1` when `0 < Lk` and
`oracleGap f p x < 0`. -/
theorem adaptiveTrialStepsize_mem_Icc {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lk : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hLk : 0 < Lk) (hgap : oracleGap f p x < 0) (j : ℕ) :
    adaptiveTrialStepsize f p Lk x j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (adaptiveTrialStepsize_mem_Ioc hLk hgap j)

/-- **Quadratic-model optimality of `adaptiveTrialStepsize` on `(0, 1]`.** For `0 < Lk`,
`oracleGap f p x < 0`, and any `β ∈ (0, 1]`, `lam = adaptiveTrialStepsize f p Lk x j` satisfies
`-|oracleGap f p x| * lam + (2^j * Lk / 2) * ‖fwDirection p x‖^2 * lam^2 ≤`
`-|oracleGap f p x| * β + (2^j * Lk / 2) * ‖fwDirection p x‖^2 * β^2`. -/
theorem adaptiveTrialStepsize_minimizes_quad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lk β : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hLk : 0 < Lk) (hgap : oracleGap f p x < 0) (j : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let lam := adaptiveTrialStepsize f p Lk x j;
    -|oracleGap f p x| * lam + ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * lam ^ 2 ≤
      -|oracleGap f p x| * β + ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * β ^ 2 := by
  dsimp only
  set a : ℝ := |oracleGap f p x|
  set b : ℝ := (2 : ℝ) ^ j * Lk * ‖fwDirection p x‖ ^ 2
  have ha_pos : 0 < a := abs_pos.2 hgap.ne
  have hd_pos : 0 < ‖fwDirection p x‖ := norm_fwDirection_pos_of_oracleGap_lt_zero hgap
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hrew : ∀ t : ℝ,
      -|oracleGap f p x| * t + ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * t ^ 2 =
        -a * t + b / 2 * t ^ 2 := fun t ↦ by
    dsimp [a, b]; ring
  rw [hrew, hrew]
  change -a * min 1 (a / b) + b / 2 * (min 1 (a / b)) ^ 2 ≤ -a * β + b / 2 * β ^ 2
  rcases le_or_gt 1 (a / b) with h1 | hlt
  · rw [min_eq_left h1]
    have hb_le_a : b ≤ a := (one_le_div hb_pos).1 h1
    have hdiff : (-a * β + b / 2 * β ^ 2) - (-a * 1 + b / 2 * 1 ^ 2) =
        (1 - β) * (a - b / 2 * (1 + β)) := by ring
    have h1β : 0 ≤ 1 - β := sub_nonneg.2 hβ1
    have hquad_nn : 0 ≤ a - b / 2 * (1 + β) := by nlinarith
    linarith [mul_nonneg h1β hquad_nn]
  · rw [min_eq_right hlt.le]
    have hdiff : (-a * β + b / 2 * β ^ 2) - (-a * (a / b) + b / 2 * (a / b) ^ 2) =
        (b / 2) * (β - a / b) ^ 2 := by
      field_simp [hb_pos.ne']
      ring
    have hsq_nn : 0 ≤ (b / 2) * (β - a / b) ^ 2 := by positivity
    linarith

/-- Backtracking acceptance predicate at trial index `j : ℕ` for adaptive Lipschitz estimate `Lk`.
-/
def adaptiveTestPred {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) : Prop :=
  let lam := adaptiveTrialStepsize f p Lk x j
  f (fwStep p x lam) ≤
    f x - |oracleGap f p x| * lam + ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * lam ^ 2

/-- Defining equivalence for `adaptiveTestPred`. -/
theorem adaptiveTestPred_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    adaptiveTestPred f p Lk x j ↔
      f (fwStep p x (adaptiveTrialStepsize f p Lk x j)) ≤
        f x - |oracleGap f p x| * adaptiveTrialStepsize f p Lk x j +
          ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 *
            adaptiveTrialStepsize f p Lk x j ^ 2 :=
  Iff.rfl

/-- **Acceptance of every trial index `j` with `L ≤ 2 ^ j * Lk`.** When `C` is convex, `f` has an
`L`-Lipschitz gradient on `C`, `p` is a linear optimization oracle, `x ∈ C` is non-stationary,
`0 < Lk`, and `L ≤ 2 ^ j * Lk`, `adaptiveTestPred f p Lk x j` holds. -/
theorem adaptive_test_of_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L Lk : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0) (hLk : 0 < Lk) {j : ℕ}
    (hj : L ≤ (2 : ℝ) ^ j * Lk) :
    adaptiveTestPred f p Lk x j := by
  rw [adaptiveTestPred_def]
  set lam := adaptiveTrialStepsize f p Lk x j
  have hdesc := apply_fwStep_le_of_convex hC hL hp hx (adaptiveTrialStepsize_mem_Icc hLk hgap j)
  have hquad_le : L / 2 * ‖fwDirection p x‖ ^ 2 * lam ^ 2 ≤
      ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * lam ^ 2 := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj zero_le_two) (sq_nonneg _))
      (sq_nonneg _)
  linarith

/-- Existence of a valid backtracking index `j : ℕ` whenever `0 < Lk`. -/
theorem exists_adaptiveTestPred {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L Lk : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0) (hLk : 0 < Lk) :
    ∃ j : ℕ, adaptiveTestPred f p Lk x j := by
  obtain ⟨m, hm⟩ := exists_nat_ge (L / Lk)
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hL_le : L ≤ (2 : ℝ) ^ m * Lk := by
    rw [div_le_iff₀ hLk] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hpow hLk.le)
  exact ⟨m, adaptive_test_of_le hC hL hp hx hgap hLk hL_le⟩

/-- Smallest backtracking index `j_k : ℕ` satisfying `adaptiveTestPred f p Lk x j` (defaulting to
`0` if no such index exists). -/
def adaptiveBacktrackIndex {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, adaptiveTestPred f p Lk x j then Nat.find h else 0

/-- Acceptance and minimality of `adaptiveBacktrackIndex` at non-stationary feasible points. -/
theorem adaptiveBacktrackIndex_spec {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L Lk : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0) (hLk : 0 < Lk) :
    adaptiveTestPred f p Lk x (adaptiveBacktrackIndex f p Lk x) ∧
      ∀ m < adaptiveBacktrackIndex f p Lk x, ¬ adaptiveTestPred f p Lk x m := by
  classical
  have hex := exists_adaptiveTestPred hC hL hp hx hgap hLk
  change adaptiveTestPred f p Lk x
      (if h : ∃ j, adaptiveTestPred f p Lk x j then Nat.find h else 0) ∧
    ∀ m < (if h : ∃ j, adaptiveTestPred f p Lk x j then Nat.find h else 0),
      ¬ adaptiveTestPred f p Lk x m
  simp only [hex, ↓reduceDIte]
  exact ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

/-- The accepted adaptive Frank–Wolfe stepsize `λ_k = adaptiveTrialStepsize f p Lk x j_k`. -/
def adaptiveStepsize {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  adaptiveTrialStepsize f p Lk x (adaptiveBacktrackIndex f p Lk x)

/-- Defining formula for `adaptiveStepsize`. -/
theorem adaptiveStepsize_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    adaptiveStepsize f p Lk x =
      adaptiveTrialStepsize f p Lk x (adaptiveBacktrackIndex f p Lk x) :=
  (rfl)

/-- Next adaptive Lipschitz constant estimate `L_{k+1} = 2 ^ (j_k - 1) * Lk`. -/
def adaptiveNextLipschitz {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 : ℝ) ^ ((adaptiveBacktrackIndex f p Lk x : ℤ) - 1) * Lk

/-- Defining formula for `adaptiveNextLipschitz`. -/
theorem adaptiveNextLipschitz_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    adaptiveNextLipschitz f p Lk x =
      (2 : ℝ) ^ ((adaptiveBacktrackIndex f p Lk x : ℤ) - 1) * Lk :=
  (rfl)

/-- Relation `(2 : ℝ) ^ j_k * Lk = 2 * adaptiveNextLipschitz f p Lk x`. -/
theorem two_pow_backtrack_mul_eq_two_mul_next {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Lk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ) ^ adaptiveBacktrackIndex f p Lk x * Lk = 2 * adaptiveNextLipschitz f p Lk x := by
  rw [adaptiveNextLipschitz_def, ← zpow_natCast, ← mul_assoc]
  congr 1
  have hpow : (2 : ℝ) ^ ((adaptiveBacktrackIndex f p Lk x : ℤ) - 1) * (2 : ℝ) ^ (1 : ℤ) =
      (2 : ℝ) ^ (((adaptiveBacktrackIndex f p Lk x : ℤ) - 1) + 1) :=
    (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
  rw [sub_add_cancel, zpow_one] at hpow
  linarith

/-- Constructive coupled sequence `k ↦ (x k, L k)` generated by the Lipschitz-based adaptive
Frank–Wolfe method starting from `(x₀, L₀)`. -/
def adaptiveTrajectorySeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, L₀)
  | k + 1 =>
    let st := adaptiveTrajectorySeq f p L₀ x₀ k
    (fwStep p st.1 (adaptiveStepsize f p st.2 st.1), adaptiveNextLipschitz f p st.2 st.1)

/-- Predicate stating that `(x, Lseq)` is a Frank–Wolfe trajectory on `C` with oracle `p` driven by
the Lipschitz-based adaptive stepsize starting from `Lseq 0 = L₀`. -/
def IsAdaptiveFWTrajectoryOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (Lseq : ℕ → ℝ) : Prop :=
  IsLinearOracleOn C f p ∧ x 0 ∈ C ∧ Lseq 0 = L₀ ∧
    ∀ k, Lseq (k + 1) = adaptiveNextLipschitz f p (Lseq k) (x k) ∧
      x (k + 1) = fwStep p (x k) (adaptiveStepsize f p (Lseq k) (x k))

/-- Defining equivalence for `IsAdaptiveFWTrajectoryOn`. -/
theorem isAdaptiveFWTrajectoryOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (Lseq : ℕ → ℝ) :
    IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq ↔
      IsLinearOracleOn C f p ∧ x 0 ∈ C ∧ Lseq 0 = L₀ ∧
        ∀ k, Lseq (k + 1) = adaptiveNextLipschitz f p (Lseq k) (x k) ∧
          x (k + 1) = fwStep p (x k) (adaptiveStepsize f p (Lseq k) (x k)) :=
  Iff.rfl

/-- Simp and grind characterization of `IsAdaptiveFWTrajectoryOn`. -/
@[simp, grind =]
theorem isAdaptiveFWTrajectoryOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ} :
    IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq ↔
      IsLinearOracleOn C f p ∧ x 0 ∈ C ∧ Lseq 0 = L₀ ∧
        ∀ k, Lseq (k + 1) = adaptiveNextLipschitz f p (Lseq k) (x k) ∧
          x (k + 1) = fwStep p (x k) (adaptiveStepsize f p (Lseq k) (x k)) :=
  Iff.rfl

/-- The constructive sequence `adaptiveTrajectorySeq f p L₀ x₀` satisfies
`IsAdaptiveFWTrajectoryOn` whenever `IsLinearOracleOn C f p` and `x₀ ∈ C`. -/
theorem isAdaptiveFWTrajectoryOn_adaptiveTrajectorySeq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hp : IsLinearOracleOn C f p) (hx₀ : x₀ ∈ C) :
    IsAdaptiveFWTrajectoryOn C f p L₀
      (fun k ↦ (adaptiveTrajectorySeq f p L₀ x₀ k).1)
      (fun k ↦ (adaptiveTrajectorySeq f p L₀ x₀ k).2) :=
  ⟨hp, hx₀, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Strict positivity `0 < Lseq k` of all adaptive Lipschitz estimates along an adaptive
Frank–Wolfe trajectory when `0 < L₀`. -/
theorem IsAdaptiveFWTrajectoryOn.lipschitzSeq_pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hL₀ : 0 < L₀) (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq) (k : ℕ) :
    0 < Lseq k := by
  induction k with
  | zero => rwa [htraj.2.2.1]
  | succ k ih =>
    rw [(htraj.2.2.2 k).1, adaptiveNextLipschitz_def]
    exact mul_pos (zpow_pos zero_lt_two _) ih

/-- Every adaptive Frank–Wolfe trajectory with `0 < L₀` and non-stationary iterates is an
`IsFWTrajectoryOn` trajectory. -/
theorem IsAdaptiveFWTrajectoryOn.isFWTrajectoryOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hL₀ : 0 < L₀) (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) :
    IsFWTrajectoryOn C f p x (fun k ↦ adaptiveStepsize f p (Lseq k) (x k)) := by
  rw [isFWTrajectoryOn_iff]
  exact ⟨htraj.1, htraj.2.1, fun k ↦
    ⟨adaptiveTrialStepsize_mem_Ioc (htraj.lipschitzSeq_pos hL₀ k) (hnonstat k) _,
      (htraj.2.2.2 k).2⟩⟩

/-- Inductive feasibility `x k ∈ C` of every iterate along an adaptive Frank–Wolfe trajectory on a
convex set `C`. -/
theorem IsAdaptiveFWTrajectoryOn.mem_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hC : Convex ℝ C) (hL₀ : 0 < L₀) (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (k : ℕ) :
    x k ∈ C :=
  (htraj.isFWTrajectoryOn hL₀ hnonstat).mem_of_convex hC k

end AdaptiveBacktracking

/-! ### Proposition 5.3: adaptive quadratic model, descent, and `L_k` / `λ_k` bounds -/

section AdaptiveProperties

/-- **Adaptive quadratic-model upper bound for any `β ∈ [0, 1]`.** At any non-stationary feasible
point `x ∈ C` with `0 < Lk`, `lam = adaptiveStepsize f p Lk x` and `j_k = adaptiveBacktrackIndex`
satisfy
`f (fwStep p x lam) ≤ f x - |oracleGap f p x| * β +`
`(2 ^ j_k * Lk / 2) * ‖fwDirection p x‖ ^ 2 * β ^ 2`.
-/
theorem adaptiveStepsize_le_quad_model {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L Lk β : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0) (hLk : 0 < Lk)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    f (fwStep p x (adaptiveStepsize f p Lk x)) ≤
      f x - |oracleGap f p x| * β +
        ((2 : ℝ) ^ adaptiveBacktrackIndex f p Lk x * Lk / 2) * ‖fwDirection p x‖ ^ 2 * β ^ 2 := by
  have hacc := (adaptiveBacktrackIndex_spec hC hL hp hx hgap hLk).1
  rw [adaptiveTestPred_def] at hacc
  have hmin := adaptiveTrialStepsize_minimizes_quad hLk hgap
    (adaptiveBacktrackIndex f p Lk x) hβ0 hβ1
  dsimp only at hmin
  rw [adaptiveStepsize_def]
  linarith

/-- **One-step `1 / 2`-factor objective decrease for adaptive stepsizes.** At any non-stationary
feasible point `x ∈ C` with `0 < Lk`,
`f (fwStep p x (adaptiveStepsize f p Lk x)) ≤`
`f x - (1 / 2) * |oracleGap f p x| * adaptiveStepsize f p Lk x`.
-/
theorem apply_fwStep_adaptive_le_half {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L Lk : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0) (hLk : 0 < Lk) :
    f (fwStep p x (adaptiveStepsize f p Lk x)) ≤
      f x - (1 / 2) * |oracleGap f p x| * adaptiveStepsize f p Lk x := by
  have hacc := (adaptiveBacktrackIndex_spec hC hL hp hx hgap hLk).1
  rw [adaptiveTestPred_def] at hacc
  set j := adaptiveBacktrackIndex f p Lk x
  set lam := adaptiveStepsize f p Lk x
  have hd_pos : 0 < ‖fwDirection p x‖ := norm_fwDirection_pos_of_oracleGap_lt_zero hgap
  have hden_pos : 0 < (2 : ℝ) ^ j * Lk * ‖fwDirection p x‖ ^ 2 := by positivity
  have hlam_nn : 0 ≤ lam := (adaptiveTrialStepsize_pos hLk hgap j).le
  have hlam_le_ratio : lam ≤ |oracleGap f p x| / ((2 : ℝ) ^ j * Lk * ‖fwDirection p x‖ ^ 2) :=
    min_le_right _ _
  have hquad_le : ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * lam ^ 2 ≤
      (1 / 2) * |oracleGap f p x| * lam := by
    have hmul := (le_div_iff₀ hden_pos).1 hlam_le_ratio
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hlam_nn)
    linarith [show lam * ((2 : ℝ) ^ j * Lk * ‖fwDirection p x‖ ^ 2) * (1 / 2 * lam) =
        ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * lam ^ 2 by ring,
      show |oracleGap f p x| * (1 / 2 * lam) = (1 / 2) * |oracleGap f p x| * lam by ring]
  change f (fwStep p x lam) ≤ f x - |oracleGap f p x| * lam +
    ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p x‖ ^ 2 * lam ^ 2 at hacc
  linarith

/-- **Uniform upper bound `Lseq k ≤ max L₀ L` on the adaptive Lipschitz sequence.** For any
adaptive Frank–Wolfe trajectory on convex `C` with `HasLipschitzGradOn C L f` and `0 < L₀`,
`Lseq k ≤ max L₀ L` for every `k : ℕ`. -/
theorem IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_max {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hL₀ : 0 < L₀)
    (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (k : ℕ) :
    Lseq k ≤ max L₀ L := by
  induction k with
  | zero =>
    rw [htraj.2.2.1]
    exact le_max_left L₀ L
  | succ k ih =>
    have hLk_pos : 0 < Lseq k := htraj.lipschitzSeq_pos hL₀ k
    have hxk : x k ∈ C := htraj.mem_of_convex hC hL₀ hnonstat k
    rw [(htraj.2.2.2 k).1, adaptiveNextLipschitz_def]
    cases hj : adaptiveBacktrackIndex f p (Lseq k) (x k) with
    | zero =>
      have hhalf : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) = 1 / 2 := by norm_num
      rw [hhalf]
      linarith [ih, hLk_pos, le_max_left L₀ L]
    | succ m =>
      have hspec := adaptiveBacktrackIndex_spec hC hL htraj.1 hxk (hnonstat k) hLk_pos
      have hfail : ¬ adaptiveTestPred f p (Lseq k) (x k) m := hspec.2 m (by omega)
      have hlt_L : (2 : ℝ) ^ m * Lseq k < L := by
        by_contra hge
        push Not at hge
        exact hfail (adaptive_test_of_le hC hL htraj.1 hxk (hnonstat k) hLk_pos hge)
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      rw [hexp, zpow_natCast]
      exact hlt_L.le.trans (le_max_right L₀ L)

/-- Corollary `Lseq k ≤ L + L₀` for `0 < L₀` and `0 < L`. -/
theorem IsAdaptiveFWTrajectoryOn.lipschitzSeq_le_add {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hL₀ : 0 < L₀)
    (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (k : ℕ) :
    Lseq k ≤ L + L₀ := by
  refine (htraj.lipschitzSeq_le_max hC hL hL₀ hnonstat k).trans ?_
  exact max_le (by linarith [hL.pos]) (by linarith)

/-- **Uniform lower bound on adaptive Frank–Wolfe stepsizes.** For `α = 2 * (L + L₀) * diam(C)^2`,
every iterate along an adaptive Frank–Wolfe trajectory satisfies
`min 1 (|oracleGap f p (x k)| / (2 * (L + L₀) * Metric.diam C ^ 2)) ≤`
`adaptiveStepsize f p (Lseq k) (x k)`.
-/
theorem adaptiveStepsize_ge_min {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hL₀ : 0 < L₀) (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (k : ℕ) :
    min 1 (|oracleGap f p (x k)| / (2 * (L + L₀) * Metric.diam C ^ 2)) ≤
      adaptiveStepsize f p (Lseq k) (x k) := by
  have hxk : x k ∈ C := htraj.mem_of_convex hC hL₀ hnonstat k
  have hLk_pos : 0 < Lseq k := htraj.lipschitzSeq_pos hL₀ k
  have hLk1_le : Lseq (k + 1) ≤ L + L₀ := htraj.lipschitzSeq_le_add hC hL hL₀ hnonstat (k + 1)
  have h2pow_eq : (2 : ℝ) ^ adaptiveBacktrackIndex f p (Lseq k) (x k) * Lseq k =
      2 * Lseq (k + 1) := by
    rw [(htraj.2.2.2 k).1]
    exact two_pow_backtrack_mul_eq_two_mul_next f p (Lseq k) (x k)
  have hd_le : ‖fwDirection p (x k)‖ ^ 2 ≤ Metric.diam C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fwDirection_le_diam hbdd htraj.1 hxk) 2
  have hden_le : (2 : ℝ) ^ adaptiveBacktrackIndex f p (Lseq k) (x k) * Lseq k *
      ‖fwDirection p (x k)‖ ^ 2 ≤ 2 * (L + L₀) * Metric.diam C ^ 2 := by
    rw [h2pow_eq]
    exact mul_le_mul (by linarith) hd_le (sq_nonneg _) (by positivity [hL.pos])
  have hden1_pos : 0 < (2 : ℝ) ^ adaptiveBacktrackIndex f p (Lseq k) (x k) * Lseq k *
      ‖fwDirection p (x k)‖ ^ 2 := by
    have hd_pos : 0 < ‖fwDirection p (x k)‖ :=
      norm_fwDirection_pos_of_oracleGap_lt_zero (hnonstat k)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ adaptiveBacktrackIndex f p (Lseq k) (x k) :=
      pow_pos zero_lt_two _
    exact mul_pos (mul_pos h2_pos hLk_pos) (sq_pos_of_pos hd_pos)
  have hden2_pos : 0 < 2 * (L + L₀) * Metric.diam C ^ 2 := by
    have hdiam_pos : 0 < Metric.diam C :=
      diam_pos_of_oracleGap_lt_zero hbdd htraj.1 hxk (hnonstat k)
    exact mul_pos (mul_pos zero_lt_two (add_pos hL.pos hL₀)) (sq_pos_of_pos hdiam_pos)
  rw [adaptiveStepsize_def, adaptiveTrialStepsize_def]
  refine min_le_min_left 1 ?_
  rw [div_le_div_iff₀ hden2_pos hden1_pos]
  exact mul_le_mul_of_nonneg_left hden_le (abs_nonneg _)

/-- **Counterexample to the printed lower bounds `2^{j_k} L_k ≥ 2 L_0` and `L_0 ≤ L_k` when
`L_0 > L`.** On `C = [0, 1]` in `EuclideanSpace ℝ (Fin 1)` with linear objective `f(x) = -x_0`
(`L = 1`-Lipschitz gradient) and initial estimate `L₀ = 2`, iteration `0` accepts `j_0 = 0`,
yielding `2^{j_0} L_0 = 2 < 4 = 2 L_0` and `L_1 = 2 ^ (-1) * 2 = 1 < L_0`. -/
theorem exists_counterexample_adaptiveLipschitzSeq_lt_init :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      IsCompact C ∧ Convex ℝ C ∧ HasLipschitzGradOn C 1 f ∧ IsLinearOracleOn C f p ∧
        x₀ ∈ C ∧ oracleGap f p x₀ < 0 ∧
        (2 : ℝ) ^ adaptiveBacktrackIndex f p 2 x₀ * 2 < 2 * 2 ∧
        (adaptiveTrajectorySeq f p 2 x₀ 1).2 < (adaptiveTrajectorySeq f p 2 x₀ 0).2 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -x.ofLp 0
  let p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e
  have hcomp : IsCompact C := by
    have hcl : IsClosed C :=
      isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
    have hsub : C ⊆ Metric.closedBall 0 1 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1, hx.2]
      exact le_of_sq_le_sq hsq zero_le_one
    exact (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  let L₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt f (-e) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (L₀.hasFDerivAt (x := x)).neg using 1
    · ext y; simp [f, L₀, e, EuclideanSpace.inner_single_left]
    · ext w; simp [L₀]
  have hL : HasLipschitzGradOn C 1 f := by
    rw [hasLipschitzGradOn_iff]
    refine ⟨zero_lt_one, fun z ↦ (hgrad z).differentiableAt, fun a _ b _ ↦ ?_⟩
    rw [(hgrad a).gradient, (hgrad b).gradient, sub_self, norm_zero, one_mul]
    exact norm_nonneg (a - b)
  have hp_oracle : IsLinearOracleOn C f p := by
    rw [isLinearOracleOn_iff]
    intro x _
    refine ⟨by simp [C, p, e], fun u hu ↦ ?_⟩
    rw [(hgrad x).gradient]
    simp only [p, inner_neg_left, e, EuclideanSpace.inner_single_left, PiLp.sub_apply,
      PiLp.single_apply, ↓reduceIte, RCLike.conj_to_real, one_mul, neg_le_neg_iff]
    linarith [hu.2]
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C]
  have hgap0 : oracleGap f p 0 < 0 := by
    rw [oracleGap_def, (hgrad 0).gradient]
    simp [p, e]
  have hj0 : adaptiveBacktrackIndex f p 2 0 = 0 := by
    have hspec := adaptiveBacktrackIndex_spec hconv hL hp_oracle h0C hgap0 zero_lt_two
    have h0_ok : adaptiveTestPred f p 2 0 0 :=
      adaptive_test_of_le hconv hL hp_oracle h0C hgap0 zero_lt_two (by norm_num)
    by_contra hne
    exact hspec.2 0 (Nat.pos_of_ne_zero hne) h0_ok
  refine ⟨C, f, p, 0, hcomp, hconv, hL, hp_oracle, h0C, hgap0, ?_, ?_⟩
  · rw [hj0]
    norm_num
  · change adaptiveNextLipschitz f p 2 0 < 2
    rw [adaptiveNextLipschitz_def, hj0]
    norm_num

end AdaptiveProperties

/-! ### Known-Lipschitz and diminishing stepsize one-step bounds (Lemma 5.4) -/

section KnownLipschitzAndDiminishing

/-- Known-Lipschitz Frank–Wolfe stepsize
`λ_k = min 1 (|oracleGap f p x| / (L * ‖fwDirection p x‖ ^ 2))`. -/
def knownLipschitzStepsize {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min 1 (|oracleGap f p x| / (L * ‖fwDirection p x‖ ^ 2))

/-- Defining formula for `knownLipschitzStepsize`. -/
theorem knownLipschitzStepsize_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    knownLipschitzStepsize f p L x =
      min 1 (|oracleGap f p x| / (L * ‖fwDirection p x‖ ^ 2)) :=
  (rfl)

/-- Notice `knownLipschitzStepsize f p L x = adaptiveTrialStepsize f p L x 0`. -/
theorem knownLipschitzStepsize_eq_trial_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    knownLipschitzStepsize f p L x = adaptiveTrialStepsize f p L x 0 := by
  rw [knownLipschitzStepsize_def, adaptiveTrialStepsize_def, pow_zero, one_mul]

/-- Interval membership `knownLipschitzStepsize f p L x ∈ Set.Ioc 0 1` when `0 < L` and
`oracleGap f p x < 0`. -/
theorem knownLipschitzStepsize_mem_Ioc {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hL : 0 < L) (hgap : oracleGap f p x < 0) :
    knownLipschitzStepsize f p L x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [knownLipschitzStepsize_eq_trial_zero]
  exact adaptiveTrialStepsize_mem_Ioc hL hgap 0

/-- **One-step quadratic bound for the known-Lipschitz stepsize.** For any `β ∈ [0, 1]`,
`f (fwStep p x (knownLipschitzStepsize f p L x)) ≤`
`f x - |oracleGap f p x| * β + (L / 2) * ‖fwDirection p x‖ ^ 2 * β ^ 2`.
-/
theorem knownLipschitz_one_step_bound {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L β : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    f (fwStep p x (knownLipschitzStepsize f p L x)) ≤
      f x - |oracleGap f p x| * β + (L / 2) * ‖fwDirection p x‖ ^ 2 * β ^ 2 := by
  rw [knownLipschitzStepsize_eq_trial_zero]
  have hdesc := apply_fwStep_le_of_convex hC hL hp hx
    (adaptiveTrialStepsize_mem_Icc hL.pos hgap 0)
  have hmin := adaptiveTrialStepsize_minimizes_quad hL.pos hgap 0 hβ0 hβ1
  rw [pow_zero, one_mul] at hmin
  linarith

/-- **One-step quadratic bound for the deterministic diminishing stepsize
`β_k = TauCeti.frankWolfeStepSize k`.** -/
theorem diminishing_one_step_bound {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (k : ℕ) :
    f (fwStep p x (TauCeti.frankWolfeStepSize k)) ≤
      f x - |oracleGap f p x| * TauCeti.frankWolfeStepSize k +
        (L / 2) * ‖fwDirection p x‖ ^ 2 * TauCeti.frankWolfeStepSize k ^ 2 :=
  apply_fwStep_le_of_convex hC hL hp hx (TauCeti.frankWolfeStepSize_mem_Icc k)

end KnownLipschitzAndDiminishing

/-! ### Theorem 5.5: `O(1 / k)` primal and minimum dual-gap convergence rates -/

section ConvergenceRates

private theorem adaptive_step_recurrence {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hL₀ : 0 < L₀) (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (m : ℕ) :
    f (x (m + 1)) - optimalValue C f ≤
      (f (x m) - optimalValue C f) - |oracleGap f p (x m)| * TauCeti.frankWolfeStepSize m +
        (2 * (L + L₀) * Metric.diam C ^ 2) / 2 * TauCeti.frankWolfeStepSize m ^ 2 := by
  have hxm : x m ∈ C := htraj.mem_of_convex hC hL₀ hnonstat m
  have hLm_pos : 0 < Lseq m := htraj.lipschitzSeq_pos hL₀ m
  have hLm1_le : Lseq (m + 1) ≤ L + L₀ := htraj.lipschitzSeq_le_add hC hL hL₀ hnonstat (m + 1)
  have hmod := adaptiveStepsize_le_quad_model hC hL htraj.1 hxm (hnonstat m) hLm_pos
    (TauCeti.frankWolfeStepSize_nonneg m) (TauCeti.frankWolfeStepSize_le_one m)
  rw [← (htraj.2.2.2 m).2] at hmod
  have h2pow : (2 : ℝ) ^ adaptiveBacktrackIndex f p (Lseq m) (x m) * Lseq m =
      2 * Lseq (m + 1) := by
    rw [(htraj.2.2.2 m).1]
    exact two_pow_backtrack_mul_eq_two_mul_next f p (Lseq m) (x m)
  have hd_le : ‖fwDirection p (x m)‖ ^ 2 ≤ Metric.diam C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fwDirection_le_diam hbdd htraj.1 hxm) 2
  have hquad_le : ((2 : ℝ) ^ adaptiveBacktrackIndex f p (Lseq m) (x m) * Lseq m / 2) *
        ‖fwDirection p (x m)‖ ^ 2 * TauCeti.frankWolfeStepSize m ^ 2 ≤
      (2 * (L + L₀) * Metric.diam C ^ 2) / 2 * TauCeti.frankWolfeStepSize m ^ 2 := by
    rw [h2pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc
      2 * Lseq (m + 1) / 2 * ‖fwDirection p (x m)‖ ^ 2
          ≤ 2 * (L + L₀) / 2 * Metric.diam C ^ 2 :=
            mul_le_mul (by linarith) hd_le (sq_nonneg _) (by positivity [hL.pos])
      _ = (2 * (L + L₀) * Metric.diam C ^ 2) / 2 := by ring
  linarith

/-- **Primal `O(1 / k)` convergence rate for Lipschitz-based adaptive Frank–Wolfe under
star-convexity.** For every `k ≥ 1`,
`f (x k) - optimalValue C f ≤ 4 * (L + L₀) * Metric.diam C ^ 2 / k`. -/
theorem adaptive_fw_suboptimality_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f) (hL₀ : 0 < L₀)
    (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optimalValue C f ≤ 4 * (L + L₀) * Metric.diam C ^ 2 / (k : ℝ) := by
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hbdd htraj.1 (htraj.mem_of_convex hC hL₀ hnonstat 0) (hnonstat 0)
  have hA_pos : 0 < 2 * (L + L₀) * Metric.diam C ^ 2 := by positivity [hL.pos]
  have hab : ∀ m, f (x m) - optimalValue C f ≤ |oracleGap f p (x m)| := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.1
      (htraj.mem_of_convex hC hL₀ hnonstat m)).2
  have hprimal := seq_rate_diminishing_primal hA_pos
    (adaptive_step_recurrence hbdd hC hL hL₀ htraj hnonstat) hab hk
  convert hprimal using 2
  ring

/-- **Minimum dual-gap `O(1 / k)` convergence rate for Lipschitz-based adaptive Frank–Wolfe under
star-convexity.** For every `k ≥ 3`,
`min_{ℓ ∈ {⌊k / 2⌋ + 2, ..., k}} |oracleGap f p (x ℓ)| ≤`
`16 * (L + L₀) * Metric.diam C ^ 2 / (k - 2)`.
-/
theorem adaptive_fw_min_dual_gap_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f) (hL₀ : 0 < L₀)
    (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
        (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
      16 * (L + L₀) * Metric.diam C ^ 2 / ((k : ℝ) - 2) := by
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hbdd htraj.1 (htraj.mem_of_convex hC hL₀ hnonstat 0) (hnonstat 0)
  have hA_pos : 0 < 2 * (L + L₀) * Metric.diam C ^ 2 := by positivity [hL.pos]
  have ha : ∀ m, 0 ≤ f (x m) - optimalValue C f := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.1
      (htraj.mem_of_convex hC hL₀ hnonstat m)).1
  have hab : ∀ m, f (x m) - optimalValue C f ≤ |oracleGap f p (x m)| := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.1
      (htraj.mem_of_convex hC hL₀ hnonstat m)).2
  have hdual := seq_rate_diminishing_min_dual ha hA_pos
    (adaptive_step_recurrence hbdd hC hL hL₀ htraj hnonstat) hab hk
  convert hdual using 2
  ring

/-- **Combined primal and minimum dual-gap iteration-complexity bounds for Lipschitz-based
adaptive Frank–Wolfe under star-convexity.** -/
theorem adaptive_fw_complexity {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L L₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Lseq : ℕ → ℝ}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f) (hL₀ : 0 < L₀)
    (htraj : IsAdaptiveFWTrajectoryOn C f p L₀ x Lseq)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) :
    (∀ k, 1 ≤ k → f (x k) - optimalValue C f ≤ 4 * (L + L₀) * Metric.diam C ^ 2 / (k : ℝ)) ∧
      ∀ k (hk : 3 ≤ k),
        (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
            (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
          16 * (L + L₀) * Metric.diam C ^ 2 / ((k : ℝ) - 2) :=
  ⟨fun _ hk ↦ adaptive_fw_suboptimality_rate hbdd hC hL hstar hL₀ htraj hnonstat hk,
    fun _ hk ↦ adaptive_fw_min_dual_gap_rate hbdd hC hL hstar hL₀ htraj hnonstat hk⟩

private theorem diminishing_step_recurrence {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (htraj : IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize) (m : ℕ) :
    f (x (m + 1)) - optimalValue C f ≤
      (f (x m) - optimalValue C f) - |oracleGap f p (x m)| * TauCeti.frankWolfeStepSize m +
        (L * Metric.diam C ^ 2) / 2 * TauCeti.frankWolfeStepSize m ^ 2 := by
  have hxm : x m ∈ C := htraj.mem_of_convex hC m
  have hdesc := diminishing_one_step_bound hC hL htraj.oracle hxm m
  rw [← htraj.step_eq m] at hdesc
  have hd_le : ‖fwDirection p (x m)‖ ^ 2 ≤ Metric.diam C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fwDirection_le_diam hbdd htraj.oracle hxm) 2
  have hquad_le : L / 2 * ‖fwDirection p (x m)‖ ^ 2 * TauCeti.frankWolfeStepSize m ^ 2 ≤
      (L * Metric.diam C ^ 2) / 2 * TauCeti.frankWolfeStepSize m ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hL.pos]
  linarith

private theorem knownLipschitz_step_recurrence {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (htraj : IsFWTrajectoryOn C f p x (fun k ↦ knownLipschitzStepsize f p L (x k)))
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (m : ℕ) :
    f (x (m + 1)) - optimalValue C f ≤
      (f (x m) - optimalValue C f) - |oracleGap f p (x m)| * TauCeti.frankWolfeStepSize m +
        (L * Metric.diam C ^ 2) / 2 * TauCeti.frankWolfeStepSize m ^ 2 := by
  have hxm : x m ∈ C := htraj.mem_of_convex hC m
  have hdesc := knownLipschitz_one_step_bound hC hL htraj.oracle hxm (hnonstat m)
    (TauCeti.frankWolfeStepSize_nonneg m) (TauCeti.frankWolfeStepSize_le_one m)
  rw [← htraj.step_eq m] at hdesc
  have hd_le : ‖fwDirection p (x m)‖ ^ 2 ≤ Metric.diam C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fwDirection_le_diam hbdd htraj.oracle hxm) 2
  have hquad_le : L / 2 * ‖fwDirection p (x m)‖ ^ 2 * TauCeti.frankWolfeStepSize m ^ 2 ≤
      (L * Metric.diam C ^ 2) / 2 * TauCeti.frankWolfeStepSize m ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hL.pos]
  linarith

/-- **Sharp `2 * L * diam(C)^2 / (k + 2)` primal convergence rate for diminishing-stepsize
Frank–Wolfe under star-convexity.** -/
theorem diminishing_fw_suboptimality_rate_sharp {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optimalValue C f ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 2) := by
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hbdd htraj.oracle (htraj.mem_of_convex hC 0) (hnonstat 0)
  have hA_pos : 0 < L * Metric.diam C ^ 2 := by positivity [hL.pos]
  have hab : ∀ m, f (x m) - optimalValue C f ≤ |oracleGap f p (x m)| := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.oracle
      (htraj.mem_of_convex hC m)).2
  have hres := seq_rate_diminishing_primal_sharp hA_pos
    (diminishing_step_recurrence hbdd hC hL htraj) hab hk
  convert hres using 2; ring

/-- **`2 * L * diam(C)^2 / k` primal convergence rate for diminishing-stepsize Frank–Wolfe under
star-convexity.** -/
theorem diminishing_fw_suboptimality_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optimalValue C f ≤ 2 * L * Metric.diam C ^ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  exact (diminishing_fw_suboptimality_rate_sharp hbdd hC hL hstar htraj hnonstat hk).trans
    (div_le_div_of_nonneg_left (by positivity [hL.pos]) hk_pos (by linarith))

/-- **`8 * L * diam(C)^2 / (k - 2)` minimum dual-gap convergence rate for diminishing-stepsize
Frank–Wolfe under star-convexity.** -/
theorem diminishing_fw_min_dual_gap_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
        (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
      8 * L * Metric.diam C ^ 2 / ((k : ℝ) - 2) := by
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hbdd htraj.oracle (htraj.mem_of_convex hC 0) (hnonstat 0)
  have hA_pos : 0 < L * Metric.diam C ^ 2 := by positivity [hL.pos]
  have hsub := fun m ↦ sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.oracle
    (htraj.mem_of_convex hC m)
  have hres := seq_rate_diminishing_min_dual (fun m ↦ (hsub m).1) hA_pos
    (diminishing_step_recurrence hbdd hC hL htraj) (fun m ↦ (hsub m).2) hk
  convert hres using 2; ring

/-- **Combined primal and minimum dual-gap bounds for diminishing-stepsize Frank–Wolfe under
star-convexity.** -/
theorem diminishing_fw_complexity {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) :
    (∀ k, 1 ≤ k → f (x k) - optimalValue C f ≤ 2 * L * Metric.diam C ^ 2 / (k : ℝ)) ∧
      ∀ k (hk : 3 ≤ k),
        (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
            (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
          8 * L * Metric.diam C ^ 2 / ((k : ℝ) - 2) :=
  ⟨fun _ hk ↦ diminishing_fw_suboptimality_rate hbdd hC hL hstar htraj hnonstat hk,
    fun _ hk ↦ diminishing_fw_min_dual_gap_rate hbdd hC hL hstar htraj hnonstat hk⟩

/-- **Primal `2 * L * diam(C)^2 / k` convergence rate for known-Lipschitz Frank–Wolfe under
star-convexity.** -/
theorem knownLipschitz_fw_suboptimality_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x (fun k ↦ knownLipschitzStepsize f p L (x k)))
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optimalValue C f ≤ 2 * L * Metric.diam C ^ 2 / (k : ℝ) := by
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hbdd htraj.oracle (htraj.mem_of_convex hC 0) (hnonstat 0)
  have hA_pos : 0 < L * Metric.diam C ^ 2 := by positivity [hL.pos]
  have hab : ∀ m, f (x m) - optimalValue C f ≤ |oracleGap f p (x m)| := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.oracle
      (htraj.mem_of_convex hC m)).2
  have hres := seq_rate_diminishing_primal hA_pos
    (knownLipschitz_step_recurrence hbdd hC hL htraj hnonstat) hab hk
  convert hres using 2; ring

/-- **Minimum dual-gap `8 * L * diam(C)^2 / (k - 2)` convergence rate for known-Lipschitz
Frank–Wolfe under star-convexity.** -/
theorem knownLipschitz_fw_min_dual_gap_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x (fun k ↦ knownLipschitzStepsize f p L (x k)))
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
        (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
      8 * L * Metric.diam C ^ 2 / ((k : ℝ) - 2) := by
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hbdd htraj.oracle (htraj.mem_of_convex hC 0) (hnonstat 0)
  have hA_pos : 0 < L * Metric.diam C ^ 2 := by positivity [hL.pos]
  have hsub := fun m ↦ sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.oracle
    (htraj.mem_of_convex hC m)
  have hres := seq_rate_diminishing_min_dual (fun m ↦ (hsub m).1) hA_pos
    (knownLipschitz_step_recurrence hbdd hC hL htraj hnonstat) (fun m ↦ (hsub m).2) hk
  convert hres using 2; ring

/-- **Combined primal and minimum dual-gap bounds for known-Lipschitz Frank–Wolfe under
star-convexity.** -/
theorem knownLipschitz_fw_complexity {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (htraj : IsFWTrajectoryOn C f p x (fun k ↦ knownLipschitzStepsize f p L (x k)))
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) :
    (∀ k, 1 ≤ k → f (x k) - optimalValue C f ≤ 2 * L * Metric.diam C ^ 2 / (k : ℝ)) ∧
      ∀ k (hk : 3 ≤ k),
        (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
            (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
          8 * L * Metric.diam C ^ 2 / ((k : ℝ) - 2) :=
  ⟨fun _ hk ↦ knownLipschitz_fw_suboptimality_rate hbdd hC hL hstar htraj hnonstat hk,
    fun _ hk ↦ knownLipschitz_fw_min_dual_gap_rate hbdd hC hL hstar htraj hnonstat hk⟩

private lemma quartic_closedBall_four_spec :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) ∧
      Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) ∧
      HasLipschitzGradOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) 196
        quarticStarExample ∧
      IsStarConvexFunOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
        quarticStarExample ∧
      ¬ ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) quarticStarExample ∧
      IsLinearOracleOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) quarticStarExample
        (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
          quarticStarExample) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  have hcomp : IsCompact C := isCompact_closedBall 0 4
  have hconv : Convex ℝ C := convex_closedBall 0 4
  have hL : HasLipschitzGradOn C 196 quarticStarExample := by
    have hL0 := hasLipschitzGradOn_quarticStarExample_of_norm_le (C := C) (R := 4)
      (by norm_num) fun z hz ↦ by simpa [C, Metric.mem_closedBall, dist_zero_right] using hz
    convert hL0 using 1; norm_num
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := Metric.mem_closedBall_self (by norm_num)
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 16 →
      (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : EuclideanSpace ℝ (Fin 2)) ∈ C := by
    intro a b hab
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]; linarith
  exact ⟨hcomp, hconv, hL, isStarConvexFunOn_quarticStarExample_of_convex hconv h0C,
    not_convexOn_quarticStarExample_of_pts (hmem 1 3 (by norm_num)) (hmem 3 1 (by norm_num)),
    isLinearOracleOn_canonicalLinearOracle hcomp ⟨0, h0C⟩ quarticStarExample⟩

private lemma quarticStarExample_smul_e0 (t : ℝ) :
    quarticStarExample (t • EuclideanSpace.single 0 (1 : ℝ)) = t ^ 2 := by
  simp [quarticStarExample_def]

private lemma canonicalLinearOracle_quartic_axis {s : ℝ} (hs0 : s ≠ 0) (hs4 : |s| ≤ 4) :
    canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
        quarticStarExample (s • EuclideanSpace.single 0 1) =
      (if 0 < s then (-4 : ℝ) else 4) • EuclideanSpace.single 0 1 ∧
      oracleGap quarticStarExample
          (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
            quarticStarExample)
          (s • EuclideanSpace.single 0 1) =
        2 * s * ((if 0 < s then (-4 : ℝ) else 4) - s) ∧
      oracleGap quarticStarExample
          (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
            quarticStarExample)
          (s • EuclideanSpace.single 0 1) < 0 := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let p := canonicalLinearOracle C quarticStarExample
  set c : ℝ := if 0 < s then (-4 : ℝ) else 4
  have hc_sq : c ^ 2 = 16 := by by_cases hs : 0 < s <;> simp [c, hs] <;> norm_num
  have hvC : c • e₀ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀, hc_sq]; norm_num
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪gradient quarticStarExample (s • e₀), u - s • e₀⟫_ℝ = 2 * s * (u.ofLp 0 - s) := by
    intro u
    have hgrad : gradient quarticStarExample (s • e₀) = (2 * s) • e₀ := by
      rw [gradient_quarticStarExample]; simp [e₀]
    rw [hgrad, inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
    simp [e₀, mul_assoc]
  have hspec := canonicalLinearOracle_spec
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ quarticStarExample (s • e₀)
  change p (s • e₀) ∈ C ∧ ∀ u ∈ C,
    ⟪gradient quarticStarExample (s • e₀), p (s • e₀) - s • e₀⟫_ℝ ≤
      ⟪gradient quarticStarExample (s • e₀), u - s • e₀⟫_ℝ at hspec
  have hy_sq : (p (s • e₀)).ofLp 0 ^ 2 + (p (s • e₀)).ofLp 1 ^ 2 ≤ 16 := by
    have hy_norm : ‖p (s • e₀)‖ ≤ 4 := by
      simpa [C, Metric.mem_closedBall, dist_zero_right] using hspec.1
    have hsq : ‖p (s • e₀)‖ ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; linarith
  have hy_le : 2 * s * ((p (s • e₀)).ofLp 0 - s) ≤ 2 * s * (c - s) := by
    have hle := hspec.2 (c • e₀) hvC
    rwa [hinner (p (s • e₀)), hinner (c • e₀), show (c • e₀).ofLp 0 = c by simp [e₀]] at hle
  have hy0 : (p (s • e₀)).ofLp 0 = c := by
    have hy0_sq : (p (s • e₀)).ofLp 0 ^ 2 ≤ 16 := by linarith [sq_nonneg ((p (s • e₀)).ofLp 1)]
    rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · have hc_eq : c = 4 := by simp [c, hs_neg.not_gt]
      rw [hc_eq] at hy_le ⊢
      have hprod : 0 ≤ (-2 * s) * ((p (s • e₀)).ofLp 0 - 4) := by linarith
      linarith [show 4 ≤ (p (s • e₀)).ofLp 0 by nlinarith,
        show (p (s • e₀)).ofLp 0 ≤ 4 by nlinarith]
    · have hc_eq : c = -4 := by simp [c, hs_pos]
      rw [hc_eq] at hy_le ⊢
      have hprod : 0 ≤ (2 * s) * (-4 - (p (s • e₀)).ofLp 0) := by linarith
      linarith [show (p (s • e₀)).ofLp 0 ≤ -4 by nlinarith,
        show -4 ≤ (p (s • e₀)).ofLp 0 by nlinarith]
  have hy1 : (p (s • e₀)).ofLp 1 = 0 := by
    have hy1_sq : (p (s • e₀)).ofLp 1 ^ 2 ≤ 0 := by rw [hy0, hc_sq] at hy_sq; linarith
    nlinarith [sq_nonneg ((p (s • e₀)).ofLp 1)]
  have hp_eq : p (s • e₀) = c • e₀ := by ext i; fin_cases i <;> simp [e₀, hy0, hy1]
  have hgap_eq : oracleGap quarticStarExample p (s • e₀) = 2 * s * (c - s) := by
    rw [oracleGap_def, hp_eq, hinner (c • e₀)]; simp [e₀]
  have hgap_lt : oracleGap quarticStarExample p (s • e₀) < 0 := by
    rw [hgap_eq]; obtain ⟨hs_ge, hs_le⟩ := abs_le.mp hs4
    rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · rw [show c = 4 by simp [c, hs_neg.not_gt]]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · rw [show c = -4 by simp [c, hs_pos]]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  exact ⟨hp_eq, hgap_eq, hgap_lt⟩

private lemma oracleGap_quartic_pow_lt_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    oracleGap quarticStarExample
        (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
          quarticStarExample)
        ((r ^ k) • EuclideanSpace.single 0 1) < 0 := by
  have hs0 : 0 < r ^ k := pow_pos hr0 k
  have hs1 : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1
  exact (canonicalLinearOracle_quartic_axis hs0.ne' (abs_le.mpr ⟨by linarith, by linarith⟩)).2.2

private lemma quartic_axis_pos_step_data {s : ℝ} (hs0 : 0 < s) (hs4 : s ≤ 4) (lam : ℝ) :
    |oracleGap quarticStarExample
        (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
          quarticStarExample)
        (s • EuclideanSpace.single 0 1)| = 2 * s * (4 + s) ∧
      ‖fwDirection
          (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
            quarticStarExample)
          (s • EuclideanSpace.single 0 1)‖ ^ 2 = (4 + s) ^ 2 ∧
      fwStep
          (canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
            quarticStarExample)
          (s • EuclideanSpace.single 0 1) lam =
        (s - lam * (4 + s)) • EuclideanSpace.single 0 1 := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let p := canonicalLinearOracle C quarticStarExample
  obtain ⟨hp_eq, hgap_eq, hgap_lt⟩ :=
    canonicalLinearOracle_quartic_axis hs0.ne' (abs_le.mpr ⟨by linarith, hs4⟩)
  have hp' : canonicalLinearOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
      quarticStarExample (s • EuclideanSpace.single 0 1) =
      (-4 : ℝ) • EuclideanSpace.single 0 1 := by simpa [C, e₀, hs0] using hp_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_neg hgap_lt]
    have hgap' : oracleGap quarticStarExample p (s • e₀) = 2 * s * (-4 - s) := by
      simpa [C, e₀, p, hs0] using hgap_eq
    rw [hgap']; ring
  · rw [fwDirection_def, hp', EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]; ring
  · rw [fwStep_def, fwDirection_def, hp']
    ext i; fin_cases i
    · simp; ring
    · simp

private lemma quartic_adaptive_step {s Lk : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hLk : Lk = 3 ∨ Lk = 3 / 2) :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p := canonicalLinearOracle C quarticStarExample
    fwStep p (s • e₀) (adaptiveStepsize quarticStarExample p Lk (s • e₀)) = (s / 3) • e₀ ∧
      adaptiveNextLipschitz quarticStarExample p Lk (s • e₀) = 3 / 2 := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let p := canonicalLinearOracle C quarticStarExample
  have hs4 : s ≤ 4 := by linarith
  have hLk_pos : 0 < Lk := by rcases hLk with rfl | rfl <;> norm_num
  obtain ⟨_, hconv, hL, _, _, hp_oracle⟩ := quartic_closedBall_four_spec
  have hxC : s • e₀ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀, sq_abs]; nlinarith
  have hgap : oracleGap quarticStarExample p (s • e₀) < 0 :=
    (canonicalLinearOracle_quartic_axis hs0.ne' (abs_le.mpr ⟨by linarith, hs4⟩)).2.2
  have htrial_eq : ∀ j : ℕ,
      adaptiveTrialStepsize quarticStarExample p Lk (s • e₀) j =
        2 * s / ((2 : ℝ) ^ j * Lk * (4 + s)) := by
    intro j
    obtain ⟨hgap_abs, hdir_sq, _⟩ := quartic_axis_pos_step_data hs0 hs4 0
    rw [adaptiveTrialStepsize_def, hgap_abs, hdir_sq]
    have h4s_ne : (4 + s) ≠ 0 := by linarith
    rw [show 2 * s * (4 + s) / ((2 : ℝ) ^ j * Lk * (4 + s) ^ 2) =
      2 * s / ((2 : ℝ) ^ j * Lk * (4 + s)) by field_simp]
    refine min_eq_right ((div_le_one (by positivity)).2 ?_)
    have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hLk_ge : (3 / 2 : ℝ) ≤ Lk := by rcases hLk with rfl | rfl <;> norm_num
    have h1 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ j * Lk := by nlinarith
    nlinarith
  have htest_iff : ∀ j : ℕ,
      adaptiveTestPred quarticStarExample p Lk (s • e₀) j ↔ 2 ≤ (2 : ℝ) ^ j * Lk := by
    intro j
    set lam := adaptiveTrialStepsize quarticStarExample p Lk (s • e₀) j
    obtain ⟨hgap_abs, hdir_sq, hstep_eq⟩ := quartic_axis_pos_step_data hs0 hs4 lam
    rw [adaptiveTestPred_def]
    change quarticStarExample (fwStep p (s • e₀) lam) ≤
      quarticStarExample (s • e₀) - |oracleGap quarticStarExample p (s • e₀)| * lam +
        ((2 : ℝ) ^ j * Lk / 2) * ‖fwDirection p (s • e₀)‖ ^ 2 * lam ^ 2 ↔ _
    rw [hstep_eq, quarticStarExample_smul_e0, quarticStarExample_smul_e0, hgap_abs, hdir_sq]
    have hlam_pos : 0 < lam := adaptiveTrialStepsize_pos hLk_pos hgap j
    have hpos_factor : 0 < (4 + s) ^ 2 * lam ^ 2 := by positivity
    have hdiff : ((s - lam * (4 + s)) ^ 2) -
        (s ^ 2 - 2 * s * (4 + s) * lam + ((2 : ℝ) ^ j * Lk / 2) * (4 + s) ^ 2 * lam ^ 2) =
        (1 - (2 : ℝ) ^ j * Lk / 2) * ((4 + s) ^ 2 * lam ^ 2) := by ring
    refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      linarith [mul_pos (by linarith : 0 < 1 - (2 : ℝ) ^ j * Lk / 2) hpos_factor]
    · linarith [mul_nonpos_of_nonpos_of_nonneg
        (by linarith : 1 - (2 : ℝ) ^ j * Lk / 2 ≤ 0) hpos_factor.le]
  have hstep_of_idx : ∀ j : ℕ,
      adaptiveBacktrackIndex quarticStarExample p Lk (s • e₀) = j →
      (2 : ℝ) ^ j * Lk = 3 →
      fwStep p (s • e₀) (adaptiveStepsize quarticStarExample p Lk (s • e₀)) = (s / 3) • e₀ ∧
        adaptiveNextLipschitz quarticStarExample p Lk (s • e₀) = 3 / 2 := by
    intro j hj h2jLk
    refine ⟨?_, ?_⟩
    · rw [adaptiveStepsize_def, hj, htrial_eq j,
        (quartic_axis_pos_step_data hs0 hs4 (2 * s / ((2 : ℝ) ^ j * Lk * (4 + s)))).2.2]
      congr 1; rw [h2jLk]
      have h4s : (4 + s) ≠ 0 := by linarith
      field_simp; ring
    · have h2 := two_pow_backtrack_mul_eq_two_mul_next quarticStarExample p Lk (s • e₀)
      rw [hj, h2jLk] at h2; linarith
  have hspec := adaptiveBacktrackIndex_spec hconv hL hp_oracle hxC hgap hLk_pos
  rcases hLk with rfl | rfl
  · have hj_eq : adaptiveBacktrackIndex quarticStarExample p 3 (s • e₀) = 0 := by
      have h0 : adaptiveTestPred quarticStarExample p 3 (s • e₀) 0 := (htest_iff 0).2 (by norm_num)
      by_contra hne; exact hspec.2 0 (Nat.pos_of_ne_zero hne) h0
    exact hstep_of_idx 0 hj_eq (by norm_num)
  · have hj_eq : adaptiveBacktrackIndex quarticStarExample p (3 / 2) (s • e₀) = 1 := by
      have h0 : ¬ adaptiveTestPred quarticStarExample p (3 / 2) (s • e₀) 0 := by
        rw [htest_iff 0]; norm_num
      rcases Nat.lt_trichotomy (adaptiveBacktrackIndex quarticStarExample p (3 / 2) (s • e₀)) 1
        with hlt | heq | hgt
      · have h0' : adaptiveBacktrackIndex quarticStarExample p (3 / 2) (s • e₀) = 0 := by omega
        exact False.elim (h0 (by simpa [p, e₀, C, h0'] using hspec.1))
      · exact heq
      · exact False.elim (hspec.2 1 hgt ((htest_iff 1).2 (by norm_num)))
    exact hstep_of_idx 1 hj_eq (by norm_num)

/-- **Joint intended-domain non-vacuity witness for adaptive Frank–Wolfe under star-convexity.**
On the compact convex disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4`, the
non-convex star-convex quartic `quarticStarExample` (`f(s, t) = s^2 t^2 + s^2 + t^2`) with
`L = 196` and `L₀ = 3` admits the exact closed-form trajectory `x_k = (1 / 3)^k e₀` with
non-stationary iterates `oracleGap f p (x_k) < 0` for all `k` and instantiates both `O(1 / k)`
primal and minimum dual-gap bounds of `adaptive_fw_complexity`. -/
theorem exists_nonconvex_adaptive_fw_rate :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (Lseq : ℕ → ℝ),
      IsCompact C ∧ Convex ℝ C ∧ HasLipschitzGradOn C 196 f ∧
        IsStarConvexFunOn C f ∧ ¬ ConvexOn ℝ C f ∧
        IsAdaptiveFWTrajectoryOn C f p 3 x Lseq ∧
        (∀ k, oracleGap f p (x k) < 0) ∧
        0 < 4 * (196 + 3) * Metric.diam C ^ 2 ∧
        (∀ k, 1 ≤ k → f (x k) - optimalValue C f ≤ 4 * (196 + 3) * Metric.diam C ^ 2 / (k : ℝ)) ∧
        ∀ k (hk : 3 ≤ k),
          (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
              (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
            16 * (196 + 3) * Metric.diam C ^ 2 / ((k : ℝ) - 2) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let p := canonicalLinearOracle C quarticStarExample
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x := fun k ↦ (adaptiveTrajectorySeq quarticStarExample p 3 e₀ k).1
  let Lseq := fun k ↦ (adaptiveTrajectorySeq quarticStarExample p 3 e₀ k).2
  obtain ⟨hcomp, hconv, hL, hstar, hnotconv, hp_oracle⟩ := quartic_closedBall_four_spec
  have hx₀C : e₀ ∈ C := by simp [C, e₀, Metric.mem_closedBall]
  have htraj : IsAdaptiveFWTrajectoryOn C quarticStarExample p 3 x Lseq :=
    isAdaptiveFWTrajectoryOn_adaptiveTrajectorySeq hp_oracle hx₀C
  have hseq : ∀ k : ℕ,
      x k = ((1 / 3 : ℝ) ^ k) • e₀ ∧ Lseq k = if k = 0 then 3 else 3 / 2 := by
    intro k
    induction k with
    | zero => simp [x, Lseq, adaptiveTrajectorySeq]
    | succ k ih =>
      have hs0 : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
      have hs1 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hLk : Lseq k = 3 ∨ Lseq k = 3 / 2 := by rw [ih.2]; split_ifs <;> simp
      have hstep := quartic_adaptive_step hs0 hs1 hLk
      change fwStep p (x k) (adaptiveStepsize quarticStarExample p (Lseq k) (x k)) =
          ((1 / 3 : ℝ) ^ (k + 1)) • e₀ ∧
        adaptiveNextLipschitz quarticStarExample p (Lseq k) (x k) =
          if k + 1 = 0 then 3 else 3 / 2
      rw [ih.1]
      exact ⟨by rw [hstep.1]; congr 1; ring, by rw [hstep.2]; simp⟩
  have hnonstat : ∀ k, oracleGap quarticStarExample p (x k) < 0 := fun k ↦ by
    rw [(hseq k).1]; exact oracleGap_quartic_pow_lt_zero (r := 1 / 3) (by norm_num) (by norm_num) k
  have hdiam_pos := diam_pos_of_oracleGap_lt_zero hcomp.isBounded hp_oracle hx₀C
    (by simpa [e₀] using oracleGap_quartic_pow_lt_zero (r := 1 / 3) (by norm_num) (by norm_num) 0)
  obtain ⟨hprimal, hdual⟩ := adaptive_fw_complexity hcomp.isBounded hconv hL hstar
    (by norm_num : (0 : ℝ) < 3) htraj hnonstat
  exact ⟨C, quarticStarExample, p, x, Lseq, hcomp, hconv, hL, hstar, hnotconv, htraj,
    hnonstat, by positivity, hprimal, hdual⟩

/-- **Joint intended-domain non-vacuity witness for diminishing-stepsize Frank–Wolfe under
star-convexity.** On `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4` with `quarticStarExample`
(`L = 196`), the alternating-sign axis trajectory driven by `TauCeti.frankWolfeStepSize` stays
non-stationary (`oracleGap f p (x_k) < 0` for all `k`) and instantiates both `O(1 / k)` bounds of
`diminishing_fw_complexity`. -/
theorem exists_nonconvex_diminishing_fw_rate :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ Convex ℝ C ∧ HasLipschitzGradOn C 196 f ∧
        IsStarConvexFunOn C f ∧ ¬ ConvexOn ℝ C f ∧
        IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize ∧
        (∀ k, oracleGap f p (x k) < 0) ∧
        0 < 2 * 196 * Metric.diam C ^ 2 ∧
        (∀ k, 1 ≤ k → f (x k) - optimalValue C f ≤ 2 * 196 * Metric.diam C ^ 2 / (k : ℝ)) ∧
        ∀ k (hk : 3 ≤ k),
          (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
              (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
            8 * 196 * Metric.diam C ^ 2 / ((k : ℝ) - 2) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let p := canonicalLinearOracle C quarticStarExample
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let s : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else if k % 2 = 1 then -4 / (k : ℝ) else 4 / ((k : ℝ) + 1)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ s k • e₀
  obtain ⟨hcomp, hconv, hL, hstar, hnotconv, hp_oracle⟩ := quartic_closedBall_four_spec
  have hs_bounds : ∀ k : ℕ, s k ≠ 0 ∧ |s k| ≤ 4 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [s]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      by_cases hmod : k % 2 = 1 <;> simp only [s, hk0, ↓reduceIte, hmod]
      · refine ⟨div_ne_zero (by norm_num) hk_pos.ne', ?_⟩
        rw [abs_div, abs_of_neg (by norm_num), abs_of_pos hk_pos, div_le_iff₀ hk_pos]; linarith
      · have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        refine ⟨div_ne_zero (by norm_num) hk1_pos.ne', ?_⟩
        rw [abs_div, abs_of_pos (by norm_num), abs_of_pos hk1_pos, div_le_iff₀ hk1_pos]; linarith
  have hnonstat : ∀ k, oracleGap quarticStarExample p (x k) < 0 := fun k ↦
    (canonicalLinearOracle_quartic_axis (hs_bounds k).1 (hs_bounds k).2).2.2
  have hx₀C : x 0 ∈ C := by simp [x, s, C, e₀, Metric.mem_closedBall]
  have hstep : ∀ k, x (k + 1) = fwStep p (x k) (TauCeti.frankWolfeStepSize k) := by
    intro k
    have hp_k : p (s k • e₀) = (if 0 < s k then (-4 : ℝ) else 4) • e₀ :=
      (canonicalLinearOracle_quartic_axis (hs_bounds k).1 (hs_bounds k).2).1
    have hfw : fwStep p (x k) (TauCeti.frankWolfeStepSize k) =
        ((1 - TauCeti.frankWolfeStepSize k) * s k +
          TauCeti.frankWolfeStepSize k * (if 0 < s k then (-4 : ℝ) else 4)) • e₀ := by
      rw [fwStep_def, fwDirection_def]
      change s k • e₀ + TauCeti.frankWolfeStepSize k • (p (s k • e₀) - s k • e₀) = _
      rw [hp_k]
      ext i; fin_cases i <;> by_cases hpos : 0 < s k <;> simp [e₀, hpos] <;> ring
    rw [hfw, TauCeti.frankWolfeStepSize_def]; change s (k + 1) • e₀ = _; congr 1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [s]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
      have hk1_ne : k + 1 ≠ 0 := by omega
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by linarith
      by_cases hmod : k % 2 = 1
      · have hmod1 : (k + 1) % 2 ≠ 1 := by omega
        have hsk_neg : ¬ (0 < s k) := by
          simp only [s, hk0, ↓reduceIte, hmod, not_lt]
          exact (div_neg_of_neg_of_pos (by norm_num) hk_pos).le
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hsk_neg h)]
        simp only [s, hk1_ne, ↓reduceIte, hmod1, hk0, hmod]; push_cast
        field_simp [hk_pos.ne', hk2_ne]; ring
      · have hmod1 : (k + 1) % 2 = 1 := by omega
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hsk_pos : 0 < s k := by
          simp only [s, hk0, ↓reduceIte, hmod]; exact div_pos (by norm_num) hk1_pos
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hsk_pos)]
        simp only [s, hk1_ne, ↓reduceIte, hmod1, hk0, hmod]; push_cast
        field_simp [hk1_pos.ne', hk2_ne]; ring
  have htraj : IsFWTrajectoryOn C quarticStarExample p x TauCeti.frankWolfeStepSize :=
    isFWTrajectoryOn_iff.2 ⟨hp_oracle, hx₀C,
      fun k ↦ ⟨TauCeti.frankWolfeStepSize_mem_Ioc k, hstep k⟩⟩
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hcomp.isBounded hp_oracle hx₀C (hnonstat 0)
  obtain ⟨hprimal, hdual⟩ :=
    diminishing_fw_complexity hcomp.isBounded hconv hL hstar htraj hnonstat
  exact ⟨C, quarticStarExample, p, x, hcomp, hconv, hL, hstar, hnotconv, htraj,
    hnonstat, by positivity, hprimal, hdual⟩

/-- **Joint intended-domain non-vacuity witness for known-Lipschitz Frank–Wolfe under
star-convexity.** On `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4` with `quarticStarExample`
(`L = 196`), the geometric axis trajectory `x_k = (97 / 98)^k e₀` driven by
`knownLipschitzStepsize f p 196` stays non-stationary (`oracleGap f p (x_k) < 0` for all `k`) and
instantiates both `O(1 / k)` bounds of `knownLipschitz_fw_complexity`. -/
theorem exists_nonconvex_knownLipschitz_fw_rate :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ Convex ℝ C ∧ HasLipschitzGradOn C 196 f ∧
        IsStarConvexFunOn C f ∧ ¬ ConvexOn ℝ C f ∧
        IsFWTrajectoryOn C f p x (fun k ↦ knownLipschitzStepsize f p 196 (x k)) ∧
        (∀ k, oracleGap f p (x k) < 0) ∧
        0 < 2 * 196 * Metric.diam C ^ 2 ∧
        (∀ k, 1 ≤ k → f (x k) - optimalValue C f ≤ 2 * 196 * Metric.diam C ^ 2 / (k : ℝ)) ∧
        ∀ k (hk : 3 ≤ k),
          (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega))
              (fun ℓ ↦ |oracleGap f p (x ℓ)|) ≤
            8 * 196 * Metric.diam C ^ 2 / ((k : ℝ) - 2) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let p := canonicalLinearOracle C quarticStarExample
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((97 / 98 : ℝ) ^ k) • e₀
  obtain ⟨hcomp, hconv, hL, hstar, hnotconv, hp_oracle⟩ := quartic_closedBall_four_spec
  have hnonstat : ∀ k, oracleGap quarticStarExample p (x k) < 0 :=
    oracleGap_quartic_pow_lt_zero (by norm_num) (by norm_num)
  have hx₀C : x 0 ∈ C := by simp [x, C, e₀, Metric.mem_closedBall]
  have hstep : ∀ k, x (k + 1) =
      fwStep p (x k) (knownLipschitzStepsize quarticStarExample p 196 (x k)) := by
    intro k
    let s : ℝ := (97 / 98 : ℝ) ^ k
    have hs0 : 0 < s := by positivity
    have hs4 : s ≤ 4 := le_trans (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    have h4s_ne : (4 + s) ≠ 0 := by linarith
    obtain ⟨hgap_abs, hdir_sq, hstep_eq⟩ :=
      quartic_axis_pos_step_data hs0 hs4 (knownLipschitzStepsize quarticStarExample p 196 (s • e₀))
    have hlam_eq : knownLipschitzStepsize quarticStarExample p 196 (s • e₀) =
        s / (98 * (4 + s)) := by
      rw [knownLipschitzStepsize_def, hgap_abs, hdir_sq,
        show 2 * s * (4 + s) / (196 * (4 + s) ^ 2) = s / (98 * (4 + s)) by field_simp; ring]
      exact min_eq_right ((div_le_one (by positivity)).2 (by linarith))
    change ((97 / 98 : ℝ) ^ (k + 1)) • e₀ =
      fwStep p (s • e₀) (knownLipschitzStepsize quarticStarExample p 196 (s • e₀))
    rw [hstep_eq, hlam_eq]; congr 1; dsimp [s]; field_simp [h4s_ne]; ring
  have htraj : IsFWTrajectoryOn C quarticStarExample p x
      (fun k ↦ knownLipschitzStepsize quarticStarExample p 196 (x k)) :=
    isFWTrajectoryOn_iff.2 ⟨hp_oracle, hx₀C, fun k ↦
      ⟨knownLipschitzStepsize_mem_Ioc (by norm_num) (hnonstat k), hstep k⟩⟩
  have hdiam_pos : 0 < Metric.diam C :=
    diam_pos_of_oracleGap_lt_zero hcomp.isBounded hp_oracle hx₀C (hnonstat 0)
  obtain ⟨hprimal, hdual⟩ :=
    knownLipschitz_fw_complexity hcomp.isBounded hconv hL hstar htraj hnonstat
  exact ⟨C, quarticStarExample, p, x, hcomp, hconv, hL, hstar, hnotconv, htraj,
    hnonstat, by positivity, hprimal, hdual⟩

end ConvergenceRates

end Papers.arxiv_2507_17272

end

end
