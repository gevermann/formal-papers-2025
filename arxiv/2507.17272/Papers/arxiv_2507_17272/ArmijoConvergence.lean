module

public import Papers.arxiv_2507_17272.ProblemAndOracle
public import Papers.arxiv_2507_17272.StarConvexExamples

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Iteration-Complexity of Frank–Wolfe with Armijo Backtracking under Star-Convexity

This module formalizes the Armijo backtracking stepsize strategy and Subsection 5.1
(`Iteration-complexity for Armijo's stepsize`) of R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Frank–Wolfe algorithm for star-convex functions"* (`arXiv:2507.17272v1`), in Lean with standard
axioms:

1. **Armijo backtracking stepsize (`Papers.arxiv_2507_17272.armijoStepIndex`,
   `Papers.arxiv_2507_17272.armijoStepsize`)**: finite termination of backtracking at every
   non-stationary iterate (`oracleGap f p x < 0`), `(0, 1]` interval bounds, sufficient decrease
   `f (fwStep p x lam) ≤ f x - ζ * lam * |oracleGap f p x|`, and inductive feasibility of Armijo
   Frank–Wolfe trajectories (`Papers.arxiv_2507_17272.IsArmijoFWTrajectoryOn`).
2. **Warm-started trial stepsizes and printed `\gamma` counterexamples**:
   explicit polynomial counterexamples showing why the unclamped update `β ^ (ℓ_k - 1) * λ̄_k`
   can exceed `1` and leave `C` when `ℓ_k = 0`
   (`Papers.arxiv_2507_17272.exists_counterexample_warmArmijo_infeasible`), and why the printed
   Lemma 5.1 formula `\gamma_{\text{printed}}` with `β` in the denominator fails under classic
   Armijo backtracking (`Papers.arxiv_2507_17272.exists_counterexample_printed_armijo_gamma`).
3. **Stepsize lower bound (`Papers.arxiv_2507_17272.armijoStepsize_ge_mul_abs_oracleGap`)**:
   under classic Armijo backtracking (`λ̄_k = 1`), every non-stationary iterate satisfies
   `γ * |oracleGap f p x| ≤ armijoStepsize f p ζ β x` with
   `γ = min (1 / (ρ * Metric.diam C)) (2 * β * (1 - ζ) / (L * Metric.diam C ^ 2)) > 0`.
4. **`O(1 / k)` objective convergence (`Papers.arxiv_2507_17272.armijo_suboptimality_rate`)**:
   combining quadratic descent `f (x (k + 1)) ≤ f (x k) - ζ * γ * oracleGap f p (x k) ^ 2` with the
   star-convex variational inequality `f (x k) - f* ≤ |oracleGap f p (x k)|` yields
   `f (x k) - optimalValue C f ≤ 1 / ((ζ * γ) * k)` for all `k ≥ 1`, verified on a concrete
   non-convex star-convex witness (`Papers.arxiv_2507_17272.exists_nonconvex_armijo_fw_rate`)
   whose iterates remain non-stationary for all `k`.

## Main declarations

* **Armijo stepsize and trajectories**: `Papers.arxiv_2507_17272.armijoStepPred`,
  `Papers.arxiv_2507_17272.exists_armijoStepPred`,
  `Papers.arxiv_2507_17272.armijoStepIndex`,
  `Papers.arxiv_2507_17272.armijoStepIndex_spec`,
  `Papers.arxiv_2507_17272.armijoStepsize`,
  `Papers.arxiv_2507_17272.armijoStepsize_def`,
  `Papers.arxiv_2507_17272.armijoStepsize_pos`,
  `Papers.arxiv_2507_17272.armijoStepsize_le_one`,
  `Papers.arxiv_2507_17272.armijoStepsize_mem_Ioc`,
  `Papers.arxiv_2507_17272.armijoStepsize_mem_Icc`,
  `Papers.arxiv_2507_17272.apply_fwStep_armijo_le`,
  `Papers.arxiv_2507_17272.IsArmijoFWTrajectoryOn`,
  `Papers.arxiv_2507_17272.IsArmijoFWTrajectoryOn.isFWTrajectoryOn`,
  `Papers.arxiv_2507_17272.IsArmijoFWTrajectoryOn.mem_of_convex`.
* **Auxiliary constants and stepsize lower bound**: `Papers.arxiv_2507_17272.gradSupNorm`,
  `Papers.arxiv_2507_17272.norm_gradient_le_gradSupNorm`,
  `Papers.arxiv_2507_17272.gradSupNorm_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.armijoRateConst`,
  `Papers.arxiv_2507_17272.armijoRateConst_pos`,
  `Papers.arxiv_2507_17272.armijoStepsize_ge_mul_abs_oracleGap`.
* **`O(1 / k)` convergence rate and non-vacuity**:
  `Papers.arxiv_2507_17272.armijo_one_step_descent`,
  `Papers.arxiv_2507_17272.armijo_suboptimality_rate_lt`,
  `Papers.arxiv_2507_17272.armijo_suboptimality_rate`,
  `Papers.arxiv_2507_17272.exists_nonconvex_armijo_fw_rate`.
* **Counterexamples**:
  `Papers.arxiv_2507_17272.warmArmijoUnclampedTrial`,
  `Papers.arxiv_2507_17272.warmArmijoUnclampedTrial_def`,
  `Papers.arxiv_2507_17272.exists_counterexample_warmArmijo_infeasible`,
  `Papers.arxiv_2507_17272.exists_counterexample_printed_armijo_gamma`.

## Source correspondence

Read against `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`):

* `\label{ls:armijo}` and `\eqref{eq:Adapt}` (Section 5, lines 371–381 & 426):
  `Papers.arxiv_2507_17272.armijoStepPred`,
  `Papers.arxiv_2507_17272.exists_armijoStepPred`,
  `Papers.arxiv_2507_17272.armijoStepIndex`,
  `Papers.arxiv_2507_17272.armijoStepsize`,
  `Papers.arxiv_2507_17272.IsArmijoFWTrajectoryOn`,
  `Papers.arxiv_2507_17272.warmArmijoUnclampedTrial`,
  `Papers.arxiv_2507_17272.exists_counterexample_warmArmijo_infeasible`.
* `\label{Sec:IntCopArmijo}` and `\eqref{eq:gamma_def}` (Subsection 5.1, lines 431–437):
  `Papers.arxiv_2507_17272.gradSupNorm`,
  `Papers.arxiv_2507_17272.armijoRateConst`,
  `Papers.arxiv_2507_17272.armijoRateConst_pos`.
* `\label{lem:lambda_lower_bound}` (Lemma 5.1, lines 439–462):
  `Papers.arxiv_2507_17272.armijoStepsize_ge_mul_abs_oracleGap`,
  `Papers.arxiv_2507_17272.exists_counterexample_printed_armijo_gamma`.
* `\label{thm:armijo_rate}` and `\eqref{eq:rate_armijo}`–`\eqref{eq:descent_scalar}` (Theorem 5.2,
  lines 467–497): `Papers.arxiv_2507_17272.armijo_one_step_descent`,
  `Papers.arxiv_2507_17272.armijo_suboptimality_rate_lt`,
  `Papers.arxiv_2507_17272.armijo_suboptimality_rate`,
  `Papers.arxiv_2507_17272.exists_nonconvex_armijo_fw_rate`.

## Formalization Notes

Two statement discrepancies in the Armijo backtracking analysis of `0.1StarConvex10July2025.tex`
(`arXiv:2507.17272v1`) are documented with counterexamples and repaired statements:

1. **Unclamped warm-started trial stepsize `\bar\lambda_{k+1} := \beta^{\ell_k - 1}\bar\lambda_k`
   in `\label{ls:armijo}` (lines 371–379)**: when `\ell_0 = 0` and `\bar\lambda_0 = 1`, the
   unclamped update sets `\bar\lambda_1 = \beta^{-1} > 1`, so at iteration `1` the trial `\ell = 0`
   tests stepsize `\beta^{-1} > 1` and can produce an infeasible iterate `x^2 \notin \mathcal{C}`
   (`Papers.arxiv_2507_17272.exists_counterexample_warmArmijo_infeasible`). Setting
   `\bar\lambda_k = 1` (classic Armijo, noted on line 380) keeps all stepsizes in `(0, 1]`.
2. **Backtracking factor `\beta` vs. `\beta^{-1}` in Lemma 5.1 (`\label{lem:lambda_lower_bound}`,
   lines 432 and 447–461)**: for `0 < \lambda_k = \beta^{\ell_k} < 1` (`\ell_k \ge 1`), the
   previous rejected trial stepsize is `\beta^{\ell_k - 1} = \lambda_k / \beta` rather than
   `\beta \lambda_k`, so the second branch of `\gamma` in `\eqref{eq:gamma_def}` has `\beta` in
   the numerator (`2 \beta (1 - \zeta) / (L \mathrm{diam}(\mathcal{C})^2)`) rather than in
   the denominator. On `[0, 1] ⊂ ℝ` with `f(z) = 2 z^2`, `p(z) = 0`, `z = 1`, `ζ = 4 / 5`, and
   `β = 1 / 2`, classic Armijo gives `λ = 1 / 4 < 4 / 5 = \gamma_{\text{printed}} |\omega(1)|`
   (`Papers.arxiv_2507_17272.exists_counterexample_printed_armijo_gamma`), while moving `β` to
   the numerator yields the valid lower bound (`Papers.arxiv_2507_17272.armijoRateConst`,
   `Papers.arxiv_2507_17272.armijoStepsize_ge_mul_abs_oracleGap`).
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2507_17272

/-! ### Armijo backtracking stepsize and finite termination -/

section ArmijoStepsize

/-- The Armijo sufficient-decrease condition at exponent `ℓ : ℕ` for trial step `β ^ ℓ` from `x`
along `fwDirection p x`:
`f (fwStep p x (β ^ ℓ)) ≤ f x - ζ * β ^ ℓ * |oracleGap f p x|`. -/
def armijoStepPred {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) : Prop :=
  f (fwStep p x (β ^ ℓ)) ≤ f x - ζ * β ^ ℓ * |oracleGap f p x|

/-- Defining equivalence for `armijoStepPred`. -/
theorem armijoStepPred_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) :
    armijoStepPred f p ζ β x ℓ ↔
      f (fwStep p x (β ^ ℓ)) ≤ f x - ζ * β ^ ℓ * |oracleGap f p x| :=
  Iff.rfl

/-- Simp and grind characterization of `armijoStepPred`. -/
@[simp, grind =]
theorem armijoStepPred_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ℓ : ℕ} :
    armijoStepPred f p ζ β x ℓ ↔
      f (fwStep p x (β ^ ℓ)) ≤ f x - ζ * β ^ ℓ * |oracleGap f p x| :=
  Iff.rfl

/-- **Finite termination of Armijo backtracking.** When `C` is convex, `f` has an `L`-Lipschitz
gradient on `C`, `p` is a linear optimization oracle for `f` on `C`, `x ∈ C` is non-stationary
(`oracleGap f p x < 0`), `ζ ∈ (0, 1)`, and `β ∈ (0, 1)`, there exists `ℓ : ℕ` satisfying
`armijoStepPred f p ζ β x ℓ`. -/
theorem exists_armijoStepPred {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0)
    (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ℓ : ℕ, armijoStepPred f p ζ β x ℓ := by
  have habs_pos : 0 < |oracleGap f p x| := abs_pos.2 hgap.ne
  have hd_pos : 0 < ‖fwDirection p x‖ := norm_fwDirection_pos_of_oracleGap_lt_zero hgap
  have hden_pos : 0 < L * ‖fwDirection p x‖ ^ 2 := mul_pos hL.pos (sq_pos_of_pos hd_pos)
  set δ : ℝ := 2 * (1 - ζ) * |oracleGap f p x| / (L * ‖fwDirection p x‖ ^ 2)
  have hδ_pos : 0 < δ := by
    have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
    positivity
  have htend : Tendsto (fun ℓ : ℕ ↦ β ^ ℓ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  obtain ⟨ℓ, hℓ_lt⟩ := ((tendsto_order.1 htend).2 δ hδ_pos).exists
  refine ⟨ℓ, ?_⟩
  rw [armijoStepPred_iff]
  have hpow_pos : 0 < β ^ ℓ := pow_pos hβ0 ℓ
  have hpow_le_one : β ^ ℓ ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
  have hdesc := apply_fwStep_le_of_convex hC hL hp hx ⟨hpow_pos.le, hpow_le_one⟩
  have hquad_le : L / 2 * ‖fwDirection p x‖ ^ 2 * (β ^ ℓ) ^ 2 ≤
      (1 - ζ) * |oracleGap f p x| * β ^ ℓ := by
    have hmul := (le_div_iff₀ hden_pos).1 hℓ_lt.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (1 / 2 : ℝ) * β ^ ℓ)
    linarith [show β ^ ℓ * (L * ‖fwDirection p x‖ ^ 2) * (1 / 2 * β ^ ℓ) =
        L / 2 * ‖fwDirection p x‖ ^ 2 * (β ^ ℓ) ^ 2 by ring,
      show 2 * (1 - ζ) * |oracleGap f p x| * (1 / 2 * β ^ ℓ) =
        (1 - ζ) * |oracleGap f p x| * β ^ ℓ by ring]
  linarith [show ζ * β ^ ℓ * |oracleGap f p x| = ζ * |oracleGap f p x| * β ^ ℓ by ring,
    show |oracleGap f p x| * β ^ ℓ - (1 - ζ) * |oracleGap f p x| * β ^ ℓ =
      ζ * |oracleGap f p x| * β ^ ℓ by ring]

/-- Smallest backtracking exponent `ℓ_k : ℕ` satisfying `armijoStepPred f p ζ β x ℓ` (defaulting
to `0` if no such exponent exists). -/
def armijoStepIndex {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, armijoStepPred f p ζ β x ℓ then Nat.find h else 0

/-- Specification and minimality of `armijoStepIndex` at non-stationary feasible points. -/
theorem armijoStepIndex_spec {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0)
    (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    armijoStepPred f p ζ β x (armijoStepIndex f p ζ β x) ∧
      ∀ m < armijoStepIndex f p ζ β x, ¬ armijoStepPred f p ζ β x m := by
  classical
  have hex := exists_armijoStepPred hC hL hp hx hgap hζ1 hβ0 hβ1
  change armijoStepPred f p ζ β x (if h : ∃ ℓ, armijoStepPred f p ζ β x ℓ then Nat.find h else 0) ∧
    ∀ m < (if h : ∃ ℓ, armijoStepPred f p ζ β x ℓ then Nat.find h else 0),
      ¬ armijoStepPred f p ζ β x m
  simp only [hex, ↓reduceDIte]
  exact ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

/-- The classic Armijo backtracking stepsize `λ_k = β ^ ℓ_k`. -/
def armijoStepsize {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  β ^ armijoStepIndex f p ζ β x

/-- Defining formula for `armijoStepsize`. -/
theorem armijoStepsize_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    armijoStepsize f p ζ β x = β ^ armijoStepIndex f p ζ β x :=
  (rfl)

/-- Strict positivity `0 < armijoStepsize f p ζ β x` when `0 < β`. -/
theorem armijoStepsize_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ : ℝ) {β : ℝ} (hβ0 : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < armijoStepsize f p ζ β x :=
  pow_pos hβ0 _

/-- Upper bound `armijoStepsize f p ζ β x ≤ 1` when `0 ≤ β ≤ 1`. -/
theorem armijoStepsize_le_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    armijoStepsize f p ζ β x ≤ 1 :=
  pow_le_one₀ hβ0 hβ1

/-- Interval membership `armijoStepsize f p ζ β x ∈ Set.Ioc 0 1` when `0 < β ≤ 1`. -/
theorem armijoStepsize_mem_Ioc {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    armijoStepsize f p ζ β x ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨armijoStepsize_pos f p ζ hβ0 x, armijoStepsize_le_one f p ζ hβ0.le hβ1 x⟩

/-- Closed-interval membership `armijoStepsize f p ζ β x ∈ Set.Icc 0 1` when `0 < β ≤ 1`. -/
theorem armijoStepsize_mem_Icc {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    armijoStepsize f p ζ β x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (armijoStepsize_mem_Ioc f p ζ hβ0 hβ1 x)

/-- Sufficient-decrease inequality satisfied by `armijoStepsize f p ζ β x` at every non-stationary
feasible point `x ∈ C`. -/
theorem apply_fwStep_armijo_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0)
    (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    f (fwStep p x (armijoStepsize f p ζ β x)) ≤
      f x - ζ * armijoStepsize f p ζ β x * |oracleGap f p x| :=
  (armijoStepIndex_spec hC hL hp hx hgap hζ1 hβ0 hβ1).1

/-- Predicate stating that `x : ℕ → EuclideanSpace ℝ (Fin n)` is a Frank–Wolfe trajectory on `C`
with oracle `p` driven by the Armijo backtracking stepsize `armijoStepsize f p ζ β`. -/
def IsArmijoFWTrajectoryOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLinearOracleOn C f p ∧ x 0 ∈ C ∧
    ∀ k, x (k + 1) = fwStep p (x k) (armijoStepsize f p ζ β (x k))

/-- Defining equivalence for `IsArmijoFWTrajectoryOn`. -/
theorem isArmijoFWTrajectoryOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζ β : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsArmijoFWTrajectoryOn C f p ζ β x ↔
      IsLinearOracleOn C f p ∧ x 0 ∈ C ∧
        ∀ k, x (k + 1) = fwStep p (x k) (armijoStepsize f p ζ β (x k)) :=
  Iff.rfl

/-- Simp and grind characterization of `IsArmijoFWTrajectoryOn`. -/
@[simp, grind =]
theorem isArmijoFWTrajectoryOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsArmijoFWTrajectoryOn C f p ζ β x ↔
      IsLinearOracleOn C f p ∧ x 0 ∈ C ∧
        ∀ k, x (k + 1) = fwStep p (x k) (armijoStepsize f p ζ β (x k)) :=
  Iff.rfl

/-- Every Armijo trajectory with `0 < β ≤ 1` is an `IsFWTrajectoryOn` trajectory. -/
theorem IsArmijoFWTrajectoryOn.isFWTrajectoryOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (htraj : IsArmijoFWTrajectoryOn C f p ζ β x) :
    IsFWTrajectoryOn C f p x (fun k ↦ armijoStepsize f p ζ β (x k)) := by
  rw [isFWTrajectoryOn_iff]
  exact ⟨htraj.1, htraj.2.1, fun k ↦ ⟨armijoStepsize_mem_Ioc f p ζ hβ0 hβ1 (x k), htraj.2.2 k⟩⟩

/-- Inductive feasibility `x k ∈ C` of every iterate along an Armijo Frank–Wolfe trajectory on a
convex set `C`. -/
theorem IsArmijoFWTrajectoryOn.mem_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (htraj : IsArmijoFWTrajectoryOn C f p ζ β x) (k : ℕ) :
    x k ∈ C :=
  (htraj.isFWTrajectoryOn hβ0 hβ1).mem_of_convex hC k

end ArmijoStepsize

/-! ### Auxiliary constants and Armijo stepsize lower bound -/

section ArmijoLowerBound

/-- Supremum gradient norm `ρ = sup_{x ∈ C} ‖gradient f x‖` of `f` over `C`. -/
def gradSupNorm {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sSup ((fun x ↦ ‖gradient f x‖) '' C)

/-- Defining formula for `gradSupNorm`. -/
theorem gradSupNorm_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gradSupNorm C f = sSup ((fun x ↦ ‖gradient f x‖) '' C) :=
  (rfl)

/-- On a compact set `C` where `f` has an `L`-Lipschitz gradient, `‖gradient f x‖ ≤ gradSupNorm C f`
for every `x ∈ C`. -/
theorem norm_gradient_le_gradSupNorm {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcomp : IsCompact C) (hL : HasLipschitzGradOn C L f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    ‖gradient f x‖ ≤ gradSupNorm C f := by
  have hbdd : BddAbove ((fun y ↦ ‖gradient f y‖) '' C) :=
    (hcomp.image_of_continuousOn hL.continuousOn_gradient.norm).bddAbove
  exact le_csSup hbdd (mem_image_of_mem _ hx)

/-- If `C` is compact, `f` has an `L`-Lipschitz gradient on `C`, and `x ∈ C` has strictly negative
oracle gap `oracleGap f p x < 0`, then `0 < gradSupNorm C f`. -/
theorem gradSupNorm_pos_of_oracleGap_lt_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact C) (hL : HasLipschitzGradOn C L f) (hx : x ∈ C)
    (hgap : oracleGap f p x < 0) :
    0 < gradSupNorm C f :=
  (norm_gradient_pos_of_oracleGap_lt_zero hgap).trans_le
    (norm_gradient_le_gradSupNorm hcomp hL hx)

/-- The Armijo stepsize proportionality constant
`γ = min (1 / (ρ * Metric.diam C)) (2 * β * (1 - ζ) / (L * Metric.diam C ^ 2))`. -/
def armijoRateConst {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ζ β : ℝ) : ℝ :=
  min (1 / (gradSupNorm C f * Metric.diam C)) (2 * β * (1 - ζ) / (L * Metric.diam C ^ 2))

/-- Defining formula for `armijoRateConst`. -/
theorem armijoRateConst_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ζ β : ℝ) :
    armijoRateConst C L f ζ β =
      min (1 / (gradSupNorm C f * Metric.diam C)) (2 * β * (1 - ζ) / (L * Metric.diam C ^ 2)) :=
  (rfl)

/-- Strict positivity `0 < armijoRateConst C L f ζ β` whenever `C` is compact, `f` has an
`L`-Lipschitz gradient on `C`, `ζ ∈ (0, 1)`, `β ∈ (0, 1)`, and there exists a non-stationary
feasible point `x ∈ C`. -/
theorem armijoRateConst_pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hcomp : IsCompact C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hgap : oracleGap f p x < 0)
    (hζ1 : ζ < 1) (hβ0 : 0 < β) :
    0 < armijoRateConst C L f ζ β := by
  have hρ_pos : 0 < gradSupNorm C f := gradSupNorm_pos_of_oracleGap_lt_zero hcomp hL hx hgap
  have hdiam_pos : 0 < Metric.diam C := diam_pos_of_oracleGap_lt_zero hcomp.isBounded hp hx hgap
  have hL_pos : 0 < L := hL.pos
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  rw [armijoRateConst_def]
  exact lt_min (by positivity) (by positivity)

/-- **Armijo stepsize lower bound.** Under compact convex `C`, `HasLipschitzGradOn C L f`, linear
oracle `p`, `ζ ∈ (0, 1)`, and `β ∈ (0, 1)`, every non-stationary point `x ∈ C` satisfies
`armijoRateConst C L f ζ β * |oracleGap f p x| ≤ armijoStepsize f p ζ β x`. -/
theorem armijoStepsize_ge_mul_abs_oracleGap {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hcomp : IsCompact C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hp : IsLinearOracleOn C f p) (hx : x ∈ C) (hgap : oracleGap f p x < 0)
    (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    armijoRateConst C L f ζ β * |oracleGap f p x| ≤ armijoStepsize f p ζ β x := by
  have hρ_pos : 0 < gradSupNorm C f := gradSupNorm_pos_of_oracleGap_lt_zero hcomp hL hx hgap
  have hdiam_pos : 0 < Metric.diam C := diam_pos_of_oracleGap_lt_zero hcomp.isBounded hp hx hgap
  have habs_nn : 0 ≤ |oracleGap f p x| := abs_nonneg _
  cases hidx : armijoStepIndex f p ζ β x with
  | zero =>
    rw [armijoStepsize_def, hidx, pow_zero]
    have hgap_le : |oracleGap f p x| ≤ gradSupNorm C f * Metric.diam C := by
      rw [abs_oracleGap_eq_neg hp hx, oracleGap_def, ← fwDirection_def]
      calc
        -⟪gradient f x, fwDirection p x⟫_ℝ
            = ⟪gradient f x, -fwDirection p x⟫_ℝ := (inner_neg_right _ _).symm
        _ ≤ ‖gradient f x‖ * ‖-fwDirection p x‖ := real_inner_le_norm _ _
        _ = ‖gradient f x‖ * ‖fwDirection p x‖ := by rw [norm_neg]
        _ ≤ gradSupNorm C f * Metric.diam C :=
              mul_le_mul (norm_gradient_le_gradSupNorm hcomp hL hx)
                (norm_fwDirection_le_diam hcomp.isBounded hp hx) (norm_nonneg _) hρ_pos.le
    have hγ_le : armijoRateConst C L f ζ β ≤ 1 / (gradSupNorm C f * Metric.diam C) :=
      min_le_left _ _
    calc
      armijoRateConst C L f ζ β * |oracleGap f p x|
          ≤ (1 / (gradSupNorm C f * Metric.diam C)) * (gradSupNorm C f * Metric.diam C) :=
            mul_le_mul hγ_le hgap_le habs_nn (by positivity)
      _ = 1 := one_div_mul_cancel (mul_pos hρ_pos hdiam_pos).ne'
  | succ m =>
    have hspec := armijoStepIndex_spec hC hL hp hx hgap hζ1 hβ0 hβ1
    have hfail : ¬ armijoStepPred f p ζ β x m := hspec.2 m (by omega)
    rw [armijoStepPred_iff, not_le] at hfail
    have hpow_pos : 0 < β ^ m := pow_pos hβ0 m
    have hpow_le_one : β ^ m ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    have hdesc := apply_fwStep_le_of_convex hC hL hp hx ⟨hpow_pos.le, hpow_le_one⟩
    have hstrict : (1 - ζ) * |oracleGap f p x| * β ^ m <
        L / 2 * ‖fwDirection p x‖ ^ 2 * (β ^ m) ^ 2 := by
      linarith [show ζ * β ^ m * |oracleGap f p x| = ζ * |oracleGap f p x| * β ^ m by ring,
        show |oracleGap f p x| * β ^ m - (1 - ζ) * |oracleGap f p x| * β ^ m =
          ζ * |oracleGap f p x| * β ^ m by ring]
    have hdiv : (1 - ζ) * |oracleGap f p x| < L / 2 * ‖fwDirection p x‖ ^ 2 * β ^ m := by
      have hfactor : (1 - ζ) * |oracleGap f p x| * β ^ m <
          (L / 2 * ‖fwDirection p x‖ ^ 2 * β ^ m) * β ^ m := by
        linarith [show L / 2 * ‖fwDirection p x‖ ^ 2 * (β ^ m) ^ 2 =
          (L / 2 * ‖fwDirection p x‖ ^ 2 * β ^ m) * β ^ m by ring]
      exact lt_of_mul_lt_mul_right hfactor hpow_pos.le
    have hd_le : ‖fwDirection p x‖ ^ 2 ≤ Metric.diam C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_fwDirection_le_diam hcomp.isBounded hp hx) 2
    have hdiam_bound : L / 2 * ‖fwDirection p x‖ ^ 2 * β ^ m ≤
        L / 2 * Metric.diam C ^ 2 * β ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd_le (div_nonneg hL.pos.le (by norm_num))) hpow_pos.le
    have hlam_eq : armijoStepsize f p ζ β x = β * β ^ m := by
      rw [armijoStepsize_def, hidx, pow_succ']
    have hLdiam_pos : 0 < L * Metric.diam C ^ 2 := mul_pos hL.pos (sq_pos_of_pos hdiam_pos)
    have hbound : 2 * β * (1 - ζ) / (L * Metric.diam C ^ 2) * |oracleGap f p x| ≤
        armijoStepsize f p ζ β x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hLdiam_pos, hlam_eq]
      have hmul := mul_le_mul_of_nonneg_left (hdiv.le.trans hdiam_bound)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ0.le)
      linarith [show 2 * β * ((1 - ζ) * |oracleGap f p x|) =
          2 * β * (1 - ζ) * |oracleGap f p x| by ring,
        show 2 * β * (L / 2 * Metric.diam C ^ 2 * β ^ m) =
          β * β ^ m * (L * Metric.diam C ^ 2) by ring]
    have hγ_le : armijoRateConst C L f ζ β ≤ 2 * β * (1 - ζ) / (L * Metric.diam C ^ 2) :=
      min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hγ_le habs_nn).trans hbound

end ArmijoLowerBound

/-! ### Iteration-complexity theorem for Armijo stepsizes under star-convexity -/

section ArmijoConvergenceRate

/-- **One-step quadratic objective descent under Armijo backtracking.** At every non-stationary
iterate `x k`, `f (x (k + 1)) ≤ f (x k) - ζ * γ * oracleGap f p (x k) ^ 2`. -/
theorem armijo_one_step_descent {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hcomp : IsCompact C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (htraj : IsArmijoFWTrajectoryOn C f p ζ β x)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) (k : ℕ) :
    f (x (k + 1)) ≤
      f (x k) - ζ * armijoRateConst C L f ζ β * oracleGap f p (x k) ^ 2 := by
  have hxk : x k ∈ C := htraj.mem_of_convex hC hβ0 hβ1.le k
  have hstep_le := apply_fwStep_armijo_le hC hL htraj.1 hxk (hnonstat k) hζ1 hβ0 hβ1
  rw [← htraj.2.2 k] at hstep_le
  have hlam_ge := armijoStepsize_ge_mul_abs_oracleGap hcomp hC hL htraj.1 hxk (hnonstat k)
    hζ1 hβ0 hβ1
  have habs_nn : 0 ≤ |oracleGap f p (x k)| := abs_nonneg _
  have hmul : ζ * armijoRateConst C L f ζ β * |oracleGap f p (x k)| ^ 2 ≤
      ζ * armijoStepsize f p ζ β (x k) * |oracleGap f p (x k)| := by
    have h1 := mul_le_mul_of_nonneg_right hlam_ge (mul_nonneg hζ0.le habs_nn)
    linarith [show armijoRateConst C L f ζ β * |oracleGap f p (x k)| *
          (ζ * |oracleGap f p (x k)|) =
        ζ * armijoRateConst C L f ζ β * |oracleGap f p (x k)| ^ 2 by ring,
      show armijoStepsize f p ζ β (x k) * (ζ * |oracleGap f p (x k)|) =
        ζ * armijoStepsize f p ζ β (x k) * |oracleGap f p (x k)| by ring]
  rw [sq_abs] at hmul
  linarith

/-- **Strict `O(1 / k)` objective convergence rate for Frank–Wolfe with Armijo backtracking under
star-convexity.** If `f` is star-convex on compact convex `C` with `L`-Lipschitz gradient,
`ζ, β ∈ (0, 1)`, and all iterates generated by Armijo Frank–Wolfe are non-stationary, then
`f (x k) - optimalValue C f < 1 / ((ζ * armijoRateConst C L f ζ β) * k)` for all `k ≥ 1`. -/
theorem armijo_suboptimality_rate_lt {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hcomp : IsCompact C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (htraj : IsArmijoFWTrajectoryOn C f p ζ β x)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optimalValue C f < 1 / ((ζ * armijoRateConst C L f ζ β) * (k : ℝ)) := by
  set a : ℕ → ℝ := fun m ↦ f (x m) - optimalValue C f
  set γ : ℝ := armijoRateConst C L f ζ β
  have hγ_pos : 0 < γ := armijoRateConst_pos hcomp hL htraj.1
    (htraj.mem_of_convex hC hβ0 hβ1.le 0) (hnonstat 0) hζ1 hβ0
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.1
      (htraj.mem_of_convex hC hβ0 hβ1.le m)).1
  have ha_le_gap : ∀ m, a m ≤ |oracleGap f p (x m)| := fun m ↦
    (sub_optimalValue_le_abs_oracleGap hL.differentiable hstar htraj.1
      (htraj.mem_of_convex hC hβ0 hβ1.le m)).2
  have hstep : ∀ m < k, (ζ * γ) * a m ^ 2 ≤ a m - a (m + 1) := by
    intro m _
    have hdesc := armijo_one_step_descent hcomp hC hL hζ0 hζ1 hβ0 hβ1 htraj hnonstat m
    have hsq : a m ^ 2 ≤ oracleGap f p (x m) ^ 2 := by
      have h1 : a m ^ 2 ≤ |oracleGap f p (x m)| ^ 2 := pow_le_pow_left₀ (ha_nn m) (ha_le_gap m) 2
      rwa [sq_abs] at h1
    have hmul : (ζ * γ) * a m ^ 2 ≤ ζ * γ * oracleGap f p (x m) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hζ0.le hγ_pos.le)
    dsimp only [a, γ] at hmul ⊢
    linarith
  exact seq_rate_quad_descent_lt ha_nn (mul_pos hζ0 hγ_pos) hk hstep

/-- **Non-strict `O(1 / k)` objective convergence rate for Frank–Wolfe with Armijo backtracking
under star-convexity.** For every `k ≥ 1`,
`f (x k) - optimalValue C f ≤ 1 / ((ζ * armijoRateConst C L f ζ β) * k)`. -/
theorem armijo_suboptimality_rate {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {ζ β : ℝ}
    (hcomp : IsCompact C) (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f)
    (hstar : IsStarConvexFunOn C f)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (htraj : IsArmijoFWTrajectoryOn C f p ζ β x)
    (hnonstat : ∀ k, oracleGap f p (x k) < 0) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optimalValue C f ≤ 1 / ((ζ * armijoRateConst C L f ζ β) * (k : ℝ)) :=
  (armijo_suboptimality_rate_lt hcomp hC hL hstar hζ0 hζ1 hβ0 hβ1 htraj hnonstat hk).le

end ArmijoConvergenceRate

/-! ### Counterexamples and joint-hypothesis non-vacuity witness -/

section CounterexamplesAndWitnesses

/-- One-step unclamped warm-started trial stepsize `β ^ ((ℓ : ℤ) - 1) * lamBar`. -/
def warmArmijoUnclampedTrial (β lamBar : ℝ) (ℓ : ℕ) : ℝ :=
  β ^ ((ℓ : ℤ) - 1) * lamBar

/-- Defining formula for `warmArmijoUnclampedTrial`. -/
theorem warmArmijoUnclampedTrial_def (β lamBar : ℝ) (ℓ : ℕ) :
    warmArmijoUnclampedTrial β lamBar ℓ = β ^ ((ℓ : ℤ) - 1) * lamBar :=
  (rfl)

/-- **Counterexample to unclamped warm-started Armijo trial stepsizes.** On the compact convex
square `C = [0, 1]^2` with smooth polynomial objective
`f(x₁, x₂) = (x₁ - 10)^2 - (1 / 10) * x₂ + 10 * x₁ * x₂`, `β = 1 / 2`, `ζ = 1 / 10`, and
`x^0 = (0, 0)`, iteration `0` accepts `ℓ_0 = 0` (`λ_0 = 1`, `x^1 = (1, 1)`), so the unclamped
trial stepsize `β ^ (0 - 1) * 1 = 2 > 1` is accepted at iteration `1` (`ℓ_1 = 0`, `λ_1 = 2`) and
drives `x^2 = (1, -1)` outside `C`. -/
theorem exists_counterexample_warmArmijo_infeasible :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ Convex ℝ C ∧ Differentiable ℝ f ∧ IsLinearOracleOn C f p ∧
        x₀ ∈ C ∧ oracleGap f p x₀ < 0 ∧
        armijoStepPred f p (1 / 10) (1 / 2) x₀ 0 ∧
        let x₁ := fwStep p x₀ (1 / 2 ^ (0 : ℕ))
        let lamBar₁ := warmArmijoUnclampedTrial (1 / 2) 1 0
        x₁ ∈ C ∧ oracleGap f p x₁ < 0 ∧ 1 < lamBar₁ ∧
          f (fwStep p x₁ lamBar₁) ≤ f x₁ - (1 / 10) * lamBar₁ * |oracleGap f p x₁| ∧
          fwStep p x₁ lamBar₁ ∉ C := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Icc (0 : ℝ) 1}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (x.ofLp 0 - 10) ^ 2 - (1 / 10) * x.ofLp 1 + 10 * x.ofLp 0 * x.ofLp 1
  let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (if 2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1 ≤ 0 then (1 : ℝ) else 0) • e₀ +
      (if -(1 / 10 : ℝ) + 10 * x.ofLp 0 ≤ 0 then (1 : ℝ) else 0) • e₁
  have hcomp : IsCompact C := by
    have hcl0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
    have hcl1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)
    have hsub : C ⊆ Metric.closedBall 0 2 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
      exact le_of_sq_le_sq hsq zero_le_two
    exact (isCompact_closedBall 0 2).of_isClosed_subset (hcl0.inter hcl1) hsub
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁
  have hL₀ : ∀ y : EuclideanSpace ℝ (Fin 2), L₀ y = y.ofLp 0 := fun y ↦ by
    simp [L₀, e₀, EuclideanSpace.inner_single_left]
  have hL₁ : ∀ y : EuclideanSpace ℝ (Fin 2), L₁ y = y.ofLp 1 := fun y ↦ by
    simp [L₁, e₁, EuclideanSpace.inner_single_left]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt f
        ((2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1) • e₀ +
          (-(1 / 10 : ℝ) + 10 * x.ofLp 0) • e₁) x := by
    intro x
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 - 10) L₀ x := by
      convert (L₀.hasFDerivAt (x := x)).sub_const (10 : ℝ) using 1
      ext y; simp [hL₀]
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) L₁ x := by
      convert L₁.hasFDerivAt (x := x) using 1
      ext y; simp [hL₁]
    have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0 - 10) ^ 2)
        ((2 * (x.ofLp 0 - 10)) • L₀) x := by
      convert hd0.mul hd0 using 1
      · ext y; simp [sq]
      · ext w; simp; ring
    have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 10 * y.ofLp 0 * y.ofLp 1)
        ((10 * x.ofLp 1) • L₀ + (10 * x.ofLp 0) • L₁) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (10 : ℝ) * y.ofLp 0)
          ((10 : ℝ) • L₀) x := by
        convert (L₀.hasFDerivAt (x := x)).const_mul (10 : ℝ) using 1
        ext y; simp [hL₀]
      convert h0.mul hd1 using 1
      ext w
      simp [hL₀, hL₁]
      ring
    have hsub1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * y.ofLp 1)
        ((1 / 10 : ℝ) • L₁) x := by
      convert (L₁.hasFDerivAt (x := x)).const_mul (1 / 10 : ℝ) using 1
      ext y; simp [hL₁]
    have hfd := (hsq0.sub hsub1).add hprod
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfd using 1
    rw [map_add, map_smul, map_smul]
    change (2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1) • L₀ +
      (-(1 / 10 : ℝ) + 10 * x.ofLp 0) • L₁ = _
    ext w
    simp [hL₀, hL₁]
    ring
  have hp_oracle : IsLinearOracleOn C f p := by
    rw [isLinearOracleOn_iff]
    intro x _
    refine ⟨?_, fun u hu ↦ ?_⟩
    · simp only [C, p, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add, e₀, e₁]
      constructor
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · rw [(hgrad x).gradient]
      have hinner : ∀ z : EuclideanSpace ℝ (Fin 2),
          ⟪(2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1) • e₀ +
              (-(1 / 10 : ℝ) + 10 * x.ofLp 0) • e₁, z - x⟫_ℝ =
            (2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1) * (z.ofLp 0 - x.ofLp 0) +
              (-(1 / 10 : ℝ) + 10 * x.ofLp 0) * (z.ofLp 1 - x.ofLp 1) := by
        intro z
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [e₀, e₁, EuclideanSpace.inner_single_left]
      rw [hinner (p x), hinner u]
      have hp0 : (p x).ofLp 0 = if 2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1 ≤ 0 then 1 else 0 := by
        simp only [p, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
          ↓reduceIte, zero_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero]
      have hp1 : (p x).ofLp 1 = if -(1 / 10 : ℝ) + 10 * x.ofLp 0 ≤ 0 then 1 else 0 := by
        simp only [p, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
          ↓reduceIte, one_ne_zero, smul_eq_mul, mul_one, mul_zero, zero_add]
      rw [hp0, hp1]
      have hu0 := hu.1
      have hu1 := hu.2
      simp only [Set.mem_Icc] at hu0 hu1
      have hterm0 : (2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1) *
          ((if 2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1 ≤ 0 then 1 else 0) - x.ofLp 0) ≤
          (2 * (x.ofLp 0 - 10) + 10 * x.ofLp 1) * (u.ofLp 0 - x.ofLp 0) := by
        split_ifs with hle
        · exact mul_le_mul_of_nonpos_left (by linarith [hu0.2]) hle
        · push Not at hle
          exact mul_le_mul_of_nonneg_left (by linarith [hu0.1]) hle.le
      have hterm1 : (-(1 / 10 : ℝ) + 10 * x.ofLp 0) *
          ((if -(1 / 10 : ℝ) + 10 * x.ofLp 0 ≤ 0 then 1 else 0) - x.ofLp 1) ≤
          (-(1 / 10 : ℝ) + 10 * x.ofLp 0) * (u.ofLp 1 - x.ofLp 1) := by
        split_ifs with hle
        · exact mul_le_mul_of_nonpos_left (by linarith [hu1.2]) hle
        · push Not at hle
          exact mul_le_mul_of_nonneg_left (by linarith [hu1.1]) hle.le
      linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by
    simp [C]
  have hp0 : p 0 = e₀ + e₁ := by
    ext i
    fin_cases i <;> norm_num [p, e₀, e₁]
  have hgap0 : oracleGap f p 0 = -(201 / 10 : ℝ) := by
    rw [oracleGap_def, (hgrad 0).gradient, hp0, sub_zero, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
    norm_num
  have hpred0 : armijoStepPred f p (1 / 10) (1 / 2) 0 0 := by
    rw [armijoStepPred_iff, pow_zero, fwStep_apply, fwDirection_apply, hp0, sub_zero, one_smul,
      zero_add, hgap0]
    simp only [f, e₀, e₁, PiLp.zero_apply, PiLp.add_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one]
    norm_num
  have hx₁_eq : fwStep p 0 (1 / 2 ^ (0 : ℕ)) = e₀ + e₁ := by
    rw [pow_zero, div_one, fwStep_apply, fwDirection_apply, hp0, sub_zero, one_smul, zero_add]
  have hx₁_mem : e₀ + e₁ ∈ C := by
    simp [C, e₀, e₁]
  have hpx₁ : p (e₀ + e₁) = e₀ := by
    ext i
    fin_cases i <;> simp [p, e₀, e₁] <;> norm_num
  have hgap1 : oracleGap f p (e₀ + e₁) = -(99 / 10 : ℝ) := by
    rw [oracleGap_def, (hgrad (e₀ + e₁)).gradient, hpx₁,
      show e₀ - (e₀ + e₁) = -e₁ by abel, inner_add_left, inner_neg_right, inner_smul_left,
      inner_smul_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
    norm_num
  have hlamBar1 : warmArmijoUnclampedTrial (1 / 2) 1 0 = 2 := by
    rw [warmArmijoUnclampedTrial_def]
    norm_num
  have hx₂_eq : fwStep p (e₀ + e₁) 2 = e₀ - e₁ := by
    rw [fwStep_apply, fwDirection_apply, hpx₁, show e₀ - (e₀ + e₁) = -e₁ by abel]
    module
  refine ⟨C, f, p, 0, hcomp, hconv, fun z ↦ (hgrad z).differentiableAt, hp_oracle, h0_mem,
    by linarith, hpred0, ?_⟩
  dsimp only
  rw [hx₁_eq, hlamBar1]
  refine ⟨hx₁_mem, by linarith, by norm_num, ?_, ?_⟩
  · rw [hx₂_eq, hgap1]
    simp only [f, e₀, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one]
    norm_num
  · rw [hx₂_eq]
    intro hmem
    have hcoord := hmem.2.1
    simp [e₀, e₁] at hcoord
    norm_num at hcoord

/-- **Counterexample to the printed Lemma 5.1 stepsize lower-bound constant.** On `C = [0, 1]`
in `EuclideanSpace ℝ (Fin 1)` with `f(z) = 2 z^2`, linear oracle `p(z) = 0`, `L = 4`, `ζ = 4 / 5`,
`β = 1 / 2`, and `x = 1`, we have `Metric.diam C = 1`, `gradSupNorm C f = 4`, and
`oracleGap f p x = -4`, so the printed constant
`γPrinted = min (1 / (ρ * diam C)) (2 * (1 - ζ) / (β * L * diam C ^ 2)) = 1 / 5` yields
`γPrinted * |oracleGap f p x| = 4 / 5`, whereas classic Armijo backtracking rejects `ℓ = 0, 1`
and accepts `ℓ = 2` (`armijoStepsize f p (4 / 5) (1 / 2) x = 1 / 4 < 4 / 5`). -/
theorem exists_counterexample_printed_armijo_gamma :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 1)),
      IsCompact C ∧ Convex ℝ C ∧ HasLipschitzGradOn C 4 f ∧
        IsStarConvexFunOn C f ∧ IsLinearOracleOn C f p ∧
        x ∈ C ∧ oracleGap f p x < 0 ∧
        let γPrinted := min (1 / (gradSupNorm C f * Metric.diam C))
          (2 * (1 - (4 / 5 : ℝ)) / ((1 / 2 : ℝ) * 4 * Metric.diam C ^ 2))
        armijoStepsize f p (4 / 5) (1 / 2) x < γPrinted * |oracleGap f p x| := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {z | z.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 2 * (z.ofLp 0) ^ 2
  let p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hcomp : IsCompact C := by
    have hcl : IsClosed C := isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
    have hsub : C ⊆ Metric.closedBall 0 1 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [hz.1, hz.2]
      exact le_of_sq_le_sq hsq zero_le_one
    exact (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
  have hconv : Convex ℝ C := by
    intro y hy z hz a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hy hz ⊢
    exact ⟨by nlinarith [hy.1, hz.1], by nlinarith [hy.2, hz.2]⟩
  let L₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀
  have hL₀ : ∀ y : EuclideanSpace ℝ (Fin 1), L₀ y = y.ofLp 0 := fun y ↦ by
    simp [L₀, e₀, EuclideanSpace.inner_single_left]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), HasGradientAt f ((4 * z.ofLp 0) • e₀) z := by
    intro z
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) L₀ z := by
      convert L₀.hasFDerivAt (x := z) using 1
      ext y; simp [hL₀]
    have hfd : HasFDerivAt f ((4 * z.ofLp 0) • L₀) z := by
      convert (hd0.mul hd0).const_mul (2 : ℝ) using 1
      · ext y; simp [f, sq]
      · ext w; simp [hL₀]; ring
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hfd
  have hL : HasLipschitzGradOn C 4 f := by
    rw [hasLipschitzGradOn_iff]
    refine ⟨by norm_num, fun z ↦ (hgrad z).differentiableAt, fun y _ z _ ↦ ?_⟩
    rw [(hgrad y).gradient, (hgrad z).gradient, ← sub_smul, norm_smul, Real.norm_eq_abs,
      he₀_norm, mul_one]
    have hdiff : ‖y - z‖ = |y.ofLp 0 - z.ofLp 0| := by
      have hsq : ‖y - z‖ ^ 2 = |y.ofLp 0 - z.ofLp 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg _))
        (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    rw [hdiff, show (4 : ℝ) * y.ofLp 0 - 4 * z.ofLp 0 = 4 * (y.ofLp 0 - z.ofLp 0) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C]
  have hstar : IsStarConvexFunOn C f := by
    refine isStarConvexFunOn_of_strict_min hconv h0_mem (fun z _ hz ↦ ?_)
      fun z _ lam hlam ↦ ?_
    · have hz0 : z.ofLp 0 ≠ 0 := by
        intro h0
        apply hz
        ext i
        fin_cases i
        simpa using h0
      have hsq_pos : 0 < (z.ofLp 0) ^ 2 := sq_pos_iff.mpr hz0
      dsimp only [f]
      simp only [PiLp.zero_apply]
      nlinarith
    · rw [smul_zero, zero_add]
      simp only [f, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (1 - lam) ^ 2 ≤ 1 - lam := by nlinarith [hlam.1, hlam.2]
      nlinarith [sq_nonneg (z.ofLp 0)]
  have hp_oracle : IsLinearOracleOn C f p := by
    rw [isLinearOracleOn_iff]
    intro z hz
    refine ⟨h0_mem, fun u hu ↦ ?_⟩
    rw [(hgrad z).gradient]
    have hinner : ∀ w : EuclideanSpace ℝ (Fin 1),
        ⟪(4 * z.ofLp 0) • e₀, w - z⟫_ℝ = 4 * z.ofLp 0 * (w.ofLp 0 - z.ofLp 0) := by
      intro w
      rw [inner_smul_left]
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [hinner (p z), hinner u]
    simp only [p, PiLp.zero_apply]
    have hz0 : 0 ≤ z.ofLp 0 := hz.1
    have hu0 : 0 ≤ u.ofLp 0 := hu.1
    nlinarith
  have he₀_mem : e₀ ∈ C := by simp [C, e₀]
  have hgap : oracleGap f p e₀ = -4 := by
    rw [oracleGap_def, (hgrad e₀).gradient, inner_smul_left]
    simp [p, e₀]
  have hdiam : Metric.diam C = 1 := by
    have hdiam_le : Metric.diam C ≤ 1 := by
      refine Metric.diam_le_of_forall_dist_le zero_le_one fun y hy z hz ↦ ?_
      rw [dist_eq_norm]
      have hsq : ‖y - z‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [hy.1, hy.2, hz.1, hz.2]
      exact le_of_sq_le_sq hsq zero_le_one
    have hdiam_ge : 1 ≤ Metric.diam C := by
      have hdist := Metric.dist_le_diam_of_mem hcomp.isBounded he₀_mem h0_mem
      rwa [dist_zero_right, he₀_norm] at hdist
    exact le_antisymm hdiam_le hdiam_ge
  have hρ : gradSupNorm C f = 4 := by
    rw [gradSupNorm_def]
    have hbdd : BddAbove ((fun z ↦ ‖gradient f z‖) '' C) :=
      (hcomp.image_of_continuousOn hL.continuousOn_gradient.norm).bddAbove
    have hmem4 : (4 : ℝ) ∈ (fun z ↦ ‖gradient f z‖) '' C := by
      refine ⟨e₀, he₀_mem, ?_⟩
      dsimp only
      rw [(hgrad e₀).gradient, norm_smul, Real.norm_eq_abs, he₀_norm]
      simp [e₀]
    have hle4 : ∀ r ∈ (fun z ↦ ‖gradient f z‖) '' C, r ≤ 4 := by
      rintro r ⟨z, hz, rfl⟩
      dsimp only
      rw [(hgrad z).gradient, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
        abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.2]
    exact le_antisymm (csSup_le ⟨4, hmem4⟩ hle4) (le_csSup hbdd hmem4)
  have hpred_iff : ∀ ℓ : ℕ, armijoStepPred f p (4 / 5) (1 / 2) e₀ ℓ ↔
      2 * (1 - (1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ 2 - (16 / 5 : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
    intro ℓ
    rw [armijoStepPred_iff, fwStep_apply, fwDirection_apply, hgap]
    have hpt : e₀ + (1 / 2 : ℝ) ^ ℓ • (p e₀ - e₀) = (1 - (1 / 2 : ℝ) ^ ℓ) • e₀ := by
      simp [p]
      module
    rw [hpt]
    have hf_pt : f ((1 - (1 / 2 : ℝ) ^ ℓ) • e₀) = 2 * (1 - (1 / 2 : ℝ) ^ ℓ) ^ 2 := by
      simp [f, e₀]
    have hf_e₀ : f e₀ = 2 := by simp [f, e₀]
    rw [hf_pt, hf_e₀]
    norm_num
    constructor <;> intro h <;> linarith
  have hnot0 : ¬ armijoStepPred f p (4 / 5) (1 / 2) e₀ 0 := by
    rw [hpred_iff]
    norm_num
  have hnot1 : ¬ armijoStepPred f p (4 / 5) (1 / 2) e₀ 1 := by
    rw [hpred_iff]
    norm_num
  have hyes2 : armijoStepPred f p (4 / 5) (1 / 2) e₀ 2 := by
    rw [hpred_iff]
    norm_num
  have hspec := armijoStepIndex_spec hconv hL hp_oracle he₀_mem (by linarith)
    (ζ := 4 / 5) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hidx0 : armijoStepIndex f p (4 / 5) (1 / 2) e₀ ≠ 0 := by
    intro h0
    have h1 := hspec.1
    rw [h0] at h1
    exact hnot0 h1
  have hidx1 : armijoStepIndex f p (4 / 5) (1 / 2) e₀ ≠ 1 := by
    intro h1
    have h2 := hspec.1
    rw [h1] at h2
    exact hnot1 h2
  have hidx2 : armijoStepIndex f p (4 / 5) (1 / 2) e₀ ≤ 2 :=
    Nat.not_lt.mp fun hgt ↦ hspec.2 2 hgt hyes2
  have hidx : armijoStepIndex f p (4 / 5) (1 / 2) e₀ = 2 := by omega
  have hlam : armijoStepsize f p (4 / 5) (1 / 2) e₀ = 1 / 4 := by
    rw [armijoStepsize_def, hidx]
    norm_num
  refine ⟨C, f, p, e₀, hcomp, hconv, hL, hstar, hp_oracle, he₀_mem, by linarith, ?_⟩
  dsimp only
  rw [hρ, hdiam, hgap, hlam]
  norm_num

private lemma quarticStarExample_smul_e0 (s : ℝ) :
    quarticStarExample (s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) = s ^ 2 := by
  simp [quarticStarExample_def]

private lemma quarticStarExample_axis_oracle
    {p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsLinearOracleOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
      quarticStarExample p)
    {s : ℝ} (hs_ne : s ≠ 0) (hs_le : |s| ≤ 4) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let c : ℝ := if 0 < s then -4 else 4
    s • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ∧
      p (s • e₀) = c • e₀ ∧
      oracleGap quarticStarExample p (s • e₀) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let c : ℝ := if 0 < s then -4 else 4
  let z : EuclideanSpace ℝ (Fin 2) := s • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact hs_le
  have hc_mem : c • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    dsimp [c]
    split_ifs <;> norm_num
  have hz0 : z.ofLp 0 = s := by simp [z, e₀]
  have hz1 : z.ofLp 1 = 0 := by simp [z, e₀]
  have hgrad : gradient quarticStarExample z = (2 * s) • e₀ := by
    rw [gradient_quarticStarExample, hz0, hz1]
    simp [e₀]
  have hinner : ∀ w : EuclideanSpace ℝ (Fin 2),
      ⟪gradient quarticStarExample z, w - z⟫_ℝ = 2 * s * (w.ofLp 0 - s) := by
    intro w
    rw [hgrad, inner_smul_left]
    simp [e₀, EuclideanSpace.inner_single_left, hz0]
  have hc0 : (c • e₀).ofLp 0 = c := by simp [e₀]
  have hpz : p z = c • e₀ := by
    let y : EuclideanSpace ℝ (Fin 2) := p z
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := hp.mem hz_mem
    have hy_min := hp.inner_le hz_mem hc_mem
    rw [hinner y, hinner (c • e₀), hc0] at hy_min
    have hy_sq : (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 ≤ 16 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy_mem
      have h1 : ‖y‖ ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy_mem 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      linarith
    by_cases hs_pos : 0 < s
    · have hc_eq : c = -4 := ite_eq_left_iff.mpr fun h ↦ False.elim (h hs_pos)
      rw [hc_eq] at hy_min
      have hy0_le : y.ofLp 0 ≤ -4 := by nlinarith
      have hy0_eq : y.ofLp 0 = -4 := by nlinarith [sq_nonneg (y.ofLp 1)]
      have hy1_eq : y.ofLp 1 = 0 := by nlinarith
      ext i
      fin_cases i <;> simp [y, e₀, hc_eq, hy0_eq, hy1_eq]
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_ne
      have hc_eq : c = 4 := ite_eq_right_iff.mpr fun h ↦ False.elim (hs_pos h)
      rw [hc_eq] at hy_min
      have hy0_ge : 4 ≤ y.ofLp 0 := by nlinarith
      have hy0_eq : y.ofLp 0 = 4 := by nlinarith [sq_nonneg (y.ofLp 1)]
      have hy1_eq : y.ofLp 1 = 0 := by nlinarith
      ext i
      fin_cases i <;> simp [y, e₀, hc_eq, hy0_eq, hy1_eq]
  have hgap : oracleGap quarticStarExample p z < 0 := by
    rw [oracleGap_def, hpz, hinner (c • e₀), hc0]
    dsimp [c]
    split_ifs with hs_pos
    · nlinarith
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_ne
      nlinarith
  exact ⟨hz_mem, hpz, hgap⟩

/-- **Joint intended-domain non-vacuity witness for Armijo Frank–Wolfe under star-convexity.**
On the compact convex disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4`, the
non-convex star-convex quartic `quarticStarExample` (`f(s, t) = s^2 t^2 + s^2 + t^2`) with
`L = 196`, `ζ = 1 / 2`, and `β = 1 / 2` admits a concrete canonical-oracle trajectory starting at
`x₀ = (√2, 0)` whose iterates remain in `(ℚ + ℚ √2) • e₀ \ {0}` (hence non-stationary for all
`k : ℕ`) and satisfy every hypothesis and the `O(1 / k)` rate bound of `armijo_suboptimality_rate`
for all `k ≥ 1`. -/
theorem exists_nonconvex_armijo_fw_rate :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ Convex ℝ C ∧ HasLipschitzGradOn C 196 f ∧
        IsStarConvexFunOn C f ∧ ¬ ConvexOn ℝ C f ∧
        IsArmijoFWTrajectoryOn C f p (1 / 2) (1 / 2) x ∧
        (∀ k, oracleGap f p (x k) < 0) ∧
        0 < (1 / 2) * armijoRateConst C 196 f (1 / 2) (1 / 2) ∧
        ∀ k, 1 ≤ k →
          f (x k) - optimalValue C f ≤
            1 / (((1 / 2) * armijoRateConst C 196 f (1 / 2) (1 / 2)) * (k : ℝ)) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    canonicalLinearOracle C quarticStarExample
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2) • e₀
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.recOn k x₀ fun _ xk ↦
      fwStep p xk (armijoStepsize quarticStarExample p (1 / 2) (1 / 2) xk)
  have hcomp : IsCompact C := isCompact_closedBall 0 4
  have hconv : Convex ℝ C := convex_closedBall 0 4
  have hL : HasLipschitzGradOn C 196 quarticStarExample := by
    have hL0 := hasLipschitzGradOn_quarticStarExample_of_norm_le (C := C) (R := 4)
      (by norm_num) fun z hz ↦ by simpa [C, Metric.mem_closedBall, dist_zero_right] using hz
    convert hL0 using 1
    norm_num
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := Metric.mem_closedBall_self (by norm_num)
  have hstar : IsStarConvexFunOn C quarticStarExample :=
    isStarConvexFunOn_quarticStarExample_of_convex hconv h0C
  let q₁ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (3 : ℝ)
  let q₂ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (3 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hp1C : q₁ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖q₁‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [q₁]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hp2C : q₂ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖q₂‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [q₂]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hnotconv : ¬ ConvexOn ℝ C quarticStarExample :=
    not_convexOn_quarticStarExample_of_pts hp1C hp2C
  have hp_oracle : IsLinearOracleOn C quarticStarExample p :=
    isLinearOracleOn_canonicalLinearOracle hcomp ⟨0, h0C⟩ quarticStarExample
  have hx₀C : x₀ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [he₀_norm, mul_one, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hsq : Real.sqrt 2 ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have htraj : IsArmijoFWTrajectoryOn C quarticStarExample p (1 / 2) (1 / 2) x :=
    ⟨hp_oracle, hx₀C, fun _ ↦ rfl⟩
  have hinv : ∀ k : ℕ, ∃ a b : ℚ, b ≠ 0 ∧
      x k = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) • e₀ ∧
      ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 ≤ 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 1, one_ne_zero, ?_, ?_⟩
      · simp [x, x₀]
      · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    | succ k ih =>
      rcases ih with ⟨a, b, hb, hxk, hs_sq⟩
      set s : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2
      have hirr : Irrational s := (irrational_sqrt_two.ratCast_mul hb).ratCast_add a
      have hs_ne : s ≠ 0 := hirr.ne_zero
      have hs_le : |s| ≤ 4 :=
        abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by norm_num))
      obtain ⟨hxk_mem, hpxk, hgapk⟩ := quarticStarExample_axis_oracle hp_oracle hs_ne hs_le
      rw [← hxk] at hxk_mem hpxk hgapk
      set ℓ : ℕ := armijoStepIndex quarticStarExample p (1 / 2) (1 / 2) (x k)
      have hℓ_ne : ℓ ≠ 0 := by
        intro hℓ0
        have hstep := apply_fwStep_armijo_le hconv hL hp_oracle hxk_mem hgapk
          (ζ := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        have hlam1 : armijoStepsize quarticStarExample p (1 / 2) (1 / 2) (x k) = 1 := by
          rw [armijoStepsize_def]
          change (1 / 2 : ℝ) ^ ℓ = 1
          rw [hℓ0, pow_zero]
        have hfw1 : fwStep p (x k) 1 = p (x k) := by
          rw [fwStep_eq_combo]
          simp
        rw [hlam1, hfw1] at hstep
        have hnn : 0 ≤ (1 / 2 : ℝ) * 1 * |oracleGap quarticStarExample p (x k)| := by
          positivity
        have hle_xk : quarticStarExample (p (x k)) ≤ quarticStarExample (x k) := by linarith
        have hpxk_val : quarticStarExample (p (x k)) = 16 := by
          rw [hpxk, quarticStarExample_smul_e0]
          split_ifs <;> norm_num
        have hxk_val : quarticStarExample (x k) = s ^ 2 := by
          rw [hxk, quarticStarExample_smul_e0]
        linarith
      let q : ℚ := (1 / 2 : ℚ) ^ ℓ
      have hq_lt : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hℓ_ne
      have h1q_ne : (1 - q : ℚ) ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
      let c : ℚ := if 0 < s then -4 else 4
      have hc_real : (c : ℝ) = if 0 < s then (-4 : ℝ) else 4 := by
        dsimp [c]
        split_ifs <;> norm_num
      have hx_succ : x (k + 1) =
          fwStep p (x k) (armijoStepsize quarticStarExample p (1 / 2) (1 / 2) (x k)) := rfl
      have hlam_eq : armijoStepsize quarticStarExample p (1 / 2) (1 / 2) (x k) = (q : ℝ) := by
        rw [armijoStepsize_def]
        change (1 / 2 : ℝ) ^ ℓ = ((1 / 2 : ℚ) ^ ℓ : ℚ)
        push_cast
        rfl
      have hx_succ_eq : x (k + 1) =
          ((((1 - q) * a + q * c : ℚ) : ℝ) +
            (((1 - q) * b : ℚ) : ℝ) * Real.sqrt 2) • e₀ := by
        rw [hx_succ, hlam_eq, fwStep_eq_combo, hpxk, hxk, ← hc_real, smul_smul, smul_smul,
          ← add_smul]
        congr 1
        push_cast
        dsimp [s]
        ring
      refine ⟨(1 - q) * a + q * c, (1 - q) * b, mul_ne_zero h1q_ne hb, hx_succ_eq, ?_⟩
      have hstep := apply_fwStep_armijo_le hconv hL hp_oracle hxk_mem hgapk
        (ζ := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [← hx_succ] at hstep
      have hlam_pos : 0 < armijoStepsize quarticStarExample p (1 / 2) (1 / 2) (x k) :=
        armijoStepsize_pos _ _ _ (by norm_num) _
      have hnn : 0 ≤ (1 / 2 : ℝ) *
          armijoStepsize quarticStarExample p (1 / 2) (1 / 2) (x k) *
          |oracleGap quarticStarExample p (x k)| := by positivity
      have hle_xk : quarticStarExample (x (k + 1)) ≤ quarticStarExample (x k) := by linarith
      have hxk_val : quarticStarExample (x k) = s ^ 2 := by
        rw [hxk, quarticStarExample_smul_e0]
      rw [hx_succ_eq, quarticStarExample_smul_e0] at hle_xk
      linarith
  have hnonstat : ∀ k, oracleGap quarticStarExample p (x k) < 0 := by
    intro k
    rcases hinv k with ⟨a, b, hb, hxk, hs_sq⟩
    set s : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2
    have hs_ne : s ≠ 0 := ((irrational_sqrt_two.ratCast_mul hb).ratCast_add a).ne_zero
    have hs_le : |s| ≤ 4 :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by norm_num))
    have hgap := (quarticStarExample_axis_oracle hp_oracle hs_ne hs_le).2.2
    rwa [← hxk] at hgap
  have hrate_pos : 0 < (1 / 2) * armijoRateConst C 196 quarticStarExample (1 / 2) (1 / 2) :=
    mul_pos (by norm_num) (armijoRateConst_pos hcomp hL hp_oracle hx₀C (hnonstat 0)
      (by norm_num) (by norm_num))
  have h_rate : ∀ k, 1 ≤ k →
      quarticStarExample (x k) - optimalValue C quarticStarExample ≤
        1 / (((1 / 2) * armijoRateConst C 196 quarticStarExample (1 / 2) (1 / 2)) * (k : ℝ)) :=
    fun k hk ↦ armijo_suboptimality_rate hcomp hconv hL hstar (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) htraj hnonstat hk
  exact ⟨C, quarticStarExample, p, x, hcomp, hconv, hL, hstar, hnotconv, htraj,
    hnonstat, hrate_pos, h_rate⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2507_17272

end

end
