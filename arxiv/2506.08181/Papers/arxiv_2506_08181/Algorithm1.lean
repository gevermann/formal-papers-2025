module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.TaylorResiduals
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Multiobjective Cubic Regularization Method (Algorithm 1) and Well-Definedness

This module formalizes the Multiobjective Cubic Regularization Method (Algorithm 1), its inner
termination and full outer-loop well-definedness, regularization parameter bounds, and function
and gradient evaluation complexity from Section 3 of `arXiv:2506.08181v1` over
`EuclideanSpace ℝ (Fin n)`, proved under standard Lean axioms:

- **Algorithm 1 configuration and execution traces (`MCRMConfig`, `MCRMTrace`)**: canonical
  formulation of Step 0 (`x₀`, `x₁`, `σ₁ > 0`, `θ ≥ 0`, `α > 1`, `κGBar ≥ 0`, `κHBar ≥ 0`), Step 1
  (`α^(i-1) * σ_t ≥ σ₁`), Step 1.1 (`IsValidInnerStep` derivative residual bounds), Step 1.2
  (`IsApproxKKTPair` subproblem conditions), Step 1.3 (`IsLineSearchAccepted` nonmonotone cubic
  decrease and minimality of the accepted inner index `iAcc t`), and Step 2 updates
  (`x (t + 1)`, `lam (t + 1)`, `σ (t + 1) = α^(iAcc t - 1) * σ t`).
- **Inner termination and full outer-loop well-definedness**: proof
  `isLineSearchAccepted_of_gt_threshold` and `exists_innerStep_acceptance` that the inner loop
  terminates finitely once `α^i * σ_t > σ_max`, full trace construction
  `exists_mcrmTrace_of_step11` from any Step 1.1 derivative approximation rule via minimal-index
  search, and unconditional existence `exists_mcrmTrace_exact` (`Nonempty (MCRMTrace F cfg)`) under
  `HasLipschitzHessian`.
- **Uniform regularization bounds and evaluation complexity**: lower and upper bounds
  `sigma_ge_sigma1` and `sigma_le_sigmaMax` (`σ₁ ≤ σ_t ≤ σ_max`), single-step logarithmic identity
  `innerCount_eq_logb`, and cumulative evaluation bound `evalCount_le_logb`.

## Main declarations

- `Papers.arxiv_2506_08181.MCRMConfig`, `Papers.arxiv_2506_08181.sigmaMax`,
  `Papers.arxiv_2506_08181.IsValidInnerStep`, `Papers.arxiv_2506_08181.IsLineSearchAccepted`,
  `Papers.arxiv_2506_08181.MCRMTrace`
- `Papers.arxiv_2506_08181.isLineSearchAccepted_of_gt_threshold`,
  `Papers.arxiv_2506_08181.exists_innerStep_acceptance`,
  `Papers.arxiv_2506_08181.exists_mcrmTrace_of_step11`,
  `Papers.arxiv_2506_08181.exists_mcrmTrace_exact`
- `Papers.arxiv_2506_08181.sigma_ge_sigma1`, `Papers.arxiv_2506_08181.sigma_le_sigmaMax`,
  `Papers.arxiv_2506_08181.innerCount_eq_logb`, `Papers.arxiv_2506_08181.evalCount_le_logb`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`, Section 3,
lines 488–605):
- Algorithm 1 (`\label{sec:MCRM}`, lines 494–537) and Remark 3.1 (lines 539–552):
  `MCRMConfig`, `IsValidInnerStep`, `IsLineSearchAccepted`, `MCRMTrace`.
- Lemma 3.2 (`\label{lem:3.1}`, lines 560–605):
  `sigmaMax`, `isLineSearchAccepted_of_gt_threshold`, `exists_innerStep_acceptance`,
  `exists_mcrmTrace_of_step11`, `exists_mcrmTrace_exact`, `sigma_ge_sigma1`, `sigma_le_sigmaMax`,
  `innerCount_eq_logb`, `evalCount_le_logb` (where `\label{eq:3.8}` has a minor typographical
  missing closing parenthesis inside `\log_\alpha(2(L + 3\alpha(2\bar\kappa_G + \bar\kappa_H)) +
  \sigma_1)` and denotes `\log_\alpha(\sigma_{\max})` as derived from `\sigma_{T+1} \le
  \sigma_{\max}` on lines 603–605).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient

section AlgorithmSpecAndConstants

/-- Initial data and algorithmic parameters for the Multiobjective Cubic Regularization Method
(Algorithm 1): initial points `x₀, x₁ ∈ ℝ^n`, initial regularization parameter `σ₁ > 0`,
approximate-KKT tolerance `θ ≥ 0`, geometric step factor `α > 1`, and derivative-residual constants
`κGBar, κHBar ≥ 0`. -/
structure MCRMConfig (n m : ℕ) where
  /-- Auxiliary initial point `x₀ ∈ ℝ^n`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Starting iterate `x₁ ∈ ℝ^n`. -/
  x₁ : EuclideanSpace ℝ (Fin n)
  /-- Initial cubic regularization parameter `σ₁`. -/
  σ₁ : ℝ
  /-- Relative stationarity tolerance `θ` for the cubic subproblem. -/
  θ : ℝ
  /-- Geometric scaling factor `α` for the inner line search. -/
  α : ℝ
  /-- Gradient approximation error constant `κ̄_G`. -/
  κGBar : ℝ
  /-- Hessian approximation error constant `κ̄_H`. -/
  κHBar : ℝ
  /-- Strict positivity `0 < σ₁`. -/
  hσ₁ : 0 < σ₁
  /-- Nonnegativity `0 ≤ θ`. -/
  hθ : 0 ≤ θ
  /-- Strict growth condition `1 < α`. -/
  hα : 1 < α
  /-- Nonnegativity `0 ≤ κGBar`. -/
  hκG : 0 ≤ κGBar
  /-- Nonnegativity `0 ≤ κHBar`. -/
  hκH : 0 ≤ κHBar

/-- Uniform regularization upper bound
`σ_max := σ₁ + 2 * (L + 3 * α * (2 * κGBar + κHBar))`. -/
noncomputable def sigmaMax {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) : ℝ :=
  cfg.σ₁ + 2 * (L + 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar))

/-- Definitional unfolding of `sigmaMax`. -/
theorem sigmaMax_def {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    sigmaMax cfg L = cfg.σ₁ + 2 * (L + 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar)) := by
  rfl

/-- Evaluation formula for `sigmaMax`. -/
@[simp, grind =]
theorem sigmaMax_apply {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    sigmaMax cfg L = cfg.σ₁ + 2 * (L + 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar)) := by
  rfl

/-- Lower bound `cfg.σ₁ ≤ sigmaMax cfg L` whenever `0 ≤ L`. -/
theorem sigma1_le_sigmaMax {n m : ℕ} (cfg : MCRMConfig n m) {L : ℝ} (hL : 0 ≤ L) :
    cfg.σ₁ ≤ sigmaMax cfg L := by
  rw [sigmaMax_apply]
  have h1 : 0 ≤ 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar) := by
    have := cfg.hα
    have := cfg.hκG
    have := cfg.hκH
    positivity
  linarith

/-- Strict positivity `0 < sigmaMax cfg L` whenever `0 ≤ L`. -/
theorem sigmaMax_pos {n m : ℕ} (cfg : MCRMConfig n m) {L : ℝ} (hL : 0 ≤ L) :
    0 < sigmaMax cfg L :=
  cfg.hσ₁.trans_le (sigma1_le_sigmaMax cfg hL)

/-- Predicate that `(g, H, x_cand, lam_cand)` is a valid inner-loop candidate at outer state
`(x_prev, x_curr, σ_curr)` and inner index `i`: `σ₁ ≤ α^(i-1) * σ_curr`, derivative residuals
satisfy the Step 1.1 bounds, and `(x_cand, lam_cand)` is an `IsApproxKKTPair` at regularization
`α^i * σ_curr` and tolerance `θ`. -/
def IsValidInnerStep {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (cfg : MCRMConfig n m)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) (σ_curr : ℝ) (i : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x_cand : EuclideanSpace ℝ (Fin n)) (lam_cand : Fin m → ℝ) : Prop :=
  cfg.σ₁ ≤ cfg.α ^ ((i : ℤ) - 1) * σ_curr ∧
    (∀ j : Fin m,
      ‖gradResidual F g x_curr j‖ ≤ cfg.κGBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2) ∧
    (∀ j : Fin m,
      ‖hessResidual F H x_curr j‖ ≤ cfg.κHBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖) ∧
    IsApproxKKTPair g H x_curr (cfg.α ^ i * σ_curr) cfg.θ x_cand lam_cand

/-- Definitional unfolding of `IsValidInnerStep`. -/
theorem isValidInnerStep_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (cfg : MCRMConfig n m)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) (σ_curr : ℝ) (i : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x_cand : EuclideanSpace ℝ (Fin n)) (lam_cand : Fin m → ℝ) :
    IsValidInnerStep F cfg x_prev x_curr σ_curr i g H x_cand lam_cand =
      (cfg.σ₁ ≤ cfg.α ^ ((i : ℤ) - 1) * σ_curr ∧
        (∀ j : Fin m,
          ‖gradResidual F g x_curr j‖ ≤
            cfg.κGBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2) ∧
        (∀ j : Fin m,
          ‖hessResidual F H x_curr j‖ ≤
            cfg.κHBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖) ∧
        IsApproxKKTPair g H x_curr (cfg.α ^ i * σ_curr) cfg.θ x_cand lam_cand) := by
  rfl

/-- Logical characterization of `IsValidInnerStep`. -/
@[simp, grind =]
theorem isValidInnerStep_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} {σ_curr : ℝ} {i : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x_cand : EuclideanSpace ℝ (Fin n)} {lam_cand : Fin m → ℝ} :
    IsValidInnerStep F cfg x_prev x_curr σ_curr i g H x_cand lam_cand ↔
      cfg.σ₁ ≤ cfg.α ^ ((i : ℤ) - 1) * σ_curr ∧
        (∀ j : Fin m,
          ‖gradResidual F g x_curr j‖ ≤
            cfg.κGBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2) ∧
        (∀ j : Fin m,
          ‖hessResidual F H x_curr j‖ ≤
            cfg.κHBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖) ∧
        IsApproxKKTPair g H x_curr (cfg.α ^ i * σ_curr) cfg.θ x_cand lam_cand := by
  rfl

/-- Nonmonotone cubic line-search acceptance condition for candidate `x_cand` at `(x_prev, x_curr,
σ_curr)` and inner index `i`: for every `j`,
`F x_curr j - F x_cand j ≥ (α^i * σ_curr / 12) * ‖x_cand - x_curr‖ ^ 3 -`
`(σ_curr / 12) * ‖x_curr - x_prev‖ ^ 3`. -/
def IsLineSearchAccepted {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (α : ℝ) (x_prev x_curr x_cand : EuclideanSpace ℝ (Fin n)) (σ_curr : ℝ) (i : ℕ) : Prop :=
  ∀ j : Fin m,
    (α ^ i * σ_curr / 12 : ℝ) * ‖x_cand - x_curr‖ ^ 3 -
        (σ_curr / 12 : ℝ) * ‖x_curr - x_prev‖ ^ 3 ≤
      F x_curr j - F x_cand j

/-- Definitional unfolding of `IsLineSearchAccepted`. -/
theorem isLineSearchAccepted_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (α : ℝ) (x_prev x_curr x_cand : EuclideanSpace ℝ (Fin n)) (σ_curr : ℝ) (i : ℕ) :
    IsLineSearchAccepted F α x_prev x_curr x_cand σ_curr i =
      (∀ j : Fin m,
        (α ^ i * σ_curr / 12 : ℝ) * ‖x_cand - x_curr‖ ^ 3 -
            (σ_curr / 12 : ℝ) * ‖x_curr - x_prev‖ ^ 3 ≤
          F x_curr j - F x_cand j) := by
  rfl

/-- Logical characterization of `IsLineSearchAccepted`. -/
@[simp, grind =]
theorem isLineSearchAccepted_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {α : ℝ} {x_prev x_curr x_cand : EuclideanSpace ℝ (Fin n)} {σ_curr : ℝ} {i : ℕ} :
    IsLineSearchAccepted F α x_prev x_curr x_cand σ_curr i ↔
      ∀ j : Fin m,
        (α ^ i * σ_curr / 12 : ℝ) * ‖x_cand - x_curr‖ ^ 3 -
            (σ_curr / 12 : ℝ) * ‖x_curr - x_prev‖ ^ 3 ≤
          F x_curr j - F x_cand j := by
  rfl

/-- Complete execution trace of Algorithm 1 (M-CRM) for objective `F` and configuration `cfg`:
records outer sequences `x`, `lam`, `σ`, accepted inner indices `iAcc`, and inner trial candidates
`(gTrial, hTrial, xTrial, lamTrial)` satisfying Steps 0–2 at every outer iteration `t ≥ 1`. -/
structure MCRMTrace {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (cfg : MCRMConfig n m) where
  /-- Outer primal iterate sequence `x_t` (`t ≥ 0`). -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Outer KKT multiplier sequence `λ_t` (`t ≥ 2` generated by Step 2). -/
  lam : ℕ → Fin m → ℝ
  /-- Outer cubic regularization sequence `σ_t` (`t ≥ 1`). -/
  σ : ℕ → ℝ
  /-- Accepted inner-loop index `i_t` at outer iteration `t ≥ 1`. -/
  iAcc : ℕ → ℕ
  /-- Inner-loop gradient approximations `∇ F̄_j(x_t)` at outer step `t` and inner step `k`. -/
  gTrial : ℕ → ℕ → Fin m → EuclideanSpace ℝ (Fin n)
  /-- Inner-loop Hessian approximations `∇² F̄_j(x_t)` at outer step `t` and inner step `k`. -/
  hTrial : ℕ → ℕ → Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  /-- Inner-loop primal subproblem candidate `x^+_{t,k}` at outer step `t` and inner step `k`. -/
  xTrial : ℕ → ℕ → EuclideanSpace ℝ (Fin n)
  /-- Inner-loop multiplier candidate `λ^+_{t,k}` at outer step `t` and inner step `k`. -/
  lamTrial : ℕ → ℕ → Fin m → ℝ
  /-- Initialization `x 0 = cfg.x₀`. -/
  hx0 : x 0 = cfg.x₀
  /-- Initialization `x 1 = cfg.x₁`. -/
  hx1 : x 1 = cfg.x₁
  /-- Initialization `σ 1 = cfg.σ₁`. -/
  hσ1 : σ 1 = cfg.σ₁
  /-- Validity of every visited inner candidate `k ≤ iAcc t` satisfying `σ₁ ≤ α^(k-1) * σ t`. -/
  hstep_valid : ∀ t ≥ 1, ∀ k ≤ iAcc t,
    cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * σ t →
      IsValidInnerStep F cfg (x (t - 1)) (x t) (σ t) k
        (gTrial t k) (hTrial t k) (xTrial t k) (lamTrial t k)
  /-- Step 1 lower bound `σ₁ ≤ α^(iAcc t - 1) * σ t` at the accepted inner index. -/
  hstep_i_ge : ∀ t ≥ 1, cfg.σ₁ ≤ cfg.α ^ ((iAcc t : ℤ) - 1) * σ t
  /-- Step 1.3 acceptance at `k = iAcc t`. -/
  hstep_accept : ∀ t ≥ 1,
    IsLineSearchAccepted F cfg.α (x (t - 1)) (x t) (xTrial t (iAcc t)) (σ t) (iAcc t)
  /-- Minimality of `iAcc t`: every earlier visited inner index `k < iAcc t` with
  `σ₁ ≤ α^(k-1) * σ t` was rejected by Step 1.3. -/
  hstep_reject : ∀ t ≥ 1, ∀ k < iAcc t,
    cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * σ t →
      ¬ IsLineSearchAccepted F cfg.α (x (t - 1)) (x t) (xTrial t k) (σ t) k
  /-- Step 2 primal update `x (t + 1) = xTrial t (iAcc t)`. -/
  hx_next : ∀ t ≥ 1, x (t + 1) = xTrial t (iAcc t)
  /-- Step 2 multiplier update `lam (t + 1) = lamTrial t (iAcc t)`. -/
  hlam_next : ∀ t ≥ 1, lam (t + 1) = lamTrial t (iAcc t)
  /-- Step 2 regularization update `σ (t + 1) = α^(iAcc t - 1) * σ t`. -/
  hσ_next : ∀ t ≥ 1, σ (t + 1) = cfg.α ^ ((iAcc t : ℤ) - 1) * σ t

/-- Valid Step 1.1–1.2 bundle at the accepted index `iAcc t`. -/
theorem MCRMTrace.accepted_isValidInnerStep {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 1 ≤ t) :
    IsValidInnerStep F cfg (tr.x (t - 1)) (tr.x t) (tr.σ t) (tr.iAcc t)
      (tr.gTrial t (tr.iAcc t)) (tr.hTrial t (tr.iAcc t))
      (tr.xTrial t (tr.iAcc t)) (tr.lamTrial t (tr.iAcc t)) :=
  tr.hstep_valid t ht (tr.iAcc t) le_rfl (tr.hstep_i_ge t ht)

/-- Monotonicity of the Step 1 threshold: if `σ₁ ≤ α^(k - 1) * σ` and `k ≤ i` with `1 < α` and
`0 < σ`, then `σ₁ ≤ α^(i - 1) * σ`. -/
theorem sigma1_le_zpow_of_le {α σ₁ σ : ℝ} (hα : 1 < α) (hσ : 0 < σ) {k i : ℕ}
    (hk : σ₁ ≤ α ^ ((k : ℤ) - 1) * σ) (hki : k ≤ i) :
    σ₁ ≤ α ^ ((i : ℤ) - 1) * σ := by
  have hle : ((k : ℤ) - 1) ≤ (i : ℤ) - 1 := by omega
  have hpow : α ^ ((k : ℤ) - 1) ≤ α ^ ((i : ℤ) - 1) :=
    zpow_le_zpow_right₀ hα.le hle
  exact hk.trans (mul_le_mul_of_nonneg_right hpow hσ.le)

/-- Inner-loop acceptance above the threshold: under `HasLipschitzHessian F L_vec`, for any valid
inner step `(g, H, x_cand, lam_cand)` at index `i` with `σ_curr > 0`, once
`α^i * σ_curr > 2 * (maxLipschitzConst L_vec + 3 * α * (2 * κGBar + κHBar))`, the line-search
criterion `IsLineSearchAccepted` holds unconditionally. -/
theorem isLineSearchAccepted_of_gt_threshold {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) (cfg : MCRMConfig n m)
    {x_prev x_curr x_cand : EuclideanSpace ℝ (Fin n)} {σ_curr : ℝ} (_hσ_curr : 0 < σ_curr)
    {i : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam_cand : Fin m → ℝ}
    (hvalid : IsValidInnerStep F cfg x_prev x_curr σ_curr i g H x_cand lam_cand)
    (hgt : 2 * (maxLipschitzConst L_vec + 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar)) <
      cfg.α ^ i * σ_curr) :
    IsLineSearchAccepted F cfg.α x_prev x_curr x_cand σ_curr i := by
  rw [isValidInnerStep_iff] at hvalid
  rcases hvalid with ⟨_, hG, hH, hkkt⟩
  rw [isApproxKKTPair_iff] at hkkt
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hρ : 1 ≤ cfg.α ^ i := one_le_pow₀ cfg.hα.le
  have hpow_z : cfg.α ^ ((i : ℤ) - 1) * cfg.α = cfg.α ^ i := by
    rw [zpow_sub₀ hα_pos.ne', zpow_one, div_mul_cancel₀ _ hα_pos.ne', zpow_natCast]
  have hpow_pos : 0 < cfg.α ^ ((i : ℤ) - 1) := zpow_pos hα_pos _
  have hκG_nn : 0 ≤ cfg.κGBar / cfg.α ^ ((i : ℤ) - 1) := div_nonneg cfg.hκG hpow_pos.le
  have hκH_nn : 0 ≤ cfg.κHBar / cfg.α ^ ((i : ℤ) - 1) := div_nonneg cfg.hκH hpow_pos.le
  have hthresh :
      2 * (maxLipschitzConst L_vec +
          3 * cfg.α ^ i *
            (2 * (cfg.κGBar / cfg.α ^ ((i : ℤ) - 1)) +
              cfg.κHBar / cfg.α ^ ((i : ℤ) - 1))) ≤
        cfg.α ^ i * σ_curr := by
    have heq :
        3 * cfg.α ^ i *
            (2 * (cfg.κGBar / cfg.α ^ ((i : ℤ) - 1)) +
              cfg.κHBar / cfg.α ^ ((i : ℤ) - 1)) =
          3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar) := by
      rw [mul_assoc 3 (cfg.α ^ i), mul_assoc 3 cfg.α]
      congr 1
      rw [← hpow_z]
      field_simp [hpow_pos.ne', hα_pos.ne']
    rw [heq]
    exact hgt.le
  rw [isLineSearchAccepted_iff]
  intro j
  have hcor := sub_apply_le_of_sigma_ge_threshold hF hκG_nn hκH_nn hρ hG hH hkkt.1 hthresh j
  have hdiv_eq : cfg.α ^ i * σ_curr / (12 * cfg.α ^ i) = σ_curr / 12 := by
    have hpi : cfg.α ^ i ≠ 0 := pow_ne_zero i hα_pos.ne'
    field_simp [hpi]
  simpa only [hdiv_eq] using hcor

/-- Existence of an explicit inner index `i0` satisfying both `σ₁ ≤ α^(i0-1) * σ_curr` and
`sigmaMax cfg L < α^i * σ_curr` for all `i ≥ i0`, so every valid Step 1.1–1.2 candidate at `i ≥ i0`
is accepted by Step 1.3. -/
theorem exists_innerStep_acceptance {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) (cfg : MCRMConfig n m) {σ_curr : ℝ}
    (hσ_curr : 0 < σ_curr) :
    ∃ i0 : ℕ, cfg.σ₁ ≤ cfg.α ^ ((i0 : ℤ) - 1) * σ_curr ∧
      ∀ i ≥ i0, ∀ {x_prev x_curr x_cand : EuclideanSpace ℝ (Fin n)}
        {g : Fin m → EuclideanSpace ℝ (Fin n)}
        {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
        {lam_cand : Fin m → ℝ},
        IsValidInnerStep F cfg x_prev x_curr σ_curr i g H x_cand lam_cand →
        IsLineSearchAccepted F cfg.α x_prev x_curr x_cand σ_curr i := by
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  let B : ℝ := max (cfg.α * cfg.σ₁) (sigmaMax cfg (maxLipschitzConst L_vec))
  obtain ⟨i0, hi0⟩ := pow_unbounded_of_one_lt (B / σ_curr) cfg.hα
  have hi0' : B < cfg.α ^ i0 * σ_curr := (div_lt_iff₀ hσ_curr).mp hi0
  refine ⟨i0, ?_, fun i hi x_prev x_curr x_cand g H lam_cand hvalid ↦ ?_⟩
  · have h1 : cfg.α * cfg.σ₁ ≤ B := le_max_left _ _
    have h2 : cfg.α * cfg.σ₁ < cfg.α ^ i0 * σ_curr := h1.trans_lt hi0'
    rw [zpow_sub₀ hα_pos.ne', zpow_one, zpow_natCast, div_mul_eq_mul_div, le_div_iff₀ hα_pos]
    linarith
  · have hpow_le : cfg.α ^ i0 ≤ cfg.α ^ i := pow_le_pow_right₀ cfg.hα.le hi
    have h2 : sigmaMax cfg (maxLipschitzConst L_vec) < cfg.α ^ i * σ_curr := by
      have hm : sigmaMax cfg (maxLipschitzConst L_vec) ≤ B := le_max_right _ _
      calc
        sigmaMax cfg (maxLipschitzConst L_vec) ≤ B := hm
        _ < cfg.α ^ i0 * σ_curr := hi0'
        _ ≤ cfg.α ^ i * σ_curr := mul_le_mul_of_nonneg_right hpow_le hσ_curr.le
    have hgt :
        2 * (maxLipschitzConst L_vec + 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar)) <
          cfg.α ^ i * σ_curr := by
      rw [sigmaMax_apply] at h2
      linarith [cfg.hσ₁]
    exact isLineSearchAccepted_of_gt_threshold hF cfg hσ_curr hvalid hgt

/-- Full outer-loop well-definedness of Algorithm 1: given `HasLipschitzHessian F L_vec`, any
configuration `cfg : MCRMConfig n m`, and any Step 1.1 derivative-approximation rule
`(gApprox, hApprox)` satisfying the Step 1.1 residual bounds whenever `0 < σ_curr` and
`σ₁ ≤ α^(i-1) * σ_curr`, there exists a full infinite execution trace `tr : MCRMTrace F cfg` using
`gApprox` and `hApprox` at every outer iteration `t ≥ 1`. -/
theorem exists_mcrmTrace_of_step11 {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) (cfg : MCRMConfig n m)
    (gApprox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ →
      Fin m → EuclideanSpace ℝ (Fin n))
    (hApprox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ →
      Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hstep11 : ∀ (x_prev x_curr : EuclideanSpace ℝ (Fin n)) {σ_curr : ℝ}, 0 < σ_curr →
      ∀ i : ℕ, cfg.σ₁ ≤ cfg.α ^ ((i : ℤ) - 1) * σ_curr →
        (∀ j : Fin m, ‖gradResidual F (gApprox x_prev x_curr σ_curr i) x_curr j‖ ≤
          cfg.κGBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2) ∧
        (∀ j : Fin m, ‖hessResidual F (hApprox x_prev x_curr σ_curr i) x_curr j‖ ≤
          cfg.κHBar / cfg.α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖)) :
    ∃ tr : MCRMTrace F cfg, ∀ t ≥ 1, ∀ k : ℕ,
      tr.gTrial t k = gApprox (tr.x (t - 1)) (tr.x t) (tr.σ t) k ∧
      tr.hTrial t k = hApprox (tr.x (t - 1)) (tr.x t) (tr.σ t) k := by
  classical
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  let candPair : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ →
      EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) :=
    fun xp xc sc k ↦
      if hsc : 0 < sc then
        let hex := exists_isApproxKKTPair (gApprox xp xc sc k) (hApprox xp xc sc k) xc
          (mul_pos (pow_pos hα_pos k) hsc) cfg.hθ
        (hex.choose, hex.choose_spec.choose)
      else (xc, fun _ ↦ 0)
  have hcand_kkt : ∀ (xp xc : EuclideanSpace ℝ (Fin n)) {sc : ℝ} (hsc : 0 < sc) (k : ℕ),
      IsApproxKKTPair (gApprox xp xc sc k) (hApprox xp xc sc k) xc (cfg.α ^ k * sc) cfg.θ
        (candPair xp xc sc k).1 (candPair xp xc sc k).2 := by
    intro xp xc sc hsc k
    simp only [candPair, hsc, ↓reduceDIte]
    exact (exists_isApproxKKTPair (gApprox xp xc sc k) (hApprox xp xc sc k) xc
      (mul_pos (pow_pos hα_pos k) hsc) cfg.hθ).choose_spec.choose_spec
  have hcand_valid : ∀ (xp xc : EuclideanSpace ℝ (Fin n)) {sc : ℝ} (hsc : 0 < sc) (k : ℕ),
      cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * sc →
        IsValidInnerStep F cfg xp xc sc k (gApprox xp xc sc k) (hApprox xp xc sc k)
          (candPair xp xc sc k).1 (candPair xp xc sc k).2 := by
    intro xp xc sc hsc k hkσ
    rcases hstep11 xp xc hsc k hkσ with ⟨hG, hH⟩
    exact isValidInnerStep_iff.mpr ⟨hkσ, hG, hH, hcand_kkt xp xc hsc k⟩
  let accPred : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ → Prop :=
    fun xp xc sc k ↦
      cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * sc ∧
        IsLineSearchAccepted F cfg.α xp xc (candPair xp xc sc k).1 sc k
  have hex_acc : ∀ (xp xc : EuclideanSpace ℝ (Fin n)) {sc : ℝ}, 0 < sc →
      ∃ k : ℕ, accPred xp xc sc k := by
    intro xp xc sc hsc
    obtain ⟨i0, hi0_ge, hi0_acc⟩ := exists_innerStep_acceptance hF cfg hsc
    exact ⟨i0, hi0_ge, hi0_acc i0 le_rfl (hcand_valid xp xc hsc i0 hi0_ge)⟩
  let chooseIdx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ :=
    fun xp xc sc ↦ if hsc : 0 < sc then Nat.find (hex_acc xp xc hsc) else 1
  let state : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × ℝ :=
    Nat.rec (cfg.x₀, cfg.x₁, fun _ ↦ 0, cfg.σ₁) fun _ st ↦
      let xp := st.1
      let xc := st.2.1
      let sc := st.2.2.2
      let idx := chooseIdx xp xc sc
      (xc, (candPair xp xc sc idx).1, (candPair xp xc sc idx).2,
        cfg.α ^ ((idx : ℤ) - 1) * sc)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n)
    | 0 => cfg.x₀
    | s + 1 => (state s).2.1
  let lamSeq : ℕ → Fin m → ℝ
    | 0 => fun _ ↦ 0
    | s + 1 => (state s).2.2.1
  let σSeq : ℕ → ℝ
    | 0 => cfg.σ₁
    | s + 1 => (state s).2.2.2
  have hstate_fst : ∀ s : ℕ, (state s).1 = xSeq s := by
    intro s
    cases s <;> rfl
  have hstate_pos : ∀ s : ℕ, 0 < (state s).2.2.2 := by
    intro s
    induction s with
    | zero => exact cfg.hσ₁
    | succ r ihr => exact mul_pos (zpow_pos hα_pos _) ihr
  have hx_eq : ∀ {t : ℕ}, 1 ≤ t → xSeq t = (state (t - 1)).2.1 := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rfl
  have hσ_eq : ∀ {t : ℕ}, 1 ≤ t → σSeq t = (state (t - 1)).2.2.2 := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rfl
  have hσSeq_pos : ∀ {t : ℕ}, 1 ≤ t → 0 < σSeq t := by
    intro t ht
    rw [hσ_eq ht]
    exact hstate_pos (t - 1)
  let iSeq : ℕ → ℕ := fun t ↦ chooseIdx (xSeq (t - 1)) (xSeq t) (σSeq t)
  have hiSeq_spec : ∀ {t : ℕ} (ht : 1 ≤ t),
      accPred (xSeq (t - 1)) (xSeq t) (σSeq t) (iSeq t) := by
    intro t ht
    have hpos := hσSeq_pos ht
    simp only [iSeq, chooseIdx, hpos, ↓reduceDIte]
    exact Nat.find_spec (hex_acc (xSeq (t - 1)) (xSeq t) hpos)
  have hiSeq_min : ∀ {t : ℕ} (ht : 1 ≤ t) {k : ℕ}, k < iSeq t →
      ¬ accPred (xSeq (t - 1)) (xSeq t) (σSeq t) k := by
    intro t ht k hk
    have hpos := hσSeq_pos ht
    simp only [iSeq, chooseIdx, hpos, ↓reduceDIte] at hk
    exact Nat.find_min (hex_acc (xSeq (t - 1)) (xSeq t) hpos) hk
  refine ⟨{
    x := xSeq
    lam := lamSeq
    σ := σSeq
    iAcc := iSeq
    gTrial := fun t k ↦ gApprox (xSeq (t - 1)) (xSeq t) (σSeq t) k
    hTrial := fun t k ↦ hApprox (xSeq (t - 1)) (xSeq t) (σSeq t) k
    xTrial := fun t k ↦ (candPair (xSeq (t - 1)) (xSeq t) (σSeq t) k).1
    lamTrial := fun t k ↦ (candPair (xSeq (t - 1)) (xSeq t) (σSeq t) k).2
    hx0 := rfl
    hx1 := rfl
    hσ1 := rfl
    hstep_valid := fun t ht k _hk hkσ ↦ hcand_valid _ _ (hσSeq_pos ht) k hkσ
    hstep_i_ge := fun t ht ↦ (hiSeq_spec ht).1
    hstep_accept := fun t ht ↦ (hiSeq_spec ht).2
    hstep_reject := fun t ht k hk hkσ hacc ↦ hiSeq_min ht hk ⟨hkσ, hacc⟩
    hx_next := by
      intro t ht
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
      change (state (s + 1)).2.1 =
        (candPair (xSeq s) (xSeq (s + 1)) (σSeq (s + 1)) (iSeq (s + 1))).1
      dsimp only [state, xSeq, σSeq, iSeq]
      rw [hstate_fst s]
    hlam_next := by
      intro t ht
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
      change (state (s + 1)).2.2.1 =
        (candPair (xSeq s) (xSeq (s + 1)) (σSeq (s + 1)) (iSeq (s + 1))).2
      dsimp only [state, xSeq, σSeq, iSeq]
      rw [hstate_fst s]
    hσ_next := by
      intro t ht
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
      change (state (s + 1)).2.2.2 = cfg.α ^ ((iSeq (s + 1) : ℤ) - 1) * σSeq (s + 1)
      dsimp only [state, xSeq, σSeq, iSeq]
      rw [hstate_fst s]
  }, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Unconditional well-definedness (`Nonempty (MCRMTrace F cfg)`) of Algorithm 1 under
`HasLipschitzHessian F L_vec` for every configuration `cfg`, realized by exact gradients and
exact Hessians in Step 1.1. -/
theorem exists_mcrmTrace_exact {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) (cfg : MCRMConfig n m) :
    Nonempty (MCRMTrace F cfg) := by
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  obtain ⟨tr, _⟩ := exists_mcrmTrace_of_step11 hF cfg
    (fun _ xc _ _ j ↦ gradient (fun y ↦ F y j) xc)
    (fun _ xc _ _ j ↦ hessianOp (fun y ↦ F y j) xc)
    (fun xp xc {_sc} _hsc i _hiσ ↦ by
      have hpow_pos : 0 ≤ cfg.α ^ ((i : ℤ) - 1) := (zpow_pos hα_pos _).le
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [gradResidual_def, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg cfg.hκG hpow_pos) (sq_nonneg _)
      · rw [hessResidual_def, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg cfg.hκH hpow_pos) (norm_nonneg _))
  exact ⟨tr⟩

end AlgorithmSpecAndConstants

section RegularizationBoundsAndEvaluations

/-- Lower bound `cfg.σ₁ ≤ tr.σ t` for all `t ≥ 1`. -/
theorem sigma_ge_sigma1 {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) : ∀ t ≥ 1, cfg.σ₁ ≤ tr.σ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact tr.hσ1.symm.le
  | succ k hk _ =>
    rw [tr.hσ_next k hk]
    exact tr.hstep_i_ge k hk

/-- Strict positivity `0 < tr.σ t` for all `t ≥ 1`. -/
theorem sigma_pos {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 1 ≤ t) : 0 < tr.σ t :=
  cfg.hσ₁.trans_le (sigma_ge_sigma1 tr t ht)

/-- Uniform upper bound `tr.σ t ≤ sigmaMax cfg (maxLipschitzConst L_vec)` for every `t ≥ 1` under
`HasLipschitzHessian F L_vec`. -/
theorem sigma_le_sigmaMax {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) :
    ∀ t ≥ 1, tr.σ t ≤ sigmaMax cfg (maxLipschitzConst L_vec) := by
  have hL_nn : 0 ≤ maxLipschitzConst L_vec := maxLipschitzConst_nonneg hF.nonneg
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [tr.hσ1]
    exact sigma1_le_sigmaMax cfg hL_nn
  | succ k hk ih =>
    have hσk_pos : 0 < tr.σ k := sigma_pos tr hk
    rw [tr.hσ_next k hk]
    by_cases hi0 : tr.iAcc k = 0
    · rw [hi0, Nat.cast_zero, zero_sub, zpow_neg_one]
      have hle_one : cfg.α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ cfg.hα.le
      exact (mul_le_of_le_one_left hσk_pos.le hle_one).trans ih
    · have hi1 : 1 ≤ tr.iAcc k := Nat.pos_of_ne_zero hi0
      by_cases hi_eq1 : tr.iAcc k = 1
      · rw [hi_eq1, Nat.cast_one, sub_self, zpow_zero, one_mul]
        exact ih
      · by_cases hgt :
            2 * (maxLipschitzConst L_vec + 3 * cfg.α * (2 * cfg.κGBar + cfg.κHBar)) <
              cfg.α ^ (tr.iAcc k - 1) * tr.σ k
        · have hk_lt : tr.iAcc k - 1 < tr.iAcc k := Nat.sub_lt hi1 zero_lt_one
          have hge0 : (0 : ℤ) ≤ ((tr.iAcc k - 1 : ℕ) : ℤ) - 1 := by omega
          have hpow1 : (1 : ℝ) ≤ cfg.α ^ (((tr.iAcc k - 1 : ℕ) : ℤ) - 1) :=
            one_le_zpow₀ cfg.hα.le hge0
          have hk_step1 : cfg.σ₁ ≤ cfg.α ^ (((tr.iAcc k - 1 : ℕ) : ℤ) - 1) * tr.σ k :=
            (sigma_ge_sigma1 tr k hk).trans (le_mul_of_one_le_left hσk_pos.le hpow1)
          have hvalid_prev := tr.hstep_valid k hk (tr.iAcc k - 1) hk_lt.le hk_step1
          have hacc_prev := isLineSearchAccepted_of_gt_threshold hF cfg hσk_pos hvalid_prev hgt
          exact absurd hacc_prev (tr.hstep_reject k hk (tr.iAcc k - 1) hk_lt hk_step1)
        · push Not at hgt
          have hpow_eq : cfg.α ^ ((tr.iAcc k : ℤ) - 1) = cfg.α ^ (tr.iAcc k - 1) := by
            rw [← Nat.cast_one, ← Nat.cast_sub hi1, zpow_natCast]
          rw [hpow_eq, sigmaMax_apply]
          linarith [cfg.hσ₁]

/-- Single-step logarithmic identity relating `iAcc t + 1` to `log_α σ_{t+1} - log_α σ_t`:
`(tr.iAcc t : ℝ) + 1 = 2 + Real.logb cfg.α (tr.σ (t + 1)) - Real.logb cfg.α (tr.σ t)`. -/
theorem innerCount_eq_logb {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 1 ≤ t) :
    (tr.iAcc t : ℝ) + 1 = 2 + Real.logb cfg.α (tr.σ (t + 1)) - Real.logb cfg.α (tr.σ t) := by
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hα_ne1 : cfg.α ≠ 1 := cfg.hα.ne'
  have hσt_pos : 0 < tr.σ t := sigma_pos tr ht
  have hpow_pos : 0 < cfg.α ^ ((tr.iAcc t : ℤ) - 1) := zpow_pos hα_pos _
  rw [tr.hσ_next t ht, Real.logb_mul hpow_pos.ne' hσt_pos.ne',
    ← Real.rpow_intCast cfg.α ((tr.iAcc t : ℤ) - 1), Real.logb_rpow hα_pos hα_ne1]
  push_cast
  ring

/-- Cumulative function/gradient evaluation bound up to outer iteration `T`: under
`HasLipschitzHessian F L_vec`, if each inner iteration uses at most `δ ≥ 0` evaluations, then
`δ * ∑ t ∈ Finset.Icc 1 T, ((tr.iAcc t : ℝ) + 1) ≤`
`δ * (2 * T + Real.logb cfg.α (sigmaMax cfg L) - Real.logb cfg.α cfg.σ₁)`. -/
theorem evalCount_le_logb {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {δ : ℝ} (hδ : 0 ≤ δ) (T : ℕ) :
    δ * ∑ t ∈ Finset.Icc 1 T, ((tr.iAcc t : ℝ) + 1) ≤
      δ * (2 * (T : ℝ) + Real.logb cfg.α (sigmaMax cfg (maxLipschitzConst L_vec)) -
        Real.logb cfg.α cfg.σ₁) := by
  refine mul_le_mul_of_nonneg_left ?_ hδ
  have hsum_eq :
      ∑ t ∈ Finset.Icc 1 T, ((tr.iAcc t : ℝ) + 1) =
        2 * (T : ℝ) + Real.logb cfg.α (tr.σ (T + 1)) - Real.logb cfg.α cfg.σ₁ := by
    induction T with
    | zero =>
      simp [tr.hσ1]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext u
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, innerCount_eq_logb tr (by omega : 1 ≤ k + 1)]
      push_cast
      ring
  rw [hsum_eq]
  have hlog_le :
      Real.logb cfg.α (tr.σ (T + 1)) ≤ Real.logb cfg.α (sigmaMax cfg (maxLipschitzConst L_vec)) :=
    Real.logb_le_logb_of_le cfg.hα (sigma_pos tr (by omega))
      (sigma_le_sigmaMax hF tr (T + 1) (by omega))
  linarith

end RegularizationBoundsAndEvaluations

end Papers.arxiv_2506_08181
