module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2503_20378.Deadzone
public import Papers.arxiv_2503_20378.Defs
public import Papers.arxiv_2503_20378.Passification

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for compiled-source discrepancies (`README.md#formalization-notes`)

Provides compiling counterexamples on canonical shared carriers satisfying all standing paper
assumptions for each compiled-source discrepancy documented in `README.md#formalization-notes`
(`arXiv:2503.20378v1`):

1. `erratum1_sg5_ge_counterexample`: printed ultimate-boundedness inequality `(sg5)` (`main.tex`
   line 141, `\overline{\lim}_{t\to\infty} Q(x(t)) \ge \Delta`) fails on a non-degenerate disturbed
   solution (`Δ_f > 0, Δ_* > 0`) satisfying all hypotheses of `ProblemAssumptions`, Theorem 1, and
   Theorem 2;
2. `erratum2_abs_rpow_not_assumptions`: printed sharpness goal `Q(x) = |x|^σ` (`main.tex`
   line 243, `0 ≤ σ < 1`) fails radial unboundedness A2 when `σ = 0` and fails differentiability
   at `0` as well as the A5 growth bound `‖∇ Q(x)‖ ≤ α₁ Q(x)^σ` on `x ≠ 0` when `0 < σ < 1`
   (since `σ - 1 < σ²`), motivating `Q(x) = |x|^{1/(1 - σ)}` (e.g. `‖x‖² / 2` for `σ = 1/2`);
3. `erratum3_theorem1_proof_le_counterexample`: printed reverse inequality
   `2 ρ λ_min(Γ) ≤ α₀ (1 - σ)` inside the proof of Theorem 1 (`main.tex` line 304, vs
   `2 ρ λ_min(Γ) ≥ α₀ (1 - σ)` in the statement on line 254) violates both the Lyapunov
   differential inequality `V'(t) ≤ -α V(t) + β` and the integrated bound
   `V(t) ≤ V(0) e^{-α t} + β / α` along an explicit coupled closed-loop trajectory with
   `Δ_f > 0, Δ_* > 0`;
4. `erratum4_passification_error_bound_factor_two_counterexample`: printed Section 4 state bound
   `(error-bound)` (`main.tex` lines 361–364) has `2 σ_*` in the denominator of its first term
   (stemming from `α₁² = λ⁺` on line 355 instead of `α₁² = 2 λ⁺` for `Q(x) = (1/2) xᵀ H x`) and
   is violated by a trajectory satisfying all repaired Section 4 hypotheses;
5. `erratum5_passification_param_thetaStar_counterexample` and
   `erratum5_passification_param_alphaLambda_counterexample`: printed Section 4 parameter
   conditions `(param)` (`main.tex` lines 366–368, `κ > α ‖θ̄ - θ^*‖² / (ε θ^*)` and `α λ > 0`)
   are each violated on genuine passified systems (`B ≠ 0, Δ_f > 0, ε > 0`) whose closed-loop
   trajectories refute both printed `(error-bound)` and repaired `passification_error_bound` /
   `passification_error_bound_printed_eps`.

## Main declarations

* `Papers.«arxiv-2503.20378».erratum1_sg5_ge_counterexample`.
* `Papers.«arxiv-2503.20378».erratum2_abs_rpow_not_assumptions`.
* `Papers.«arxiv-2503.20378».erratum3_theorem1_proof_le_counterexample`.
* `Papers.«arxiv-2503.20378».erratum4_passification_error_bound_factor_two_counterexample`.
* `Papers.«arxiv-2503.20378».erratum5_passification_param_thetaStar_counterexample`,
  `Papers.«arxiv-2503.20378».erratum5_passification_param_alphaLambda_counterexample`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix Real Set
open scoped Topology InnerProductSpace

section Helpers

/-- Canonical scalar test problem `ξ_{c, f}` on `EuclideanSpace ℝ (Fin 1)` with drift
`F(x, θ, t) = -x + c • θ`, disturbance `f`, quadratic goal `Q(x) = ‖x‖² / 2`, and
constant-control admissible class. -/
private noncomputable def scalarControlProblem (c : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 1)) : ControlProblem 1 1 where
  F := fun x θ _ ↦ -x + c • θ
  f := f
  Q := fun x ↦ ‖x‖ ^ 2 / 2
  admissible := fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀

/-- Reusable verification that `scalarControlProblem c f` satisfies `ProblemAssumptions` with
`(α₀, α₁, σ, Δ_f, θ_*) = (2, √2, 1/2, Δf, 0)`. -/
private lemma scalar_linear_assumptions (c : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 1)} {Δf : ℝ}
    (hΔf : 0 ≤ Δf) (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ Δf) :
    let ξ := scalarControlProblem c f
    ProblemAssumptions ξ 2 (√2) (1 / 2) Δf 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt ξ.Q y y) ∧
      (∀ y θ t, HasGradientAt (fun ϑ ↦ speedFunction ξ.F ξ.Q y ϑ t) (c • y) θ) := by
  intro ξ
  let F := ξ.F
  let Q := ξ.Q
  have hQ_grad : ∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt Q y y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasFDerivAt_id y (𝕜 := ℝ)).inner ℝ (hasFDerivAt_id y (𝕜 := ℝ))
    have h2 := h1.const_smul (2 : ℝ)⁻¹
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [Q, ξ, scalarControlProblem, div_eq_inv_mul])
    ext v
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm v y]
    ring
  have hw_formula : ∀ y θ t, speedFunction F Q y θ t = -‖y‖ ^ 2 + ⟪c • y, θ⟫_ℝ := by
    intro y θ t
    rw [speedFunction_def, (hQ_grad y).gradient]
    simp only [F, ξ, scalarControlProblem, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
  have hw_grad_theta : ∀ y θ t,
      HasGradientAt (fun ϑ ↦ speedFunction F Q y ϑ t) (c • y) θ := by
    intro y θ t
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun ϑ ↦ -‖y‖ ^ 2 + ⟪c • y, ϑ⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (c • y)) θ := by
      have h1 := (hasFDerivAt_const (-‖y‖ ^ 2) θ).add
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (c • y)).hasFDerivAt
      refine (h1.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun ϑ ↦ ?_)
      change (-‖y‖ ^ 2) + ⟪c • y, ϑ⟫_ℝ = -‖y‖ ^ 2 + ⟪c • y, ϑ⟫_ℝ
      rfl
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun ϑ ↦ hw_formula y ϑ t)
  refine ⟨?_, hQ_grad, hw_grad_theta⟩
  exact
    { Q_nonneg := fun y ↦ by dsimp [ξ, scalarControlProblem]; positivity
      Q_diff := fun y ↦ (hQ_grad y).differentiableAt
      w_diff_theta := fun y t _ θ ↦ (hw_grad_theta y θ t).differentiableAt
      F_loc_bdd := fun R ↦ ⟨|R| + |c| * |R|, fun y θ _ hy hθ _ ↦ by
        have hy' : ‖y‖ ≤ |R| := hy.trans (le_abs_self R)
        have hθ' : ‖θ‖ ≤ |R| := hθ.trans (le_abs_self R)
        have hsmul : ‖c • θ‖ ≤ |c| * |R| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hθ' (abs_nonneg c)
        simpa [ξ, scalarControlProblem] using
          (norm_add_le (-y) (c • θ)).trans (by rw [norm_neg]; exact add_le_add hy' hsmul)⟩
      gradQ_loc_bdd := fun R ↦ ⟨max R 0, fun y hy ↦ by
        rw [show gradient ξ.Q y = y from (hQ_grad y).gradient]
        exact hy.trans (le_max_left R 0)⟩
      gradW_loc_bdd := fun R ↦ ⟨|c| * max R 0, fun y θ t hy _ _ ↦ by
        rw [(hw_grad_theta y θ t).gradient, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left R 0)) (abs_nonneg c)⟩
      Q_continuous := by dsimp [ξ, scalarControlProblem]; fun_prop
      Q_coercive := by
        dsimp [ξ, scalarControlProblem]
        have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖)
            (cocompact (EuclideanSpace ℝ (Fin 1))) atTop := tendsto_norm_cocompact_atTop
        have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
            (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
        exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
      w_convex := fun y θ θ' t _ ↦ by
        rw [(hw_grad_theta y θ t).gradient, hw_formula, hw_formula, inner_sub_right]
        linarith
      alpha0_pos := by norm_num
      attainability := fun y t _ ↦ by
        change speedFunction F Q y 0 t ≤ -2 * ξ.Q y
        rw [hw_formula]
        simp only [inner_zero_right, add_zero, ξ, scalarControlProblem]
        linarith
      alpha1_pos := by positivity
      sigma_nonneg := by norm_num
      sigma_lt_one := by norm_num
      gradQ_bound := fun y ↦ by
        rw [show gradient ξ.Q y = y from (hQ_grad y).gradient]
        dsimp [ξ, scalarControlProblem]
        have hs : √(‖y‖ ^ 2 / 2) = ‖y‖ / √2 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        rw [← Real.sqrt_eq_rpow, hs, mul_div_cancel₀ _ (by positivity)]
      deltaF_nonneg := hΔf
      f_bound := hf
      admissible_iff_const := fun _ ↦ Iff.rfl }

private lemma posDef_one_fin_two : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v hv ↦ by
    simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp_all)
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)⟩

private lemma posDef_one_fin_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v hv ↦ by
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    simpa [dotProduct] using mul_self_pos.mpr hv0⟩

end Helpers

section Errata1To3

/-- **Erratum 1 counterexample (`sg5` inequality direction, `main.tex` line 141)**:
on `n = m = 1`, `F(x, θ, t) = -x + θ`, `Q(x) = ‖x‖² / 2`, nonzero disturbance `f(t) ≡ (1/2) e₀`
(`Δ_f = 1 / 2 > 0`), `Δ_* = 1 / 8 > 0`, `Δ = 1 > Δ_*`, `Γ = 1`, and `ζ(θ) = θ - (1/2) e₀`, the
trajectory `x(t) ≡ (1/2) e₀, θ(t) ≡ 0` satisfies all hypotheses of `ProblemAssumptions`,
Theorem 1 (`IsCombinedFeedbackSGLaw`), and Theorem 2 (`IsDeadzoneSGLaw`), yet
`limsup_{t → ∞} Q(x(t)) = 1 / 8 < 1 = Δ`, refuting printed `limsup Q(x(t)) ≥ Δ`. -/
theorem erratum1_sg5_ge_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x θ _ ↦ -x + (1 : ℝ) • θ
    let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e₀
    let admissible :
        ((ℝ → EuclideanSpace ℝ (Fin 1)) → (ℝ → EuclideanSpace ℝ (Fin 1)) → Prop) → Prop :=
      fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀
    let ξ : ControlProblem 1 1 := ⟨F, f, Q, admissible⟩
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ζ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ϑ ↦ (1 : ℝ) • (ϑ - (1 / 2 : ℝ) • e₀)
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e₀
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    ∃ (hΓ : Γ.PosDef),
      ProblemAssumptions ξ 2 (√2) (1 / 2) (1 / 2) 0 ∧
      ((1 / 2 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ (1 / 8 : ℝ) ∧
      ConditionNF ζ 0 (1 / 2) (1 / 8) ∧
      (2 : ℝ) * (1 - (1 / 2 : ℝ)) ≤ 2 * (1 / 2) * hΓ.isHermitian.minEigenvalue ∧
      IsDisturbedPlantSol F f x θ ∧
      IsCombinedFeedbackSGLaw F Q Γ 1 ζ (fun _ _ _ ↦ 0) x θ ∧
      IsDeadzoneSGLaw F Q Γ 1 x θ ∧
      (1 / 8 : ℝ) < 1 ∧
      ¬ ((1 : ℝ) ≤ limsup (fun t ↦ Q (x t)) atTop) := by
  intro e₀ F Q f admissible ξ Γ ζ x θ
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have hf_bnd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ (1 / 2 : ℝ) := fun _ _ ↦ by
    dsimp [f]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  obtain ⟨hA, _, hw_grad⟩ := scalar_linear_assumptions 1 (by norm_num) hf_bnd
  have hξ_eq : scalarControlProblem 1 f = ξ := rfl
  rw [hξ_eq] at hA hw_grad
  have hΓ : Γ.PosDef := posDef_one_fin_one
  have hΔ : ((1 / 2 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ (1 / 8 : ℝ) := by
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, Real.rpow_two, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hNF : ConditionNF ζ 0 (1 / 2) (1 / 8) :=
    conditionNF_smul_sub zero_lt_one ((1 / 2 : ℝ) • e₀) 0 (by norm_num) (by
      rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
      norm_num)
  have hcond : (2 : ℝ) * (1 - (1 / 2 : ℝ)) ≤ 2 * (1 / 2) * hΓ.isHermitian.minEigenvalue := by
    rw [Matrix.IsHermitian.minEigenvalue_one]; norm_num
  have hx : IsDisturbedPlantSol F f x θ := by
    rw [isDisturbedPlantSol_iff]
    intro t _
    have h0 : F (x t) (θ t) t + f t = 0 := by simp [F, x, θ, f]
    rw [h0]; exact hasDerivAt_const t _
  have hθ_comb : IsCombinedFeedbackSGLaw F Q Γ 1 ζ (fun _ _ _ ↦ 0) x θ := by
    rw [isCombinedFeedbackSGLaw_iff]
    intro t _
    have hg : gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) = (1 / 2 : ℝ) • e₀ := by
      have hgt := (hw_grad (x t) (θ t) t).gradient
      dsimp only [ξ] at hgt
      simpa [x] using hgt
    have hrhs : -Γ.toEuclideanLin
        ((1 : ℝ) • gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) + ζ (θ t + 0)) = 0 := by
      rw [hg]; dsimp [ζ, θ]
      rw [one_smul, one_smul, zero_add, zero_sub, add_neg_cancel, map_zero, neg_zero]
    have hlhs : (fun s ↦ θ s + (0 : EuclideanSpace ℝ (Fin 1))) = fun _ ↦ 0 := by
      ext s i; simp [θ]
    rw [hlhs, hrhs]; exact hasDerivAt_const t _
  have hQ_val : ∀ t, Q (x t) = 1 / 8 := fun t ↦ by
    dsimp [Q, x]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hθ_dz : IsDeadzoneSGLaw F Q Γ 1 x θ := by
    refine isDeadzoneSGLaw_of_hasDerivAt continuousOn_const hA.gradW_loc_bdd fun t _ ↦ ?_
    have hnot : ¬ (1 : ℝ) ≤ Q (x t) := by rw [hQ_val t]; norm_num
    simp only [hnot, ↓reduceIte]
    exact hasDerivAt_const t _
  have hlim : ¬ ((1 : ℝ) ≤ limsup (fun t ↦ Q (x t)) atTop) := by
    simp_rw [hQ_val, limsup_const]
    norm_num
  exact ⟨hΓ, hA, hΔ, hNF, hcond, hx, hθ_comb, hθ_dz, by norm_num, hlim⟩

/-- **Erratum 2 counterexample (`Q(x) = |x|^σ` in Proposition 1 remark, `main.tex` line 243)**:
for every `0 ≤ σ < 1`, the scalar goal `Q_σ(x) = ‖x‖ ^ σ` on `EuclideanSpace ℝ (Fin 1)`:
- when `σ = 0`, fails radial unboundedness A2 (`¬ Tendsto Q_σ (cocompact _) atTop`);
- when `0 < σ < 1`, is neither differentiable at `0` (`¬ DifferentiableAt ℝ Q_σ 0`) nor satisfies
  the A5 growth inequality `‖∇ Q_σ(x)‖ ≤ α₁ Q_σ(x)^σ` even on `x ≠ 0` for any `α₁ > 0`. -/
theorem erratum2_abs_rpow_not_assumptions {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    let Qσ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ σ
    (σ = 0 → ¬ Tendsto Qσ (cocompact (EuclideanSpace ℝ (Fin 1))) atTop) ∧
    (0 < σ → ¬ DifferentiableAt ℝ Qσ 0 ∧
      ¬ ∃ α₁ > 0, ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 → ‖gradient Qσ x‖ ≤ α₁ * (Qσ x) ^ σ) := by
  intro Qσ
  have _ := hσ0
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearMap :=
        { toFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
          map_add' := fun a b ↦ by ext i; simp
          map_smul' := fun c a ↦ by ext i; simp }
      cont := by
        change Continuous (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
        fun_prop }
  have hι_norm : ∀ t : ℝ, ‖ι t‖ = |t| := fun t ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp [ι, Real.sqrt_sq_eq_abs]
  constructor
  · rintro rfl hcoerc
    have hconst : Qσ = fun _ ↦ 1 := by ext x; simp [Qσ]
    rw [hconst] at hcoerc
    have hev : ∀ᶠ _ : EuclideanSpace ℝ (Fin 1) in cocompact (EuclideanSpace ℝ (Fin 1)),
        (2 : ℝ) ≤ 1 := hcoerc.eventually_ge_atTop 2
    obtain ⟨_, hx⟩ := hev.exists
    linarith
  · intro hσ_pos
    refine ⟨?_, ?_⟩
    · intro hdiff
      have hι0 : ι 0 = 0 := by ext i; simp [ι]
      have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ Qσ (ι t)) 0 :=
        (hι0.symm ▸ hdiff).comp 0 ι.differentiableAt
      have heq : (fun t : ℝ ↦ Qσ (ι t)) = fun t : ℝ ↦ |t| ^ σ := by
        ext t; simp [Qσ, hι_norm]
      rw [heq] at hcomp
      have hpow_diff : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (1 / σ)) ((|(0 : ℝ)|) ^ σ) := by
        rw [abs_zero, zero_rpow hσ_pos.ne']
        exact (Real.hasDerivAt_rpow_const
          (Or.inr ((one_le_div hσ_pos).mpr hσ1.le))).differentiableAt
      have habs_diff : DifferentiableAt ℝ ((fun y : ℝ ↦ y ^ (1 / σ)) ∘ fun t : ℝ ↦ |t| ^ σ) 0 :=
        DifferentiableAt.comp 0 hpow_diff hcomp
      have habs_eq : ((fun y : ℝ ↦ y ^ (1 / σ)) ∘ fun t : ℝ ↦ |t| ^ σ) = abs := by
        ext t
        dsimp
        rw [← Real.rpow_mul (abs_nonneg t), mul_one_div_cancel hσ_pos.ne', Real.rpow_one]
      rw [habs_eq] at habs_diff
      exact not_differentiableAt_abs_zero habs_diff
    · rintro ⟨α₁, hα₁_pos, hbound⟩
      have hexp_pos : 0 < 1 - σ + σ ^ 2 := by nlinarith
      let M : ℝ := α₁ / σ + 1
      have hM_pos : 0 < M := by positivity
      let t₀ : ℝ := M ^ (-(1 / (1 - σ + σ ^ 2)))
      have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hM_pos _
      let x₀ : EuclideanSpace ℝ (Fin 1) := ι t₀
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        have hn : ‖x₀‖ = 0 := by simp [h0]
        rw [hι_norm, abs_of_pos ht₀_pos] at hn
        linarith
      have hgrad_at : HasGradientAt Qσ (ι (σ * t₀ ^ (σ - 1))) x₀ := by
        rw [hasGradientAt_iff_hasFDerivAt]
        let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hproj_norm : ∀ z : EuclideanSpace ℝ (Fin 1), z ∈ Metric.ball x₀ (t₀ / 2) →
            Qσ z = (proj z) ^ σ := by
          intro z hz
          have hdist : ‖z - x₀‖ < t₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have hdiff_c : |proj z - t₀| ≤ ‖z - x₀‖ := by
            have hp : proj z - t₀ = z.ofLp 0 - x₀.ofLp 0 := by simp [proj, x₀, ι]
            rw [hp, PiLp.norm_eq_of_L2]
            simp [Real.sqrt_sq_eq_abs]
          have hpz_pos : 0 < proj z := by
            have h1 := neg_abs_le (proj z - t₀)
            linarith
          have hznorm : ‖z‖ = proj z := by
            rw [PiLp.norm_eq_of_L2]
            simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
            exact abs_of_pos hpz_pos
          dsimp [Qσ]
          rw [hznorm]
        have hx₀_proj : proj x₀ = t₀ := by simp [proj, x₀, ι]
        have hrpow_fd : HasFDerivAt (fun s : ℝ ↦ s ^ σ)
            (ContinuousLinearMap.toSpanSingleton ℝ (σ * t₀ ^ (σ - 1))) (proj x₀) := by
          rw [hx₀_proj]
          exact (Real.hasDerivAt_rpow_const (p := σ) (Or.inl ht₀_pos.ne')).hasFDerivAt
        have hcomp_fd := hrpow_fd.comp x₀ proj.hasFDerivAt
        have hev_eq : Qσ =ᶠ[𝓝 x₀] fun z ↦ (proj z) ^ σ :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ (half_pos ht₀_pos)) hproj_norm
        refine (hcomp_fd.congr_of_eventuallyEq hev_eq).congr_fderiv ?_
        ext v
        simp [proj, ι, InnerProductSpace.toDual_apply_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hgrad_norm : ‖gradient Qσ x₀‖ = σ * t₀ ^ (σ - 1) := by
        rw [hgrad_at.gradient, hι_norm, abs_of_pos (by positivity)]
      have hQ_val : Qσ x₀ = t₀ ^ σ := by
        dsimp [Qσ, x₀]
        rw [hι_norm, abs_of_pos ht₀_pos]
      have hb := hbound x₀ hx₀_ne
      rw [hgrad_norm, hQ_val, ← Real.rpow_mul ht₀_pos.le] at hb
      have hdiv_le : t₀ ^ (σ - 1 - σ ^ 2) ≤ α₁ / σ := by
        have h1 : t₀ ^ (σ - 1) * (t₀ ^ (σ * σ))⁻¹ ≤ α₁ / σ := by
          rw [le_div_iff₀' hσ_pos]
          have hpos_pow : 0 < t₀ ^ (σ * σ) := Real.rpow_pos_of_pos ht₀_pos _
          have hmul := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hpos_pow.le)
          simpa [mul_assoc, mul_inv_cancel₀ hpos_pow.ne', sq] using hmul
        rwa [← Real.rpow_neg ht₀_pos.le, ← Real.rpow_add ht₀_pos, ← sub_eq_add_neg, ← sq] at h1
      have ht₀_pow : t₀ ^ (σ - 1 - σ ^ 2) = M := by
        dsimp [t₀]
        rw [← Real.rpow_mul hM_pos.le]
        have hexp_eq : -(1 / (1 - σ + σ ^ 2)) * (σ - 1 - σ ^ 2) = 1 := by
          have hne : 1 - σ + σ ^ 2 ≠ 0 := hexp_pos.ne'
          field_simp [hne]
          ring
        rw [hexp_eq, Real.rpow_one]
      rw [ht₀_pow] at hdiv_le
      dsimp [M] at hdiv_le
      linarith

/-- **Erratum 3 counterexample (`2 ρ λ ≤ α₀ (1 - σ)` inside Theorem 1 proof, `main.tex` line 304)**:
on `n = m = 1`, coupled drift `F(x, θ, t) = -x + θ`, `Q(x) = ‖x‖² / 2`
(`α₀ = 2, α₁ = √2, σ = 1/2, α = 1`), nonzero disturbance `f(t) = -e^{-t / 4} e₀` (`Δ_f = 1 > 0`),
`Δ_* = 1 / 2 > 0`, `θ_* = 0`, `Γ = 1` (`λ_min(Γ) = 1`), `ζ(θ) = (1 / 4) θ`
(`ConditionNF ζ 0 (1 / 8) (1 / 10000)`), `k = 1 / 200`, `ψ = 0`, the printed proof inequality
`2 ρ λ_min(Γ) = 1 / 4 ≤ 1 = α₀ (1 - σ)` holds, and along the exact closed-loop trajectory
`x(t) ≡ 0, θ(t) = e^{-t / 4} e₀` the Lyapunov function
`V(t) = Q(x(t)) + (2 k)⁻¹ θ(t)ᵀ Γ⁻¹ θ(t) = 100 e^{-t / 2}` satisfies `V'(0) = -50 > -99.48 =
-α V(0) + β` and `V(2) = 100 e^{-1} > 100 e^{-2} + 13 / 25 = V(0) e^{-2 α} + β / α`. -/
theorem erratum3_theorem1_proof_le_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x θ _ ↦ -x + (1 : ℝ) • θ
    let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ -Real.exp (-(1 / 4 : ℝ) * t))
    let admissible :
        ((ℝ → EuclideanSpace ℝ (Fin 1)) → (ℝ → EuclideanSpace ℝ (Fin 1)) → Prop) → Prop :=
      fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀
    let ξ : ControlProblem 1 1 := ⟨F, f, Q, admissible⟩
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ζ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun ϑ ↦ (1 / 4 : ℝ) • ϑ
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-(1 / 4 : ℝ) * t))
    let k : ℝ := 1 / 200
    let Δstar : ℝ := 1 / 2
    let V : ℝ → ℝ := fun t ↦ Q (x t) + (2 * k)⁻¹ * ((θ t).ofLp ⬝ᵥ (Γ⁻¹ *ᵥ (θ t).ofLp))
    let α : ℝ := (2 : ℝ) * (1 - (1 / 2 : ℝ))
    let β : ℝ := (1 / 10000 : ℝ) / k + α * Δstar
    ∃ (hΓ : Γ.PosDef),
      ProblemAssumptions ξ 2 (√2) (1 / 2) 1 0 ∧
      ((1 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ Δstar ∧
      ConditionNF ζ 0 (1 / 8) (1 / 10000) ∧
      2 * (1 / 8) * hΓ.isHermitian.minEigenvalue ≤ α ∧
      IsDisturbedPlantSol F f x θ ∧
      IsCombinedFeedbackSGLaw F Q Γ k ζ (fun _ _ _ ↦ 0) x θ ∧
      HasDerivAt V (-50) 0 ∧
      ¬ ((-50 : ℝ) ≤ -α * V 0 + β) ∧
      ¬ (V 2 ≤ V 0 * Real.exp (-α * 2) + β / α) := by
  intro F Q f admissible ξ Γ ζ x θ k Δstar V α β
  have hf_bnd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ 1 := fun t ht ↦ by
    dsimp [f]
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    rw [Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨hA, _, hw_grad⟩ := scalar_linear_assumptions 1 zero_le_one hf_bnd
  have hξ_eq : scalarControlProblem 1 f = ξ := rfl
  rw [hξ_eq] at hA hw_grad
  have hΓ : Γ.PosDef := posDef_one_fin_one
  have hΔ : ((1 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ Δstar := by
    dsimp [Δstar]
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, one_mul, Real.rpow_two, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hNF : ConditionNF ζ 0 (1 / 8) (1 / 10000) := by
    have h := conditionNF_smul (m := 1) (α := 1 / 4) (ρ' := 1 / 10000)
      (by norm_num) 0 (by norm_num) (by simp)
    convert h using 1
    norm_num
  have hle : 2 * (1 / 8) * hΓ.isHermitian.minEigenvalue ≤ α := by
    rw [Matrix.IsHermitian.minEigenvalue_one]
    dsimp [α]; norm_num
  have hx : IsDisturbedPlantSol F f x θ := by
    rw [isDisturbedPlantSol_iff]
    intro t _
    have h0 : F (x t) (θ t) t + f t = 0 := by ext i; simp [F, x, θ, f]
    rw [h0]; exact hasDerivAt_const t _
  have hθ : IsCombinedFeedbackSGLaw F Q Γ k ζ (fun _ _ _ ↦ 0) x θ := by
    rw [isCombinedFeedbackSGLaw_iff]
    intro t _
    have hg0 : gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) = 0 := by
      have hg := (hw_grad (x t) (θ t) t).gradient
      dsimp [ξ, x] at hg
      simpa using hg
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-(1 / 4 : ℝ) * s))
        (Real.exp (-(1 / 4 : ℝ) * t) * -(1 / 4 : ℝ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 4 : ℝ) * s) (-(1 / 4 : ℝ)) t :=
        ((hasDerivAt_id t).const_mul (-(1 / 4 : ℝ))).congr_deriv (mul_one _)
      exact hlin.exp
    let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toLinearMap :=
          { toFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
            map_add' := fun a b ↦ by ext i; simp
            map_smul' := fun c a ↦ by ext i; simp }
        cont := by change Continuous (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)); fun_prop }
    have hθ_eq : (fun s ↦ θ s + (0 : EuclideanSpace ℝ (Fin 1))) =
        fun s ↦ ι (Real.exp (-(1 / 4 : ℝ) * s)) := by ext s i; simp [θ, ι]
    have hrhs_eq :
        -Γ.toEuclideanLin
            (k • gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) + ζ (θ t + 0)) =
          ι (Real.exp (-(1 / 4 : ℝ) * t) * -(1 / 4 : ℝ)) := by
      rw [hg0]; ext i; simp [Γ, ζ, θ, ι]; ring
    rw [hθ_eq, hrhs_eq]
    exact ι.hasFDerivAt.comp_hasDerivAt t hexp_d
  have hΓ_inv : Γ⁻¹ = 1 := by simp [Γ]
  have hV_eq : V = fun t ↦ 100 * Real.exp (-(1 / 2 : ℝ) * t) := by
    ext t
    dsimp [V, Q, x, θ, k]
    rw [hΓ_inv, Matrix.one_mulVec]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add, dotProduct, Fin.sum_univ_one]
    have hexp2 : Real.exp (-(1 / 4 : ℝ) * t) * Real.exp (-(1 / 4 : ℝ) * t) =
        Real.exp (-(1 / 2 : ℝ) * t) := by rw [← Real.exp_add]; congr 1; ring
    calc (2 * (1 / 200 : ℝ))⁻¹ * (Real.exp (-(1 / 4 : ℝ) * t) * Real.exp (-(1 / 4 : ℝ) * t))
        = 100 * (Real.exp (-(1 / 4 : ℝ) * t) * Real.exp (-(1 / 4 : ℝ) * t)) := by norm_num
      _ = 100 * Real.exp (-(1 / 2 : ℝ) * t) := by rw [hexp2]
  have hVd0 : HasDerivAt V (-50) 0 := by
    rw [hV_eq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s) (-(1 / 2 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ))
    refine (HasDerivAt.const_mul 100 (HasDerivAt.exp hd1)).congr_deriv ?_
    simp; norm_num
  have hV0 : V 0 = 100 := by rw [hV_eq]; simp
  have hnot_deriv : ¬ ((-50 : ℝ) ≤ -α * V 0 + β) := by
    rw [hV0]; dsimp [α, β, k, Δstar]; norm_num
  have hnot_int : ¬ (V 2 ≤ V 0 * Real.exp (-α * 2) + β / α) := by
    rw [hV0, show V 2 = 100 * Real.exp (-1) by rw [hV_eq]; ring_nf]
    dsimp [α, β, k, Δstar]
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp_m1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hexp_m2 : Real.exp (-(2 * (1 - 1 / 2)) * 2) = ((Real.exp 1)⁻¹) ^ 2 := by
      rw [show -(2 * (1 - (1 / 2 : ℝ))) * 2 = -(2 : ℝ) by norm_num,
        show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add, hexp_m1]
      ring
    rw [hexp_m1, hexp_m2]
    intro hle
    have he_lt : Real.exp 1 < 4 := by
      have h_m1 := Real.add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)
      have hhalf_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
      have hexp_half_lt : Real.exp (1 / 2) < 2 := by nlinarith
      have hexp1_sq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    set u : ℝ := (Real.exp 1)⁻¹
    have hu_gt : 1 / 4 < u := by
      dsimp [u]; rw [one_div, inv_lt_inv₀ (by norm_num) he_pos]; exact he_lt
    have hu_lt : u < 1 / 2 := by
      dsimp [u]; rw [one_div, inv_lt_inv₀ he_pos (by norm_num)]; exact he_gt
    nlinarith
  exact ⟨hΓ, hA, hΔ, hNF, hle, hx, hθ, hVd0, hnot_deriv, hnot_int⟩

end Errata1To3

section Errata4And5

/-- **Erratum 4 counterexample (missing factor of `2` in `(error-bound)`, `main.tex` line 362)**:
on `n = 2, l = 1`, `A = -1`, `H = 1` (`λ⁺ = λ⁻ = 1`), `B = e₁`,
`L = Matrix.of (fun i _ ↦ if i = 1 then 1 else 0)`, `g = e₀^{(1)}` (`H B = L g`),
`θ_* = 0` (`σ_* = 1`), `θ̄ = 0`, `Γ = 1`, `α = 2`, `κ = 10`, `Δ_f = 2`, `ε = 1 / 4`, and
constant disturbance `f ≡ 2 e₀`, the stationary trajectory `x(t) ≡ 2 e₀, θ(t) ≡ 0` satisfies all
repaired Section 4 hypotheses (`κ > 0`, `α λ_min(Γ) = 2 ≥ σ_*`), yet
`limsup ‖x(t)‖ = 2 > 9 / 8 = √(λ⁺ / λ⁻) Δ_f / (2 σ_*) + ε σ_* / (Δ_f √(λ⁺ λ⁻))`. -/
theorem erratum4_passification_error_bound_factor_two_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let θbar : EuclideanSpace ℝ (Fin 1) := 0
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ (2 : ℝ) • e₀
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (2 : ℝ) • e₀
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    ∃ (hH : H.PosDef) (hΓ : Γ.PosDef),
      H *ᵥ B.ofLp = L *ᵥ g.ofLp ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
          -(1 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) ∧
      (2 : ℝ) * ‖θbar - θstar‖ ^ 2 / ((1 / 4 : ℝ) * 1) < 10 ∧
      (1 : ℝ) ≤ 2 * hΓ.isHermitian.minEigenvalue ∧
      (∀ z u t, ‖f z u t‖ ≤ 2) ∧
      IsPassifiedPlantSol A B L f x θ ∧
      IsPassificationOutputController L Γ 10 2 g θbar x θ ∧
      ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (2 / (2 * 1)) +
          (1 / 4) * 1 / (2 * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
  intro A H e₀ B L g θstar θbar Γ f x θ
  have hH : H.PosDef := posDef_one_fin_two
  have hΓ : Γ.PosDef := posDef_one_fin_one
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp := by
    ext i
    fin_cases i <;> simp [H, B, L, g, Matrix.mulVec, dotProduct]
  have hlyap : ∀ v : EuclideanSpace ℝ (Fin 2),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -(1 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
    intro v
    have h0 : θstar.ofLp = 0 := rfl
    rw [h0, Matrix.mulVec_zero, Matrix.vecMulVec_zero, add_zero]
    dsimp [H, A]
    rw [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    linarith
  have hκ_lb : (2 : ℝ) * ‖θbar - θstar‖ ^ 2 / ((1 / 4 : ℝ) * 1) < 10 := by
    simp [θbar, θstar]
  have hcond : (1 : ℝ) ≤ 2 * hΓ.isHermitian.minEigenvalue := by
    rw [Matrix.IsHermitian.minEigenvalue_one]
    norm_num
  have hf : ∀ z u t, ‖f z u t‖ ≤ 2 := fun _ _ _ ↦ by
    dsimp [f]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hx : IsPassifiedPlantSol A B L f x θ := by
    rw [isPassifiedPlantSol_iff]
    intro t _
    have hsum : passificationPlantF A B L (x t) (θ t) t +
        f (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t = 0 := by
      rw [passificationPlantF_def]
      dsimp [x, θ, f, A]
      rw [inner_zero_left, zero_smul, add_zero]
      ext i
      fin_cases i <;> simp [e₀, Matrix.mulVec, dotProduct]
    rw [hsum]
    exact hasDerivAt_const t _
  have hθ : IsPassificationOutputController L Γ 10 2 g θbar x θ := by
    rw [isPassificationOutputController_iff]
    intro t _
    have hy0 : (WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext j
      fin_cases j
      simp [L, x, e₀, Matrix.mulVec, dotProduct]
    have hrhs : -Γ.toEuclideanLin
        ((10 * ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ) • WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) +
          (2 : ℝ) • (θ t - θbar)) = 0 := by
      rw [hy0]
      simp [θ, θbar]
    rw [hrhs]
    exact hasDerivAt_const t _
  have hviol : ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
      √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (2 / (2 * 1)) +
        (1 / 4) * 1 / (2 * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
    have hx_norm : (fun t : ℝ ↦ ‖x t‖) = fun _ ↦ 2 := by
      ext t
      dsimp [x]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    rw [hx_norm, limsup_const, Matrix.IsHermitian.maxEigenvalue_one,
      Matrix.IsHermitian.minEigenvalue_one]
    norm_num
  exact ⟨hH, hΓ, hHB, hlyap, hκ_lb, hcond, hf, hx, hθ, hviol⟩

/-- **Erratum 5a counterexample (`θ^*` in place of `σ_*` in `(param)`, `main.tex` line 367)**:
on `n = 2, l = 1`, `A = -3 • 1`, `H = 1`, `B = e₀`,
`L = Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)`, `g = e₀^{(1)}`, `θ_* = -e₀^{(1)}` (scalar
`θ^* = -1`, `A_* = diag(-4, -3)`, `σ_* = 3`), `Δ_f = 1`, `f ≡ e₀`, `Γ = 1`, `α = 4`
(`α λ_min(Γ) = 4 ≥ σ_*`), `κ = 4`, `θ̄ = 3 • e₀^{(1)}`, `ε = 1 / 6`, the stationary trajectory
`x(t) ≡ e₀, θ(t) ≡ 2 • e₀^{(1)}` satisfies printed scalar `κ = 4 > -384 = α ‖θ̄ - θ_*‖² / (ε θ^*)`
and `α λ_min(Γ) > 0`, yet `limsup ‖x(t)‖ = 1` exceeds both printed `(error-bound)` (`2 / 3`) and
the repaired bound (`7 / 12` and `5 / 6`), because `κ = 4 < 128 = α ‖θ̄ - θ_*‖² / (ε σ_*)`. -/
theorem erratum5_passification_param_thetaStar_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : EuclideanSpace ℝ (Fin 2) := e₀
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let θstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let θbar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ e₀
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![2]
    ∃ (hH : H.PosDef) (hΓ : Γ.PosDef),
      H *ᵥ B.ofLp = L *ᵥ g.ofLp ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
          -(3 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) ∧
      (4 : ℝ) * ‖θbar - θstar‖ ^ 2 / ((1 / 6 : ℝ) * θstar.ofLp 0) < 4 ∧
      (3 : ℝ) ≤ 4 * hΓ.isHermitian.minEigenvalue ∧
      (∀ z u t, ‖f z u t‖ ≤ 1) ∧
      IsPassifiedPlantSol A B L f x θ ∧
      IsPassificationOutputController L Γ 4 4 g θbar x θ ∧
      ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (1 / 3) +
          (1 / 6) * 3 / (1 * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
  intro A H e₀ B L g θstar θbar Γ f x θ
  have hH : H.PosDef := posDef_one_fin_two
  have hΓ : Γ.PosDef := posDef_one_fin_one
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp := by
    ext i
    fin_cases i <;> simp [H, B, e₀, L, g, Matrix.mulVec, dotProduct]
  have hlyap : ∀ v : EuclideanSpace ℝ (Fin 2),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -(3 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
    intro v
    dsimp [H, A, B, e₀, L, θstar]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hdiff_sq : ‖θbar - θstar‖ ^ 2 = 16 := by
    have hsub : θbar - θstar = WithLp.toLp 2 ![4] := by
      ext i
      fin_cases i
      simp [θbar, θstar]
      norm_num
    rw [hsub, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have hκ_printed : (4 : ℝ) * ‖θbar - θstar‖ ^ 2 / ((1 / 6 : ℝ) * θstar.ofLp 0) < 4 := by
    rw [hdiff_sq]
    simp [θstar]
    norm_num
  have hcond : (3 : ℝ) ≤ 4 * hΓ.isHermitian.minEigenvalue := by
    rw [Matrix.IsHermitian.minEigenvalue_one]
    norm_num
  have hf : ∀ z u t, ‖f z u t‖ ≤ 1 := fun _ _ _ ↦ by simp [f, he₀_norm]
  have hy_eq : ∀ t, (WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) : EuclideanSpace ℝ (Fin 1)) = g := by
    intro t
    ext j
    fin_cases j
    simp [L, x, e₀, g, Matrix.mulVec, dotProduct]
  have hx : IsPassifiedPlantSol A B L f x θ := by
    rw [isPassifiedPlantSol_iff]
    intro t _
    have hsum : passificationPlantF A B L (x t) (θ t) t +
        f (x t) ⟪θ t, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ t = 0 := by
      rw [passificationPlantF_def, hy_eq t]
      have hin : ⟪θ t, g⟫_ℝ = 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp [θ, g, dotProduct]
      rw [hin]
      ext i
      fin_cases i
      · simp [A, B, x, f, e₀, Matrix.mulVec, dotProduct]
        ring
      · simp [A, B, x, f, e₀, Matrix.mulVec, dotProduct]
    rw [hsum]
    exact hasDerivAt_const t _
  have hθ : IsPassificationOutputController L Γ 4 4 g θbar x θ := by
    rw [isPassificationOutputController_iff]
    intro t _
    have hrhs : -Γ.toEuclideanLin
        ((4 * ⟪g, WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp)⟫_ℝ) • WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) +
          (4 : ℝ) • (θ t - θbar)) = 0 := by
      rw [hy_eq t]
      have hgg : ⟪g, g⟫_ℝ = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp [g, dotProduct]
      rw [hgg, mul_one]
      have hvec0 : (4 : ℝ) • g + (4 : ℝ) • (θ t - θbar) = 0 := by
        ext j
        fin_cases j
        simp [g, θ, θbar]
        ring
      rw [hvec0, map_zero, neg_zero]
    rw [hrhs]
    exact hasDerivAt_const t _
  have hviol : ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
      √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (1 / 3) +
        (1 / 6) * 3 / (1 * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
    have hx_norm : (fun t : ℝ ↦ ‖x t‖) = fun _ ↦ 1 := by ext t; simp [x, he₀_norm]
    rw [hx_norm, limsup_const, Matrix.IsHermitian.maxEigenvalue_one,
      Matrix.IsHermitian.minEigenvalue_one]
    norm_num
  exact ⟨hH, hΓ, hHB, hlyap, hκ_printed, hcond, hf, hx, hθ, hviol⟩

/-- **Erratum 5b counterexample (`α λ > 0` vs `α λ ≥ σ_*` in `(param)`, `main.tex` line 367)**:
on `n = 1, l = 1`, `A = -1`, `H = 1` (`λ⁺ = λ⁻ = 1`), `B = e₀ ≠ 0`, `L = 1`, `g = e₀ ≠ 0`
(`H B = L g = e₀`, `θ_* = 0`, `σ_* = 1`), `α = 1`, `ε = 1 / 2 > 0`, `θ̄ = (1 / 5) e₀`,
`κ = 81 / 1000 > 80 / 1000 = α ‖θ̄ - θ_*‖² / (ε σ_*)`, `Γ = 10⁻⁴ • 1`
(`0 < α λ_min(Γ) = 10⁻⁴ < 1 = σ_*`), and `Δ_f = 92 / 50 = 1.84 > 0`, the smooth periodic
closed-loop trajectory `x(t) = 2 cos³(10⁻³ t) e₀` with exact 3-harmonic periodic parameter
`θ(t)` satisfies `IsPassifiedPlantSol`, `IsPassificationOutputController`, and `‖f‖ ≤ Δ_f`, yet
`limsup_{t → ∞} ‖x(t)‖ = 2` violates both printed `(error-bound)` (`< 1.20`) and the repaired
state bound `passification_error_bound` (`< 1.98 < 2`). -/
theorem erratum5_passification_param_alphaLambda_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : EuclideanSpace ℝ (Fin 1) := e₀
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let g : EuclideanSpace ℝ (Fin 1) := e₀
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let θbar : EuclideanSpace ℝ (Fin 1) := (1 / 5 : ℝ) • e₀
    let lam : ℝ := 1 / 10000
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let κ : ℝ := 81 / 1000
    let Δf : ℝ := 92 / 50
    let ε : ℝ := 1 / 2
    let ω : ℝ := 1 / 1000
    let θ_s : ℝ → ℝ := fun t ↦
      1 / 5 - (81 / 800 : ℝ) -
        (243 / 1600 : ℝ) * ((1 / (1 + 400 : ℝ)) * Real.cos (2 * ω * t) +
          (20 / (1 + 400 : ℝ)) * Real.sin (2 * ω * t)) -
        (243 / 4000 : ℝ) * ((1 / (1 + 1600 : ℝ)) * Real.cos (4 * ω * t) +
          (40 / (1 + 1600 : ℝ)) * Real.sin (4 * ω * t)) -
        (81 / 8000 : ℝ) * ((1 / (1 + 3600 : ℝ)) * Real.cos (6 * ω * t) +
          (60 / (1 + 3600 : ℝ)) * Real.sin (6 * ω * t))
    let x_s : ℝ → ℝ := fun t ↦ 2 * Real.cos (ω * t) ^ 3
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (x_s t) • e₀
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (θ_s t) • e₀
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ t ↦
      (-6 * ω * Real.cos (ω * t) ^ 2 * Real.sin (ω * t) + (1 - θ_s t) * x_s t) • e₀
    ∃ (hH : H.PosDef) (hΓ : Γ.PosDef),
      B ≠ 0 ∧
      0 < Δf ∧
      0 < ε ∧
      H *ᵥ B.ofLp = L *ᵥ g.ofLp ∧
      (∀ v : EuclideanSpace ℝ (Fin 1),
        v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
          -(1 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) ∧
      0 < (1 : ℝ) * hΓ.isHermitian.minEigenvalue ∧
      (1 : ℝ) * hΓ.isHermitian.minEigenvalue < 1 ∧
      (1 : ℝ) * ‖θbar - θstar‖ ^ 2 / (ε * 1) < κ ∧
      (∀ z u t, ‖f z u t‖ ≤ Δf) ∧
      IsPassifiedPlantSol A B L f x θ ∧
      IsPassificationOutputController L Γ κ 1 g θbar x θ ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t‖) ∧
      ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / (2 * 1)) +
          ε * 1 / (Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) ∧
      ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
        √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / 1) +
          ε * 1 / (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
  intro e₀ A H B L g θstar θbar lam Γ κ Δf ε ω θ_s x_s x θ f
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have hB_ne : B ≠ 0 := fun h0 ↦ by dsimp [B] at h0; simp [h0] at he₀_norm
  have hH : H.PosDef := posDef_one_fin_one
  have hΓ : Γ.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.isHermitian_one.eq]
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
      have hlam : 0 < lam := by dsimp [lam]; norm_num
      simp only [Γ, star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
      nlinarith
  have hΓ_min : hΓ.isHermitian.minEigenvalue = lam := by
    obtain ⟨i, hi⟩ := hΓ.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    have htr := hΓ.isHermitian.trace_eq_sum_eigenvalues
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hΓ_tr : Γ.trace = lam := by simp [Γ, Matrix.trace]
    rw [Fin.sum_univ_one] at htr
    change Γ.trace = hΓ.isHermitian.eigenvalues 0 at htr
    linarith
  have hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp := by simp [H, B, L, g]
  have hlyap : ∀ v : EuclideanSpace ℝ (Fin 1),
      v.ofLp ⬝ᵥ (H *ᵥ ((A + Matrix.vecMulVec B.ofLp (L *ᵥ θstar.ofLp)) *ᵥ v.ofLp)) ≤
        -(1 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := fun v ↦ by
    have h0 : θstar.ofLp = 0 := rfl
    rw [h0, Matrix.mulVec_zero, Matrix.vecMulVec_zero, add_zero]
    dsimp [H, A]
    rw [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    linarith
  have hκ_lb : (1 : ℝ) * ‖θbar - θstar‖ ^ 2 / (ε * 1) < κ := by
    dsimp [θbar, θstar, ε, κ]
    rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearMap :=
        { toFun := fun r ↦ r • e₀
          map_add' := fun a b ↦ add_smul a b e₀
          map_smul' := fun c a ↦ by simp [mul_smul] }
      cont := by fun_prop }
  have hxs_abs : ∀ t, |x_s t| ≤ 2 := fun t ↦ by
    dsimp [x_s]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
    have hc := Real.abs_cos_le_one (ω * t)
    have hp : |Real.cos (ω * t)| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hc 3
    linarith
  have h1mθ_abs : ∀ t, |1 - θ_s t| ≤ 917 / 1000 := fun t ↦ by
    have hsplit : 1 - θ_s t = 721 / 800 +
        (243 / 1600 : ℝ) * ((1 / 401 : ℝ) * Real.cos (2 * ω * t) +
          (20 / 401 : ℝ) * Real.sin (2 * ω * t)) +
        (243 / 4000 : ℝ) * ((1 / 1601 : ℝ) * Real.cos (4 * ω * t) +
          (40 / 1601 : ℝ) * Real.sin (4 * ω * t)) +
        (81 / 8000 : ℝ) * ((1 / 3601 : ℝ) * Real.cos (6 * ω * t) +
          (60 / 3601 : ℝ) * Real.sin (6 * ω * t)) := by
      dsimp [θ_s]; ring
    rw [hsplit]
    have habs_lin : ∀ {a b u : ℝ}, 0 ≤ a → 0 ≤ b →
        |a * Real.cos u + b * Real.sin u| ≤ a + b := fun {a b u} ha hb ↦ by
      have hc := Real.abs_cos_le_one u
      have hs := Real.abs_sin_le_one u
      calc |a * Real.cos u + b * Real.sin u|
          ≤ |a * Real.cos u| + |b * Real.sin u| := abs_add_le _ _
        _ = a * |Real.cos u| + b * |Real.sin u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hc ha)
            (mul_le_mul_of_nonneg_left hs hb)
        _ = a + b := by ring
    have hb2 : |(1 / 401 : ℝ) * Real.cos (2 * ω * t) + (20 / 401 : ℝ) * Real.sin (2 * ω * t)| ≤
        21 / 401 := by
      have h :=
        habs_lin (a := 1 / 401) (b := 20 / 401) (u := 2 * ω * t) (by norm_num) (by norm_num)
      linarith
    have hb4 : |(1 / 1601 : ℝ) * Real.cos (4 * ω * t) + (40 / 1601 : ℝ) * Real.sin (4 * ω * t)| ≤
        41 / 1601 := by
      have h :=
        habs_lin (a := 1 / 1601) (b := 40 / 1601) (u := 4 * ω * t) (by norm_num) (by norm_num)
      linarith
    have hb6 : |(1 / 3601 : ℝ) * Real.cos (6 * ω * t) + (60 / 3601 : ℝ) * Real.sin (6 * ω * t)| ≤
        61 / 3601 := by
      have h :=
        habs_lin (a := 1 / 3601) (b := 60 / 3601) (u := 6 * ω * t) (by norm_num) (by norm_num)
      linarith
    have htri1 := abs_add_le
      (721 / 800 + (243 / 1600 : ℝ) * ((1 / 401 : ℝ) * Real.cos (2 * ω * t) +
          (20 / 401 : ℝ) * Real.sin (2 * ω * t)) +
        (243 / 4000 : ℝ) * ((1 / 1601 : ℝ) * Real.cos (4 * ω * t) +
          (40 / 1601 : ℝ) * Real.sin (4 * ω * t)))
      ((81 / 8000 : ℝ) * ((1 / 3601 : ℝ) * Real.cos (6 * ω * t) +
        (60 / 3601 : ℝ) * Real.sin (6 * ω * t)))
    have htri2 := abs_add_le
      (721 / 800 + (243 / 1600 : ℝ) * ((1 / 401 : ℝ) * Real.cos (2 * ω * t) +
          (20 / 401 : ℝ) * Real.sin (2 * ω * t)))
      ((243 / 4000 : ℝ) * ((1 / 1601 : ℝ) * Real.cos (4 * ω * t) +
        (40 / 1601 : ℝ) * Real.sin (4 * ω * t)))
    have htri3 := abs_add_le (721 / 800 : ℝ)
      ((243 / 1600 : ℝ) * ((1 / 401 : ℝ) * Real.cos (2 * ω * t) +
        (20 / 401 : ℝ) * Real.sin (2 * ω * t)))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 721 / 800),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 243 / 1600)] at htri3
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 243 / 4000)] at htri2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 81 / 8000)] at htri1
    linarith
  have hf_bnd : ∀ z u t, ‖f z u t‖ ≤ Δf := fun _ _ t ↦ by
    dsimp [f, Δf]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have hd_abs : |-6 * ω * Real.cos (ω * t) ^ 2 * Real.sin (ω * t)| ≤ 6 / 1000 := by
      have hc2 : Real.cos (ω * t) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (ω * t)) 2
      have hs1 := Real.abs_sin_le_one (ω * t)
      have habs_split : |-6 * ω * Real.cos (ω * t) ^ 2 * Real.sin (ω * t)| =
          (6 / 1000 : ℝ) * Real.cos (ω * t) ^ 2 * |Real.sin (ω * t)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos (ω * t)))]
        have hw6 : |-6 * ω| = 6 / 1000 := by dsimp [ω]; norm_num
        rw [hw6]
      rw [habs_split]
      nlinarith [abs_nonneg (Real.sin (ω * t)), sq_nonneg (Real.cos (ω * t))]
    have hprod_abs : |(1 - θ_s t) * x_s t| ≤ (917 / 1000) * 2 := by
      rw [abs_mul]
      exact mul_le_mul (h1mθ_abs t) (hxs_abs t) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hx_sol : IsPassifiedPlantSol A B L f x θ := by
    rw [isPassifiedPlantSol_iff]
    intro t _
    have hxs_d : HasDerivAt x_s (-6 * ω * Real.cos (ω * t) ^ 2 * Real.sin (ω * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        h1.cos
      have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s) ^ 3)
          ((3 : ℕ) * Real.cos (ω * t) ^ (3 - 1) * (-Real.sin (ω * t) * ω)) t := h2.pow 3
      refine (h3.const_mul 2).congr_deriv ?_
      push_cast; ring
    have hx_d : HasDerivAt x ((-6 * ω * Real.cos (ω * t) ^ 2 * Real.sin (ω * t)) • e₀) t :=
      ι.hasFDerivAt.comp_hasDerivAt t hxs_d
    refine hx_d.congr_deriv ?_
    rw [passificationPlantF_def]
    have hy : (WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) : EuclideanSpace ℝ (Fin 1)) = x_s t • e₀ := by
      ext i; fin_cases i; simp [L, x, e₀]
    rw [hy]
    have hin : ⟪θ t, x_s t • e₀⟫_ℝ = θ_s t * x_s t := by
      dsimp [θ]
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      simp
    rw [hin]
    ext i; fin_cases i
    simp [A, B, x, f, e₀, Matrix.mulVec, dotProduct]
    ring
  have hcos6 : ∀ u : ℝ, Real.cos u ^ 6 =
      (1 / 32 : ℝ) * (10 + 15 * Real.cos (2 * u) + 6 * Real.cos (4 * u) + Real.cos (6 * u)) := by
    intro u
    have hc2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
    have hc4 : Real.cos (4 * u) = 2 * Real.cos (2 * u) ^ 2 - 1 := by
      rw [show 4 * u = 2 * (2 * u) by ring, Real.cos_two_mul]
    have hc6 : Real.cos (6 * u) = 4 * Real.cos (2 * u) ^ 3 - 3 * Real.cos (2 * u) := by
      rw [show 6 * u = 3 * (2 * u) by ring, Real.cos_three_mul]
    rw [hc6, hc4, hc2]
    ring
  have hharm : ∀ (k t : ℝ),
      let D : ℝ := 1 + k ^ 2
      HasDerivAt (fun s : ℝ ↦ (1 / D) * Real.cos (k * lam * s) + (k / D) * Real.sin (k * lam * s))
        (-lam * ((1 / D) * Real.cos (k * lam * t) + (k / D) * Real.sin (k * lam * t)) +
          lam * Real.cos (k * lam * t)) t := by
    intro k t D
    have hlin : HasDerivAt (fun s : ℝ ↦ k * lam * s) (k * lam) t := by
      simpa using (hasDerivAt_id t).const_mul (k * lam)
    have hd := (hlin.cos.const_mul (1 / D)).add (hlin.sin.const_mul (k / D))
    refine hd.congr_deriv ?_
    have hD_ne : D ≠ 0 := by dsimp [D]; positivity
    dsimp [D]
    field_simp [hD_ne]
    ring
  have hθ_sol : IsPassificationOutputController L Γ κ 1 g θbar x θ := by
    rw [isPassificationOutputController_iff]
    intro t _
    have h20 : (20 : ℝ) * lam = 2 * ω := by dsimp [lam, ω]; norm_num
    have h40 : (40 : ℝ) * lam = 4 * ω := by dsimp [lam, ω]; norm_num
    have h60 : (60 : ℝ) * lam = 6 * ω := by dsimp [lam, ω]; norm_num
    have hd20 := hharm 20 t
    have hd40 := hharm 40 t
    have hd60 := hharm 60 t
    simp only [h20, show (20 : ℝ) ^ 2 = 400 by norm_num] at hd20
    simp only [h40, show (40 : ℝ) ^ 2 = 1600 by norm_num] at hd40
    simp only [h60, show (60 : ℝ) ^ 2 = 3600 by norm_num] at hd60
    have hθs_d : HasDerivAt θ_s (-lam * (κ * x_s t ^ 2 + (θ_s t - 1 / 5))) t := by
      have hd_const : HasDerivAt (fun _ : ℝ ↦ (1 / 5 : ℝ) - (81 / 800 : ℝ)) 0 t :=
        hasDerivAt_const t _
      have hd_all := ((hd_const.sub (hd20.const_mul (243 / 1600 : ℝ))).sub
        (hd40.const_mul (243 / 4000 : ℝ))).sub (hd60.const_mul (81 / 8000 : ℝ))
      refine hd_all.congr_deriv ?_
      have hx2 : x_s t ^ 2 =
          (1 / 8 : ℝ) * (10 + 15 * Real.cos (2 * ω * t) + 6 * Real.cos (4 * ω * t) +
            Real.cos (6 * ω * t)) := by
        dsimp [x_s]
        calc (2 * Real.cos (ω * t) ^ 3) ^ 2 = 4 * Real.cos (ω * t) ^ 6 := by ring
          _ = (1 / 8 : ℝ) * (10 + 15 * Real.cos (2 * ω * t) + 6 * Real.cos (4 * ω * t) +
                Real.cos (6 * ω * t)) := by
              rw [hcos6 (ω * t), show 2 * (ω * t) = 2 * ω * t by ring,
                show 4 * (ω * t) = 4 * ω * t by ring, show 6 * (ω * t) = 6 * ω * t by ring]
              ring
      rw [hx2]
      dsimp [θ_s, κ]
      ring
    have hθ_d := ι.hasFDerivAt.comp_hasDerivAt t hθs_d
    refine hθ_d.congr_deriv ?_
    have hy : (WithLp.toLp 2 (Lᵀ *ᵥ (x t).ofLp) : EuclideanSpace ℝ (Fin 1)) = x_s t • e₀ := by
      ext i; fin_cases i; simp [L, x, e₀]
    rw [hy]
    have hgy : ⟪g, x_s t • e₀⟫_ℝ = x_s t := by
      dsimp [g]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      ring
    rw [hgy]
    ext i; fin_cases i
    simp [ι, Γ, θ, θbar, e₀]
    ring
  have hx_norm_le : ∀ t, ‖x t‖ ≤ 2 := fun t ↦ by
    dsimp [x]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    exact hxs_abs t
  have hx_norm_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t‖) :=
    Filter.isBoundedUnder_of ⟨2, hx_norm_le⟩
  have hlim_ge : (2 : ℝ) ≤ limsup (fun t ↦ ‖x t‖) atTop := by
    refine Filter.le_limsup_of_frequently_le ?_ hx_norm_bdd
    rw [Filter.frequently_atTop]
    intro T
    obtain ⟨N, hN⟩ := exists_nat_ge (T / (2000 * Real.pi))
    let tN : ℝ := (N : ℝ) * (2000 * Real.pi)
    have hpi_pos : 0 < 2000 * Real.pi := by positivity
    have htN_ge : T ≤ tN := (div_le_iff₀ hpi_pos).mp hN
    refine ⟨tN, htN_ge, ?_⟩
    have hωt : ω * tN = (N : ℝ) * (2 * Real.pi) := by dsimp [ω, tN]; ring
    have hx_tN : ‖x tN‖ = 2 := by
      dsimp [x, x_s]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, hωt, Real.cos_nat_mul_two_pi]
      norm_num
    linarith
  have hnot_repaired : ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
      √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / 1) +
        ε * 1 / (2 * Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
    rw [Matrix.IsHermitian.maxEigenvalue_one, Matrix.IsHermitian.minEigenvalue_one]
    dsimp [Δf, ε]
    intro hle
    have hval :
        √((1 : ℝ) / 1) * (92 / 50 / 1) + 1 / 2 * 1 / (2 * (92 / 50) * √(1 * 1)) < 2 := by
      simp only [div_one, mul_one, Real.sqrt_one, one_mul]
      norm_num
    linarith
  have hnot_printed : ¬ (limsup (fun t ↦ ‖x t‖) atTop ≤
      √(hH.isHermitian.maxEigenvalue / hH.isHermitian.minEigenvalue) * (Δf / (2 * 1)) +
        ε * 1 / (Δf * √(hH.isHermitian.maxEigenvalue * hH.isHermitian.minEigenvalue))) := by
    rw [Matrix.IsHermitian.maxEigenvalue_one, Matrix.IsHermitian.minEigenvalue_one]
    dsimp [Δf, ε]
    intro hle
    have hval : √((1 : ℝ) / 1) * (92 / 50 / (2 * 1)) + 1 / 2 * 1 / (92 / 50 * √(1 * 1)) < 2 := by
      simp only [div_one, mul_one, Real.sqrt_one, one_mul]
      norm_num
    linarith
  exact ⟨hH, hΓ, hB_ne, by dsimp [Δf]; norm_num, by dsimp [ε]; norm_num, hHB, hlyap,
    by rw [hΓ_min]; dsimp [lam]; norm_num,
    by rw [hΓ_min]; dsimp [lam]; norm_num,
    hκ_lb, hf_bnd, hx_sol, hθ_sol, hx_norm_bdd, hnot_printed, hnot_repaired⟩

end Errata4And5

end Papers.arxiv_2503_20378
