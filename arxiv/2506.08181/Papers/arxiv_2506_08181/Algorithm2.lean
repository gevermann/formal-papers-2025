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

public import Papers.arxiv_2506_08181.HessianFiniteDifferences

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Derivative-Free M-CRM (Algorithm 2), Complexity, and Stopping Guarantees

This module formalizes the derivative-free Multiobjective Cubic Regularization Method (Algorithm 2),
its Step 1.1 finite-difference residual guarantees, single-step and full-trace well-definedness,
explicit dimension-dependent iteration and function-evaluation complexity bounds, and practical
derivative-free stopping guarantees from Subsection 3.3.2 of `arXiv:2506.08181v1` over
`EuclideanSpace ℝ (Fin n)`, proved under standard Lean axioms:

- **Algorithm 2 specification, step-size rule, and well-definedness**: unified step size
  `alg2StepSize`, configuration constructor `alg2Config` (`κGBar = L * n ^ ((1 - 2 * β) / 2)`,
  `κHBar = L * n ^ (1 - β)`), joint residual verification `alg2_step_valid_residuals` for
  `centralFDGrad` and `symmetrizeFDMatrix ∘ symFourPtFDMatrix` whenever `x_curr ≠ x_prev`,
  execution-trace predicate `IsAlg2Trace`, single-outer-step termination `exists_alg2_outer_step`,
  and full-trace existence `exists_isAlg2Trace`.
- **Dimension-scaling iteration and function-evaluation complexity**: dimension- and
  `β`-independent base constant `alg2BaseConst`, explicit `n ^ (3 * (1 - β) / 2)` bound
  `deltaZero_alg2Config_le` for `β ∈ [0, 1]`, and `alg2_MCRM_complexity` proving
  `O(n ^ (3 * (1 - β) / 2) * ε ^ (-3 / 2))` outer-iteration complexity together with the
  `O(m * n ^ ((7 - 3 * β) / 2) * ε ^ (-3 / 2))` leading function-evaluation bound for
  `δ = m * (2 + 2 * n + 4 * n ^ 2)` evaluations per inner iteration.
- **Derivative-free stopping criterion and optimality guarantee**: weighted approximate-gradient
  bound `norm_weightedApproxGrad_le`, eventual termination `eventually_alg2_stopping_criterion` of
  both `‖∑ j, λ_{t,j} ∇ F̄_j(x_t)‖ ≤ ε` and `‖x_t - x_{t-1}‖ ^ 2 ≤ ε`, and the
  `((1 + α * κGBar) * ε)`-approximate Pareto criticality certificate
  `isApproxParetoCritical_of_alg2_stopping`.

## Main declarations

- `Papers.arxiv_2506_08181.alg2StepSize`, `Papers.arxiv_2506_08181.alg2Config`,
  `Papers.arxiv_2506_08181.alg2_step_valid_residuals`
- `Papers.arxiv_2506_08181.IsAlg2Trace`, `Papers.arxiv_2506_08181.exists_alg2_outer_step`,
  `Papers.arxiv_2506_08181.exists_isAlg2Trace`
- `Papers.arxiv_2506_08181.alg2BaseConst`, `Papers.arxiv_2506_08181.deltaZero_alg2Config_le`,
  `Papers.arxiv_2506_08181.alg2_MCRM_complexity`
- `Papers.arxiv_2506_08181.norm_weightedApproxGrad_le`,
  `Papers.arxiv_2506_08181.eventually_alg2_stopping_criterion`,
  `Papers.arxiv_2506_08181.isApproxParetoCritical_of_alg2_stopping`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Subsection 3.3.2, lines 1208–1272):
- Algorithm 2 (lines 1208–1249): `alg2StepSize`, `alg2Config`, `alg2_step_valid_residuals`,
  `IsAlg2Trace`, `exists_alg2_outer_step`, `exists_isAlg2Trace`.
- Remark 3.15(i) (`\label{rem:a90}`, lines 1252–1257): `alg2BaseConst`, `deltaZero_alg2Config_le`,
  `alg2_MCRM_complexity`.
- Remark 3.15(ii) (`\label{rem:a90}`, lines 1257–1272): `norm_weightedApproxGrad_le`,
  `eventually_alg2_stopping_criterion`, `isApproxParetoCritical_of_alg2_stopping`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient

section Algorithm2SpecAndWellDefinedness

/-- Unified finite-difference step size prescribed at inner iteration `i` of Algorithm 2:
`min (√6 / (n ^ β * α ^ (i - 1)) ^ (1 / 2)) (3 / (2 * n ^ β * α ^ (i - 1))) * ‖x_curr - x_prev‖`.
-/
noncomputable def alg2StepSize {n : ℕ} (β α : ℝ) (i : ℕ)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min (Real.sqrt 6 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ))
    (3 / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) * ‖x_curr - x_prev‖

/-- Definitional unfolding of `alg2StepSize`. -/
theorem alg2StepSize_def {n : ℕ} (β α : ℝ) (i : ℕ)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) :
    alg2StepSize β α i x_prev x_curr =
      min (Real.sqrt 6 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ))
        (3 / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) * ‖x_curr - x_prev‖ := by
  rfl

/-- Evaluation formula for `alg2StepSize`. -/
@[simp, grind =]
theorem alg2StepSize_apply {n : ℕ} (β α : ℝ) (i : ℕ)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) :
    alg2StepSize β α i x_prev x_curr =
      min (Real.sqrt 6 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ))
        (3 / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) * ‖x_curr - x_prev‖ := by
  rfl

/-- Algorithm 1 configuration associated with Derivative-Free M-CRM (Algorithm 2), setting
`κGBar = L * n ^ ((1 - 2 * β) / 2)` and `κHBar = L * n ^ (1 - β)`. -/
noncomputable def alg2Config {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    MCRMConfig n m where
  x₀ := x₀
  x₁ := x₁
  σ₁ := σ₁
  θ := θ
  α := α
  κGBar := L * (n : ℝ) ^ ((1 - 2 * β) / 2)
  κHBar := L * (n : ℝ) ^ (1 - β)
  hσ₁ := hσ₁
  hθ := hθ
  hα := hα
  hκG := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  hκH := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Definitional unfolding of `alg2Config`. -/
theorem alg2Config_def {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL =
      { x₀ := x₀, x₁ := x₁, σ₁ := σ₁, θ := θ, α := α,
        κGBar := L * (n : ℝ) ^ ((1 - 2 * β) / 2),
        κHBar := L * (n : ℝ) ^ (1 - β),
        hσ₁ := hσ₁, hθ := hθ, hα := hα,
        hκG := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        hκH := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg n) _) } := by
  rfl

/-- Initial auxiliary point of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_x₀ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).x₀ = x₀ := by
  rfl

/-- Starting iterate of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_x₁ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).x₁ = x₁ := by
  rfl

/-- Initial regularization parameter of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_σ₁ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).σ₁ = σ₁ := by
  rfl

/-- Subproblem tolerance of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_θ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).θ = θ := by
  rfl

/-- Geometric scaling factor of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_α {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).α = α := by
  rfl

/-- Gradient error constant `κGBar = L * n ^ ((1 - 2 * β) / 2)` of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_κGBar {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).κGBar =
      L * (n : ℝ) ^ ((1 - 2 * β) / 2) := by
  rfl

/-- Hessian error constant `κHBar = L * n ^ (1 - β)` of `alg2Config`. -/
@[simp, grind =]
theorem alg2Config_κHBar {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).κHBar =
      L * (n : ℝ) ^ (1 - β) := by
  rfl

/-- Whenever `x_curr ≠ x_prev`, `centralFDGrad` and `symmetrizeFDMatrix ∘ symFourPtFDMatrix`
evaluated at `h = alg2StepSize β α i x_prev x_curr` jointly satisfy both inner-step residual bounds
with `κGBar = maxLipschitzConst L_vec * n ^ ((1 - 2 * β) / 2)` and
`κHBar = maxLipschitzConst L_vec * n ^ (1 - β)`. -/
theorem alg2_step_valid_residuals {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {β α : ℝ} (_hβ : 0 ≤ β) (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev) (j : Fin m) :
    let h := alg2StepSize β α i x_prev x_curr
    let L := maxLipschitzConst L_vec
    ‖gradResidual F (centralFDGrad F h x_curr) x_curr j‖ ≤
        (L * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2 ∧
      ‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x_curr)) x_curr j‖ ≤
        (L * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
  intro h L
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα_pow : 0 < α ^ ((i : ℤ) - 1) := zpow_pos (zero_lt_one.trans hα) _
  have hden1 : 0 < (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β) hα_pow
  have hden_rpow : 0 < ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hden1 _
  have hdx_pos : 0 < ‖x_curr - x_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh_pos : 0 < h := by
    simp only [h, alg2StepSize_apply]
    refine mul_pos (lt_min ?_ ?_) hdx_pos
    · exact div_pos (Real.sqrt_pos.mpr (by norm_num)) hden_rpow
    · exact div_pos (by norm_num) (mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hn_pos β))
        hα_pow)
  have hh_le1 : h ≤ Real.sqrt 6 * ‖x_curr - x_prev‖ /
      ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) := by
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hdx_pos.le
  have hh_le2 : h ≤ 3 * ‖x_curr - x_prev‖ / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) := by
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hdx_pos.le
  have hLj_le : L_vec j ≤ L := le_maxLipschitzConst L_vec j
  refine ⟨?_, ?_⟩
  · have hsq_le := pow_le_pow_left₀ hh_pos.le hh_le1 2
    have hsq_den : (((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ)) ^ 2 =
        (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hden1.le]
      norm_num
    have h1 := norm_gradResidual_centralFDGrad_le hF hh_pos x_curr j
    calc
      ‖gradResidual F (centralFDGrad F h x_curr) x_curr j‖
          ≤ (Real.sqrt n * L_vec j / 6) *
              (Real.sqrt 6 * ‖x_curr - x_prev‖ /
                ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ)) ^ 2 :=
            h1.trans (mul_le_mul_of_nonneg_left hsq_le (by have := hF.nonneg j; positivity))
      _ = L_vec j * (Real.sqrt n / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) *
            ‖x_curr - x_prev‖ ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), hsq_den]
          ring
      _ = (L_vec j * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
            ‖x_curr - x_prev‖ ^ 2 := by
          rw [rpow_dim_step_ident hα i]
          ring
      _ ≤ (L * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2 := by
          have := hα_pow.le
          have := (Real.rpow_pos_of_pos hn_pos ((1 - 2 * β) / 2)).le
          gcongr
  · have hrpow_div : (n : ℝ) / (n : ℝ) ^ β = (n : ℝ) ^ (1 - β) := by
      rw [Real.rpow_sub hn_pos 1 β, Real.rpow_one]
    have h2 := norm_hessResidual_symFourPtFD_le hF hh_pos x_curr j
    calc
      ‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x_curr)) x_curr j‖
          ≤ (2 * (n : ℝ) * L_vec j / 3) *
              (3 * ‖x_curr - x_prev‖ / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) :=
            h2.trans (mul_le_mul_of_nonneg_left hh_le2 (by have := hF.nonneg j; positivity))
      _ = L_vec j * ((n : ℝ) / (n : ℝ) ^ β) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
          field_simp [hα_pow.ne', (Real.rpow_pos_of_pos hn_pos β).ne']
      _ = (L_vec j * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
          rw [hrpow_div]
      _ ≤ (L * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
          have := hα_pow.le
          have := (Real.rpow_pos_of_pos hn_pos (1 - β)).le
          gcongr

/-- Predicate characterizing an Algorithm 2 execution trace: `x₀ ≠ x₁`, `0 ≤ β`, and at every
visited inner step `(t, k)` (`t ≥ 1`, `k ≤ tr.iAcc t`, `σ₁ ≤ α ^ (k - 1) * tr.σ t`) with
`tr.x t ≠ tr.x (t - 1)`, the trial gradient and Hessian approximations are computed via
`centralFDGrad` and `symmetrizeFDMatrix ∘ symFourPtFDMatrix` at
`alg2StepSize β α k (tr.x (t - 1)) (tr.x t)`. -/
def IsAlg2Trace {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {β σ₁ θ α L : ℝ}
    {hσ₁ : 0 < σ₁} {hθ : 0 ≤ θ} {hα : 1 < α} {hL : 0 ≤ L}
    (tr : MCRMTrace F (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL)) : Prop :=
  x₀ ≠ x₁ ∧ 0 ≤ β ∧
    ∀ t ≥ 1, ∀ k ≤ tr.iAcc t,
      σ₁ ≤ α ^ ((k : ℤ) - 1) * tr.σ t →
      tr.x t ≠ tr.x (t - 1) →
        let h := alg2StepSize β α k (tr.x (t - 1)) (tr.x t)
        tr.gTrial t k = centralFDGrad F h (tr.x t) ∧
          tr.hTrial t k = symmetrizeFDMatrix (symFourPtFDMatrix F h (tr.x t))

/-- Definitional unfolding of `IsAlg2Trace`. -/
theorem isAlg2Trace_def {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {β σ₁ θ α L : ℝ}
    {hσ₁ : 0 < σ₁} {hθ : 0 ≤ θ} {hα : 1 < α} {hL : 0 ≤ L}
    (tr : MCRMTrace F (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL)) :
    IsAlg2Trace tr =
      (x₀ ≠ x₁ ∧ 0 ≤ β ∧
        ∀ t ≥ 1, ∀ k ≤ tr.iAcc t,
          σ₁ ≤ α ^ ((k : ℤ) - 1) * tr.σ t →
          tr.x t ≠ tr.x (t - 1) →
            let h := alg2StepSize β α k (tr.x (t - 1)) (tr.x t)
            tr.gTrial t k = centralFDGrad F h (tr.x t) ∧
              tr.hTrial t k = symmetrizeFDMatrix (symFourPtFDMatrix F h (tr.x t))) := by
  rfl

/-- Logical characterization of `IsAlg2Trace`. -/
@[simp, grind =]
theorem isAlg2Trace_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {β σ₁ θ α L : ℝ}
    {hσ₁ : 0 < σ₁} {hθ : 0 ≤ θ} {hα : 1 < α} {hL : 0 ≤ L}
    {tr : MCRMTrace F (alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL)} :
    IsAlg2Trace tr ↔
      x₀ ≠ x₁ ∧ 0 ≤ β ∧
        ∀ t ≥ 1, ∀ k ≤ tr.iAcc t,
          σ₁ ≤ α ^ ((k : ℤ) - 1) * tr.σ t →
          tr.x t ≠ tr.x (t - 1) →
            let h := alg2StepSize β α k (tr.x (t - 1)) (tr.x t)
            tr.gTrial t k = centralFDGrad F h (tr.x t) ∧
              tr.hTrial t k = symmetrizeFDMatrix (symFourPtFDMatrix F h (tr.x t)) := by
  rfl

/-- Single-outer-step well-definedness of Algorithm 2: at any outer state `(x_prev, x_curr, σ_curr)`
with `x_curr ≠ x_prev` and `0 < σ_curr`, evaluating `centralFDGrad` and
`symmetrizeFDMatrix ∘ symFourPtFDMatrix` at `alg2StepSize β α k x_prev x_curr` admits approximate
KKT candidate sequences `(xCand, lamCand)` and a finite minimal accepted inner index `i` producing
a valid accepted iterate `(xCand i, lamCand i, α ^ (i - 1) * σ_curr)`. -/
theorem exists_alg2_outer_step {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {β σ₁ θ α : ℝ}
    (hβ : 0 ≤ β) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev)
    {σ_curr : ℝ} (hσ_curr : 0 < σ_curr) :
    let L := maxLipschitzConst L_vec
    let cfg := alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα
      (maxLipschitzConst_nonneg hF.nonneg)
    let gStep : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k ↦
      centralFDGrad F (alg2StepSize β α k x_prev x_curr) x_curr
    let hStep : ℕ → Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ symmetrizeFDMatrix
        (symFourPtFDMatrix F (alg2StepSize β α k x_prev x_curr) x_curr)
    ∃ (xCand : ℕ → EuclideanSpace ℝ (Fin n)) (lamCand : ℕ → Fin m → ℝ) (i : ℕ),
      (∀ k : ℕ, σ₁ ≤ α ^ ((k : ℤ) - 1) * σ_curr →
        IsValidInnerStep F cfg x_prev x_curr σ_curr k
          (gStep k) (hStep k) (xCand k) (lamCand k)) ∧
      σ₁ ≤ α ^ ((i : ℤ) - 1) * σ_curr ∧
      IsLineSearchAccepted F α x_prev x_curr (xCand i) σ_curr i ∧
      ∀ k < i, σ₁ ≤ α ^ ((k : ℤ) - 1) * σ_curr →
        ¬ IsLineSearchAccepted F α x_prev x_curr (xCand k) σ_curr k := by
  intro L cfg gStep hStep
  classical
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let pair : ℕ → EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) := fun k ↦
    let hex := exists_isApproxKKTPair (gStep k) (hStep k) x_curr
      (mul_pos (pow_pos hα_pos k) hσ_curr) hθ
    (hex.choose, hex.choose_spec.choose)
  have hkkt : ∀ k : ℕ,
      IsApproxKKTPair (gStep k) (hStep k) x_curr (cfg.α ^ k * σ_curr) cfg.θ
        (pair k).1 (pair k).2 := by
    intro k
    simpa only [cfg, alg2Config_α, alg2Config_θ] using
      (exists_isApproxKKTPair (gStep k) (hStep k) x_curr
        (mul_pos (pow_pos hα_pos k) hσ_curr) hθ).choose_spec.choose_spec
  have hvalid : ∀ k : ℕ, σ₁ ≤ α ^ ((k : ℤ) - 1) * σ_curr →
      IsValidInnerStep F cfg x_prev x_curr σ_curr k
        (gStep k) (hStep k) (pair k).1 (pair k).2 := by
    intro k hkσ
    refine isValidInnerStep_iff.mpr ⟨?_, ?_, ?_, hkkt k⟩
    · simpa only [cfg, alg2Config_σ₁, alg2Config_α] using hkσ
    · intro j
      simpa only [cfg, alg2Config_κGBar, alg2Config_α, L] using
        (alg2_step_valid_residuals hF hβ hα k hx j).1
    · intro j
      simpa only [cfg, alg2Config_κHBar, alg2Config_α, L] using
        (alg2_step_valid_residuals hF hβ hα k hx j).2
  obtain ⟨i0, hi0_ge, hi0_acc⟩ := exists_innerStep_acceptance hF cfg hσ_curr
  have hi0_ge' : σ₁ ≤ α ^ ((i0 : ℤ) - 1) * σ_curr := by
    simpa only [cfg, alg2Config_σ₁, alg2Config_α] using hi0_ge
  have hex_acc : ∃ k : ℕ, σ₁ ≤ α ^ ((k : ℤ) - 1) * σ_curr ∧
      IsLineSearchAccepted F α x_prev x_curr (pair k).1 σ_curr k := by
    refine ⟨i0, hi0_ge', ?_⟩
    simpa only [cfg, alg2Config_α] using hi0_acc i0 le_rfl (hvalid i0 hi0_ge')
  let i := Nat.find hex_acc
  have hi_spec := Nat.find_spec hex_acc
  refine ⟨fun k ↦ (pair k).1, fun k ↦ (pair k).2, i, hvalid, hi_spec.1, hi_spec.2,
    fun k hk hkσ hacc ↦ Nat.find_min hex_acc hk ⟨hkσ, hacc⟩⟩

/-- Unconditional existence of an infinite Algorithm 2 execution trace `tr` satisfying
`IsAlg2Trace` for any `x₀ ≠ x₁`, `0 ≤ β`, `0 < σ₁`, `0 ≤ θ`, and `1 < α` under
`HasLipschitzHessian F L_vec`. -/
theorem exists_isAlg2Trace {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} (hx01 : x₀ ≠ x₁)
    {β σ₁ θ α : ℝ} (hβ : 0 ≤ β) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) :
    ∃ tr : MCRMTrace F (alg2Config (m := m) x₀ x₁ β σ₁ θ α (maxLipschitzConst L_vec)
        hσ₁ hθ hα (maxLipschitzConst_nonneg hF.nonneg)),
      IsAlg2Trace tr := by
  classical
  let L := maxLipschitzConst L_vec
  let cfg := alg2Config (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα (maxLipschitzConst_nonneg hF.nonneg)
  let gApprox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ →
      Fin m → EuclideanSpace ℝ (Fin n) :=
    fun xp xc _sc k ↦
      if xc = xp then fun j ↦ gradient (fun y ↦ F y j) xc
      else centralFDGrad F (alg2StepSize β α k xp xc) xc
  let hApprox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℕ →
      Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun xp xc _sc k ↦
      if xc = xp then fun j ↦ hessianOp (fun y ↦ F y j) xc
      else symmetrizeFDMatrix (symFourPtFDMatrix F (alg2StepSize β α k xp xc) xc)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨tr, htr⟩ := exists_mcrmTrace_of_step11 hF cfg gApprox hApprox
    (fun xp xc {_sc} _hsc k _hkσ ↦ by
      by_cases hxp : xc = xp
      · simp only [gApprox, hApprox, hxp, ↓reduceIte, cfg, alg2Config_α]
        have hpow_nn : 0 ≤ α ^ ((k : ℤ) - 1) := (zpow_pos hα_pos _).le
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [gradResidual_def, sub_self, norm_zero]
          exact mul_nonneg (div_nonneg cfg.hκG hpow_nn) (sq_nonneg _)
        · rw [hessResidual_def, sub_self, norm_zero]
          exact mul_nonneg (div_nonneg cfg.hκH hpow_nn) (norm_nonneg _)
      · simp only [gApprox, hApprox, hxp, ↓reduceIte, cfg, alg2Config_κGBar, alg2Config_κHBar,
          alg2Config_α, L]
        exact ⟨fun j ↦ (alg2_step_valid_residuals hF hβ hα k hxp j).1,
          fun j ↦ (alg2_step_valid_residuals hF hβ hα k hxp j).2⟩)
  refine ⟨tr, isAlg2Trace_iff.mpr ⟨hx01, hβ, fun t ht k _hk _hkσ hne ↦ ?_⟩⟩
  rcases htr t ht k with ⟨hg_eq, hh_eq⟩
  simp only [gApprox, hApprox, hne, ↓reduceIte] at hg_eq hh_eq
  exact ⟨hg_eq, hh_eq⟩

end Algorithm2SpecAndWellDefinedness

section Algorithm2ComplexityAndStopping

/-- Dimension- and `β`-independent base complexity constant for Derivative-Free M-CRM (Algorithm 2):
`((L + 2 * θ + (σ₁ + 2 * L * (1 + 9 * α) + 4 * L) * α) / 2) ^ (3 / 2 : ℝ)`. -/
noncomputable def alg2BaseConst {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) : ℝ :=
  ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 9 * cfg.α) + 4 * L) * cfg.α) / 2 : ℝ) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `alg2BaseConst`. -/
theorem alg2BaseConst_def {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    alg2BaseConst cfg L =
      ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 9 * cfg.α) + 4 * L) * cfg.α) / 2 : ℝ) ^
        (3 / 2 : ℝ) := by
  rfl

/-- Evaluation formula for `alg2BaseConst`. -/
@[simp, grind =]
theorem alg2BaseConst_apply {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    alg2BaseConst cfg L =
      ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 9 * cfg.α) + 4 * L) * cfg.α) / 2 : ℝ) ^
        (3 / 2 : ℝ) := by
  rfl

/-- Nonnegativity `0 ≤ alg2BaseConst cfg L` when `0 ≤ L`. -/
theorem alg2BaseConst_nonneg {n m : ℕ} (cfg : MCRMConfig n m) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ alg2BaseConst cfg L := by
  rw [alg2BaseConst_def]
  have := cfg.hθ
  have := cfg.hσ₁
  have := cfg.hα
  positivity

/-- Explicit dimension-scaling upper bound on `deltaZero` for Algorithm 2 (`κGBar = L * n ^
((1 - 2 * β) / 2)`, `κHBar = L * n ^ (1 - β)`): for `n ≥ 1`, `0 ≤ L`, and `β ∈ [0, 1]`,
`deltaZero cfg L ≤ alg2BaseConst cfg L * n ^ (3 * (1 - β) / 2)`. -/
theorem deltaZero_alg2Config_le {n m : ℕ} [NeZero n]
    {cfg : MCRMConfig n m} {L β : ℝ} (hL : 0 ≤ L) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hG : cfg.κGBar = L * (n : ℝ) ^ ((1 - 2 * β) / 2))
    (hH : cfg.κHBar = L * (n : ℝ) ^ (1 - β)) :
    deltaZero cfg L ≤ alg2BaseConst cfg L * (n : ℝ) ^ (3 * (1 - β) / 2) := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
  have hα_nn : 0 ≤ cfg.α := (zero_lt_one.trans cfg.hα).le
  let E : ℝ := (n : ℝ) ^ (1 - β)
  have hE_ge1 : 1 ≤ E := Real.one_le_rpow hn_ge1 (by linarith [hβ.2])
  have hE_nn : 0 ≤ E := zero_le_one.trans hE_ge1
  have hG_le : cfg.κGBar ≤ L * E := by
    rw [hG]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hL
  have h2G_H : 2 * cfg.κGBar + cfg.κHBar ≤ 3 * L * E := by
    linarith [hH]
  have hσ_le : sigmaMax cfg L ≤ cfg.σ₁ + 2 * (L + 3 * cfg.α * (3 * L * E)) := by
    rw [sigmaMax_apply]
    have hm := mul_le_mul_of_nonneg_left h2G_H (by positivity : 0 ≤ 3 * cfg.α)
    linarith
  let b0 : ℝ := (L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 9 * cfg.α) + 4 * L) * cfg.α) / 2
  have hb0_nn : 0 ≤ b0 := by
    have := cfg.hθ
    have := cfg.hσ₁
    have := cfg.hα
    positivity
  let a0 : ℝ := (L + 2 * cfg.θ + (sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar) * cfg.α) / 2
  have ha0_nn : 0 ≤ a0 := by
    have := (sigmaMax_pos cfg hL).le
    have := cfg.hθ
    have := cfg.hα
    have := cfg.hκG
    have := cfg.hκH
    positivity
  let a1 : ℝ :=
    (L + 2 * cfg.θ + ((cfg.σ₁ + 2 * (L + 3 * cfg.α * (3 * L * E))) + 4 * L * E) * cfg.α) / 2
  have ha0_a1 : a0 ≤ a1 := by
    have hsum_inner :
        sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar ≤
          (cfg.σ₁ + 2 * (L + 3 * cfg.α * (3 * L * E))) + 4 * L * E := by
      linarith [hH]
    have hmul_α := mul_le_mul_of_nonneg_right hsum_inner hα_nn
    dsimp only [a0, a1]
    linarith
  have ha1_b0 : a1 ≤ b0 * E := by
    have hident :
        b0 * E - a1 = ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L) * cfg.α) / 2) * (E - 1) := by
      dsimp only [a1, b0]
      ring
    have hcoef_nn : 0 ≤ (L + 2 * cfg.θ + (cfg.σ₁ + 2 * L) * cfg.α) / 2 := by
      have := cfg.hθ
      have := cfg.hσ₁
      have := cfg.hα
      positivity
    linarith [mul_nonneg hcoef_nn (sub_nonneg.mpr hE_ge1)]
  rw [deltaZero_apply, alg2BaseConst_apply]
  calc
    a0 ^ (3 / 2 : ℝ) ≤ (b0 * E) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow ha0_nn (ha0_a1.trans ha1_b0) (by norm_num)
    _ = b0 ^ (3 / 2 : ℝ) * E ^ (3 / 2 : ℝ) := Real.mul_rpow hb0_nn hE_nn
    _ = b0 ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 * (1 - β) / 2) := by
      congr 1
      dsimp only [E]
      rw [← Real.rpow_mul hn_pos.le]
      congr 1
      ring

/-- Outer-iteration and function-evaluation complexity of Derivative-Free M-CRM (Algorithm 2): for
`β ∈ [0, 1]` and `ε > 0`, an `ε`-approximate Pareto critical point is generated within
`T_bound = max 2 (1 + ⌈alg2BaseConst cfg L * Δ₁ * n ^ (3 * (1 - β) / 2) * ε ^ (-3 / 2)⌉₊)` outer
iterations, the `δ`-weighted cumulative inner-step count up to `T_act` satisfies the logarithmic
bound for every `δ ≥ 0`, and for the per-inner-iteration function evaluation count
`δ_alg2 = m * (2 + 2 * n + 4 * n ^ 2)` (`≤ 8 * m * n ^ 2`), the leading complexity product scales
as at most `8 * alg2BaseConst cfg L * Δ₁ * m * n ^ ((7 - 3 * β) / 2) * ε ^ (-3 / 2)`. -/
theorem alg2_MCRM_complexity {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hG : cfg.κGBar = maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2))
    (hH : cfg.κHBar = maxLipschitzConst L_vec * (n : ℝ) ^ (1 - β))
    {ε : ℝ} (hε : 0 < ε) :
    let L := maxLipschitzConst L_vec
    let T_act := max 2 (1 + ⌈deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))⌉₊)
    let T_bound := max 2 (1 + ⌈alg2BaseConst cfg L * deltaOne F F_star cfg *
      (n : ℝ) ^ (3 * (1 - β) / 2) * ε ^ (-(3 / 2 : ℝ))⌉₊)
    T_act ≤ T_bound ∧
      (∃ t ∈ Finset.Icc 2 T_bound, IsApproxParetoCritical F ε (tr.x t)) ∧
      (∀ {δ : ℝ}, 0 ≤ δ →
        δ * ∑ t ∈ Finset.Icc 1 T_act, ((tr.iAcc t : ℝ) + 1) ≤
          δ * (2 * (T_act : ℝ) + Real.logb cfg.α (sigmaMax cfg L) - Real.logb cfg.α cfg.σ₁)) ∧
      ((m : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) *
          (deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))) ≤
        8 * alg2BaseConst cfg L * deltaOne F F_star cfg * (m : ℝ) *
          (n : ℝ) ^ ((7 - 3 * β) / 2) * ε ^ (-(3 / 2 : ℝ)) := by
  intro L T_act T_bound
  have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
  have hd0 : deltaZero cfg L ≤ alg2BaseConst cfg L * (n : ℝ) ^ (3 * (1 - β) / 2) :=
    deltaZero_alg2Config_le hL_nn hβ hG hH
  have hd1_nn : 0 ≤ deltaOne F F_star cfg := deltaOne_nonneg hB cfg
  have heps_nn : 0 ≤ ε ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hε.le _
  have hprod_le :
      deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)) ≤
        alg2BaseConst cfg L * deltaOne F F_star cfg *
          (n : ℝ) ^ (3 * (1 - β) / 2) * ε ^ (-(3 / 2 : ℝ)) := by
    calc
      deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))
          ≤ (alg2BaseConst cfg L * (n : ℝ) ^ (3 * (1 - β) / 2)) *
              deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd0 hd1_nn) heps_nn
      _ = alg2BaseConst cfg L * deltaOne F F_star cfg *
            (n : ℝ) ^ (3 * (1 - β) / 2) * ε ^ (-(3 / 2 : ℝ)) := by ring
  have hT_le : T_act ≤ T_bound :=
    max_le_max le_rfl (Nat.add_le_add_left (Nat.ceil_mono hprod_le) 1)
  refine ⟨hT_le, ?_, fun hδ ↦ evalCount_le_logb hF tr hδ T_act, ?_⟩
  · obtain ⟨t, ht_mem, hcrit⟩ := exists_approxParetoCritical_of_MCRMTrace hF hB tr hε
    exact ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht_mem).1,
      (Finset.mem_Icc.mp ht_mem).2.trans hT_le⟩, hcrit⟩
  · have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hn_pos.le (sub_nonneg.mpr hn_ge1)]
    have h1_le_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := hn_ge1.trans hn_le_sq
    have hδ_le :
        (m : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) ^ 2) ≤ 8 * (m : ℝ) * (n : ℝ) ^ 2 := by
      have hpoly : 2 + 2 * (n : ℝ) + 4 * (n : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ 2 := by linarith
      calc
        (m : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) ^ 2)
            ≤ (m : ℝ) * (8 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg m)
        _ = 8 * (m : ℝ) * (n : ℝ) ^ 2 := by ring
    have hprod_nn : 0 ≤ deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (deltaZero_nonneg cfg hL_nn) hd1_nn) heps_nn
    have hexp_mul :
        (n : ℝ) ^ 2 * (n : ℝ) ^ (3 * (1 - β) / 2) = (n : ℝ) ^ ((7 - 3 * β) / 2) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      congr 1
      push_cast
      ring
    have hb_nn : 0 ≤ alg2BaseConst cfg L := alg2BaseConst_nonneg cfg hL_nn
    calc
      ((m : ℝ) * (2 + 2 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) *
          (deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)))
          ≤ (8 * (m : ℝ) * (n : ℝ) ^ 2) *
              (alg2BaseConst cfg L * deltaOne F F_star cfg *
                (n : ℝ) ^ (3 * (1 - β) / 2) * ε ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hδ_le hprod_le hprod_nn (by positivity)
      _ = 8 * alg2BaseConst cfg L * deltaOne F F_star cfg * (m : ℝ) *
            ((n : ℝ) ^ 2 * (n : ℝ) ^ (3 * (1 - β) / 2)) * ε ^ (-(3 / 2 : ℝ)) := by ring
      _ = 8 * alg2BaseConst cfg L * deltaOne F F_star cfg * (m : ℝ) *
            (n : ℝ) ^ ((7 - 3 * β) / 2) * ε ^ (-(3 / 2 : ℝ)) := by rw [hexp_mul]

/-- Weighted approximate-gradient norm bound along any M-CRM trace: for `t ≥ 2` and any inner
index `k` whose gradient approximations `g_approx` satisfy
`‖gradResidual F g_approx (tr.x t) j‖ ≤ (cfg.κGBar / cfg.α ^ (k - 1)) * ‖tr.x t - tr.x (t - 1)‖^2`,
we have
`‖∑ j, tr.lam t j • g_approx j‖ ≤`
`‖∑ j, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖ + cfg.α * cfg.κGBar *`
`‖tr.x t - tr.x (t - 1)‖ ^ 2`. -/
theorem norm_weightedApproxGrad_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t k : ℕ} (ht : 2 ≤ t)
    {g_approx : Fin m → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ j : Fin m,
      ‖gradResidual F g_approx (tr.x t) j‖ ≤
        cfg.κGBar / cfg.α ^ ((k : ℤ) - 1) * ‖tr.x t - tr.x (t - 1)‖ ^ 2) :
    ‖∑ j : Fin m, tr.lam t j • g_approx j‖ ≤
      ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖ +
        cfg.α * cfg.κGBar * ‖tr.x t - tr.x (t - 1)‖ ^ 2 := by
  have hkkt_prev := isApproxKKTPair_iff.mp
    (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep (by omega : 1 ≤ t - 1))).2.2.2
  have hlam_eq : tr.lamTrial (t - 1) (tr.iAcc (t - 1)) = tr.lam t := by
    have h := (tr.hlam_next (t - 1) (by omega)).symm
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ t)] using h
  rw [hlam_eq] at hkkt_prev
  have hlam_nn := hkkt_prev.2.1
  have hlam_sum := hkkt_prev.2.2.1
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hinv_le : (cfg.α ^ ((k : ℤ) - 1))⁻¹ ≤ cfg.α := by
    have hge : cfg.α⁻¹ ≤ cfg.α ^ ((k : ℤ) - 1) := by
      simpa only [zpow_neg_one] using zpow_le_zpow_right₀ cfg.hα.le (by omega : (-1 : ℤ) ≤ _)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hα_pos) hge
  have hdiv_le : cfg.κGBar / cfg.α ^ ((k : ℤ) - 1) ≤ cfg.α * cfg.κGBar := by
    rw [div_eq_mul_inv, mul_comm cfg.α cfg.κGBar]
    exact mul_le_mul_of_nonneg_left hinv_le cfg.hκG
  have hsplit :
      ∑ j : Fin m, tr.lam t j • g_approx j =
        (∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)) -
          ∑ j : Fin m, tr.lam t j • gradResidual F g_approx (tr.x t) j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, gradResidual_def, sub_sub_cancel]
  have hres_sum :
      ‖∑ j : Fin m, tr.lam t j • gradResidual F g_approx (tr.x t) j‖ ≤
        cfg.α * cfg.κGBar * ‖tr.x t - tr.x (t - 1)‖ ^ 2 := by
    calc
      ‖∑ j : Fin m, tr.lam t j • gradResidual F g_approx (tr.x t) j‖
          ≤ ∑ j : Fin m, ‖tr.lam t j • gradResidual F g_approx (tr.x t) j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, tr.lam t j * ‖gradResidual F g_approx (tr.x t) j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hlam_nn j)]
      _ ≤ ∑ j : Fin m, tr.lam t j * (cfg.α * cfg.κGBar * ‖tr.x t - tr.x (t - 1)‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn j)
        exact (hg j).trans (mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _))
      _ = cfg.α * cfg.κGBar * ‖tr.x t - tr.x (t - 1)‖ ^ 2 := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]
  rw [hsplit]
  linarith [norm_sub_le (∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t))
    (∑ j : Fin m, tr.lam t j • gradResidual F g_approx (tr.x t) j)]

/-- Eventual satisfaction of the derivative-free stopping criterion: under
`HasLipschitzHessian F L_vec` and `HasLowerBound F F_star`, for every tolerance `ε > 0`,
eventually both `‖∑ j, tr.lam t j • tr.gTrial t (tr.iAcc t) j‖ ≤ ε` and
`‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤ ε` hold along `tr`. -/
theorem eventually_alg2_stopping_criterion {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      ‖∑ j : Fin m, tr.lam t j • tr.gTrial t (tr.iAcc t) j‖ ≤ ε ∧
        ‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤ ε := by
  have htend_g := tendsto_norm_weightedGrad_zero hF hB tr
  have htend_dx2 : Tendsto (fun t : ℕ ↦ ‖tr.x t - tr.x (t - 1)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using (tendsto_norm_step_zero hF hB tr).pow 2
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hden_pos : 0 < cfg.α * cfg.κGBar + 1 := by have := cfg.hκG; positivity
  let δ := min ε ((ε / 2) / (cfg.α * cfg.κGBar + 1))
  have hδ_pos : 0 < δ := lt_min hε (div_pos (half_pos hε) hden_pos)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend_g (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend_dx2 δ hδ_pos
  refine eventually_atTop.mpr ⟨max 2 (max N₁ N₂), fun t ht ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have hN1_t : N₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hN2_t : N₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hg_lt := hN₁ t hN1_t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hg_lt
  have hdx_lt := hN₂ t hN2_t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdx_lt
  have hdx_eps : ‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤ ε :=
    hdx_lt.le.trans (min_le_left _ _)
  have hdx_half : cfg.α * cfg.κGBar * ‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤ ε / 2 := by
    have hle_div : ‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤ (ε / 2) / (cfg.α * cfg.κGBar + 1) :=
      hdx_lt.le.trans (min_le_right _ _)
    calc
      cfg.α * cfg.κGBar * ‖tr.x t - tr.x (t - 1)‖ ^ 2
          ≤ (cfg.α * cfg.κGBar + 1) * ((ε / 2) / (cfg.α * cfg.κGBar + 1)) :=
            mul_le_mul (by linarith) hle_div (sq_nonneg _) hden_pos.le
      _ = ε / 2 := mul_div_cancel₀ _ hden_pos.ne'
  have hval := isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep (by omega : 1 ≤ t))
  have hub := norm_weightedApproxGrad_le tr ht2 hval.2.1
  exact ⟨by linarith [hg_lt.le], hdx_eps⟩

/-- Optimality certificate of the derivative-free stopping criterion: if probability-simplex
weights `lam` (`0 ≤ lam j`, `∑ j, lam j = 1`), iterates `x_prev, x_curr`, and approximate gradients
`g_approx` satisfy `‖gradResidual F g_approx x_curr j‖ ≤ α * κGBar * ‖x_curr - x_prev‖ ^ 2`
together with `‖∑ j, lam j • g_approx j‖ ≤ ε` and `‖x_curr - x_prev‖ ^ 2 ≤ ε` (`0 ≤ α, κGBar`),
then `x_curr` is a `((1 + α * κGBar) * ε)`-approximate Pareto critical point of `F`. -/
theorem isApproxParetoCritical_of_alg2_stopping {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {lam : Fin m → ℝ} (hlam_nn : ∀ j : Fin m, 0 ≤ lam j) (hlam_sum : ∑ j : Fin m, lam j = 1)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} {g_approx : Fin m → EuclideanSpace ℝ (Fin n)}
    {α κGBar ε : ℝ} (hα : 0 ≤ α) (hκG : 0 ≤ κGBar)
    (hres : ∀ j : Fin m, ‖gradResidual F g_approx x_curr j‖ ≤ α * κGBar * ‖x_curr - x_prev‖ ^ 2)
    (hg_stop : ‖∑ j : Fin m, lam j • g_approx j‖ ≤ ε)
    (hdx_stop : ‖x_curr - x_prev‖ ^ 2 ≤ ε) :
    IsApproxParetoCritical F ((1 + α * κGBar) * ε) x_curr := by
  refine isApproxParetoCritical_iff.mpr ⟨lam, hlam_nn, hlam_sum, ?_⟩
  have hsplit :
      ∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_curr =
        (∑ j : Fin m, lam j • g_approx j) +
          ∑ j : Fin m, lam j • gradResidual F g_approx x_curr j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, gradResidual_def, add_sub_cancel]
  have hres_sum :
      ‖∑ j : Fin m, lam j • gradResidual F g_approx x_curr j‖ ≤
        α * κGBar * ‖x_curr - x_prev‖ ^ 2 := by
    calc
      ‖∑ j : Fin m, lam j • gradResidual F g_approx x_curr j‖
          ≤ ∑ j : Fin m, ‖lam j • gradResidual F g_approx x_curr j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, lam j * ‖gradResidual F g_approx x_curr j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hlam_nn j)]
      _ ≤ ∑ j : Fin m, lam j * (α * κGBar * ‖x_curr - x_prev‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hres j) (hlam_nn j)
      _ = α * κGBar * ‖x_curr - x_prev‖ ^ 2 := by rw [← Finset.sum_mul, hlam_sum, one_mul]
  have htri := norm_add_le (∑ j : Fin m, lam j • g_approx j)
    (∑ j : Fin m, lam j • gradResidual F g_approx x_curr j)
  rw [← hsplit] at htri
  have hmul : α * κGBar * ‖x_curr - x_prev‖ ^ 2 ≤ α * κGBar * ε :=
    mul_le_mul_of_nonneg_left hdx_stop (mul_nonneg hα hκG)
  linarith [show ε + α * κGBar * ε = (1 + α * κGBar) * ε from by ring]

end Algorithm2ComplexityAndStopping

end Papers.arxiv_2506_08181
