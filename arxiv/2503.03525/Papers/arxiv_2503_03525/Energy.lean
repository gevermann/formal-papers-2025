module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03525.ErrorBounds

import Mathlib.Topology.Order.Basic

/-!
# Discrete Energy Dissipation and Numerical Experiment Benchmarks

This module formalizes Section 5 (`\label{sec:Energy}`, `\eqref{discrete_energy}`,
`\eqref{discrete_v2}`, Lemma `\label{energy_lemma}`, `\eqref{diss2}`, `\eqref{diss1}`, and the
`α = 0` dissipation remark) and the analytical benchmark properties in Section 6
(`\label{sec:NumericalExp}`, `u₀(x) = π(1 - x)x` and `u₀(x) = 9π(1 - x)x`) of Nam Anh Nguyen and
Arnold Reusken, *Discretization error analysis for a radially symmetric harmonic map heat flow
problem* (`arXiv:2503.03525`, `HMHFdiscreteRevision.tex`).

## Main declarations (in `Papers.arxiv_2503_03525`)

* `discreteSinVec`, `discreteDirichletEnergy`, `discreteDirichletEnergy_nonneg`
* `isDiscreteHMHFStep_v2_iff`, `discreteDirichletEnergy_step_master_le`
* `discreteDirichletEnergy_step_le_of_step_cond`,
  `discreteDirichletEnergy_step_le_of_step_cond'`,
  `discreteDirichletEnergy_step_le_of_error_const`,
  `discreteDirichletEnergy_step_le_of_smooth_solution`,
  `tendsto_meshStep_rpow_mul_abs_log_zero`,
  `tendsto_meshStep_rpow_mul_scaling_sq_zero`,
  `discreteDirichletEnergy_step_le_alpha_zero`
* `smoothBenchmarkInit`, `supNormIcc_smoothBenchmarkInit`,
  `supNormIcc_smoothBenchmarkInit_eq_criticalThreshold`,
  `norm_gridRestrict_smoothBenchmarkInit_le`,
  `norm_gridDiagPow_neg_gridRestrict_smoothBenchmarkInit_le`,
  `smoothBenchmark_gridDiagPow_stability`,
  `smoothBenchmark_energy_dissipation`, `blowupBenchmarkInit`, `blowupBenchmarkInit_half`

## Source correspondence

`HMHFdiscreteRevision.tex`:
* Section 5 (`\label{sec:Energy}`, `\eqref{discrete_energy}`, `\eqref{discrete_v2}`,
  `\eqref{diss2}`, `\eqref{diss1}`, lines 496–582):
  `discreteSinVec`, `discreteDirichletEnergy`, `discreteDirichletEnergy_nonneg`,
  `isDiscreteHMHFStep_v2_iff`, `discreteDirichletEnergy_step_master_le`,
  `discreteDirichletEnergy_step_le_of_step_cond`, `discreteDirichletEnergy_step_le_of_error_const`,
  `discreteDirichletEnergy_step_le_of_smooth_solution`,
  `tendsto_meshStep_rpow_mul_abs_log_zero`, `tendsto_meshStep_rpow_mul_scaling_sq_zero`,
  `discreteDirichletEnergy_step_le_alpha_zero`.
* Section 6 (`\label{sec:NumericalExp}`, lines 587–688):
  `smoothBenchmarkInit`, `supNormIcc_smoothBenchmarkInit`,
  `supNormIcc_smoothBenchmarkInit_eq_criticalThreshold`,
  `norm_gridRestrict_smoothBenchmarkInit_le`,
  `norm_gridDiagPow_neg_gridRestrict_smoothBenchmarkInit_le`,
  `smoothBenchmark_gridDiagPow_stability`,
  `smoothBenchmark_energy_dissipation`, `blowupBenchmarkInit`, `blowupBenchmarkInit_half`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2503_03525

/-! ### 1. Discrete Dirichlet Energy `\eqref{discrete_energy}` -/

/-- Componentwise sine vector `F(u) = (sin(u₁), ..., sin(u_N))ᵀ` in `\eqref{discrete_energy}`. -/
noncomputable def discreteSinVec {N : ℕ} (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.sin (u i)

/-- Definitional unfolding of `discreteSinVec`. -/
theorem discreteSinVec_def {N : ℕ} (u : Fin N → ℝ) :
    discreteSinVec u = fun i ↦ Real.sin (u i) := rfl

@[simp, grind =]
theorem discreteSinVec_apply {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    discreteSinVec u i = Real.sin (u i) := rfl

/-- Discrete Dirichlet energy functional
`E_h(u) = h ⟨D C u, u⟩ + h ⟨D⁻¹ F(u), F(u)⟩` in `\eqref{discrete_energy}`. -/
noncomputable def discreteDirichletEnergy {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ u) u +
    scaledL2Inner (gridDiagPow N (-1) *ᵥ discreteSinVec u) (discreteSinVec u)

/-- Definitional unfolding of `discreteDirichletEnergy`. -/
theorem discreteDirichletEnergy_def {N : ℕ} (u : Fin N → ℝ) :
    discreteDirichletEnergy u =
      scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ u) u +
        scaledL2Inner (gridDiagPow N (-1) *ᵥ discreteSinVec u) (discreteSinVec u) := rfl

/-- Nonnegativity `0 ≤ discreteDirichletEnergy u` for every `u : Fin N → ℝ`. -/
theorem discreteDirichletEnergy_nonneg {N : ℕ} (u : Fin N → ℝ) :
    0 ≤ discreteDirichletEnergy u := by
  rw [discreteDirichletEnergy_def, scaledL2Inner_def, scaledL2Inner_def]
  have hDC_nn : 0 ≤ ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ u) ⬝ᵥ u := by
    by_cases hu : u = 0
    · simp [hu]
    · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
        (posDef_gridDiagMatrix_mul_radialLinearMatrix N)).2 hu
      rw [star_trivial, dotProduct_comm] at hpos
      exact hpos.le
  have hF_nn : 0 ≤ (gridDiagPow N (-1) *ᵥ discreteSinVec u) ⬝ᵥ discreteSinVec u := by
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [gridDiagPow_mulVec_apply, discreteSinVec_apply, Real.rpow_neg_one]
    have hxi_pos : 0 < gridPoint N i := gridPoint_pos N i
    have hsq_nn : 0 ≤ Real.sin (u i) * Real.sin (u i) := mul_self_nonneg _
    have hterm : (gridPoint N i)⁻¹ * Real.sin (u i) * Real.sin (u i) =
        (gridPoint N i)⁻¹ * (Real.sin (u i) * Real.sin (u i)) := by ring
    rw [hterm]
    exact mul_nonneg (inv_nonneg.mpr hxi_pos.le) hsq_nn
  exact add_nonneg (mul_nonneg (meshStep_pos N).le hDC_nn) (mul_nonneg (meshStep_pos N).le hF_nn)

/-- Vanishing `discreteDirichletEnergy 0 = 0`. -/
@[simp]
theorem discreteDirichletEnergy_zero (N : ℕ) : discreteDirichletEnergy (0 : Fin N → ℝ) = 0 := by
  have hsin0 : discreteSinVec (0 : Fin N → ℝ) = 0 := by ext i; simp
  simp [discreteDirichletEnergy_def, scaledL2Inner_def, hsin0]

/-! ### 2. Equivalent Step Form `\eqref{discrete_v2}` and Energy Dissipation -/

/-- Equivalent reformulation `\eqref{discrete_v2}` of the semi-implicit Euler step:
`(u^{n+1} - u^n) / Δt = -C u^{n+1} - G(u^{n+1}) D⁻² u^{n+1} + (G(u^{n+1}) - G(u^n)) D⁻² u^{n+1}`. -/
theorem isDiscreteHMHFStep_v2_iff (N : ℕ) (dt : ℝ) (uCurr uNext : Fin N → ℝ) :
    IsDiscreteHMHFStep N dt uCurr uNext ↔
      (1 / dt) • (uNext - uCurr) =
        -(radialLinearMatrix N *ᵥ uNext) -
          (nonlinDiagMatrix uNext * gridDiagPow N (-2)) *ᵥ uNext +
          ((nonlinDiagMatrix uNext - nonlinDiagMatrix uCurr) * gridDiagPow N (-2)) *ᵥ uNext := by
  rw [isDiscreteHMHFStep_def]
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [Matrix.sub_mul, Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢ <;> linarith

/-- Master single-step discrete energy identity/inequality (`\eqref{ee}`, `\eqref{eee}`, and lines
566–570 of TeX): for `‖uCurr‖ ≤ π / 4`, `‖uNext‖ ≤ π / 4`, and
`x_i^(-α) |uCurr i|, x_i^(-α) |uNext i| ≤ d_α`,
`(2 / Δt) ‖uNext - uCurr‖_{D, h}^2 + E_h(uNext) ≤ E_h(uCurr) +
  (8 / 3) d_α^2 h^(2(α - 1)) ‖uNext - uCurr‖_{D, h}^2`. -/
theorem discreteDirichletEnergy_step_master_le (N : ℕ) {dt α dα : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {uCurr uNext : Fin N → ℝ} (hcurr_pi : ‖uCurr‖ ≤ Real.pi / 4)
    (hnext_pi : ‖uNext‖ ≤ Real.pi / 4)
    (hcurr_bound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uCurr i| ≤ dα)
    (hnext_bound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uNext i| ≤ dα)
    (hstep : IsDiscreteHMHFStep N dt uCurr uNext) :
    (2 / dt) * diagScaledL2Norm (uNext - uCurr) ^ 2 + discreteDirichletEnergy uNext ≤
      discreteDirichletEnergy uCurr +
        (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) * diagScaledL2Norm (uNext - uCurr) ^ 2 := by
  have hv2 := (isDiscreteHMHFStep_v2_iff N dt uCurr uNext).mp hstep
  have hms_pos : 0 < meshStep N := meshStep_pos N
  let w : Fin N → ℝ := gridDiagMatrix N *ᵥ (uNext - uCurr)
  have hinner_eq :
      scaledL2Inner ((1 / dt) • (uNext - uCurr)) w =
        scaledL2Inner
          (-(radialLinearMatrix N *ᵥ uNext) -
            (nonlinDiagMatrix uNext * gridDiagPow N (-2)) *ᵥ uNext +
            ((nonlinDiagMatrix uNext - nonlinDiagMatrix uCurr) * gridDiagPow N (-2)) *ᵥ uNext) w :=
    congrArg (fun z ↦ scaledL2Inner z w) hv2
  have hlhs_val : scaledL2Inner ((1 / dt) • (uNext - uCurr)) w =
      (1 / dt) * diagScaledL2Norm (uNext - uCurr) ^ 2 := by
    rw [scaledL2Inner_def, smul_dotProduct, smul_eq_mul, diagScaledL2Norm_sq, dotProduct_comm w]
    dsimp [w]
    ring
  have hC_quad :
      scaledL2Inner (radialLinearMatrix N *ᵥ uNext) w =
        (1 / 2) *
            (scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) uNext -
              scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uCurr) uCurr) +
          (1 / 2) *
            scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ (uNext - uCurr))
              (uNext - uCurr) := by
    have hDC_symm := isSymm_gridDiagMatrix_mul_radialLinearMatrix N
    have h1 : (radialLinearMatrix N *ᵥ uNext) ⬝ᵥ w =
        ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ (uNext - uCurr) := by
      dsimp [w]
      rw [gridDiagMatrix_def, dotProduct, dotProduct, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsym_cross :
        ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ uCurr =
          ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uCurr) ⬝ᵥ uNext := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDC_symm.eq]
    have h2 : ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ (uNext - uCurr) =
        (1 / 2) *
            (((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ uNext -
              ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uCurr) ⬝ᵥ uCurr) +
          (1 / 2) *
            (((gridDiagMatrix N * radialLinearMatrix N) *ᵥ (uNext - uCurr)) ⬝ᵥ
              (uNext - uCurr)) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym_cross]
      ring
    simp only [scaledL2Inner_def]
    rw [h1, h2]
    ring
  have hC_pos_term :
      0 ≤ scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ (uNext - uCurr))
        (uNext - uCurr) := by
    rw [scaledL2Inner_def]
    refine mul_nonneg hms_pos.le ?_
    by_cases hdiff : uNext - uCurr = 0
    · simp [hdiff]
    · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
        (posDef_gridDiagMatrix_mul_radialLinearMatrix N)).2 hdiff
      rw [star_trivial, dotProduct_comm] at hpos
      exact hpos.le
  have hG_conv :
      (1 / 2) *
          (scaledL2Inner (gridDiagPow N (-1) *ᵥ discreteSinVec uNext) (discreteSinVec uNext) -
            scaledL2Inner (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) (discreteSinVec uCurr)) ≤
        scaledL2Inner ((nonlinDiagMatrix uNext * gridDiagPow N (-2)) *ᵥ uNext) w := by
    simp only [scaledL2Inner_def, dotProduct]
    have hsplit_sum :
        (1 / 2 : ℝ) *
            (meshStep N * ∑ i : Fin N,
                (gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
              meshStep N * ∑ i : Fin N,
                (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i) =
          meshStep N * ∑ i : Fin N,
            (1 / 2 : ℝ) *
              ((gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
                (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i) := by
      calc
        (1 / 2 : ℝ) *
            (meshStep N * ∑ i : Fin N,
                (gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
              meshStep N * ∑ i : Fin N,
                (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i)
          = meshStep N * ((1 / 2 : ℝ) *
              (∑ i : Fin N,
                  (gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
                ∑ i : Fin N,
                  (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i)) := by
              ring
        _ = meshStep N * ∑ i : Fin N,
              (1 / 2 : ℝ) *
                ((gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
                  (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hms_pos.le
    dsimp [w]
    simp only [gridDiagMatrix_def, nonlinDiagMatrix_def, gridDiagPow_def,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
      discreteSinVec_apply, Pi.sub_apply]
    set x_i : ℝ := gridPoint N i
    have hxi_pos : 0 < x_i := gridPoint_pos N i
    have hrp1 : x_i ^ (-2 : ℝ) * x_i = x_i⁻¹ := by
      calc
        x_i ^ (-2 : ℝ) * x_i = x_i ^ (-2 : ℝ) * x_i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x_i ^ ((-2 : ℝ) + 1) := (Real.rpow_add hxi_pos _ _).symm
        _ = x_i ^ (-1 : ℝ) := by norm_num
        _ = x_i⁻¹ := Real.rpow_neg_one x_i
    have hcurr_i : uCurr i ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) :=
      abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm uCurr i).trans hcurr_pi)
    have hnext_i : uNext i ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) :=
      abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm uNext i).trans hnext_pi)
    have hsin_ineq := sin_sq_sub_sin_sq_le_sin_two_mul hcurr_i hnext_i
    have hrhs_i : hmhfNonlinFactor (uNext i) * x_i ^ (-2 : ℝ) * uNext i *
        (x_i * (uNext i - uCurr i)) =
        x_i⁻¹ * ((1 / 2 : ℝ) * (Real.sin (2 * uNext i) * (uNext i - uCurr i))) := by
      calc
        hmhfNonlinFactor (uNext i) * x_i ^ (-2 : ℝ) * uNext i * (x_i * (uNext i - uCurr i))
          = (x_i ^ (-2 : ℝ) * x_i) * ((hmhfNonlinFactor (uNext i) * uNext i) *
              (uNext i - uCurr i)) := by ring
        _ = x_i⁻¹ * ((Real.sin (2 * uNext i) / 2) * (uNext i - uCurr i)) := by
              rw [hrp1, hmhfNonlinFactor_mul]
        _ = x_i⁻¹ * ((1 / 2 : ℝ) * (Real.sin (2 * uNext i) * (uNext i - uCurr i))) := by ring
    have hlhs_i : (1 / 2 : ℝ) *
        (x_i ^ (-1 : ℝ) * Real.sin (uNext i) * Real.sin (uNext i) -
          x_i ^ (-1 : ℝ) * Real.sin (uCurr i) * Real.sin (uCurr i)) =
        x_i⁻¹ * ((1 / 2 : ℝ) * (Real.sin (uNext i) ^ 2 - Real.sin (uCurr i) ^ 2)) := by
      rw [Real.rpow_neg_one]
      ring
    rw [hlhs_i, hrhs_i]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsin_ineq (by norm_num)) (inv_nonneg.mpr hxi_pos.le)
  have hnonlin_rhs :
      scaledL2Inner
        (((nonlinDiagMatrix uNext - nonlinDiagMatrix uCurr) * gridDiagPow N (-2)) *ᵥ uNext) w ≤
        (4 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) * diagScaledL2Norm (uNext - uCurr) ^ 2 := by
    rw [scaledL2Inner_def, diagScaledL2Norm_sq, dotProduct, dotProduct]
    conv_rhs =>
      rw [← mul_assoc,
        mul_comm ((4 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1))) (meshStep N),
        mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hms_pos.le
    dsimp [w]
    simp only [nonlinDiagMatrix_def, gridDiagPow_def, gridDiagMatrix_def,
      Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.sub_apply]
    set x_i : ℝ := gridPoint N i
    have hxi_pos : 0 < x_i := gridPoint_pos N i
    have hdα_nn : 0 ≤ dα :=
      (mul_nonneg (Real.rpow_nonneg hxi_pos.le _) (abs_nonneg _)).trans (hcurr_bound i)
    have hmax_a : x_i ^ (-α) * max |uNext i| |uCurr i| ≤ dα := by
      rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hxi_pos.le _)]
      exact max_le (hnext_bound i) (hcurr_bound i)
    have hpow_fac :
        x_i ^ (-2 : ℝ) * x_i = x_i ^ (2 * (α - 1)) * x_i * (x_i ^ (-α) * x_i ^ (-α)) := by
      calc
        x_i ^ (-2 : ℝ) * x_i = x_i ^ (-2 : ℝ) * x_i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x_i ^ ((-2 : ℝ) + 1) := (Real.rpow_add hxi_pos _ _).symm
        _ = x_i ^ (2 * (α - 1) + 1 + (-α) + (-α)) := congrArg (fun e : ℝ ↦ x_i ^ e) (by ring)
        _ = x_i ^ (2 * (α - 1)) * x_i ^ (1 : ℝ) * (x_i ^ (-α) * x_i ^ (-α)) := by
              rw [Real.rpow_add hxi_pos, Real.rpow_add hxi_pos, Real.rpow_add hxi_pos]
              ring
        _ = x_i ^ (2 * (α - 1)) * x_i * (x_i ^ (-α) * x_i ^ (-α)) := by rw [Real.rpow_one]
    have hpow_mono : x_i ^ (2 * (α - 1)) ≤ (meshStep N) ^ (2 * (α - 1)) := by
      rw [show 2 * (α - 1) = -(2 * (1 - α)) by ring, Real.rpow_neg hxi_pos.le,
        Real.rpow_neg hms_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hms_pos (2 * (1 - α)))
        (Real.rpow_le_rpow hms_pos.le (meshStep_le_gridPoint N i) (by linarith [hα.2]))
    have hsq_abs : |uNext i - uCurr i| * |uNext i - uCurr i| =
        (uNext i - uCurr i) * (uNext i - uCurr i) := by
      rw [← sq, sq_abs, sq]
    calc
      (hmhfNonlinFactor (uNext i) - hmhfNonlinFactor (uCurr i)) * x_i ^ (-2 : ℝ) * uNext i *
          (x_i * (uNext i - uCurr i))
        ≤ |(hmhfNonlinFactor (uNext i) - hmhfNonlinFactor (uCurr i)) * x_i ^ (-2 : ℝ) * uNext i *
            (x_i * (uNext i - uCurr i))| := le_abs_self _
      _ = |hmhfNonlinFactor (uNext i) - hmhfNonlinFactor (uCurr i)| *
            (x_i ^ (-2 : ℝ) * x_i) * |uNext i| * |uNext i - uCurr i| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxi_pos (-2 : ℝ)),
            abs_mul x_i, abs_of_pos hxi_pos]
          ring
      _ ≤ ((4 / 3) * max |uNext i| |uCurr i| * |uNext i - uCurr i|) *
            (x_i ^ (-2 : ℝ) * x_i) * |uNext i| * |uNext i - uCurr i| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_hmhfNonlinFactor_sub_le (uNext i) (uCurr i))
                (by positivity))
              (abs_nonneg _))
            (abs_nonneg _)
      _ = (4 / 3) * ((x_i ^ (-α) * max |uNext i| |uCurr i|) * (x_i ^ (-α) * |uNext i|)) *
            x_i ^ (2 * (α - 1)) * (x_i * (|uNext i - uCurr i| * |uNext i - uCurr i|)) := by
          rw [hpow_fac]
          ring
      _ = (4 / 3) * ((x_i ^ (-α) * max |uNext i| |uCurr i|) * (x_i ^ (-α) * |uNext i|)) *
            x_i ^ (2 * (α - 1)) * (x_i * (uNext i - uCurr i) * (uNext i - uCurr i)) := by
          rw [hsq_abs]
          ring
      _ ≤ (4 / 3) * (dα * dα) * (meshStep N) ^ (2 * (α - 1)) *
            (x_i * (uNext i - uCurr i) * (uNext i - uCurr i)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul hmax_a (hnext_bound i) (by positivity) hdα_nn) (by norm_num))
              hpow_mono (Real.rpow_nonneg hxi_pos.le _) (by positivity))
            (by
              have hsq : 0 ≤ (uNext i - uCurr i) * (uNext i - uCurr i) := mul_self_nonneg _
              nlinarith [hxi_pos])
      _ = (4 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) *
            (x_i * (uNext i - uCurr i) * (uNext i - uCurr i)) := by ring
  have hsplit_inner :
      scaledL2Inner
        (-(radialLinearMatrix N *ᵥ uNext) -
          (nonlinDiagMatrix uNext * gridDiagPow N (-2)) *ᵥ uNext +
          ((nonlinDiagMatrix uNext - nonlinDiagMatrix uCurr) * gridDiagPow N (-2)) *ᵥ uNext) w =
        -scaledL2Inner (radialLinearMatrix N *ᵥ uNext) w -
          scaledL2Inner ((nonlinDiagMatrix uNext * gridDiagPow N (-2)) *ᵥ uNext) w +
          scaledL2Inner
            (((nonlinDiagMatrix uNext - nonlinDiagMatrix uCurr) * gridDiagPow N (-2)) *ᵥ uNext)
            w := by
    simp only [scaledL2Inner_def, add_dotProduct, sub_dotProduct, neg_dotProduct]
    ring
  rw [hlhs_val, hsplit_inner, hC_quad] at hinner_eq
  rw [discreteDirichletEnergy_def, discreteDirichletEnergy_def,
    show (2 / dt) * diagScaledL2Norm (uNext - uCurr) ^ 2 =
      2 * ((1 / dt) * diagScaledL2Norm (uNext - uCurr) ^ 2) by ring]
  linarith

/-- Monotone discrete energy dissipation `\eqref{diss2}` (allowing `d_α ≥ 0`):
if `(8 / 3) * d_α^2 * h^(2 * (α - 1)) ≤ 2 / Δt`, then `E_h(u^{n+1}) ≤ E_h(u^n)`. -/
theorem discreteDirichletEnergy_step_le_of_step_cond' (N : ℕ) {T α dα : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {u₀ : ℝ → ℝ}
    (hu₀ : ‖gridRestrict N u₀‖ ≤ min (Real.pi / 4) (criticalThreshold α))
    {M : ℕ} (hT : 0 < T) (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq)
    (hdα : ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ ≤ dα)
    (hstep_cond : (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) ≤ 2 / timeStep T M)
    {n : ℕ} (hn : n < M) :
    discreteDirichletEnergy (uSeq (n + 1)) ≤ discreteDirichletEnergy (uSeq n) := by
  have hu₀_pi4 : ‖gridRestrict N u₀‖ ≤ Real.pi / 4 := hu₀.trans (min_le_left _ _)
  have hu₀_cα : ‖gridRestrict N u₀‖ ≤ criticalThreshold α := hu₀.trans (min_le_right _ _)
  have h0_eq : uSeq 0 = gridRestrict N u₀ := ((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).1
  have hpi2 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcurr_pi : ‖uSeq n‖ ≤ Real.pi / 4 := by
    refine (norm_le_of_isDiscreteHMHFSolution hT hM (hu₀_pi4.trans hpi2) hsol hn.le).trans ?_
    rwa [h0_eq]
  have hnext_pi : ‖uSeq (n + 1)‖ ≤ Real.pi / 4 := by
    refine (norm_le_of_isDiscreteHMHFSolution hT hM (hu₀_pi4.trans hpi2) hsol
      (Nat.succ_le_of_lt hn)).trans ?_
    rwa [h0_eq]
  have hw_bound : ∀ k ≤ M, ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq k i| ≤ dα := by
    intro k hk i
    have h1 := norm_le_pi_norm (gridDiagPow N (-α) *ᵥ uSeq k) i
    rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (gridPoint_pos N i) (-α))] at h1
    refine h1.trans ?_
    refine (norm_gridDiagPow_neg_le_of_isDiscreteHMHFSolution hT hM hα hu₀_cα hsol hk).trans ?_
    rwa [h0_eq]
  have hmaster := discreteDirichletEnergy_step_master_le N hα hcurr_pi hnext_pi
    (hw_bound n hn.le) (hw_bound (n + 1) (Nat.succ_le_of_lt hn))
    (((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).2 n hn)
  have habsorb :
      (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) *
          diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2 ≤
        (2 / timeStep T M) * diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2 :=
    mul_le_mul_of_nonneg_right hstep_cond (sq_nonneg _)
  linarith

/-- Monotone discrete energy dissipation `\eqref{diss2}` (Lemma `\ref{energy_lemma}`, part 1):
for `α ∈ [0, 1)`, `‖u⁰‖_∞ ≤ min {π / 4, c_α}`, and `Δt ≤ (3 / 4) * d_α^(-2) * h^(2 * (1 - α))`,
`E_h(u^{n+1}) ≤ E_h(u^n)`. -/
theorem discreteDirichletEnergy_step_le_of_step_cond (N : ℕ) {T α dα : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hdα_pos : 0 < dα) {u₀ : ℝ → ℝ}
    (hu₀ : ‖gridRestrict N u₀‖ ≤ min (Real.pi / 4) (criticalThreshold α))
    {M : ℕ} (hT : 0 < T) (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq)
    (hdα : ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ ≤ dα)
    (hstep_cond : timeStep T M ≤ (3 / 4) * dα ^ (-2 : ℝ) * (meshStep N) ^ (2 * (1 - α)))
    {n : ℕ} (hn : n < M) :
    discreteDirichletEnergy (uSeq (n + 1)) ≤ discreteDirichletEnergy (uSeq n) := by
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have hh_pos : 0 < meshStep N := meshStep_pos N
  have hcond' : (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) ≤ 2 / timeStep T M := by
    rw [le_div_iff₀ hdt_pos]
    have h1 : timeStep T M * (dα ^ 2 * (meshStep N) ^ (2 * (α - 1))) ≤ 3 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hstep_cond
        (mul_nonneg (sq_nonneg dα) (Real.rpow_nonneg hh_pos.le (2 * (α - 1))))
      have hmesh_id : (meshStep N) ^ (2 * (1 - α)) * (meshStep N) ^ (2 * (α - 1)) = 1 := by
        rw [← Real.rpow_add hh_pos, show 2 * (1 - α) + 2 * (α - 1) = (0 : ℝ) by ring,
          Real.rpow_zero]
      have hid : (3 / 4) * dα ^ (-2 : ℝ) * (meshStep N) ^ (2 * (1 - α)) *
          (dα ^ 2 * (meshStep N) ^ (2 * (α - 1))) = 3 / 4 := by
        calc
          (3 / 4) * dα ^ (-2 : ℝ) * (meshStep N) ^ (2 * (1 - α)) *
              (dα ^ 2 * (meshStep N) ^ (2 * (α - 1)))
            = (3 / 4) * (dα ^ (-2 : ℝ) * dα ^ 2) *
                ((meshStep N) ^ (2 * (1 - α)) * (meshStep N) ^ (2 * (α - 1))) := by ring
          _ = 3 / 4 := by
                rw [hmesh_id, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_neg hdα_pos.le, Real.rpow_natCast]
                field_simp [hdα_pos.ne']
      linarith
    linarith
  exact discreteDirichletEnergy_step_le_of_step_cond' N hα hu₀ hT hM hsol hdα hcond' hn

/-- Perturbed discrete energy dissipation `\eqref{diss1}` (Lemma `\ref{energy_lemma}`, part 2):
for `α ∈ (1 / 2, 1)` and error constant `c` from Theorem `\label{mainthm}`,
`E_h(u^{n+1}) ≤ E_h(u^n) + (64 / 3) (c')^2 d_α^2 (h^(2(α - 1)) (Δt)^2 + h^(2(α + 1)) |ln h|)`. -/
theorem discreteDirichletEnergy_step_le_of_error_const (N : ℕ) {T α dα c : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hreg : IsSmoothRadialHMHFProfile T u)
    (hu₀ : ‖gridRestrict N u₀‖ ≤ min (Real.pi / 4) (criticalThreshold α))
    {M : ℕ} (hT : 0 < T) (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq)
    (hdα : ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ ≤ dα)
    (herr : ∀ k ≤ M,
      diagScaledL2Norm (discretizationError N T M u uSeq k) ≤
        c * (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)))
    {n : ℕ} (hn : n < M) :
    discreteDirichletEnergy (uSeq (n + 1)) ≤
      discreteDirichletEnergy (uSeq n) +
        (64 / 3) * (c + (1 / 2) * partialTSupNorm 1 T u) ^ 2 * dα ^ 2 *
          ((meshStep N) ^ (2 * (α - 1)) * (timeStep T M) ^ 2 +
            (meshStep N) ^ (2 * (α + 1)) * |Real.log (meshStep N)|) := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hu₀_pi4 : ‖gridRestrict N u₀‖ ≤ Real.pi / 4 := hu₀.trans (min_le_left _ _)
  have hu₀_cα : ‖gridRestrict N u₀‖ ≤ criticalThreshold α := hu₀.trans (min_le_right _ _)
  have h0_eq : uSeq 0 = gridRestrict N u₀ := ((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).1
  have hpi2 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcurr_pi : ‖uSeq n‖ ≤ Real.pi / 4 := by
    refine (norm_le_of_isDiscreteHMHFSolution hT hM (hu₀_pi4.trans hpi2) hsol hn.le).trans ?_
    rwa [h0_eq]
  have hnext_pi : ‖uSeq (n + 1)‖ ≤ Real.pi / 4 := by
    refine (norm_le_of_isDiscreteHMHFSolution hT hM (hu₀_pi4.trans hpi2) hsol
      (Nat.succ_le_of_lt hn)).trans ?_
    rwa [h0_eq]
  have hw_bound : ∀ k ≤ M, ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq k i| ≤ dα := by
    intro k hk i
    have h1 := norm_le_pi_norm (gridDiagPow N (-α) *ᵥ uSeq k) i
    rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (gridPoint_pos N i) (-α))] at h1
    refine h1.trans ?_
    refine (norm_gridDiagPow_neg_le_of_isDiscreteHMHFSolution hT hM hα_ico hu₀_cα hsol hk).trans ?_
    rwa [h0_eq]
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have hh_pos : 0 < meshStep N := meshStep_pos N
  have hmaster := discreteDirichletEnergy_step_master_le N hα_ico hcurr_pi hnext_pi
    (hw_bound n hn.le) (hw_bound (n + 1) (Nat.succ_le_of_lt hn))
    (((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).2 n hn)
  have hgrad_nn : 0 ≤ (2 / timeStep T M) * diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2 := by
    positivity
  have hsub := diagScaledL2Norm_sub_succ_le N hT hreg hM hn herr
  set c' : ℝ := c + (1 / 2) * partialTSupNorm 1 T u
  set L : ℝ := |Real.log (meshStep N)| ^ (1 / 2 : ℝ)
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (abs_nonneg _) _
  have hL_sq : L ^ 2 = |Real.log (meshStep N)| := by
    dsimp [L]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _)]
  have hsub_sq : diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2 ≤
      8 * c' ^ 2 * ((timeStep T M) ^ 2 + (meshStep N) ^ 4 * |Real.log (meshStep N)|) := by
    have h1 : diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2 ≤
        (2 * c' * (timeStep T M + meshStep N ^ 2 * L)) ^ 2 := by
      have hc'_nn : 0 ≤ c' := by
        dsimp [c']
        have hc_nn : 0 ≤ c := by
          have h0 := herr 0 (Nat.zero_le M)
          have hpos : 0 < timeStep T M + meshStep N ^ 2 * L := by positivity
          nlinarith [diagScaledL2Norm_nonneg (discretizationError N T M u uSeq 0)]
        have ht1 := partialTSupNorm_nonneg 1 T u
        positivity
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (diagScaledL2Norm_nonneg _),
        abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hc'_nn) (by positivity))]
      exact hsub
    have h2 : (timeStep T M + meshStep N ^ 2 * L) ^ 2 ≤
        2 * ((timeStep T M) ^ 2 + (meshStep N ^ 2 * L) ^ 2) := by
      nlinarith [sq_nonneg (timeStep T M - meshStep N ^ 2 * L)]
    have h3 : (meshStep N ^ 2 * L) ^ 2 = (meshStep N) ^ 4 * |Real.log (meshStep N)| := by
      rw [mul_pow, hL_sq]
      ring
    calc
      diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2
        ≤ 4 * c' ^ 2 * (timeStep T M + meshStep N ^ 2 * L) ^ 2 := by
            linarith [show (2 * c' * (timeStep T M + meshStep N ^ 2 * L)) ^ 2 =
              4 * c' ^ 2 * (timeStep T M + meshStep N ^ 2 * L) ^ 2 by ring]
      _ ≤ 4 * c' ^ 2 * (2 * ((timeStep T M) ^ 2 + (meshStep N ^ 2 * L) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * c' ^ 2 * ((timeStep T M) ^ 2 + (meshStep N) ^ 4 * |Real.log (meshStep N)|) := by
            rw [h3]; ring
  have hpow4 : (meshStep N) ^ (2 * (α - 1)) * (meshStep N) ^ 4 = (meshStep N) ^ (2 * (α + 1)) := by
    rw [← Real.rpow_natCast (meshStep N) 4, ← Real.rpow_add hh_pos]
    congr 1; ring
  have hrhs_bound :
      (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) *
          diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2 ≤
        (64 / 3) * c' ^ 2 * dα ^ 2 *
          ((meshStep N) ^ (2 * (α - 1)) * (timeStep T M) ^ 2 +
            (meshStep N) ^ (2 * (α + 1)) * |Real.log (meshStep N)|) := by
    calc
      (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) *
          diagScaledL2Norm (uSeq (n + 1) - uSeq n) ^ 2
        ≤ (8 / 3) * dα ^ 2 * (meshStep N) ^ (2 * (α - 1)) *
            (8 * c' ^ 2 * ((timeStep T M) ^ 2 + (meshStep N) ^ 4 * |Real.log (meshStep N)|)) :=
          mul_le_mul_of_nonneg_left hsub_sq (by positivity)
      _ = (64 / 3) * c' ^ 2 * dα ^ 2 *
            ((meshStep N) ^ (2 * (α - 1)) * (timeStep T M) ^ 2 +
              ((meshStep N) ^ (2 * (α - 1)) * (meshStep N) ^ 4) * |Real.log (meshStep N)|) := by
          ring
      _ = (64 / 3) * c' ^ 2 * dα ^ 2 *
            ((meshStep N) ^ (2 * (α - 1)) * (timeStep T M) ^ 2 +
              (meshStep N) ^ (2 * (α + 1)) * |Real.log (meshStep N)|) := by
          rw [hpow4]
  linarith

/-- Unconditional perturbed discrete energy dissipation for smooth radial HMHF solutions with
`(h, Δt)`-independent error constant `hmhfErrorConst`:
`E_h(u^{n+1}) ≤ E_h(u^n) + (64 / 3) c^2 d_α^2 (h^(2(α - 1)) Δt^2 + h^(2(α + 1)) |ln h|)`. -/
theorem discreteDirichletEnergy_step_le_of_smooth_solution (N : ℕ) {T α : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsRadialHMHFSolution T u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    (hu₀ : ‖gridRestrict N u₀‖ ≤ min (Real.pi / 4) (criticalThreshold α))
    {M : ℕ} (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ} (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq)
    {n : ℕ} (hn : n < M) :
    discreteDirichletEnergy (uSeq (n + 1)) ≤
      discreteDirichletEnergy (uSeq n) +
        (64 / 3) *
          hmhfErrorConst T α ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ u ^ 2 *
          ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ ^ 2 *
          ((meshStep N) ^ (2 * (α - 1)) * (timeStep T M) ^ 2 +
            (meshStep N) ^ (2 * (α + 1)) * |Real.log (meshStep N)|) := by
  have hu' := (isRadialHMHFSolution_def T u₀ u).mp hu
  have hT : 0 < T := ((isInhomogeneousRadialHMHFSolution_def T 0 u₀ u).mp hu').1
  have hu₀_max : max ‖gridRestrict N u₀‖ |(0 : ℝ)| ≤ criticalThreshold α := by
    rw [abs_zero, max_eq_left (norm_nonneg _)]
    exact hu₀.trans (min_le_right _ _)
  rw [hmhfErrorConst_def]
  exact discreteDirichletEnergy_step_le_of_error_const N hα hreg hu₀ hT hM hsol le_rfl
    (fun k hk ↦ by
      have h := diagScaledL2Norm_discretizationError_le_hmhfCoreErrorConst_of_isInhomogeneous N hα
        hu' hreg hu₀_max hM ((isInhomogeneousDiscreteHMHFSolution_zero_iff N M T u₀ uSeq).mpr hsol)
        hk
      rwa [abs_zero, max_eq_left (norm_nonneg _)] at h)
    hn

/-- Asymptotic vanishing `(meshStep N)^(2(α + 1)) * |ln(meshStep N)| → 0` as `N → ∞` for every
`α ∈ (1 / 2, 1)`. -/
theorem tendsto_meshStep_rpow_mul_abs_log_zero {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (meshStep N) ^ (2 * (α + 1)) * |Real.log (meshStep N)|)
      Filter.atTop (𝓝 0) := by
  have htend_h : Filter.Tendsto (fun N : ℕ ↦ meshStep N) Filter.atTop (𝓝 0) := by
    simp only [meshStep_def]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hexp_pos : 0 < 2 * α + 1 := by linarith [hα.1]
  have htend_pow : Filter.Tendsto (fun N : ℕ ↦ (meshStep N) ^ (2 * α + 1)) Filter.atTop (𝓝 0) := by
    have hcomp :=
      (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp htend_h
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcomp
  refine squeeze_zero (fun N ↦ mul_nonneg (Real.rpow_nonneg (meshStep_pos N).le _) (abs_nonneg _))
    (fun N ↦ ?_) htend_pow
  have hh_pos : 0 < meshStep N := meshStep_pos N
  have hh_le_one : meshStep N ≤ 1 := by
    rw [meshStep_def]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  have habs_log : |Real.log (meshStep N)| ≤ (meshStep N) ^ (-1 : ℝ) := by
    have hlog_np : Real.log (meshStep N) ≤ 0 := Real.log_nonpos hh_pos.le hh_le_one
    rw [abs_of_nonpos hlog_np, ← Real.log_inv, Real.rpow_neg_one]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hh_pos)).trans (by linarith)
  calc
    (meshStep N) ^ (2 * (α + 1)) * |Real.log (meshStep N)|
      ≤ (meshStep N) ^ (2 * (α + 1)) * (meshStep N) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left habs_log (Real.rpow_nonneg hh_pos.le _)
    _ = (meshStep N) ^ (2 * α + 1) := by
        rw [← Real.rpow_add hh_pos]; congr 1; ring

/-- Asymptotic vanishing `(meshStep N)^(2(α - 1)) * (c * (meshStep N)^γ)^2 → 0` as `N → ∞` whenever
`1 - α < γ` (in particular for linear scaling `Δt = c * h`, `γ = 1`, when `α ∈ (1 / 2, 1)`). -/
theorem tendsto_meshStep_rpow_mul_scaling_sq_zero {α γ : ℝ} (hγ : 1 - α < γ) (c : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (meshStep N) ^ (2 * (α - 1)) * (c * (meshStep N) ^ γ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have htend_h : Filter.Tendsto (fun N : ℕ ↦ meshStep N) Filter.atTop (𝓝 0) := by
    simp only [meshStep_def]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hexp_pos : 0 < 2 * (γ - (1 - α)) := by linarith
  have htend_pow :
      Filter.Tendsto (fun N : ℕ ↦ (meshStep N) ^ (2 * (γ - (1 - α)))) Filter.atTop (𝓝 0) := by
    have hcomp :=
      (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp htend_h
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcomp
  have hmul :
      Filter.Tendsto (fun N : ℕ ↦ c ^ 2 * (meshStep N) ^ (2 * (γ - (1 - α)))) Filter.atTop
        (𝓝 0) := by
    simpa using htend_pow.const_mul (c ^ 2)
  refine hmul.congr fun N ↦ ?_
  have hh_pos : 0 < meshStep N := meshStep_pos N
  rw [mul_pow, ← Real.rpow_natCast ((meshStep N) ^ γ) 2, ← Real.rpow_mul hh_pos.le,
    show (meshStep N) ^ (2 * (α - 1)) * (c ^ 2 * (meshStep N) ^ (γ * (2 : ℕ))) =
      c ^ 2 * ((meshStep N) ^ (2 * (α - 1)) * (meshStep N) ^ (γ * (2 : ℕ))) by ring,
    ← Real.rpow_add hh_pos]
  congr 1; congr 1; push_cast; ring

private lemma discreteDirichletEnergy_step_le_of_dt_le_two_mul_sq (N : ℕ) {dt : ℝ}
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ 2 * (meshStep N) ^ 2) {uCurr uNext : Fin N → ℝ}
    (hcurr_pi : ‖uCurr‖ ≤ Real.pi / 2) (hstep : IsDiscreteHMHFStep N dt uCurr uNext) :
    discreteDirichletEnergy uNext ≤ discreteDirichletEnergy uCurr := by
  have hms_pos : 0 < meshStep N := meshStep_pos N
  let w : Fin N → ℝ := gridDiagMatrix N *ᵥ (uNext - uCurr)
  have hinner_eq :
      scaledL2Inner ((1 / dt) • (uNext - uCurr)) w =
        scaledL2Inner
          (-(radialLinearMatrix N *ᵥ uNext) -
            (nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) w :=
    congrArg (fun z ↦ scaledL2Inner z w) ((isDiscreteHMHFStep_def N dt uCurr uNext).mp hstep)
  have hlhs_val : scaledL2Inner ((1 / dt) • (uNext - uCurr)) w =
      (1 / dt) * diagScaledL2Norm (uNext - uCurr) ^ 2 := by
    rw [scaledL2Inner_def, smul_dotProduct, smul_eq_mul, diagScaledL2Norm_sq, dotProduct_comm w]
    dsimp [w]; ring
  have hC_quad :
      (1 / 2) *
          (scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) uNext -
            scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uCurr) uCurr) ≤
        scaledL2Inner (radialLinearMatrix N *ᵥ uNext) w := by
    have hDC_symm := isSymm_gridDiagMatrix_mul_radialLinearMatrix N
    have h1 : (radialLinearMatrix N *ᵥ uNext) ⬝ᵥ w =
        ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ (uNext - uCurr) := by
      dsimp [w]
      rw [gridDiagMatrix_def, dotProduct, dotProduct, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsym_cross :
        ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ uCurr =
          ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uCurr) ⬝ᵥ uNext := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDC_symm.eq]
    have h2 : ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ (uNext - uCurr) =
        (1 / 2) *
            (((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uNext) ⬝ᵥ uNext -
              ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ uCurr) ⬝ᵥ uCurr) +
          (1 / 2) *
            (((gridDiagMatrix N * radialLinearMatrix N) *ᵥ (uNext - uCurr)) ⬝ᵥ
              (uNext - uCurr)) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym_cross]; ring
    have hpos_diff :
        0 ≤ ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ (uNext - uCurr)) ⬝ᵥ (uNext - uCurr) := by
      by_cases hdiff : uNext - uCurr = 0
      · simp [hdiff]
      · have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp
          (posDef_gridDiagMatrix_mul_radialLinearMatrix N)).2 hdiff
        rw [star_trivial, dotProduct_comm] at hp
        exact hp.le
    simp only [scaledL2Inner_def]
    rw [h1, h2]
    nlinarith [hms_pos]
  have hG_quad :
      (1 / 2) *
          (scaledL2Inner (gridDiagPow N (-1) *ᵥ discreteSinVec uNext) (discreteSinVec uNext) -
            scaledL2Inner (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) (discreteSinVec uCurr)) -
        scaledL2Inner ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) w ≤
      (1 / (2 * (meshStep N) ^ 2)) * diagScaledL2Norm (uNext - uCurr) ^ 2 := by
    simp only [scaledL2Inner_def, diagScaledL2Norm_sq, dotProduct]
    have hlhs :
        (1 / 2 : ℝ) *
            (meshStep N * ∑ i : Fin N,
                (gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
              meshStep N * ∑ i : Fin N,
                (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i) -
          meshStep N * ∑ i : Fin N,
            ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) i * w i =
          meshStep N * ∑ i : Fin N,
            ((1 / 2 : ℝ) *
                ((gridDiagPow N (-1) *ᵥ discreteSinVec uNext) i * discreteSinVec uNext i -
                  (gridDiagPow N (-1) *ᵥ discreteSinVec uCurr) i * discreteSinVec uCurr i) -
              ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) i * w i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    have hrhs :
        (1 / (2 * (meshStep N) ^ 2)) *
            (meshStep N * ∑ i : Fin N,
              (gridDiagMatrix N *ᵥ (uNext - uCurr)) i * (uNext - uCurr) i) =
          meshStep N * ∑ i : Fin N,
            (1 / (2 * (meshStep N) ^ 2)) *
              ((gridDiagMatrix N *ᵥ (uNext - uCurr)) i * (uNext - uCurr) i) := by
      calc
        (1 / (2 * (meshStep N) ^ 2)) *
            (meshStep N * ∑ i : Fin N,
              (gridDiagMatrix N *ᵥ (uNext - uCurr)) i * (uNext - uCurr) i)
          = meshStep N * ((1 / (2 * (meshStep N) ^ 2)) * ∑ i : Fin N,
              (gridDiagMatrix N *ᵥ (uNext - uCurr)) i * (uNext - uCurr) i) := by ring
        _ = meshStep N * ∑ i : Fin N,
              (1 / (2 * (meshStep N) ^ 2)) *
                ((gridDiagMatrix N *ᵥ (uNext - uCurr)) i * (uNext - uCurr) i) := by
            congr 1
            exact Finset.mul_sum _ _ _
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hms_pos.le
    dsimp [w]
    simp only [gridDiagMatrix_def, nonlinDiagMatrix_def, gridDiagPow_def,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, discreteSinVec_apply, Pi.sub_apply]
    set x_i : ℝ := gridPoint N i
    have hxi_pos : 0 < x_i := gridPoint_pos N i
    have hcurr_abs : |uCurr i| ≤ Real.pi / 2 :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm uCurr i).trans hcurr_pi
    have hsin_q := sin_sq_sub_sin_sq_sub_two_mul_hmhfNonlinFactor_le_sq hcurr_abs (uNext i)
    have hrp1 : x_i ^ (-2 : ℝ) * x_i = x_i⁻¹ := by
      calc
        x_i ^ (-2 : ℝ) * x_i = x_i ^ (-2 : ℝ) * x_i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x_i ^ ((-2 : ℝ) + 1) := (Real.rpow_add hxi_pos (-2) 1).symm
        _ = x_i ^ (-1 : ℝ) := by norm_num
        _ = x_i⁻¹ := Real.rpow_neg_one x_i
    have hstep1 :
        (1 / 2 : ℝ) *
            (x_i ^ (-1 : ℝ) * Real.sin (uNext i) * Real.sin (uNext i) -
              x_i ^ (-1 : ℝ) * Real.sin (uCurr i) * Real.sin (uCurr i)) -
          hmhfNonlinFactor (uCurr i) * x_i ^ (-2 : ℝ) * uNext i * (x_i * (uNext i - uCurr i)) ≤
        (1 / 2 : ℝ) * x_i⁻¹ * (uNext i - uCurr i) ^ 2 := by
      have hid1 :
          (1 / 2 : ℝ) *
              (x_i ^ (-1 : ℝ) * Real.sin (uNext i) * Real.sin (uNext i) -
                x_i ^ (-1 : ℝ) * Real.sin (uCurr i) * Real.sin (uCurr i)) -
            hmhfNonlinFactor (uCurr i) * x_i ^ (-2 : ℝ) * uNext i * (x_i * (uNext i - uCurr i)) =
          (1 / 2 : ℝ) * x_i⁻¹ *
            (Real.sin (uNext i) ^ 2 - Real.sin (uCurr i) ^ 2 -
              2 * hmhfNonlinFactor (uCurr i) * uNext i * (uNext i - uCurr i)) := by
        have hmul_rp :
            hmhfNonlinFactor (uCurr i) * x_i ^ (-2 : ℝ) * uNext i * (x_i * (uNext i - uCurr i)) =
              hmhfNonlinFactor (uCurr i) * (x_i ^ (-2 : ℝ) * x_i) * uNext i *
                (uNext i - uCurr i) := by ring
        rw [Real.rpow_neg_one, hmul_rp, hrp1]
        ring
      rw [hid1]
      exact mul_le_mul_of_nonneg_left hsin_q (mul_nonneg (by norm_num) (inv_nonneg.mpr hxi_pos.le))
    have hinv_le : x_i⁻¹ ≤ (1 / (meshStep N) ^ 2) * x_i := by
      rw [one_div_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hxi_pos (sq_pos_of_pos hms_pos)]
      nlinarith [meshStep_le_gridPoint N i]
    refine hstep1.trans ?_
    calc
      (1 / 2 : ℝ) * x_i⁻¹ * (uNext i - uCurr i) ^ 2
        ≤ (1 / 2 : ℝ) * ((1 / (meshStep N) ^ 2) * x_i) * (uNext i - uCurr i) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
            (sq_nonneg _)
      _ = (1 / (2 * (meshStep N) ^ 2)) * (x_i * (uNext i - uCurr i) * (uNext i - uCurr i)) := by
          ring
  have hsplit_inner :
      scaledL2Inner
        (-(radialLinearMatrix N *ᵥ uNext) -
          (nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) w =
      -scaledL2Inner (radialLinearMatrix N *ᵥ uNext) w -
        scaledL2Inner ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) w := by
    rw [scaledL2Inner_sub_left, scaledL2Inner_neg_left]
  have hcoef : 1 / (2 * (meshStep N) ^ 2) ≤ 1 / dt :=
    (div_le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hms_pos)) hdt_pos).mpr (by linarith)
  have hnorm_le := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (diagScaledL2Norm (uNext - uCurr)))
  rw [hlhs_val, hsplit_inner] at hinner_eq
  rw [discreteDirichletEnergy_def, discreteDirichletEnergy_def]
  linarith

/-- Monotone discrete energy dissipation at `α = 0` across the full threshold range
`‖u⁰‖_∞ ≤ c_0 = π / 2`: under `Δt ≤ (3 / 4) * ‖u⁰‖_∞^(-2) * h^2` (for `‖u⁰‖_∞ > 0`),
`E_h(u^{n+1}) ≤ E_h(u^n)`. -/
theorem discreteDirichletEnergy_step_le_alpha_zero (N : ℕ) {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_pos : 0 < ‖gridRestrict N u₀‖) (hu₀_pi2 : ‖gridRestrict N u₀‖ ≤ Real.pi / 2)
    {M : ℕ} (hT : 0 < T) (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq)
    (hstep_cond : timeStep T M ≤ (3 / 4) * ‖gridRestrict N u₀‖ ^ (-2 : ℝ) * (meshStep N) ^ 2)
    {n : ℕ} (hn : n < M) :
    discreteDirichletEnergy (uSeq (n + 1)) ≤ discreteDirichletEnergy (uSeq n) := by
  rcases le_or_gt ‖gridRestrict N u₀‖ (Real.pi / 4) with hu₀_pi4 | hu₀_gt
  · have h0_ico : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    have hu₀_min : ‖gridRestrict N u₀‖ ≤ min (Real.pi / 4) (criticalThreshold 0) := by
      rw [criticalThreshold_zero]
      exact le_min hu₀_pi4 hu₀_pi2
    have hd0 : ‖gridDiagPow N (-(0 : ℝ)) *ᵥ gridRestrict N u₀‖ ≤ ‖gridRestrict N u₀‖ := by
      rw [neg_zero, gridDiagPow_zero, Matrix.one_mulVec]
    have hcond' : timeStep T M ≤
        (3 / 4) * ‖gridRestrict N u₀‖ ^ (-2 : ℝ) * (meshStep N) ^ (2 * ((1 : ℝ) - 0)) := by
      simpa [Real.rpow_two] using hstep_cond
    exact discreteDirichletEnergy_step_le_of_step_cond N h0_ico hu₀_pos hu₀_min hT hM hsol hd0
      hcond' hn
  · have h3_le_pi : 3 ≤ Real.pi := by
      have hs := Real.sin_pi_div_six
      have hle := Real.sin_le (by positivity [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 6)
      linarith
    have hgt_34 : (3 / 4 : ℝ) < ‖gridRestrict N u₀‖ := by linarith
    have hsq_gt : (9 / 16 : ℝ) ≤ ‖gridRestrict N u₀‖ ^ 2 := by nlinarith
    have hrpow_le : ‖gridRestrict N u₀‖ ^ (-2 : ℝ) ≤ 16 / 9 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu₀_pos.le,
        Real.rpow_natCast, show (16 / 9 : ℝ) = (9 / 16 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hsq_gt
    have hdt_le : timeStep T M ≤ 2 * (meshStep N) ^ 2 := by
      refine hstep_cond.trans ?_
      have hcoef : (3 / 4) * ‖gridRestrict N u₀‖ ^ (-2 : ℝ) ≤ 2 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have h0_eq : uSeq 0 = gridRestrict N u₀ :=
      ((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).1
    have hcurr_pi : ‖uSeq n‖ ≤ Real.pi / 2 := by
      refine (norm_le_of_isDiscreteHMHFSolution hT hM hu₀_pi2 hsol hn.le).trans ?_
      rwa [h0_eq]
    exact discreteDirichletEnergy_step_le_of_dt_le_two_mul_sq N (timeStep_pos hT hM) hdt_le
      hcurr_pi (((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).2 n hn)

/-! ### 3. Section 6 Numerical Experiment Benchmark Properties -/

/-- Smooth benchmark initial datum `u₀(x) = π(1 - x)x` in Section 6. -/
noncomputable def smoothBenchmarkInit (x : ℝ) : ℝ :=
  Real.pi * (1 - x) * x

/-- Definitional unfolding of `smoothBenchmarkInit`. -/
theorem smoothBenchmarkInit_def (x : ℝ) :
    smoothBenchmarkInit x = Real.pi * (1 - x) * x := rfl

@[simp]
theorem smoothBenchmarkInit_zero : smoothBenchmarkInit 0 = 0 := by simp [smoothBenchmarkInit]

@[simp]
theorem smoothBenchmarkInit_one : smoothBenchmarkInit 1 = 0 := by simp [smoothBenchmarkInit]

/-- Exact maximum norm `sup_{x ∈ [0, 1]} |π(1 - x)x| = π / 4` (Section 6, line 647). -/
theorem supNormIcc_smoothBenchmarkInit : supNormIcc smoothBenchmarkInit = Real.pi / 4 := by
  have hcont : ContinuousOn smoothBenchmarkInit (Set.Icc 0 1) := by
    unfold smoothBenchmarkInit; fun_prop
  have hbdd := bddAbove_abs_image_Icc_of_continuousOn hcont
  refine le_antisymm ?_ ?_
  · refine (supNormIcc_le_iff hbdd).mpr fun x hx ↦ ?_
    dsimp [smoothBenchmarkInit]
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le h1mx) hx.1)]
    have hquad : (1 - x) * x ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    calc
      Real.pi * (1 - x) * x = Real.pi * ((1 - x) * x) := by ring
      _ ≤ Real.pi * (1 / 4) := mul_le_mul_of_nonneg_left hquad Real.pi_pos.le
      _ = Real.pi / 4 := by ring
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    have hle := abs_le_supNormIcc hbdd hhalf
    have hval : |smoothBenchmarkInit (1 / 2)| = Real.pi / 4 := by
      dsimp [smoothBenchmarkInit]
      rw [abs_of_pos (by positivity [Real.pi_pos])]
      ring
    linarith

/-- Identity `‖u₀‖_∞ = π / 4 = criticalThreshold √(2 / π)` for `u₀(x) = π(1 - x)x` (line 647). -/
theorem supNormIcc_smoothBenchmarkInit_eq_criticalThreshold :
    supNormIcc smoothBenchmarkInit = criticalThreshold (Real.sqrt (2 / Real.pi)) :=
  supNormIcc_smoothBenchmarkInit.trans criticalThreshold_sqrt_two_div_pi.symm

/-- Grid bound `‖gridRestrict N smoothBenchmarkInit‖ ≤ criticalThreshold √(2 / π)`. -/
theorem norm_gridRestrict_smoothBenchmarkInit_le (N : ℕ) :
    ‖gridRestrict N smoothBenchmarkInit‖ ≤ criticalThreshold (Real.sqrt (2 / Real.pi)) := by
  rw [criticalThreshold_sqrt_two_div_pi]
  refine (pi_norm_le_iff_of_nonneg (by positivity [Real.pi_pos])).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, gridRestrict_apply]
  have hcont : ContinuousOn smoothBenchmarkInit (Set.Icc 0 1) := by
    unfold smoothBenchmarkInit; fun_prop
  exact (abs_le_supNormIcc (bddAbove_abs_image_Icc_of_continuousOn hcont)
    ⟨(gridPoint_pos N i).le, gridPoint_le_one N i⟩).trans_eq supNormIcc_smoothBenchmarkInit

/-- Weighted norm bound `‖D^(-α) *ᵥ gridRestrict N smoothBenchmarkInit‖ ≤ π` for
`α = √(2 / π)` via `\eqref{destimate}`. -/
theorem norm_gridDiagPow_neg_gridRestrict_smoothBenchmarkInit_le (N : ℕ) :
    ‖gridDiagPow N (-Real.sqrt (2 / Real.pi)) *ᵥ gridRestrict N smoothBenchmarkInit‖ ≤
      Real.pi := by
  have h2_lt_pi : 2 < Real.pi :=
    lt_of_le_of_ne Real.two_le_pi fun h ↦ by
      have hs := Real.sin_pi_div_six
      rw [← h] at hs
      have hle := Real.sin_le (by norm_num : (0 : ℝ) ≤ 2 / 6)
      linarith
  have h2pi_pos : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  have hα_ico : Real.sqrt (2 / Real.pi) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h2pi_pos ((div_lt_one Real.pi_pos).mpr h2_lt_pi)
  have hdiff : ContDiffOn ℝ 1 smoothBenchmarkInit (Set.Icc 0 1) := by
    unfold smoothBenchmarkInit; fun_prop
  have hslope := norm_gridDiagPow_neg_gridRestrict_le_supNormIcc_derivWithin N
    smoothBenchmarkInit_zero hdiff ⟨hα_ico.1, hα_ico.2.le⟩
  refine hslope.trans ?_
  have hcont_d : ContinuousOn (derivWithin smoothBenchmarkInit (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have hd_eq : Set.EqOn (derivWithin smoothBenchmarkInit (Set.Icc 0 1))
        (fun x : ℝ ↦ Real.pi * (1 - 2 * x)) (Set.Icc 0 1) := by
      intro x hx
      have hd : HasDerivAt smoothBenchmarkInit (Real.pi * (1 - 2 * x)) x := by
        unfold smoothBenchmarkInit
        convert ((hasDerivAt_const x Real.pi).mul
          ((hasDerivAt_const x 1).sub (hasDerivAt_id' x))).mul (hasDerivAt_id' x) using 1
        simp
        ring
      exact (hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    exact (by fun_prop : Continuous fun x : ℝ ↦ Real.pi * (1 - 2 * x)).continuousOn.congr hd_eq
  refine (supNormIcc_le_iff (bddAbove_abs_image_Icc_of_continuousOn hcont_d)).mpr fun x hx ↦ ?_
  have hd : HasDerivAt smoothBenchmarkInit (Real.pi * (1 - 2 * x)) x := by
    unfold smoothBenchmarkInit
    convert ((hasDerivAt_const x Real.pi).mul
      ((hasDerivAt_const x 1).sub (hasDerivAt_id' x))).mul (hasDerivAt_id' x) using 1
    simp
    ring
  rw [(hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx), abs_mul,
    abs_of_pos Real.pi_pos]
  calc
    Real.pi * |1 - 2 * x| ≤ Real.pi * 1 :=
      mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩) Real.pi_pos.le
    _ = Real.pi := mul_one _

/-- Uniform weighted discrete stability `‖D^(-√(2 / π)) *ᵥ u^n‖_∞ ≤ π` for all steps `n ≤ M` of any
discrete HMHF solution starting from `smoothBenchmarkInit`. -/
theorem smoothBenchmark_gridDiagPow_stability (N : ℕ) {T : ℝ} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {uSeq : ℕ → Fin N → ℝ} (hsol : IsDiscreteHMHFSolution N M T smoothBenchmarkInit uSeq)
    {n : ℕ} (hn : n ≤ M) :
    ‖gridDiagPow N (-Real.sqrt (2 / Real.pi)) *ᵥ uSeq n‖ ≤ Real.pi := by
  let α : ℝ := Real.sqrt (2 / Real.pi)
  have h2_lt_pi : 2 < Real.pi :=
    lt_of_le_of_ne Real.two_le_pi fun h ↦ by
      have hs := Real.sin_pi_div_six; rw [← h] at hs
      linarith [Real.sin_le (by norm_num : (0 : ℝ) ≤ 2 / 6)]
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
      ((div_lt_one Real.pi_pos).mpr h2_lt_pi)⟩
  have h0_eq : uSeq 0 = gridRestrict N smoothBenchmarkInit :=
    ((isDiscreteHMHFSolution_def N M T smoothBenchmarkInit uSeq).mp hsol).1
  refine (norm_gridDiagPow_neg_le_of_isDiscreteHMHFSolution hT hM hα_ico
    (norm_gridRestrict_smoothBenchmarkInit_le N) hsol hn).trans ?_
  rw [h0_eq]
  exact norm_gridDiagPow_neg_gridRestrict_smoothBenchmarkInit_le N

/-- Verification of the Section 6 smooth energy-dissipation experiment (line 655):
at `N = 999` (`h = 10⁻³`), `M = 100000` (`Δt = 10⁻⁶` on `T = 0.1`), and `α = √(2 / π)`,
the step-size condition of `\eqref{diss2}` holds and `E_h(u^{n+1}) ≤ E_h(u^n)` for all
`n < 100000`. -/
theorem smoothBenchmark_energy_dissipation {uSeq : ℕ → Fin 999 → ℝ}
    (hsol : IsDiscreteHMHFSolution 999 100000 (1 / 10) smoothBenchmarkInit uSeq)
    {n : ℕ} (hn : n < 100000) :
    discreteDirichletEnergy (uSeq (n + 1)) ≤ discreteDirichletEnergy (uSeq n) := by
  let α : ℝ := Real.sqrt (2 / Real.pi)
  have h2_lt_pi : 2 < Real.pi :=
    lt_of_le_of_ne Real.two_le_pi fun h ↦ by
      have hs := Real.sin_pi_div_six
      rw [← h] at hs
      have hle := Real.sin_le (by norm_num : (0 : ℝ) ≤ 2 / 6)
      linarith
  have h2pi_pos : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h2pi_pos ((div_lt_one Real.pi_pos).mpr h2_lt_pi)
  have hu₀_min : ‖gridRestrict 999 smoothBenchmarkInit‖ ≤
      min (Real.pi / 4) (criticalThreshold α) := by
    have h := norm_gridRestrict_smoothBenchmarkInit_le 999
    rw [criticalThreshold_sqrt_two_div_pi] at h ⊢
    exact le_min h h
  have hdα : ‖gridDiagPow 999 (-α) *ᵥ gridRestrict 999 smoothBenchmarkInit‖ ≤ Real.pi :=
    norm_gridDiagPow_neg_gridRestrict_smoothBenchmarkInit_le 999
  have hms : meshStep 999 = 1 / 1000 := by rw [meshStep_def]; norm_num
  have hdt : timeStep (1 / 10) 100000 = 1 / 1000000 := by rw [timeStep_def]; norm_num
  have hcond : timeStep (1 / 10) 100000 ≤
      (3 / 4) * Real.pi ^ (-2 : ℝ) * (meshStep 999) ^ (2 * (1 - α)) := by
    rw [hdt, hms]
    have hpi4 : (1 / 16 : ℝ) ≤ Real.pi ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
        Real.rpow_natCast, show (1 / 16 : ℝ) = (16 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (sq_pos_of_pos Real.pi_pos) (by nlinarith [Real.pi_le_four, Real.pi_pos])
    have hexp_le : 2 * (1 - α) ≤ 1 := by
      have hα_gt : 1 / 2 < α := by
        refine (Real.lt_sqrt (by norm_num)).mpr ?_
        rw [lt_div_iff₀ Real.pi_pos]
        linarith [Real.pi_le_four]
      linarith
    have hrp_ge : (1 / 1000 : ℝ) ≤ (1 / 1000 : ℝ) ^ (2 * (1 - α)) := by
      calc
        (1 / 1000 : ℝ) = (1 / 1000 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 1000 : ℝ) ^ (2 * (1 - α)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
    nlinarith
  exact discreteDirichletEnergy_step_le_of_step_cond 999 hα_ico Real.pi_pos hu₀_min
    (by norm_num) (by norm_num) hsol hdα hcond hn

/-- Blow-up benchmark initial datum `u₀(x) = 9π(1 - x)x` in Section 6 (line 663). -/
noncomputable def blowupBenchmarkInit (x : ℝ) : ℝ :=
  9 * Real.pi * (1 - x) * x

/-- Definitional unfolding of `blowupBenchmarkInit`. -/
theorem blowupBenchmarkInit_def (x : ℝ) :
    blowupBenchmarkInit x = 9 * Real.pi * (1 - x) * x := rfl

/-- Threshold exceedance `π < u₀(1 / 2)` (`u₀(1 / 2) = 9π / 4 > π`, Section 6, line 663). -/
theorem blowupBenchmarkInit_half : Real.pi < blowupBenchmarkInit (1 / 2) := by
  dsimp [blowupBenchmarkInit]
  linarith [Real.pi_pos]

end Papers.arxiv_2503_03525
