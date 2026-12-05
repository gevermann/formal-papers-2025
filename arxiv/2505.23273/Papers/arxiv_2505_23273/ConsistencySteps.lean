/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.Concentration

/-!
# Error-Regime Decomposition Steps for Huber Phase Retrieval Consistency

This module formalizes the statistical convergence rate $r_n$ and the first three regime bounds
(Steps 1–3) in the proof of Theorem 3.2 (`\label{consistency}`) of
`IP2025.tex`:

1. **Statistical convergence rate (`convergenceRate`, $r_n$)**: definition, nonnegativity,
   positivity, and comparison with the threshold $t_n$ under `\label{cond-lambda-consistency}`.
2. **Step 1 (`\label{Fx-lb}`, `\label{sum-ub}`, lines 597–630)**: strict objective excess
   $F(\mathbf{x}) > F(\mathbf{x}^\diamond)$ on the event $E_1$ whenever
   $\|\mathbf{x} - \mathbf{x}^\diamond\|\,\|\mathbf{x} + \mathbf{x}^\diamond\| \ge
   (1 - \rho_0)\alpha$.
3. **Step 2 (`\label{FFr1}`, lines 634–680)**: strict objective excess
   $F(\mathbf{x}) > F(\mathbf{x}^\diamond)$ on the event $E_2$ in the intermediate annulus
   $t_n^{1/3} < \|\mathbf{x} - \mathbf{x}^\diamond\|\,\|\mathbf{x} + \mathbf{x}^\diamond\| <
   (1 - \rho_0)\alpha$.
4. **Step 3 (`\label{nonasyp-ub}`, lines 686–732)**: support containment
   $\mathrm{supp}(\mathbf{x}^\diamond) \subseteq \mathrm{supp}(\mathbf{x})$, coordinate lower
   bounds $|x_j| \ge |\mathbf{x}^\diamond|_{\mathrm{min}} / 2$, concavity bound on the
   $\ell_{1/2}$ penalty difference, and strict objective excess
   $F(\mathbf{x}) > F(\mathbf{x}^\diamond)$ on $E_2$ in the local regime.

## Main declarations

* `Papers.«arxiv-2505.23273».convergenceRate`, `Papers.«arxiv-2505.23273».convergenceRate_def`,
  `Papers.«arxiv-2505.23273».convergenceRate_nonneg`,
  `Papers.«arxiv-2505.23273».convergenceRate_pos`,
  `Papers.«arxiv-2505.23273».statThreshold_le_convergenceRate`
* `Papers.«arxiv-2505.23273».huberPRObjective_gt_of_step1`
* `Papers.«arxiv-2505.23273».huberPRObjective_sub_ge_of_eventE2`
* `Papers.«arxiv-2505.23273».huberPRObjective_gt_of_step2`
* `Papers.«arxiv-2505.23273».huberPRObjective_gt_of_step3`

## Source correspondence

Anchored to `IP2025.tex` (Section 3, lines 590–732):

* `\label{consistency}` (line 590): `convergenceRate`, `statThreshold_le_convergenceRate`.
* `\label{Fx-lb}`, `\label{sum-ub}` (lines 597–630): `huberPRObjective_gt_of_step1`.
* `\label{FFr1}` (lines 634–680): `huberPRObjective_sub_ge_of_eventE2`,
  `huberPRObjective_gt_of_step2`.
* `\label{nonasyp-ub}` (lines 686–732): `huberPRObjective_gt_of_step3`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_23273

/-! ### 1. Statistical Convergence Rate $r_n$ -/

section ConvergenceRate

/-- The statistical convergence rate
$r_n = \frac{\sqrt{2}\lambda \|\mathbf{x}^\diamond\|_0^{1/2}}
{\underline{C}_2 |\mathbf{x}^\diamond|_{\mathrm{min}}^{1/2} \|\mathbf{x}^\diamond\|^2}$
(`Theorem 3.2`, line 590). -/
noncomputable def convergenceRate (_n p : ℕ) (lam C₂ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
    (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2)

/-- Definitional unfolding of `convergenceRate`. -/
theorem convergenceRate_def (n p : ℕ) (lam C₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    convergenceRate n p lam C₂ x₀ =
      Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
        (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2) :=
  rfl

/-- Nonnegativity of `convergenceRate n p lam C₂ x₀` when `0 ≤ lam` and `0 ≤ C₂`. -/
theorem convergenceRate_nonneg (n p : ℕ) {lam C₂ : ℝ} (hlam : 0 ≤ lam) (hC₂ : 0 ≤ C₂)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ convergenceRate n p lam C₂ x₀ := by
  rw [convergenceRate_def]
  positivity

/-- Positivity of `convergenceRate n p lam C₂ x₀` when `0 < lam`, `0 < C₂`, and `x₀ ≠ 0`. -/
theorem convergenceRate_pos (n p : ℕ) {lam C₂ : ℝ} (hlam : 0 < lam) (hC₂ : 0 < C₂)
    {x₀ : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0) :
    0 < convergenceRate n p lam C₂ x₀ := by
  rw [convergenceRate_def]
  have hl0 : 0 < (l0Norm x₀ : ℝ) := by exact_mod_cast l0Norm_pos_iff.2 hx₀
  have hmin : 0 < minNonzeroMag x₀ := minNonzeroMag_pos_iff.2 hx₀
  have hnorm : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  positivity

/-- Under the lower regularization scaling in `\label{cond-lambda-consistency}`,
`statThreshold n p ≤ convergenceRate n p lam C₂ x₀`. -/
theorem statThreshold_le_convergenceRate {n p : ℕ} {lam C₂ : ℝ} (hC₂ : 0 < C₂)
    {x₀ : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hlam_low : (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 *
      statThreshold n p ≤ lam * Real.sqrt (l0Norm x₀)) :
    statThreshold n p ≤ convergenceRate n p lam C₂ x₀ := by
  rw [convergenceRate_def]
  have hmin : 0 < minNonzeroMag x₀ := minNonzeroMag_pos_iff.2 hx₀
  have hnorm : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  have hden : 0 < C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hmul := mul_le_mul_of_nonneg_left hlam_low (Real.sqrt_nonneg 2)
  calc statThreshold n p * (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2)
      = Real.sqrt 2 *
          ((Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 *
            statThreshold n p) := by
        calc statThreshold n p * (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2)
            = ((Real.sqrt 2 * Real.sqrt 2) / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) *
                ‖x₀‖ ^ 2 * statThreshold n p := by rw [hsq2]; ring
          _ = Real.sqrt 2 *
                ((Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 *
                  statThreshold n p) := by ring
    _ ≤ Real.sqrt 2 * (lam * Real.sqrt (l0Norm x₀)) := hmul
    _ = Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) := by ring

end ConvergenceRate

/-! ### 2. Four-Step Error Analysis (`Theorem 3.2`) -/

section FourStepProof

private lemma norm_inner_sq_sub_norm_inner_sq {p : ℕ}
    (a x x₀ : EuclideanSpace ℝ (Fin p)) :
    ‖⟪a, x⟫_ℝ‖ ^ 2 - ‖⟪a, x₀⟫_ℝ‖ ^ 2 = ⟪x - x₀, a⟫_ℝ * ⟪a, x + x₀⟫_ℝ := by
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, real_inner_comm a (x - x₀),
    inner_sub_right, inner_add_right]
  ring

private lemma huberScore_residual_x0_eq {p : ℕ} (α : ℝ)
    (a x₀ : EuclideanSpace ℝ (Fin p)) (ε : ℝ) :
    huberScore α (‖⟪a, x₀⟫_ℝ‖ ^ 2 - prMeasurement a x₀ ε) = huberScore α ε := by
  have h : ‖⟪a, x₀⟫_ℝ‖ ^ 2 - prMeasurement a x₀ ε = -ε := by
    rw [prMeasurement_apply]; ring
  rw [h, huberScore_neg]

private lemma huberScore_residual_x_eq {p : ℕ} (α : ℝ)
    (a x x₀ : EuclideanSpace ℝ (Fin p)) (ε : ℝ) :
    huberScore α (‖⟪a, x⟫_ℝ‖ ^ 2 - prMeasurement a x₀ ε) =
      huberScore α (ε - ⟪x - x₀, a⟫_ℝ * ⟪a, x + x₀⟫_ℝ) := by
  have h : ‖⟪a, x⟫_ℝ‖ ^ 2 - prMeasurement a x₀ ε =
      -(ε - ⟪x - x₀, a⟫_ℝ * ⟪a, x + x₀⟫_ℝ) := by
    rw [prMeasurement_apply, ← norm_inner_sq_sub_norm_inner_sq a x x₀]
    ring
  rw [h, huberScore_neg]

/-- **Step 1 of Theorem 3.2** (`\label{Fx-lb}`, `\label{sum-ub}`): on the event $E_1$, any point
`x` satisfying `‖x - x₀‖ * ‖x + x₀‖ ≥ (1 - ρ₀) * α` has strictly larger objective value than
`x₀`. -/
theorem huberPRObjective_gt_of_step1 {n p : ℕ} (hn : 1 ≤ n)
    {α lam C₁ ρ₀ meanAbsEps : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (hstab : IsStableDesign a C₁)
    (hC₁ : 1 / 2 < C₁) (_hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ρ₀ < 1 - 1 / (2 * C₁))
    (hα_cond : 6 * meanAbsEps ≤ α * (2 * (1 - ρ₀) * C₁ - 1))
    (ht_cond : statThreshold n p ≤ (1 / 18) * α * (2 * (1 - ρ₀) * C₁ - 1))
    {x₀ x : EuclideanSpace ℝ (Fin p)}
    (hlam_cond : lam * halfNormPow x₀ ≤ (1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1))
    {ε : Fin n → ℝ} (hE1 : (1 / (n : ℝ)) * ∑ i : Fin n, |ε i| ≤ meanAbsEps + statThreshold n p)
    (hx_far : (1 - ρ₀) * α ≤ ‖x - x₀‖ * ‖x + x₀‖) :
    huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ <
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hgap_pos : 0 < 2 * (1 - ρ₀) * C₁ - 1 := by
    have h1 : 1 / (2 * C₁) < 1 - ρ₀ := by linarith
    have h2 := (div_lt_iff₀ (by linarith : 0 < 2 * C₁)).1 h1
    linarith
  have hterm : ∀ i : Fin n,
      α * |⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ| - 2 * α * |ε i| - α ^ 2 / 2 ≤
        huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
          huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) := by
    intro i
    have h1 := mul_abs_sub_sq_div_two_le_huberScore hα.le
      (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i))
    have h2 : huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) ≤ α * |ε i| := by
      rw [huberScore_residual_x0_eq]
      exact huberScore_le_mul_abs hα.le (ε i)
    have h3 : |⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ| - |ε i| ≤
        |‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)| := by
      have heq : ‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i) =
          ⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ - ε i := by
        rw [prMeasurement_apply, ← norm_inner_sq_sub_norm_inner_sq (a i) x x₀]; ring
      rw [heq]
      exact abs_sub_abs_le_abs_sub _ _
    have h4 : α * (|⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ| - |ε i|) ≤
        α * |‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)| :=
      mul_le_mul_of_nonneg_left h3 hα.le
    linarith
  have hloss_diff :
      α * (C₁ * ‖x - x₀‖ * ‖x + x₀‖) - 2 * α * ((1 / (n : ℝ)) * ∑ i : Fin n, |ε i|) - α ^ 2 / 2 ≤
        huberPRLoss α a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x -
          huberPRLoss α a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ := by
    rw [huberPRLoss_def, huberPRLoss_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hinv_nn
    rw [Finset.sum_sub_distrib]
    have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * (α ^ 2 / 2)) = α ^ 2 / 2 := by
      field_simp [hn_pos.ne']
    have hstab_mul : α * (C₁ * ‖x - x₀‖ * ‖x + x₀‖) ≤
        α * ((1 / (n : ℝ)) * ∑ i : Fin n, |⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ|) :=
      mul_le_mul_of_nonneg_left (hstab.2 (x - x₀) (x + x₀)) hα.le
    linarith
  have hobj_diff :
      (1 / 2) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) - 2 * α * (meanAbsEps + statThreshold n p) -
          lam * halfNormPow x₀ ≤
        huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x -
          huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ := by
    rw [huberPRObjective_def, huberPRObjective_def]
    have hfar_mul : α * (C₁ * ((1 - ρ₀) * α)) ≤ α * (C₁ * ‖x - x₀‖ * ‖x + x₀‖) := by
      have : C₁ * ((1 - ρ₀) * α) ≤ C₁ * ‖x - x₀‖ * ‖x + x₀‖ := by
        have := mul_le_mul_of_nonneg_left hx_far (by linarith : 0 ≤ C₁)
        linarith
      exact mul_le_mul_of_nonneg_left this hα.le
    have hε_mul : 2 * α * ((1 / (n : ℝ)) * ∑ i : Fin n, |ε i|) ≤
        2 * α * (meanAbsEps + statThreshold n p) :=
      mul_le_mul_of_nonneg_left hE1 (by positivity)
    have hpen : 0 ≤ lam * halfNormPow x := mul_nonneg hlam (halfNormPow_nonneg x)
    have halg : α * (C₁ * ((1 - ρ₀) * α)) - α ^ 2 / 2 =
        (1 / 2) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by ring
    linarith
  have hα_mul : 2 * α * meanAbsEps ≤ (1 / 3) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by
    have := mul_le_mul_of_nonneg_left hα_cond hα.le
    linarith
  have ht_mul : 2 * α * statThreshold n p ≤ (1 / 9) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by
    have := mul_le_mul_of_nonneg_left ht_cond hα.le
    linarith
  have hpos : 0 < (1 / 180) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by positivity
  linarith

/-- Quadratic-plus-Bregman objective difference lower bound (`\label{FFr1}`) on the event $E_2$
when `‖x - x₀‖ * ‖x + x₀‖ ≤ (1 - ρ₀) * α`. -/
theorem huberPRObjective_sub_ge_of_eventE2 {n p : ℕ} (hn : 1 ≤ n)
    {α lam C₂ ρ₀ : ℝ} (hα : 0 < α) (hρ₀_le : ρ₀ ≤ 1)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → ℝ}
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂)
    (hE2 : supSphereScoreBilinear α a ε ≤ statThreshold n p * α + α / (n : ℝ))
    {x₀ x : EuclideanSpace ℝ (Fin p)}
    (hx_near : ‖x - x₀‖ * ‖x + x₀‖ ≤ (1 - ρ₀) * α) :
    (1 / 2) * C₂ * ‖x - x₀‖ ^ 2 * ‖x + x₀‖ ^ 2 -
        ‖x - x₀‖ * ‖x + x₀‖ * (statThreshold n p + 1 / (n : ℝ)) * α +
        lam * (halfNormPow x - halfNormPow x₀) ≤
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x -
        huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ := by
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  set I₀ := inlierIndices α ρ₀ ε
  set d : Fin n → ℝ := fun i ↦ ⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ
  have hd_le : ∀ i : Fin n, |d i| ≤ (1 - ρ₀) * α := by
    intro i
    have h1 : |⟪x - x₀, a i⟫_ℝ| ≤ ‖x - x₀‖ := by
      simpa [ha i] using abs_real_inner_le_norm (x - x₀) (a i)
    have h2 : |⟪a i, x + x₀⟫_ℝ| ≤ ‖x + x₀‖ := by
      simpa [ha i] using abs_real_inner_le_norm (a i) (x + x₀)
    calc |d i| = |⟪x - x₀, a i⟫_ℝ| * |⟪a i, x + x₀⟫_ℝ| := abs_mul _ _
      _ ≤ ‖x - x₀‖ * ‖x + x₀‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ ≤ (1 - ρ₀) * α := hx_near
  have hin_eq : ∀ i ∈ I₀,
      huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
        huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) =
      d i ^ 2 / 2 - d i * huberScoreDeriv α (ε i) := by
    intro i hi
    have hεi : |ε i| ≤ ρ₀ * α := mem_inlierIndices.1 hi
    have hεi_le_α : |ε i| ≤ α := hεi.trans (mul_le_of_le_one_left hα.le hρ₀_le)
    have hres_le_α : |‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)| ≤ α := by
      have heq : ‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i) = d i - ε i := by
        dsimp only [d]; rw [prMeasurement_apply, ← norm_inner_sq_sub_norm_inner_sq (a i) x x₀]; ring
      rw [heq]
      calc |d i - ε i| ≤ |d i| + |ε i| := abs_sub _ _
        _ ≤ (1 - ρ₀) * α + ρ₀ * α := add_le_add (hd_le i) hεi
        _ = α := by ring
    rw [huberScore_of_abs_le hres_le_α, huberScore_residual_x0_eq,
      huberScore_of_abs_le hεi_le_α, huberScoreDeriv_of_abs_le hεi_le_α]
    have heq : ‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i) = d i - ε i := by
      dsimp only [d]; rw [prMeasurement_apply, ← norm_inner_sq_sub_norm_inner_sq (a i) x x₀]; ring
    rw [heq]
    ring
  have hout_ge : ∀ i ∈ Finset.univ \ I₀,
      -d i * huberScoreDeriv α (ε i) ≤
        huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
          huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) := by
    intro i _
    rw [huberScore_residual_x_eq, huberScore_residual_x0_eq]
    have hb := bregman_huberScore_nonneg hα (ε i) (ε i - d i)
    linarith
  have hsum_split :
      (∑ i ∈ I₀, (d i ^ 2 / 2)) - ∑ i : Fin n, d i * huberScoreDeriv α (ε i) ≤
        ∑ i : Fin n,
          (huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
            huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i))) := by
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ I₀)
      (f := fun i ↦
        huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
          huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)))
    have hsdiff_d := Finset.sum_sdiff (Finset.subset_univ I₀)
      (f := fun i ↦ d i * huberScoreDeriv α (ε i))
    have h1 : ∑ i ∈ I₀,
        (huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
          huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i))) =
        (∑ i ∈ I₀, d i ^ 2 / 2) - ∑ i ∈ I₀, d i * huberScoreDeriv α (ε i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hin_eq
    have h2 : -(∑ i ∈ Finset.univ \ I₀, d i * huberScoreDeriv α (ε i)) ≤
        ∑ i ∈ Finset.univ \ I₀,
          (huberScore α (‖⟪a i, x⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i)) -
            huberScore α (‖⟪a i, x₀⟫_ℝ‖ ^ 2 - prMeasurement (a i) x₀ (ε i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have := hout_ge i hi
      linarith
    linarith
  have hbilin_le :
      (1 / (n : ℝ)) * ∑ i : Fin n, d i * huberScoreDeriv α (ε i) ≤
        ‖x - x₀‖ * ‖x + x₀‖ * (statThreshold n p + 1 / (n : ℝ)) * α := by
    have h1 := le_abs_self (empiricalScoreBilinear α a ε (x - x₀) (x + x₀))
    have h2 := abs_empiricalScoreBilinear_le_supSphere_mul α a ε (x - x₀) (x + x₀)
    have h3 : supSphereScoreBilinear α a ε * ‖x - x₀‖ * ‖x + x₀‖ ≤
        (statThreshold n p * α + α / (n : ℝ)) * ‖x - x₀‖ * ‖x + x₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hE2 (norm_nonneg _)) (norm_nonneg _)
    have heq : empiricalScoreBilinear α a ε (x - x₀) (x + x₀) =
        (1 / (n : ℝ)) * ∑ i : Fin n, d i * huberScoreDeriv α (ε i) := rfl
    have hrhs : (statThreshold n p * α + α / (n : ℝ)) * ‖x - x₀‖ * ‖x + x₀‖ =
        ‖x - x₀‖ * ‖x + x₀‖ * (statThreshold n p + 1 / (n : ℝ)) * α := by ring
    linarith
  have hquad_ge :
      (1 / 2) * C₂ * ‖x - x₀‖ ^ 2 * ‖x + x₀‖ ^ 2 ≤
        (1 / (n : ℝ)) * ∑ i ∈ I₀, (d i ^ 2 / 2) := by
    have h := hC₂.2 (x - x₀) (x + x₀)
    have heq : (1 / (n : ℝ)) * ∑ i ∈ I₀, (d i ^ 2 / 2) =
        (1 / 2) * ((1 / (n : ℝ)) * ∑ i ∈ I₀, (⟪x - x₀, a i⟫_ℝ * ⟪a i, x + x₀⟫_ℝ) ^ 2) := by
      simp only [d, ← Finset.sum_div]
      ring
    rw [heq]
    linarith
  rw [huberPRObjective_def, huberPRObjective_def, huberPRLoss_def, huberPRLoss_def]
  have hmul := mul_le_mul_of_nonneg_left hsum_split hinv_nn
  rw [Finset.sum_sub_distrib, mul_sub, mul_sub] at hmul
  linarith

/-- **Step 2 of Theorem 3.2** (lines 634–680): on the event $E_2$, any point `x` in the
intermediate annulus `statThreshold n p ^ (1 / 3) < ‖x - x₀‖ * ‖x + x₀‖ < (1 - ρ₀) * α`
has strictly larger objective value than `x₀`. -/
theorem huberPRObjective_gt_of_step2 {n p : ℕ} (hn : 1 ≤ n)
    {α lam C₂ ρ₀ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hρ₀_le : ρ₀ ≤ 1)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → ℝ}
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂)
    (hE2 : supSphereScoreBilinear α a ε ≤ statThreshold n p * α + α / (n : ℝ))
    (ht43 : α * statThreshold n p ^ ((4 : ℝ) / 3) ≤
      (1 / 5) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3))
    (ht13 : (1 / (n : ℝ)) * statThreshold n p ^ ((1 : ℝ) / 3) * α ≤
      (1 / 20) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3))
    {x₀ x : EuclideanSpace ℝ (Fin p)}
    (hlam_cond : lam * halfNormPow x₀ ≤ (1 / 4) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3))
    (hx_low : statThreshold n p ^ ((1 : ℝ) / 3) < ‖x - x₀‖ * ‖x + x₀‖)
    (hx_high : ‖x - x₀‖ * ‖x + x₀‖ < (1 - ρ₀) * α) :
    huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ <
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x := by
  have ht_pos : 0 < statThreshold n p := statThreshold_pos hn
  have hC₂_pos : 0 < C₂ := hC₂.1
  set s : ℝ := statThreshold n p ^ ((1 : ℝ) / 3)
  set u : ℝ := ‖x - x₀‖ * ‖x + x₀‖
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
  have hs2 : s ^ 2 = statThreshold n p ^ ((2 : ℝ) / 3) := by
    calc s ^ 2 = (statThreshold n p ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) := by norm_cast
      _ = statThreshold n p ^ (((1 : ℝ) / 3) * 2) := (Real.rpow_mul ht_pos.le _ _).symm
      _ = statThreshold n p ^ ((2 : ℝ) / 3) := by congr 1; norm_num
  have hs4 : s ^ 4 = statThreshold n p ^ ((4 : ℝ) / 3) := by
    calc s ^ 4 = (statThreshold n p ^ ((1 : ℝ) / 3)) ^ (4 : ℝ) := by norm_cast
      _ = statThreshold n p ^ (((1 : ℝ) / 3) * 4) := (Real.rpow_mul ht_pos.le _ _).symm
      _ = statThreshold n p ^ ((4 : ℝ) / 3) := by congr 1; norm_num
  have ht_eq : statThreshold n p = s ^ 3 := by
    calc statThreshold n p = statThreshold n p ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = statThreshold n p ^ (((1 : ℝ) / 3) * 3) := by congr 1; norm_num
      _ = (statThreshold n p ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := Real.rpow_mul ht_pos.le _ _
      _ = s ^ 3 := by norm_cast
  have hB_mul_s : (statThreshold n p + 1 / (n : ℝ)) * α * s ≤ (1 / 4) * C₂ * s ^ 2 := by
    have h1 : statThreshold n p * α * s = α * s ^ 4 := by rw [ht_eq]; ring
    have h2 : (1 / (n : ℝ)) * α * s = (1 / (n : ℝ)) * s * α := by ring
    rw [← hs2] at ht13
    rw [← hs2, ← hs4] at ht43
    nlinarith
  have hB_le : (statThreshold n p + 1 / (n : ℝ)) * α ≤ (1 / 4) * C₂ * s := by
    have : ((statThreshold n p + 1 / (n : ℝ)) * α) * s ≤ ((1 / 4) * C₂ * s) * s := by
      linarith [show ((1 / 4) * C₂ * s) * s = (1 / 4) * C₂ * s ^ 2 by ring]
    exact le_of_mul_le_mul_right this hs_pos
  have hquad_gt :
      (1 / 2) * C₂ * s ^ 2 - (statThreshold n p + 1 / (n : ℝ)) * α * s <
        (1 / 2) * C₂ * u ^ 2 - u * (statThreshold n p + 1 / (n : ℝ)) * α := by
    have hdiff : ((1 / 2) * C₂ * u ^ 2 - u * (statThreshold n p + 1 / (n : ℝ)) * α) -
        ((1 / 2) * C₂ * s ^ 2 - (statThreshold n p + 1 / (n : ℝ)) * α * s) =
        (u - s) * ((1 / 2) * C₂ * (u + s) - (statThreshold n p + 1 / (n : ℝ)) * α) := by ring
    have hfac1 : 0 < u - s := sub_pos.2 hx_low
    have hfac2 : 0 < (1 / 2) * C₂ * (u + s) - (statThreshold n p + 1 / (n : ℝ)) * α := by
      nlinarith
    linarith [mul_pos hfac1 hfac2]
  have hbase := huberPRObjective_sub_ge_of_eventE2 (lam := lam) hn hα hρ₀_le ha hC₂ hE2 hx_high.le
  have hpen : 0 ≤ lam * halfNormPow x := mul_nonneg hlam (halfNormPow_nonneg x)
  rw [hs2] at *
  have halg : (1 / 2) * C₂ * u ^ 2 - u * (statThreshold n p + 1 / (n : ℝ)) * α =
      (1 / 2) * C₂ * ‖x - x₀‖ ^ 2 * ‖x + x₀‖ ^ 2 -
        ‖x - x₀‖ * ‖x + x₀‖ * (statThreshold n p + 1 / (n : ℝ)) * α := by
    dsimp [u]; ring
  linarith

private lemma sum_abs_coord_le_sqrt_l0Norm_mul_norm {p : ℕ}
    (x₀ y : EuclideanSpace ℝ (Fin p)) :
    ∑ j ∈ signalSupport x₀, |y j| ≤ Real.sqrt (l0Norm x₀) * ‖y‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (signalSupport x₀)
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |y j|)
  have hones : ∑ _j ∈ signalSupport x₀, (1 : ℝ) ^ 2 = (l0Norm x₀ : ℝ) := by
    simp [l0Norm_def]
  have hsq_le : ∑ j ∈ signalSupport x₀, |y j| ^ 2 ≤ ‖y‖ ^ 2 := by
    calc ∑ j ∈ signalSupport x₀, |y j| ^ 2
        ≤ ∑ j : Fin p, ‖y j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsqrt_le : Real.sqrt (∑ j ∈ signalSupport x₀, |y j| ^ 2) ≤ ‖y‖ := by
    calc Real.sqrt (∑ j ∈ signalSupport x₀, |y j| ^ 2)
        ≤ Real.sqrt (‖y‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = ‖y‖ := Real.sqrt_sq (norm_nonneg y)
  simp only [one_mul, hones] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))

private lemma halfNormPow_sub_le_of_coord_lower {p : ℕ}
    {x₀ x : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hcoord : ∀ j ∈ signalSupport x₀, minNonzeroMag x₀ / 2 ≤ |x j|) :
    halfNormPow x₀ - halfNormPow x ≤
      (Real.sqrt 2 * Real.sqrt (l0Norm x₀) / Real.sqrt (minNonzeroMag x₀)) * ‖x - x₀‖ := by
  have hmin_pos : 0 < minNonzeroMag x₀ := minNonzeroMag_pos_iff.2 hx₀
  have hhalf_pos : 0 < minNonzeroMag x₀ / 2 := by linarith
  have hsqrt_half_pos : 0 < Real.sqrt (minNonzeroMag x₀ / 2) := Real.sqrt_pos.2 hhalf_pos
  have hx₀_sum : halfNormPow x₀ = ∑ j ∈ signalSupport x₀, Real.sqrt |x₀ j| := by
    rw [halfNormPow_def]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have : x₀ j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
    simp [this]
  have hx_sum : ∑ j ∈ signalSupport x₀, Real.sqrt |x j| ≤ halfNormPow x := by
    rw [halfNormPow_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hterm : ∀ j ∈ signalSupport x₀,
      Real.sqrt |x₀ j| - Real.sqrt |x j| ≤
        (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j - x₀ j| := by
    intro j hj
    have hxj_ge : minNonzeroMag x₀ / 2 ≤ |x j| := hcoord j hj
    have hsqrt_xj_ge : Real.sqrt (minNonzeroMag x₀ / 2) ≤ Real.sqrt |x j| :=
      Real.sqrt_le_sqrt hxj_ge
    have hden_pos : 0 < Real.sqrt |x₀ j| + Real.sqrt |x j| := by
      have := Real.sqrt_nonneg |x₀ j|
      linarith
    have hrat : Real.sqrt |x₀ j| - Real.sqrt |x j| =
        (|x₀ j| - |x j|) / (Real.sqrt |x₀ j| + Real.sqrt |x j|) := by
      rw [eq_div_iff hden_pos.ne']
      calc (Real.sqrt |x₀ j| - Real.sqrt |x j|) * (Real.sqrt |x₀ j| + Real.sqrt |x j|)
          = Real.sqrt |x₀ j| ^ 2 - Real.sqrt |x j| ^ 2 := by ring
        _ = |x₀ j| - |x j| := by
          rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    have hnum : |x₀ j| - |x j| ≤ |x j - x₀ j| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have hsqrt_half_eq : Real.sqrt (minNonzeroMag x₀ / 2) =
        Real.sqrt (minNonzeroMag x₀) / Real.sqrt 2 :=
      Real.sqrt_div hmin_pos.le 2
    calc Real.sqrt |x₀ j| - Real.sqrt |x j|
        = (|x₀ j| - |x j|) / (Real.sqrt |x₀ j| + Real.sqrt |x j|) := hrat
      _ ≤ |x j - x₀ j| / (Real.sqrt |x₀ j| + Real.sqrt |x j|) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ |x j - x₀ j| / Real.sqrt (minNonzeroMag x₀ / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hsqrt_half_pos
            (by linarith [Real.sqrt_nonneg |x₀ j|])
      _ = (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j - x₀ j| := by
          rw [hsqrt_half_eq, div_div_eq_mul_div]
          ring
  calc halfNormPow x₀ - halfNormPow x
      ≤ ∑ j ∈ signalSupport x₀, (Real.sqrt |x₀ j| - Real.sqrt |x j|) := by
        rw [hx₀_sum, Finset.sum_sub_distrib]
        linarith
    _ ≤ ∑ j ∈ signalSupport x₀,
          (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j - x₀ j| :=
        Finset.sum_le_sum hterm
    _ = (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) *
          ∑ j ∈ signalSupport x₀, |x j - x₀ j| := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) *
          (Real.sqrt (l0Norm x₀) * ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_coord_le_sqrt_l0Norm_mul_norm x₀ (x - x₀))
          (by positivity)
    _ = (Real.sqrt 2 * Real.sqrt (l0Norm x₀) / Real.sqrt (minNonzeroMag x₀)) * ‖x - x₀‖ := by
        ring

private lemma huberPRObjective_gt_of_step3_aligned {n p : ℕ} (hn : 1 ≤ n)
    {α lam C₂ ρ₀ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hρ₀_le : ρ₀ ≤ 1)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → ℝ}
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂)
    (hE2 : supSphereScoreBilinear α a ε ≤ statThreshold n p * α + α / (n : ℝ))
    {x₀ x : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hmin : 2 * statThreshold n p ^ ((1 : ℝ) / 6) ≤ minNonzeroMag x₀)
    (hprod : ‖x - x₀‖ * ‖x + x₀‖ ≤ statThreshold n p ^ ((1 : ℝ) / 3))
    (hx_near : ‖x - x₀‖ * ‖x + x₀‖ ≤ (1 - ρ₀) * α)
    (haligned : ‖x - x₀‖ ≤ ‖x + x₀‖)
    (hfar : 2 * statThreshold n p * α / (C₂ * ‖x₀‖) +
        2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) + 2 * convergenceRate n p lam C₂ x₀ ≤ ‖x - x₀‖) :
    huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ <
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_pos : 0 < statThreshold n p := statThreshold_pos hn
  have hC₂_pos : 0 < C₂ := hC₂.1
  have hmin_pos : 0 < minNonzeroMag x₀ := minNonzeroMag_pos_iff.2 hx₀
  have hnorm_x₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  have hrate_pos : 0 < convergenceRate n p lam C₂ x₀ :=
    convergenceRate_pos n p hlam hC₂_pos hx₀
  have hsub_pos : 0 < ‖x - x₀‖ := by
    have h1 : 0 ≤ 2 * statThreshold n p * α / (C₂ * ‖x₀‖) := by positivity
    have h2 : 0 ≤ 2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) := by positivity
    linarith
  have hnorm_x₀_le : ‖x₀‖ ≤ ‖x + x₀‖ := by
    have htri : ‖(x + x₀) - (x - x₀)‖ ≤ ‖x + x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
    have h2 : (x + x₀) - (x - x₀) = (2 : ℝ) • x₀ := by module
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have hadd_pos : 0 < ‖x + x₀‖ := lt_of_lt_of_le hnorm_x₀_pos hnorm_x₀_le
  have ht16_pos : 0 < statThreshold n p ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos ht_pos _
  have hsub_lt_t16 : ‖x - x₀‖ < statThreshold n p ^ ((1 : ℝ) / 6) := by
    by_contra hge
    push Not at hge
    have h2t : 2 * statThreshold n p ^ ((1 : ℝ) / 6) ≤ ‖x + x₀‖ :=
      hmin.trans ((minNonzeroMag_le_norm x₀).trans hnorm_x₀_le)
    have hmul : ‖x - x₀‖ * (2 * statThreshold n p ^ ((1 : ℝ) / 6)) ≤
        (statThreshold n p ^ ((1 : ℝ) / 6)) ^ 2 := by
      calc ‖x - x₀‖ * (2 * statThreshold n p ^ ((1 : ℝ) / 6))
          ≤ ‖x - x₀‖ * ‖x + x₀‖ :=
            mul_le_mul_of_nonneg_left h2t (norm_nonneg _)
        _ ≤ statThreshold n p ^ ((1 : ℝ) / 3) := hprod
        _ = (statThreshold n p ^ ((1 : ℝ) / 6)) ^ 2 := by
            rw [sq, ← Real.rpow_add ht_pos]
            congr 1; norm_num
    nlinarith
  have hcoord_strict : ∀ j ∈ signalSupport x₀, minNonzeroMag x₀ / 2 < |x j| := by
    intro j hj
    have h1 : minNonzeroMag x₀ ≤ |x₀ j| := minNonzeroMag_le_norm_coord (mem_signalSupport.1 hj)
    have h2 : |x₀ j| - |x j| ≤ ‖x - x₀‖ := by
      have := abs_sub_abs_le_abs_sub (x₀ j) (x j)
      have hcoord_le : |x₀ j - x j| ≤ ‖x - x₀‖ := by
        rw [abs_sub_comm]
        exact PiLp.norm_apply_le (x - x₀) j
      linarith
    linarith
  have hbase :=
    huberPRObjective_sub_ge_of_eventE2 (lam := lam) hn hα hρ₀_le ha hC₂ hE2 hx_near
  have hpen_diff := halfNormPow_sub_le_of_coord_lower hx₀ fun j hj ↦ (hcoord_strict j hj).le
  have hbrack_nonneg :
      0 ≤ C₂ * ‖x - x₀‖ * ‖x + x₀‖ - 2 * (statThreshold n p + 1 / (n : ℝ)) * α -
        2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
          (Real.sqrt (minNonzeroMag x₀) * ‖x + x₀‖) := by
    have hquad_mono : C₂ * ‖x - x₀‖ * ‖x₀‖ ≤ C₂ * ‖x - x₀‖ * ‖x + x₀‖ :=
      mul_le_mul_of_nonneg_left hnorm_x₀_le (by positivity)
    have hrate_mono :
        2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
          (Real.sqrt (minNonzeroMag x₀) * ‖x + x₀‖) ≤
        2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
          (Real.sqrt (minNonzeroMag x₀) * ‖x₀‖) := by
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Real.sqrt_pos.2 hmin_pos) hnorm_x₀_pos) ?_
      exact mul_le_mul_of_nonneg_left hnorm_x₀_le (Real.sqrt_nonneg _)
    have hfar_mul := mul_le_mul_of_nonneg_left hfar (mul_pos hC₂_pos hnorm_x₀_pos).le
    have hcancel : (C₂ * ‖x₀‖) *
        (2 * statThreshold n p * α / (C₂ * ‖x₀‖) +
          2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) + 2 * convergenceRate n p lam C₂ x₀) =
        2 * (statThreshold n p + 1 / (n : ℝ)) * α +
          2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
            (Real.sqrt (minNonzeroMag x₀) * ‖x₀‖) := by
      rw [convergenceRate_def]
      field_simp [hC₂_pos.ne', hnorm_x₀_pos.ne', hn_pos.ne', (Real.sqrt_pos.2 hmin_pos).ne']
    linarith
  have hfactor :
      (1 / 2) * C₂ * ‖x - x₀‖ ^ 2 * ‖x + x₀‖ ^ 2 -
        ‖x - x₀‖ * ‖x + x₀‖ * (statThreshold n p + 1 / (n : ℝ)) * α -
        lam * ((Real.sqrt 2 * Real.sqrt (l0Norm x₀) / Real.sqrt (minNonzeroMag x₀)) *
          ‖x - x₀‖) =
      (1 / 2) * ‖x - x₀‖ * ‖x + x₀‖ *
        (C₂ * ‖x - x₀‖ * ‖x + x₀‖ - 2 * (statThreshold n p + 1 / (n : ℝ)) * α -
          2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
            (Real.sqrt (minNonzeroMag x₀) * ‖x + x₀‖)) := by
    field_simp [hadd_pos.ne']
  by_cases h_eq_on_supp : ∀ j ∈ signalSupport x₀, x j = x₀ j
  · have hhalf_ge : halfNormPow x₀ ≤ halfNormPow x := by
      have hx₀_sum : halfNormPow x₀ = ∑ j ∈ signalSupport x₀, Real.sqrt |x₀ j| := by
        rw [halfNormPow_def]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        have : x₀ j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
        simp [this]
      calc halfNormPow x₀ = ∑ j ∈ signalSupport x₀, Real.sqrt |x j| := by
            rw [hx₀_sum]
            exact Finset.sum_congr rfl fun j hj ↦ by rw [h_eq_on_supp j hj]
        _ ≤ halfNormPow x := by
            rw [halfNormPow_def]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hlam_pen : 0 ≤ lam * (halfNormPow x - halfNormPow x₀) :=
      mul_nonneg hlam.le (sub_nonneg.2 hhalf_ge)
    have hstrict_pos :
        0 < (1 / 2) * C₂ * ‖x - x₀‖ ^ 2 * ‖x + x₀‖ ^ 2 -
          ‖x - x₀‖ * ‖x + x₀‖ * (statThreshold n p + 1 / (n : ℝ)) * α := by
      have hrem : 0 < lam * ((Real.sqrt 2 * Real.sqrt (l0Norm x₀) / Real.sqrt (minNonzeroMag x₀)) *
          ‖x - x₀‖) := by
        have hl0 : 0 < (l0Norm x₀ : ℝ) := by exact_mod_cast l0Norm_pos_iff.2 hx₀
        have : 0 < Real.sqrt (minNonzeroMag x₀) := Real.sqrt_pos.2 hmin_pos
        positivity
      have hprod_nonneg :
          0 ≤ (1 / 2) * ‖x - x₀‖ * ‖x + x₀‖ *
            (C₂ * ‖x - x₀‖ * ‖x + x₀‖ - 2 * (statThreshold n p + 1 / (n : ℝ)) * α -
              2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
                (Real.sqrt (minNonzeroMag x₀) * ‖x + x₀‖)) :=
        mul_nonneg (by positivity) hbrack_nonneg
      linarith
    linarith
  · push Not at h_eq_on_supp
    obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := h_eq_on_supp
    have hdiff_j₀_pos : 0 < |x j₀ - x₀ j₀| := abs_pos.2 (sub_ne_zero.2 hj₀_ne)
    have hhalf_pos : 0 < minNonzeroMag x₀ / 2 := by linarith
    have hsqrt_half_pos : 0 < Real.sqrt (minNonzeroMag x₀ / 2) := Real.sqrt_pos.2 hhalf_pos
    have hsqrt_j₀_gt : Real.sqrt (minNonzeroMag x₀ / 2) < Real.sqrt |x j₀| :=
      Real.sqrt_lt_sqrt hhalf_pos.le (hcoord_strict j₀ hj₀_mem)
    have hterm_j₀_strict :
        Real.sqrt |x₀ j₀| - Real.sqrt |x j₀| <
          (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j₀ - x₀ j₀| := by
      have hden_pos : 0 < Real.sqrt |x₀ j₀| + Real.sqrt |x j₀| := by
        have := Real.sqrt_nonneg |x₀ j₀|
        linarith
      have hrat : Real.sqrt |x₀ j₀| - Real.sqrt |x j₀| =
          (|x₀ j₀| - |x j₀|) / (Real.sqrt |x₀ j₀| + Real.sqrt |x j₀|) := by
        rw [eq_div_iff hden_pos.ne']
        calc (Real.sqrt |x₀ j₀| - Real.sqrt |x j₀|) * (Real.sqrt |x₀ j₀| + Real.sqrt |x j₀|)
            = Real.sqrt |x₀ j₀| ^ 2 - Real.sqrt |x j₀| ^ 2 := by ring
          _ = |x₀ j₀| - |x j₀| := by
            rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      have hnum : |x₀ j₀| - |x j₀| ≤ |x j₀ - x₀ j₀| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      have hsqrt_half_eq : Real.sqrt (minNonzeroMag x₀ / 2) =
          Real.sqrt (minNonzeroMag x₀) / Real.sqrt 2 :=
        Real.sqrt_div hmin_pos.le 2
      calc Real.sqrt |x₀ j₀| - Real.sqrt |x j₀|
          = (|x₀ j₀| - |x j₀|) / (Real.sqrt |x₀ j₀| + Real.sqrt |x j₀|) := hrat
        _ ≤ |x j₀ - x₀ j₀| / (Real.sqrt |x₀ j₀| + Real.sqrt |x j₀|) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ < |x j₀ - x₀ j₀| / Real.sqrt (minNonzeroMag x₀ / 2) :=
            div_lt_div_of_pos_left hdiff_j₀_pos hsqrt_half_pos
              (by linarith [Real.sqrt_nonneg |x₀ j₀|])
        _ = (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j₀ - x₀ j₀| := by
            rw [hsqrt_half_eq, div_div_eq_mul_div]
            ring
    have hx₀_sum : halfNormPow x₀ = ∑ j ∈ signalSupport x₀, Real.sqrt |x₀ j| := by
      rw [halfNormPow_def]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have : x₀ j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
      simp [this]
    have hx_sum : ∑ j ∈ signalSupport x₀, Real.sqrt |x j| ≤ halfNormPow x := by
      rw [halfNormPow_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hterm_all : ∀ j ∈ signalSupport x₀,
        Real.sqrt |x₀ j| - Real.sqrt |x j| ≤
          (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j - x₀ j| := by
      intro j hj
      have hden_pos : 0 < Real.sqrt |x₀ j| + Real.sqrt |x j| := by
        have := Real.sqrt_nonneg |x₀ j|
        linarith [Real.sqrt_pos.2 (lt_trans hhalf_pos (hcoord_strict j hj))]
      have hrat : Real.sqrt |x₀ j| - Real.sqrt |x j| =
          (|x₀ j| - |x j|) / (Real.sqrt |x₀ j| + Real.sqrt |x j|) := by
        rw [eq_div_iff hden_pos.ne']
        calc (Real.sqrt |x₀ j| - Real.sqrt |x j|) * (Real.sqrt |x₀ j| + Real.sqrt |x j|)
            = Real.sqrt |x₀ j| ^ 2 - Real.sqrt |x j| ^ 2 := by ring
          _ = |x₀ j| - |x j| := by
            rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      have hnum : |x₀ j| - |x j| ≤ |x j - x₀ j| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      have hsqrt_half_eq : Real.sqrt (minNonzeroMag x₀ / 2) =
          Real.sqrt (minNonzeroMag x₀) / Real.sqrt 2 :=
        Real.sqrt_div hmin_pos.le 2
      calc Real.sqrt |x₀ j| - Real.sqrt |x j|
          = (|x₀ j| - |x j|) / (Real.sqrt |x₀ j| + Real.sqrt |x j|) := hrat
        _ ≤ |x j - x₀ j| / (Real.sqrt |x₀ j| + Real.sqrt |x j|) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ |x j - x₀ j| / Real.sqrt (minNonzeroMag x₀ / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hsqrt_half_pos
              (by linarith [Real.sqrt_nonneg |x₀ j|,
                Real.sqrt_le_sqrt (hcoord_strict j hj).le])
        _ = (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j - x₀ j| := by
            rw [hsqrt_half_eq, div_div_eq_mul_div]
            ring
    have hsum_strict :
        halfNormPow x₀ - halfNormPow x <
          (Real.sqrt 2 * Real.sqrt (l0Norm x₀) / Real.sqrt (minNonzeroMag x₀)) * ‖x - x₀‖ := by
      calc halfNormPow x₀ - halfNormPow x
          ≤ ∑ j ∈ signalSupport x₀, (Real.sqrt |x₀ j| - Real.sqrt |x j|) := by
            rw [hx₀_sum, Finset.sum_sub_distrib]; linarith
        _ < ∑ j ∈ signalSupport x₀,
              (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) * |x j - x₀ j| :=
            Finset.sum_lt_sum hterm_all ⟨j₀, hj₀_mem, hterm_j₀_strict⟩
        _ = (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) *
              ∑ j ∈ signalSupport x₀, |x j - x₀ j| := by rw [← Finset.mul_sum]
        _ ≤ (Real.sqrt 2 / Real.sqrt (minNonzeroMag x₀)) *
              (Real.sqrt (l0Norm x₀) * ‖x - x₀‖) :=
            mul_le_mul_of_nonneg_left (sum_abs_coord_le_sqrt_l0Norm_mul_norm x₀ (x - x₀))
              (by positivity)
        _ = (Real.sqrt 2 * Real.sqrt (l0Norm x₀) / Real.sqrt (minNonzeroMag x₀)) * ‖x - x₀‖ := by
            ring
    have hlam_strict := mul_lt_mul_of_pos_left hsum_strict hlam
    have hprod_nonneg :
        0 ≤ (1 / 2) * ‖x - x₀‖ * ‖x + x₀‖ *
          (C₂ * ‖x - x₀‖ * ‖x + x₀‖ - 2 * (statThreshold n p + 1 / (n : ℝ)) * α -
            2 * Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
              (Real.sqrt (minNonzeroMag x₀) * ‖x + x₀‖)) :=
      mul_nonneg (by positivity) hbrack_nonneg
    linarith

/-- **Step 3 of Theorem 3.2** (`\label{nonasyp-ub}`, lines 686–732): on the event $E_2$, any
point `x` satisfying `‖x - x₀‖ * ‖x + x₀‖ ≤ statThreshold n p ^ (1 / 3)`,
`‖x - x₀‖ * ‖x + x₀‖ ≤ (1 - ρ₀) * α`, and
`min ‖x - x₀‖ ‖x + x₀‖ ≥ 2 * t_n * α / (C₂ * ‖x₀‖) + 2 * α / (C₂ * ‖x₀‖ * n) + 2 * r_n`
has strictly larger objective value than `x₀`. -/
theorem huberPRObjective_gt_of_step3 {n p : ℕ} (hn : 1 ≤ n)
    {α lam C₂ ρ₀ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hρ₀_le : ρ₀ ≤ 1)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    {ε : Fin n → ℝ}
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂)
    (hE2 : supSphereScoreBilinear α a ε ≤ statThreshold n p * α + α / (n : ℝ))
    {x₀ x : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hmin : 2 * statThreshold n p ^ ((1 : ℝ) / 6) ≤ minNonzeroMag x₀)
    (hprod : ‖x - x₀‖ * ‖x + x₀‖ ≤ statThreshold n p ^ ((1 : ℝ) / 3))
    (hx_near : ‖x - x₀‖ * ‖x + x₀‖ ≤ (1 - ρ₀) * α)
    (hfar : 2 * statThreshold n p * α / (C₂ * ‖x₀‖) +
        2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) + 2 * convergenceRate n p lam C₂ x₀ ≤
      min ‖x - x₀‖ ‖x + x₀‖) :
    huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ <
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x := by
  rcases le_total ‖x - x₀‖ ‖x + x₀‖ with hle | hle
  · exact huberPRObjective_gt_of_step3_aligned hn hα hlam hρ₀_le ha hC₂ hE2 hx₀ hmin hprod
      hx_near hle (hfar.trans (min_le_left _ _))
  · have hneg_sub : ‖(-x) - x₀‖ = ‖x + x₀‖ := by
      rw [show (-x) - x₀ = -(x + x₀) by module, norm_neg]
    have hneg_add : ‖(-x) + x₀‖ = ‖x - x₀‖ := by
      rw [show (-x) + x₀ = -(x - x₀) by module, norm_neg]
    rw [← huberPRObjective_neg α lam a _ x]
    refine huberPRObjective_gt_of_step3_aligned hn hα hlam hρ₀_le ha hC₂ hE2 hx₀ hmin ?_ ?_ ?_ ?_
    · rw [hneg_sub, hneg_add, mul_comm]; exact hprod
    · rw [hneg_sub, hneg_add, mul_comm]; exact hx_near
    · rw [hneg_sub, hneg_add]; exact hle
    · rw [hneg_sub]; exact hfar.trans (min_le_right _ _)

end FourStepProof

end Papers.arxiv_2505_23273
