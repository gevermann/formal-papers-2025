module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_00680.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Detection and Ratio Bracketing Bisection

Formalization of Subroutine 1 (`alg.local detection`) and its R&B bisection analysis from
Sections 3.1, 3.2.2, 3.2.3, and Appendix B of Jiang, Zhang, Jiang, and Ye
(`main_arxiv.tex`, `arXiv:2511.00680`), on
`EuclideanSpace ℝ (Fin n)`. Standing convexity, nondegeneracy (`∇ f y ≠ 0`), outer KKT
(`IsTRPlusKKT`), and `0 < ε_g < 1` hypotheses are stated explicitly, and both the non-diving global
analysis path (`localDetectionGlobal`) and the full subroutine (`localDetection`) are formalized.

## Main declarations

- **R&B functions**: `Papers.arxiv_2511_00680.rOfMu`, `Papers.arxiv_2511_00680.gOfMu`,
  `Papers.arxiv_2511_00680.rbMuLo`, `Papers.arxiv_2511_00680.rbMuHi`.
- **Calculus & monotonicity**: `Papers.arxiv_2511_00680.continuousOn_rOfMu`,
  `Papers.arxiv_2511_00680.antitoneOn_rOfMu`, `Papers.arxiv_2511_00680.strictAntiOn_rOfMu`,
  `Papers.arxiv_2511_00680.hasDerivAt_rOfMu`, `Papers.arxiv_2511_00680.continuousOn_gOfMu`,
  `Papers.arxiv_2511_00680.strictMonoOn_gOfMu`, `Papers.arxiv_2511_00680.hasDerivAt_gOfMu`,
  `Papers.arxiv_2511_00680.deriv_gOfMu_pos_and_le`,
  `Papers.arxiv_2511_00680.continuousOn_deriv_gOfMu`.
- **Subroutine 1**: `Papers.arxiv_2511_00680.track0Cond`,
  `Papers.arxiv_2511_00680.newtonStep`, `Papers.arxiv_2511_00680.newtonIterate`,
  `Papers.arxiv_2511_00680.track1MaxIter`, `Papers.arxiv_2511_00680.track1Run`,
  `Papers.arxiv_2511_00680.localDetectionTrack1`,
  `Papers.arxiv_2511_00680.RBBisectionState`, `Papers.arxiv_2511_00680.rbInit`,
  `Papers.arxiv_2511_00680.rbStep`, `Papers.arxiv_2511_00680.rbRun`,
  `Papers.arxiv_2511_00680.rbMaxIter`, `Papers.arxiv_2511_00680.localDetectionTrack2`,
  `Papers.arxiv_2511_00680.LDResult`, `Papers.arxiv_2511_00680.localDetectionGlobal`,
  `Papers.arxiv_2511_00680.localDetection`.
- **R&B analysis**: `Papers.arxiv_2511_00680.lem_oneToOne_correspondence`,
  `Papers.arxiv_2511_00680.lem_valid_bracketing`,
  `Papers.arxiv_2511_00680.lem_bound_target_interval`, `Papers.arxiv_2511_00680.lem_rboutput`,
  `Papers.arxiv_2511_00680.lem_bound_initial_interval`,
  `Papers.arxiv_2511_00680.lem_upper_bound_zero_lambda`,
  `Papers.arxiv_2511_00680.coro_second_et`,
  `Papers.arxiv_2511_00680.localDetection_et_true_stat`,
  `Papers.arxiv_2511_00680.localDetection_oracleCalls_le`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2511.00680`):
  - `\label{alg.local detection}`: `track0Cond`, `newtonStep`, `newtonIterate`,
    `localDetectionTrack1`, `RBBisectionState`, `rbInit`, `rbStep`, `rbRun`, `localDetectionTrack2`,
    `LDResult`, `localDetectionGlobal`, `localDetection`.
  - `\label{eq.value mu}`, `\label{eq.auxiliary function for bisection}`: `rbMuLo`, `rbMuHi`,
    `rOfMu`, `gOfMu`.
  - `\label{lem.one-to-one correspondence}`,
    `\label{eq.derivative bound}`: `lem_oneToOne_correspondence`, `continuousOn_gOfMu`,
    `strictMonoOn_gOfMu`, `hasDerivAt_gOfMu`, `deriv_gOfMu_pos_and_le`, `continuousOn_deriv_gOfMu`.
  - `\label{lem.rboutput}`,
    `\label{coro.second et}`: matching Lean declarations above.

## Formalization Notes

None.
-/

@[expose] public section

open Optimization Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

variable {n : ℕ}

/-! ### Section 1: R&B Auxiliary Functions -/

section RBFunctions

/-- Regularized Newton step norm `r_y(μ) = ‖(gradHessian f y + μ • id)⁻¹ (∇ f y)‖`. -/
noncomputable def rOfMu (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (μ : ℝ) : ℝ := resolventStepNorm (gradHessian f y) (∇ f y) μ

lemma rOfMu_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    rOfMu f y μ = resolventStepNorm (gradHessian f y) (∇ f y) μ := rfl
lemma rOfMu_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    0 ≤ rOfMu f y μ := resolventStepNorm_nonneg (gradHessian f y) (∇ f y) μ
@[simp, grind =] lemma rOfMu_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y = 0) (μ : ℝ) : rOfMu f y μ = 0 := by
  rw [rOfMu_def, hg, resolventStepNorm_zero_grad]
lemma rOfMu_const (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    rOfMu (fun _ ↦ c) y μ = 0 := by rw [rOfMu_def, gradient_fun_const, resolventStepNorm_zero_grad]
lemma rOfMu_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) : 0 < rOfMu f y μ :=
  resolventStepNorm_pos (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg hμ

/-- Auxiliary ratio function `g_y(μ) = μ / rOfMu f y μ` used in R&B bisection. -/
noncomputable def gOfMu (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (μ : ℝ) : ℝ := resolventRatio (gradHessian f y) (∇ f y) μ

lemma gOfMu_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    gOfMu f y μ = resolventRatio (gradHessian f y) (∇ f y) μ := rfl
lemma gOfMu_eq_div (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    gOfMu f y μ = μ / rOfMu f y μ := by rw [gOfMu_def, resolventRatio_def, rOfMu_def]
@[simp, grind =] lemma gOfMu_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : gOfMu f y 0 = 0 := by
  rw [gOfMu_def, resolventRatio_zero_param]
@[simp, grind =] lemma gOfMu_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y = 0) (μ : ℝ) : gOfMu f y μ = 0 := by
  rw [gOfMu_def, hg, resolventRatio_zero_grad]
lemma gOfMu_const (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    gOfMu (fun _ ↦ c) y μ = 0 := by rw [gOfMu_def, gradient_fun_const, resolventRatio_zero_grad]
lemma gOfMu_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) {μ : ℝ}
    (hμ : 0 ≤ μ) : 0 ≤ gOfMu f y μ := by
  rw [gOfMu_eq_div]; exact div_nonneg hμ (rOfMu_nonneg f y μ)
lemma gOfMu_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) : 0 < gOfMu f y μ := by
  rw [gOfMu_eq_div]; exact div_pos hμ (rOfMu_pos hf_conv hf_cd hg hμ)

/-- Lower multiplier bracket `μ_- = M * ‖d_+‖` in R&B bisection. -/
noncomputable def rbMuLo (M : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) : ℝ := M * ‖dPlus‖

lemma rbMuLo_def (M : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) : rbMuLo M dPlus = M * ‖dPlus‖ := rfl
@[simp, grind =] lemma rbMuLo_zero (M : ℝ) :
    rbMuLo M (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [rbMuLo_def]
lemma rbMuLo_nonneg {M : ℝ} (hM : 0 ≤ M) (dPlus : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rbMuLo M dPlus := mul_nonneg hM (norm_nonneg dPlus)
lemma rbMuLo_pos {M : ℝ} (hM : 0 < M) {dPlus : EuclideanSpace ℝ (Fin n)} (hd : dPlus ≠ 0) :
    0 < rbMuLo M dPlus := mul_pos hM (norm_pos_iff.mpr hd)

/-- Upper multiplier bracket `μ_+ = (Real.sqrt (2 * M) / 2) * ‖∇ f y‖ ^ (1 / 2)`. -/
noncomputable def rbMuHi (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt (2 * M) / 2) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)

lemma rbMuHi_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rbMuHi f M y = (Real.sqrt (2 * M) / 2) * (‖∇ f y‖) ^ ((1 : ℝ) / 2) := rfl
@[simp, grind =] lemma rbMuHi_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} (M : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y = 0) : rbMuHi f M y = 0 := by
  rw [rbMuHi_def, hg, norm_zero, Real.zero_rpow (by norm_num), mul_zero]
lemma rbMuHi_const (c M : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rbMuHi (fun _ ↦ c) M y = 0 := by
  rw [rbMuHi_def, gradient_fun_const, norm_zero, Real.zero_rpow (by norm_num), mul_zero]
lemma rbMuHi_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rbMuHi f M y := by rw [rbMuHi_def]; positivity
lemma rbMuHi_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 < M)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) : 0 < rbMuHi f M y := by
  rw [rbMuHi_def]; have hgn : 0 < ‖∇ f y‖ := norm_pos_iff.mpr hg; positivity
lemma rbMuHi_eq_sqrt (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rbMuHi f M y = (Real.sqrt (2 * M) / 2) * Real.sqrt ‖∇ f y‖ := by
  rw [rbMuHi_def, ← Real.sqrt_eq_rpow]
lemma rbMuHi_sq (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (y : EuclideanSpace ℝ (Fin n)) : (rbMuHi f M y) ^ 2 = (M / 2 : ℝ) * ‖∇ f y‖ := by
  rw [rbMuHi_eq_sqrt, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (norm_nonneg _)]; ring
lemma rbMuHi_eq_M_mul_radius (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ} (hM : 0 < M)
    (y : EuclideanSpace ℝ (Fin n)) :
    M * ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) = rbMuHi f M y := by
  have hs : Real.sqrt (2 * M) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [rbMuHi_def, ← mul_assoc, show M * (1 / Real.sqrt (2 * M)) = Real.sqrt (2 * M) / 2 by
    field_simp [hs]; rw [Real.sq_sqrt (by positivity)]]

end RBFunctions

/-! ### Section 2: Calculus and Monotonicity of `rOfMu` and `gOfMu` -/

section CalculusProperties

/-- Continuity of `rOfMu f y` on `Ioi 0` when `f` is convex on `Set.univ` and `C^2`. -/
theorem continuousOn_rOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) (y : EuclideanSpace ℝ (Fin n)) : ContinuousOn (rOfMu f y) (Ioi 0) := by
  rw [show rOfMu f y = resolventStepNorm (gradHessian f y) (∇ f y) from funext (rOfMu_def f y)]
  exact continuousOn_resolventStepNorm (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) (∇ f y)

/-- Antitonicity of `rOfMu f y` on `Ioi 0` when `f` is convex on `Set.univ` and `C^2`. -/
theorem antitoneOn_rOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) (y : EuclideanSpace ℝ (Fin n)) : AntitoneOn (rOfMu f y) (Ioi 0) := by
  rw [show rOfMu f y = resolventStepNorm (gradHessian f y) (∇ f y) from funext (rOfMu_def f y)]
  exact antitoneOn_resolventStepNorm (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) (∇ f y)

/-- Strict antitonicity of `rOfMu f y` on `Ioi 0` when `f` is convex on `Set.univ`, `C^2`, and
`∇ f y ≠ 0`. -/
theorem strictAntiOn_rOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) :
    StrictAntiOn (rOfMu f y) (Ioi 0) := by
  rw [show rOfMu f y = resolventStepNorm (gradHessian f y) (∇ f y) from funext (rOfMu_def f y)]
  exact strictAntiOn_resolventStepNorm (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg

/-- Exact derivative of `rOfMu f y` at `0 < μ` when `f` is convex on `Set.univ`, `C^2`, and
`∇ f y ≠ 0`. -/
theorem hasDerivAt_rOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) :
    let hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
    HasDerivAt (rOfMu f y) (-(∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      ((hH.isSymmetric.eigenvectorBasis rfl).repr (∇ f y) i) ^ 2 /
        (hH.isSymmetric.eigenvalues rfl i + μ) ^ 3) / rOfMu f y μ) μ := by
  rw [show rOfMu f y = resolventStepNorm (gradHessian f y) (∇ f y) from funext (rOfMu_def f y)]
  exact hasDerivAt_resolventStepNorm (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg hμ

/-- Continuity of `gOfMu f y` on `Ioi 0` when `f` is convex on `Set.univ`, `C^2`, and
`∇ f y ≠ 0`. -/
theorem continuousOn_gOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) :
    ContinuousOn (gOfMu f y) (Ioi 0) := by
  rw [show gOfMu f y = resolventRatio (gradHessian f y) (∇ f y) from funext (gOfMu_def f y)]
  exact continuousOn_resolventRatio (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg

/-- Strict monotonicity of `gOfMu f y` on `Ioi 0` when `f` is convex on `Set.univ`, `C^2`, and
`∇ f y ≠ 0`. -/
theorem strictMonoOn_gOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) :
    StrictMonoOn (gOfMu f y) (Ioi 0) := by
  rw [show gOfMu f y = resolventRatio (gradHessian f y) (∇ f y) from funext (gOfMu_def f y)]
  exact strictMonoOn_resolventRatio (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg

/-- Exact derivative formula for `gOfMu f y` at `0 < μ` when `f` is convex on `Set.univ`, `C^2`,
and `∇ f y ≠ 0`. -/
theorem hasDerivAt_gOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) :
    let hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
    HasDerivAt (gOfMu f y) (1 / rOfMu f y μ + (μ / rOfMu f y μ ^ 3) *
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        ((hH.isSymmetric.eigenvectorBasis rfl).repr (∇ f y) i) ^ 2 /
          (hH.isSymmetric.eigenvalues rfl i + μ) ^ 3) μ := by
  rw [show gOfMu f y = resolventRatio (gradHessian f y) (∇ f y) from funext (gOfMu_def f y)]
  exact hasDerivAt_resolventRatio (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg hμ

/-- Derivative bounds `0 < deriv (gOfMu f y) μ ≤ 2 / rOfMu f y μ` at `0 < μ` when `f` is convex
on `Set.univ`, `C^2`, and `∇ f y ≠ 0`. -/
theorem deriv_gOfMu_pos_and_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    0 < deriv (gOfMu f y) μ ∧ deriv (gOfMu f y) μ ≤ 2 / rOfMu f y μ := by
  rw [show gOfMu f y = resolventRatio (gradHessian f y) (∇ f y) from funext (gOfMu_def f y),
    rOfMu_def]
  exact deriv_resolventRatio_pos_and_le (isPositive_gradHessian_of_convexOn hf_conv hf_cd y) hg hμ

/-- Continuity of `deriv (gOfMu f y)` on `Ioi 0` when `f` is convex on `Set.univ`, `C^2`, and
`∇ f y ≠ 0`. -/
theorem continuousOn_deriv_gOfMu {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) :
    ContinuousOn (deriv (gOfMu f y)) (Ioi 0) := by
  let hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  let ψ : ℝ → ℝ := fun μ ↦ 1 / rOfMu f y μ + (μ / rOfMu f y μ ^ 3) *
    ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      (b.repr (∇ f y) i) ^ 2 / (ζ i + μ) ^ 3
  have hr_cont := continuousOn_rOfMu hf_conv hf_cd y
  have hr_ne : ∀ μ ∈ Ioi (0 : ℝ), rOfMu f y μ ≠ 0 :=
    fun μ hμ ↦ (rOfMu_pos hf_conv hf_cd hg hμ).ne'
  have hψ_cont : ContinuousOn ψ (Ioi 0) :=
    (continuousOn_const.div hr_cont hr_ne).add
      ((continuousOn_id.div (hr_cont.pow 3) fun μ hμ ↦ pow_ne_zero 3 (hr_ne μ hμ)).mul
        (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.div
          ((continuousOn_const.add continuousOn_id).pow 3) fun μ hμ ↦
            pow_ne_zero 3 (add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ).ne'))
  exact hψ_cont.congr fun μ hμ ↦ (hasDerivAt_gOfMu hf_conv hf_cd hg hμ).deriv

end CalculusProperties

/-! ### Section 3: Subroutine 1 (Local Detection) -/

section LocalDetectionDef

/-- Track 0 stationarity check guard: `‖dPlus‖ ≤ min (epsG / (2 * κH)) (Real.sqrt (epsG / M))`. -/
def track0Cond (M κH epsG : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖dPlus‖ ≤ min (epsG / (2 * κH)) (Real.sqrt (epsG / M))

lemma track0Cond_def (M κH epsG : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) :
    track0Cond M κH epsG dPlus = (‖dPlus‖ ≤ min (epsG / (2 * κH)) (Real.sqrt (epsG / M))) := rfl
@[simp, grind =] lemma track0Cond_iff (M κH epsG : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) :
    track0Cond M κH epsG dPlus ↔ ‖dPlus‖ ≤ min (epsG / (2 * κH)) (Real.sqrt (epsG / M)) := Iff.rfl

/-- Pure Newton step `z - (gradHessian f z)⁻¹ (∇ f z)`, guarded to `z` if singular. -/
noncomputable def newtonStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := z - resolventCLM (gradHessian f z) 0 (∇ f z)

lemma newtonStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    newtonStep f z = z - resolventCLM (gradHessian f z) 0 (∇ f z) := rfl
lemma newtonStep_of_isUnit {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hu : IsUnit (gradHessian f z)) : gradHessian f z (z - newtonStep f z) = ∇ f z := by
  have hu' : IsUnit (gradHessian f z + (0 : ℝ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by simpa using hu
  rw [newtonStep_def, sub_sub_cancel, resolventCLM_of_isUnit hu']
  have happly : (gradHessian f z + (0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      ((ContinuousLinearEquiv.ofUnit hu'.unit).symm (∇ f z)) = ∇ f z :=
    (ContinuousLinearEquiv.ofUnit hu'.unit).apply_symm_apply (∇ f z)
  simpa using happly

/-- `i`-th Newton iterate starting from `y`. -/
noncomputable def newtonIterate (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : ℕ) : EuclideanSpace ℝ (Fin n) := Nat.iterate (newtonStep f) i y

lemma newtonIterate_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : ℕ) : newtonIterate f y i = Nat.iterate (newtonStep f) i y := rfl
@[simp, grind =] lemma newtonIterate_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : newtonIterate f y 0 = y := rfl
@[simp, grind =] lemma newtonIterate_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    newtonIterate f y (i + 1) = newtonStep f (newtonIterate f y i) :=
  Function.iterate_succ_apply' (newtonStep f) i y

/-- Track 1 iteration cap `⌈log₂ (‖∇ f y‖ / epsG)⌉`. -/
noncomputable def track1MaxIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : ℕ := Nat.ceil (Real.logb 2 (‖∇ f y‖ / epsG))

lemma track1MaxIter_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : track1MaxIter f y epsG = Nat.ceil (Real.logb 2 (‖∇ f y‖ / epsG)) := rfl

/-- Bounded Newton scan for steps `i = 1, ..., k`: returns first `(z_i, true, i)` with
`‖∇ f z_i‖ ≤ epsG`, or `(y, false, k)`. -/
noncomputable def track1Run (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : ℕ → EuclideanSpace ℝ (Fin n) × Bool × ℕ
  | 0 => (y, false, 0)
  | k + 1 => by
      classical
      let prev := track1Run f y epsG k
      exact if prev.2.1 then prev
      else if ‖∇ f (newtonIterate f y (k + 1))‖ ≤ epsG then (newtonIterate f y (k + 1), true, k + 1)
      else (y, false, k + 1)

@[simp, grind =] lemma track1Run_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (epsG : ℝ) : track1Run f y epsG 0 = (y, false, 0) := rfl

lemma track1Run_calls_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : ∀ k : ℕ, (track1Run f y epsG k).2.2 ≤ k
  | 0 => le_rfl
  | k + 1 => by
      classical have ih := track1Run_calls_le f y epsG k; dsimp only [track1Run]
      split_ifs <;> [exact ih.trans (Nat.le_succ k); exact le_rfl; exact le_rfl]

lemma track1Run_true_of_exists (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) {k : ℕ} : ∀ {i : ℕ}, 1 ≤ i → i ≤ k →
      ‖∇ f (newtonIterate f y i)‖ ≤ epsG → (track1Run f y epsG k).2.1 = true := by
  induction k with
  | zero => intro i hi1 hi0; omega
  | succ k ih =>
      intro i hi1 hik hi; classical dsimp only [track1Run]
      by_cases hp : (track1Run f y epsG k).2.1 = true
      · simp only [hp, ↓reduceIte]
      · by_cases hm : ‖∇ f (newtonIterate f y (k + 1))‖ ≤ epsG
        · simp only [hp, hm, Bool.false_eq_true, ↓reduceIte]
        · rcases Nat.eq_or_lt_of_le hik with rfl | hlt
          · exact absurd hi hm
          · exact absurd (ih hi1 (Nat.lt_succ_iff.mp hlt) hi) hp

lemma track1Run_of_true (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : ∀ {k : ℕ}, (track1Run f y epsG k).2.1 = true →
      1 ≤ (track1Run f y epsG k).2.2 ∧
      (track1Run f y epsG k).1 = newtonIterate f y (track1Run f y epsG k).2.2 ∧
      ‖∇ f (track1Run f y epsG k).1‖ ≤ epsG ∧
      ∀ j : ℕ, 1 ≤ j → j < (track1Run f y epsG k).2.2 → epsG < ‖∇ f (newtonIterate f y j)‖
  | 0, h => by simp at h
  | k + 1, h => by
      classical dsimp only [track1Run] at h ⊢
      by_cases hp : (track1Run f y epsG k).2.1 = true
      · simp only [hp, ↓reduceIte]; exact track1Run_of_true f y epsG hp
      · by_cases hm : ‖∇ f (newtonIterate f y (k + 1))‖ ≤ epsG
        · simp only [hp, hm, ↓reduceIte]
          refine ⟨Nat.succ_pos k, rfl, hm, fun j hj1 hjk ↦ ?_⟩
          by_contra hle; push Not at hle
          exact absurd (track1Run_true_of_exists f y epsG hj1 (Nat.lt_succ_iff.mp hjk) hle) hp
        · simp only [hp, hm, ↓reduceIte] at h; simp at h

lemma track1Run_of_false (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : ∀ {k : ℕ}, (track1Run f y epsG k).2.1 = false →
      (track1Run f y epsG k).1 = y ∧ (track1Run f y epsG k).2.2 = k ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → epsG < ‖∇ f (newtonIterate f y j)‖
  | 0, _ => ⟨rfl, rfl, fun j hj1 hj0 ↦ by omega⟩
  | k + 1, h => by
      classical dsimp only [track1Run] at h ⊢
      by_cases hp : (track1Run f y epsG k).2.1 = true
      · simp only [hp, ↓reduceIte] at h; simp at h
      · by_cases hm : ‖∇ f (newtonIterate f y (k + 1))‖ ≤ epsG
        · simp only [hp, hm, ↓reduceIte] at h; simp at h
        · simp only [hp, hm, ↓reduceIte]
          have h3 := (track1Run_of_false f y epsG (Bool.eq_false_iff.mpr hp)).2.2
          refine ⟨rfl, rfl, fun j hj1 hjk ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
          · exact lt_of_not_ge hm
          · exact h3 j hj1 (Nat.lt_succ_iff.mp hlt)

/-- Track 1 (local diving) running up to `track1MaxIter f y epsG` Newton steps. -/
noncomputable def localDetectionTrack1 (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (epsG : ℝ) : EuclideanSpace ℝ (Fin n) × Bool × ℕ :=
  track1Run f y epsG (track1MaxIter f y epsG)

lemma localDetectionTrack1_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : localDetectionTrack1 f y epsG = track1Run f y epsG (track1MaxIter f y epsG) := rfl
lemma localDetectionTrack1_calls_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (epsG : ℝ) :
    (localDetectionTrack1 f y epsG).2.2 ≤ track1MaxIter f y epsG := track1Run_calls_le f y epsG _
lemma localDetectionTrack1_of_true {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {epsG : ℝ} (h : (localDetectionTrack1 f y epsG).2.1 = true) :
    1 ≤ (localDetectionTrack1 f y epsG).2.2 ∧
      (localDetectionTrack1 f y epsG).1 = newtonIterate f y (localDetectionTrack1 f y epsG).2.2 ∧
      ‖∇ f (localDetectionTrack1 f y epsG).1‖ ≤ epsG :=
  let ⟨h1, h2, h3, _⟩ := track1Run_of_true f y epsG h; ⟨h1, h2, h3⟩
lemma localDetectionTrack1_of_false {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {epsG : ℝ} (h : (localDetectionTrack1 f y epsG).2.1 = false) :
    (localDetectionTrack1 f y epsG).1 = y ∧
      (localDetectionTrack1 f y epsG).2.2 = track1MaxIter f y epsG :=
  let ⟨h1, h2, _⟩ := track1Run_of_false f y epsG h; ⟨h1, h2⟩

/-- State of the Track 2 Ratio Bracketing and Bisection (R&B) loop in dimension `n`. -/
@[ext] structure RBBisectionState (n : ℕ) where
  /-- Lower trust-region radius bracket `r_-`. -/
  rLo : ℝ
  /-- Upper trust-region radius bracket `r_+`. -/
  rHi : ℝ
  /-- Current candidate step `d`. -/
  d : EuclideanSpace ℝ (Fin n)
  /-- Current candidate multiplier `μ`. -/
  mu : ℝ
  /-- Termination flag (`true` once `M ≤ μ / ‖d‖ ≤ 2 * M`, or on immediate exit). -/
  done : Bool
  /-- Number of `(TR_+)` oracle evaluations performed during R&B bisection. -/
  calls : ℕ

/-- Initial R&B state for Track 2: exits immediately if `μPlus / ‖dPlus‖ ≤ 2 * M`, otherwise
initializes the bracket `[‖dPlus‖, rOfMu f y (rbMuLo M dPlus)]`. -/
noncomputable def rbInit (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (M μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) : RBBisectionState n := by
  classical
  exact if μPlus / ‖dPlus‖ ≤ 2 * M then ⟨‖dPlus‖, ‖dPlus‖, dPlus, μPlus, true, 0⟩
  else ⟨‖dPlus‖, rOfMu f y (rbMuLo M dPlus), dPlus, μPlus, false, 0⟩

lemma rbInit_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (M μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) : rbInit f y M μPlus dPlus = by
      classical
      exact if μPlus / ‖dPlus‖ ≤ 2 * M then ⟨‖dPlus‖, ‖dPlus‖, dPlus, μPlus, true, 0⟩
      else ⟨‖dPlus‖, rOfMu f y (rbMuLo M dPlus), dPlus, μPlus, false, 0⟩ := rfl
lemma rbInit_of_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {M μPlus : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)} (hle : μPlus / ‖dPlus‖ ≤ 2 * M) :
    rbInit f y M μPlus dPlus = ⟨‖dPlus‖, ‖dPlus‖, dPlus, μPlus, true, 0⟩ := by
  classical simp only [rbInit_def, hle, ↓reduceIte]
lemma rbInit_of_gt {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {M μPlus : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)} (hgt : 2 * M < μPlus / ‖dPlus‖) :
    rbInit f y M μPlus dPlus = ⟨‖dPlus‖, rOfMu f y (rbMuLo M dPlus), dPlus, μPlus, false, 0⟩ := by
  classical simp only [rbInit_def, not_le_of_gt hgt, ↓reduceIte]

/-- Single bisection iteration of Track 2 R&B. Once `s.done = true`, leaves `s` unchanged. -/
noncomputable def rbStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (M : ℝ) (s : RBBisectionState n) : RBBisectionState n := by
  classical
  exact if s.done then s else
    let rMid := (s.rLo + s.rHi) / 2; let p := trPlusPair f y 0 rMid
    if p.2 / ‖p.1‖ < M then ⟨s.rLo, rMid, p.1, p.2, false, s.calls + 1⟩
    else if 2 * M < p.2 / ‖p.1‖ then ⟨rMid, s.rHi, p.1, p.2, false, s.calls + 1⟩
    else ⟨s.rLo, s.rHi, p.1, p.2, true, s.calls + 1⟩

lemma rbStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (M : ℝ)
    (s : RBBisectionState n) : rbStep f y M s = by
      classical
      exact if s.done then s else
        let rMid := (s.rLo + s.rHi) / 2; let p := trPlusPair f y 0 rMid
        if p.2 / ‖p.1‖ < M then ⟨s.rLo, rMid, p.1, p.2, false, s.calls + 1⟩
        else if 2 * M < p.2 / ‖p.1‖ then ⟨rMid, s.rHi, p.1, p.2, false, s.calls + 1⟩
        else ⟨s.rLo, s.rHi, p.1, p.2, true, s.calls + 1⟩ := rfl
lemma rbStep_of_done {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    {s : RBBisectionState n} (hd : s.done = true) : rbStep f y M s = s := by
  classical simp only [rbStep_def, hd, ↓reduceIte]

/-- `N`-step bounded execution of Track 2 R&B starting from state `s`. -/
noncomputable def rbRun (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (M : ℝ) (N : ℕ) (s : RBBisectionState n) : RBBisectionState n :=
  Nat.iterate (rbStep f y M) N s

lemma rbRun_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (M : ℝ)
    (N : ℕ) (s : RBBisectionState n) : rbRun f y M N s = Nat.iterate (rbStep f y M) N s := rfl
@[simp, grind =] lemma rbRun_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (M : ℝ) (s : RBBisectionState n) : rbRun f y M 0 s = s := rfl
@[simp, grind =] lemma rbRun_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (M : ℝ) (N : ℕ) (s : RBBisectionState n) :
    rbRun f y M (N + 1) s = rbStep f y M (rbRun f y M N s) :=
  Function.iterate_succ_apply' (rbStep f y M) N s
lemma rbRun_of_done {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (N : ℕ) {s : RBBisectionState n} (hd : s.done = true) : rbRun f y M N s = s := by
  induction N with | zero => rfl | succ k ih => rw [rbRun_succ, ih, rbStep_of_done hd]
lemma rbRun_freeze {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    {s : RBBisectionState n} {k m : ℕ} (hkm : k ≤ m) (hk : (rbRun f y M k s).done = true) :
    rbRun f y M m s = rbRun f y M k s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => rfl
  | succ t ih => rw [← add_assoc, rbRun_succ, ih (by omega), rbStep_of_done hk]

/-- Explicit oracle-call budget guaranteeing termination of Track 2 R&B bisection. -/
noncomputable def rbMaxIter (M κH μPlus epsG : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (((κH + μPlus) ^ 3 / (4 * M ^ 3)) *
    max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))))

lemma rbMaxIter_def (M κH μPlus epsG : ℝ) :
    rbMaxIter M κH μPlus epsG = Nat.ceil (Real.logb 2 (((κH + μPlus) ^ 3 / (4 * M ^ 3)) *
      max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2)))) := rfl

/-- Track 2 (Ratio Bracketing and Bisection) executed with iteration cap `rbMaxIter`. -/
noncomputable def localDetectionTrack2 (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : RBBisectionState n :=
  rbRun f y M (rbMaxIter M κH μPlus epsG) (rbInit f y M μPlus dPlus)

lemma localDetectionTrack2_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) (epsG : ℝ) :
    localDetectionTrack2 f M κH y μPlus dPlus epsG =
      rbRun f y M (rbMaxIter M κH μPlus epsG) (rbInit f y M μPlus dPlus) := rfl

/-- Output record of Subroutine 1 (`alg.local detection`) in dimension `n`. -/
@[ext] structure LDResult (n : ℕ) where
  /-- Output iterate point (`y + d_+`, `z_i`, or `y + d`). -/
  point : EuclideanSpace ℝ (Fin n)
  /-- Returned second-order step `d` relative to `y`. -/
  step : EuclideanSpace ℝ (Fin n)
  /-- Returned regularization multiplier `μ`. -/
  mu : ℝ
  /-- Early termination flag (`true` on Track 0 or Track 1 exit, `false` on Track 2 exit). -/
  et : Bool
  /-- Number of oracle / linear-system evaluations performed inside Local Detection. -/
  oracleCalls : ℕ

/-- Non-diving (Track 0 + Track 2) branch of Subroutine 1 used in the global worst-case
complexity analysis when local diving (Track 1) does not trigger early termination. -/
noncomputable def localDetectionGlobal (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : LDResult n := by
  classical
  exact if track0Cond M κH epsG dPlus then ⟨y + dPlus, dPlus, μPlus, true, 0⟩
  else let st := localDetectionTrack2 f M κH y μPlus dPlus epsG
       ⟨y + st.d, st.d, st.mu, false, st.calls⟩

lemma localDetectionGlobal_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) (epsG : ℝ) :
    localDetectionGlobal f M κH y μPlus dPlus epsG = by
      classical
      exact if track0Cond M κH epsG dPlus then ⟨y + dPlus, dPlus, μPlus, true, 0⟩
      else let st := localDetectionTrack2 f M κH y μPlus dPlus epsG
           ⟨y + st.d, st.d, st.mu, false, st.calls⟩ := rfl

/-- Full Subroutine 1 (`alg.local detection`) combining Track 0 (stationarity check), Track 1
(local diving by Newton's method), and Track 2 (ratio bracketing and bisection). -/
noncomputable def localDetection (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n))
    (epsG : ℝ) : LDResult n := by
  classical
  exact if track0Cond M κH epsG dPlus then ⟨y + dPlus, dPlus, μPlus, true, 0⟩
  else let t1 := localDetectionTrack1 f y epsG
       if t1.2.1 then ⟨t1.1, t1.1 - y, μPlus, true, t1.2.2⟩
       else let st := localDetectionTrack2 f M κH y μPlus dPlus epsG
            ⟨y + st.d, st.d, st.mu, false, t1.2.2 + st.calls⟩

lemma localDetection_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μPlus : ℝ) (dPlus : EuclideanSpace ℝ (Fin n)) (epsG : ℝ) :
    localDetection f M κH y μPlus dPlus epsG = by
      classical
      exact if track0Cond M κH epsG dPlus then ⟨y + dPlus, dPlus, μPlus, true, 0⟩
      else let t1 := localDetectionTrack1 f y epsG
           if t1.2.1 then ⟨t1.1, t1.1 - y, μPlus, true, t1.2.2⟩
           else let st := localDetectionTrack2 f M κH y μPlus dPlus epsG
                ⟨y + st.d, st.d, st.mu, false, t1.2.2 + st.calls⟩ := rfl

lemma localDetection_of_track0 {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {μPlus : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (ht0 : track0Cond M κH epsG dPlus) :
    localDetection f M κH y μPlus dPlus epsG = ⟨y + dPlus, dPlus, μPlus, true, 0⟩ := by
  classical simp only [localDetection_def, ht0, ↓reduceIte]
lemma localDetection_of_track1_true {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {μPlus : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (ht0 : ¬ track0Cond M κH epsG dPlus) (ht1 : (localDetectionTrack1 f y epsG).2.1 = true) :
    let t1 := localDetectionTrack1 f y epsG
    localDetection f M κH y μPlus dPlus epsG = ⟨t1.1, t1.1 - y, μPlus, true, t1.2.2⟩ := by
  classical simp only [localDetection_def, ht0, ht1, ↓reduceIte]
lemma localDetection_of_track1_false {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {μPlus : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (ht0 : ¬ track0Cond M κH epsG dPlus) (ht1 : (localDetectionTrack1 f y epsG).2.1 = false) :
    let st := localDetectionTrack2 f M κH y μPlus dPlus epsG
    localDetection f M κH y μPlus dPlus epsG =
      ⟨y + st.d, st.d, st.mu, false, track1MaxIter f y epsG + st.calls⟩ := by
  classical
  have hcalls := (localDetectionTrack1_of_false ht1).2
  simp only [localDetection_def, ht0, ht1, Bool.false_eq_true, ↓reduceIte, hcalls]
lemma localDetection_eq_localDetectionGlobal_of_track1_false
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {μPlus : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (ht1 : (localDetectionTrack1 f y epsG).2.1 = false) :
    let res := localDetection f M κH y μPlus dPlus epsG
    let resG := localDetectionGlobal f M κH y μPlus dPlus epsG
    res.point = resG.point ∧ res.step = resG.step ∧ res.mu = resG.mu ∧ res.et = resG.et := by
  classical
  by_cases ht0 : track0Cond M κH epsG dPlus
  · simp only [localDetection_of_track0 ht0, localDetectionGlobal_def, ht0, ↓reduceIte, and_self]
  · simp only [localDetection_of_track1_false ht0 ht1, localDetectionGlobal_def, ht0, ↓reduceIte,
      and_self]

end LocalDetectionDef

/-! ### Section 4: One-to-One Correspondence, Bracketing, and Target Interval -/

section CorrespondenceAndBracketing

/-- For `σ = 0` and `r ≤ rOfMu f y μLo` with `0 < μLo` and `∇ f y ≠ 0`, any KKT pair `(d, lam)`
for `(TR_+)` at `(y, 0, r)` has `0 < lam`, `d = -resolventCLM (gradHessian f y) lam (∇ f y)`, and
`rOfMu f y lam = r`. -/
theorem IsTRPlusKKT.lam_pos_and_rOfMu_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μLo r : ℝ} (hμLo : 0 < μLo)
    (hr : r ≤ rOfMu f y μLo) {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hKKT : IsTRPlusKKT f y 0 r d lam) :
    0 < lam ∧ d = -(resolventCLM (gradHessian f y) lam (∇ f y)) ∧ rOfMu f y lam = r := by
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hKKT.lam_nonneg with rfl | hpos
    · exfalso
      have hstat : gradHessian f y d = -∇ f y := by simpa using hKKT.stationarity_add
      let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
      have hcoord : ∀ i, ζ i * b.repr d i = -(b.repr (∇ f y) i) := fun i ↦ by
        have h1 : b.repr (gradHessian f y d) i = b.repr (-∇ f y) i :=
          congrArg (fun v ↦ v i) (congrArg b.repr hstat)
        have h2 : (hH.isSymmetric.eigenvectorBasis rfl).repr (gradHessian f y d) i =
            ζ i * (hH.isSymmetric.eigenvectorBasis rfl).repr d i :=
          hH.isSymmetric.eigenvectorBasis_apply_self_apply rfl d i
        change b.repr (gradHessian f y d) i = ζ i * b.repr d i at h2
        rw [← h2]; simpa using h1
      obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr (∇ f y) i ≠ 0 := by
        by_contra hnot; push Not at hnot
        exact hg (b.repr.injective (WithLp.ofLp_injective 2 (funext fun i ↦ by simpa using hnot i)))
      have hζ₀_pos : 0 < ζ i₀ := lt_of_le_of_ne (hH.nonneg_eigenvalues rfl i₀) fun h0 ↦ by
        have hz := hcoord i₀; rw [← h0, zero_mul] at hz; exact hi₀ (neg_eq_zero.mp hz.symm)
      have hd₀_ne : b.repr d i₀ ≠ 0 := fun hz ↦ by
        have hc := hcoord i₀; rw [hz, mul_zero] at hc; exact hi₀ (neg_eq_zero.mp hc.symm)
      have hterm : ∀ i, (b.repr (∇ f y) i) ^ 2 / (ζ i + μLo) ^ 2 =
          ((ζ i) ^ 2 / (ζ i + μLo) ^ 2) * (b.repr d i) ^ 2 := fun i ↦ by
        have hgsq := congrArg (fun x : ℝ ↦ x ^ 2) (hcoord i)
        rw [mul_pow, neg_sq] at hgsq; rw [← hgsq]; ring
      have hr_sq : rOfMu f y μLo ^ 2 < ‖d‖ ^ 2 := by
        rw [rOfMu_def, resolventStepNorm_def, norm_sq_resolventCLM hH hμLo (∇ f y),
          ← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · intro i _
          have hfrac : (ζ i) ^ 2 / (ζ i + μLo) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos (add_pos_of_nonneg_of_pos
              (hH.nonneg_eigenvalues rfl i) hμLo))]
            nlinarith [hH.nonneg_eigenvalues rfl i]
          rw [hterm i, Real.norm_eq_abs, sq_abs]
          exact (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)).trans_eq (one_mul _)
        · have hfrac : (ζ i₀) ^ 2 / (ζ i₀ + μLo) ^ 2 < 1 := by
            rw [div_lt_one (sq_pos_of_pos (add_pos hζ₀_pos hμLo))]; nlinarith
          rw [hterm i₀, Real.norm_eq_abs, sq_abs]
          exact (mul_lt_mul_of_pos_right hfrac (sq_pos_of_ne_zero hd₀_ne)).trans_eq (one_mul _)
      have hr_lt : rOfMu f y μLo < ‖d‖ := by nlinarith [rOfMu_nonneg f y μLo, norm_nonneg d]
      linarith [hKKT.norm_le]
    · exact hpos
  have hOpKKT : Optimization.IsTrBallOpKKT (gradHessian f y) (∇ f y) r d lam := by
    simpa [isTRPlusKKT_iff] using hKKT
  have hd_eq := hOpKKT.eq_neg_resolventCLM_of_pos hH hlam_pos
  exact ⟨hlam_pos, hd_eq, by
    rw [rOfMu_def, resolventStepNorm_def, ← norm_neg, ← hd_eq, hKKT.norm_eq_of_pos hlam_pos]⟩

/-- **One-to-one correspondence**: for convex `C^2` `f`,
`0 < μLo ≤ μHi`, `∇ f y ≠ 0`, and any `r ∈ Set.Icc (rOfMu f y μHi) (rOfMu f y μLo)`, there exists
a unique `μ ∈ Set.Icc μLo μHi` with `rOfMu f y μ = r`, and `trPlusPair f y 0 r` equals
`(-resolventCLM (gradHessian f y) μ (∇ f y), μ)`. -/
theorem lem_oneToOne_correspondence {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μLo μHi : ℝ}
    (hμLo : 0 < μLo) (hμ_le : μLo ≤ μHi) {r : ℝ}
    (hr : r ∈ Set.Icc (rOfMu f y μHi) (rOfMu f y μLo)) :
    (∃! μ, μ ∈ Set.Icc μLo μHi ∧ rOfMu f y μ = r) ∧
      ∀ μ, μ ∈ Set.Icc μLo μHi → rOfMu f y μ = r →
        trPlusPair f y 0 r = (-resolventCLM (gradHessian f y) μ (∇ f y), μ) := by
  have hIcc_sub : Set.Icc μLo μHi ⊆ Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le hμLo hμ.1
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := intermediate_value_Icc' hμ_le
    ((continuousOn_rOfMu hf_conv hf_cd y).mono hIcc_sub) hr
  have hanti := strictAntiOn_rOfMu hf_conv hf_cd hg
  refine ⟨⟨μ₀, ⟨hμ₀_mem, hμ₀_eq⟩, fun μ' ⟨hμ'_mem, hμ'_eq⟩ ↦
    hanti.injOn (hIcc_sub hμ'_mem) (hIcc_sub hμ₀_mem) (hμ'_eq.trans hμ₀_eq.symm)⟩,
    fun μ hμ_mem hμ_eq ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le
    (rOfMu_pos hf_conv hf_cd hg (lt_of_lt_of_le hμLo hμ_le)) hr.1
  have hKKT := trPlusPair_isTRPlusKKT hf_conv hf_cd y le_rfl (Or.inl hr_pos)
  obtain ⟨hlam_pos, hd_eq, hr_lam⟩ := hKKT.lam_pos_and_rOfMu_eq hf_conv hf_cd hg hμLo hr.2
  have hlam_eq : (trPlusPair f y 0 r).2 = μ :=
    hanti.injOn hlam_pos (hIcc_sub hμ_mem) (hr_lam.trans hμ_eq.symm)
  exact Prod.ext (by rw [hd_eq, hlam_eq]) hlam_eq

private lemma rOfMu_eq_norm_of_isTRPlusKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {y dPlus : EuclideanSpace ℝ (Fin n)} {μPlus rK : ℝ} (hμPlus : 0 < μPlus)
    (hKKT : IsTRPlusKKT f y μPlus rK dPlus 0) :
    dPlus = -resolventCLM (gradHessian f y) μPlus (∇ f y) ∧ rOfMu f y μPlus = ‖dPlus‖ := by
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  have hstat : (gradHessian f y + μPlus •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) dPlus = -∇ f y := by
    simpa using hKKT.stationarity_add
  have hd_eq : dPlus = -resolventCLM (gradHessian f y) μPlus (∇ f y) := by
    have hs := congrArg (resolventCLM (gradHessian f y) μPlus) hstat
    rwa [resolventCLM_apply_shifted hH hμPlus dPlus, map_neg] at hs
  exact ⟨hd_eq, by rw [rOfMu_def, resolventStepNorm_def, ← norm_neg, ← hd_eq]⟩

/-- **Valid bracketing**: when entering Track 2 R&B bisection
(`2 * M < μPlus / ‖dPlus‖`) with `μPlus = rbMuHi f M y` and `IsTRPlusKKT f y μPlus rK dPlus 0`,
we have `0 < rbMuLo M dPlus < μPlus`, `∇ f y ≠ 0`, `gOfMu f y (rbMuLo M dPlus) < M`, and
`2 * M < gOfMu f y μPlus`. -/
theorem lem_valid_bracketing {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M : ℝ} (hM : 0 < M)
    {y : EuclideanSpace ℝ (Fin n)} {rK : ℝ} {dPlus : EuclideanSpace ℝ (Fin n)}
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y) rK dPlus 0) (hgt : 2 * M < rbMuHi f M y / ‖dPlus‖) :
    0 < rbMuLo M dPlus ∧ rbMuLo M dPlus < rbMuHi f M y ∧ ∇ f y ≠ 0 ∧
      gOfMu f y (rbMuLo M dPlus) < M ∧ 2 * M < gOfMu f y (rbMuHi f M y) := by
  set μPlus := rbMuHi f M y
  have hdiv_pos : 0 < μPlus / ‖dPlus‖ := lt_trans (by positivity) hgt
  have hd_pos : 0 < ‖dPlus‖ := lt_of_le_of_ne (norm_nonneg dPlus) fun h0 ↦ by
    rw [← h0, div_zero] at hdiv_pos; exact lt_irrefl 0 hdiv_pos
  have hμPlus_pos : 0 < μPlus := by
    by_contra hle; push Not at hle; linarith [div_nonpos_of_nonpos_of_nonneg hle hd_pos.le]
  have hg_ne : ∇ f y ≠ 0 := fun h0 ↦ by linarith [rbMuHi_of_grad_eq_zero M h0]
  have hμLo_pos : 0 < rbMuLo M dPlus := mul_pos hM hd_pos
  have hμLo_lt : rbMuLo M dPlus < μPlus := by
    have hmul := (lt_div_iff₀ hd_pos).mp hgt; rw [rbMuLo_def]; nlinarith
  have hr_eq := (rOfMu_eq_norm_of_isTRPlusKKT hf_conv hf_cd hμPlus_pos hKKT).2
  have hr_lt : ‖dPlus‖ < rOfMu f y (rbMuLo M dPlus) := by
    rw [← hr_eq]; exact strictAntiOn_rOfMu hf_conv hf_cd hg_ne hμLo_pos hμPlus_pos hμLo_lt
  refine ⟨hμLo_pos, hμLo_lt, hg_ne, ?_, by rw [gOfMu_eq_div, hr_eq]; exact hgt⟩
  rw [gOfMu_eq_div, div_lt_iff₀ (rOfMu_pos hf_conv hf_cd hg_ne hμLo_pos), rbMuLo_def]
  exact mul_lt_mul_of_pos_left hr_lt hM

/-- **Target interval length**: existence
of `μ_l < μ_u` in `(μLo, μHi)` with `gOfMu f y μ_l = M`, `gOfMu f y μ_u = 2 * M`,
`M ≤ gOfMu f y μ ≤ 2 * M` on `Set.Icc μ_l μ_u`, and `μ_u - μ_l ≥ M * rOfMu f y μ_u / 2`. -/
theorem lem_bound_target_interval {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M : ℝ} (hM : 0 < M)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μLo μHi : ℝ} (hμLo : 0 < μLo)
    (hμ_le : μLo ≤ μHi) (hlo : gOfMu f y μLo < M) (hhi : 2 * M < gOfMu f y μHi) :
    ∃ μ_l μ_u, μLo < μ_l ∧ μ_l < μ_u ∧ μ_u < μHi ∧ gOfMu f y μ_l = M ∧ gOfMu f y μ_u = 2 * M ∧
      (∀ μ ∈ Set.Icc μ_l μ_u, M ≤ gOfMu f y μ ∧ gOfMu f y μ ≤ 2 * M) ∧
      M * rOfMu f y μ_u / 2 ≤ μ_u - μ_l := by
  have hIcc_sub : Set.Icc μLo μHi ⊆ Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le hμLo hμ.1
  have hcont := (continuousOn_gOfMu hf_conv hf_cd hg).mono hIcc_sub
  have hmono := strictMonoOn_gOfMu hf_conv hf_cd hg
  obtain ⟨μ_l, hμ_l_mem, hμ_l_eq⟩ := intermediate_value_Icc hμ_le hcont
    ⟨le_of_lt hlo, le_of_lt (lt_trans (by linarith) hhi)⟩
  obtain ⟨μ_u, hμ_u_mem, hμ_u_eq⟩ := intermediate_value_Icc hμ_le hcont
    ⟨le_of_lt (lt_trans hlo (by linarith)), le_of_lt hhi⟩
  have hlt_lo : μLo < μ_l := lt_of_le_of_ne hμ_l_mem.1 fun h ↦ by rw [← h] at hμ_l_eq; linarith
  have hlt_hi : μ_u < μHi := lt_of_le_of_ne hμ_u_mem.2 fun h ↦ by rw [h] at hμ_u_eq; linarith
  have hlt_lu : μ_l < μ_u := by
    by_contra hle; push Not at hle
    linarith [hmono.monotoneOn (hIcc_sub hμ_u_mem) (hIcc_sub hμ_l_mem) hle]
  have hμ_l_pos : 0 < μ_l := lt_trans hμLo hlt_lo
  have hIcc_lu_sub : Set.Icc μ_l μ_u ⊆ Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le hμ_l_pos hμ.1
  have hband : ∀ μ ∈ Set.Icc μ_l μ_u, M ≤ gOfMu f y μ ∧ gOfMu f y μ ≤ 2 * M := fun μ hμ ↦
    ⟨hμ_l_eq ▸ hmono.monotoneOn (hIcc_sub hμ_l_mem) (hIcc_lu_sub hμ) hμ.1,
     hμ_u_eq ▸ hmono.monotoneOn (hIcc_lu_sub hμ) (hIcc_sub hμ_u_mem) hμ.2⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (gOfMu f y) (deriv (gOfMu f y)) hlt_lu
    ((continuousOn_gOfMu hf_conv hf_cd hg).mono hIcc_lu_sub) fun x hx ↦
      (hasDerivAt_gOfMu hf_conv hf_cd hg (lt_trans hμ_l_pos hx.1)).differentiableAt.hasDerivAt
  have hξ_pos : 0 < ξ := lt_trans hμ_l_pos hξ_mem.1
  have hμ_u_pos : 0 < μ_u := lt_trans hμ_l_pos hlt_lu
  have hru_pos := rOfMu_pos hf_conv hf_cd hg hμ_u_pos
  have hcomb : M / (μ_u - μ_l) ≤ 2 / rOfMu f y μ_u :=
    (show M / (μ_u - μ_l) = deriv (gOfMu f y) ξ by rw [hξ_eq, hμ_u_eq, hμ_l_eq]; ring) ▸
      (deriv_gOfMu_pos_and_le hf_conv hf_cd hg hξ_pos).2.trans (div_le_div_of_nonneg_left
        (by norm_num) hru_pos (antitoneOn_rOfMu hf_conv hf_cd y hξ_pos hμ_u_pos hξ_mem.2.le))
  have hmul : M * rOfMu f y μ_u ≤ 2 * (μ_u - μ_l) := by
    rwa [div_le_div_iff₀ (sub_pos.mpr hlt_lu) hru_pos] at hcomb
  exact ⟨μ_l, μ_u, hlt_lo, hlt_lu, hlt_hi, hμ_l_eq, hμ_u_eq, hband, by linarith⟩

end CorrespondenceAndBracketing

/-! ### Section 5: Bisection Correctness, Complexity, and Local Detection Guarantees -/

section BisectionAndComplexity

private lemma r_target_gap_lower {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M κH : ℝ} (hM : 0 < M)
    (hκH : HasBoundedHessian f κH) {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0)
    {μ_l μ_u : ℝ} (hμ_l_pos : 0 < μ_l) (hlt_lu : μ_l < μ_u)
    (hμ_gap : M * rOfMu f y μ_u / 2 ≤ μ_u - μ_l) :
    M * ‖∇ f y‖ ^ 2 / (2 * (κH + μ_u) ^ 3) ≤ rOfMu f y μ_l - rOfMu f y μ_u := by
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  have hIcc_sub : Set.Icc μ_l μ_u ⊆ Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le hμ_l_pos hμ.1
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (rOfMu f y) (deriv (rOfMu f y)) hlt_lu
    ((continuousOn_rOfMu hf_conv hf_cd y).mono hIcc_sub) fun x hx ↦
      (hasDerivAt_rOfMu hf_conv hf_cd hg (lt_trans hμ_l_pos hx.1)).differentiableAt.hasDerivAt
  have hξ_pos : 0 < ξ := lt_trans hμ_l_pos hξ_mem.1
  have hμ_u_pos : 0 < μ_u := lt_trans hμ_l_pos hlt_lu
  have hgap_eq : rOfMu f y μ_l - rOfMu f y μ_u =
      ((∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          (b.repr (∇ f y) i) ^ 2 / (ζ i + ξ) ^ 3) / rOfMu f y ξ) * (μ_u - μ_l) := by
    have hmul : deriv (rOfMu f y) ξ * (μ_u - μ_l) = rOfMu f y μ_u - rOfMu f y μ_l := by
      rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_lu.ne')]
    rw [(hasDerivAt_rOfMu hf_conv hf_cd hg hξ_pos).deriv, show (-∑ i, (b.repr (∇ f y) i) ^ 2 /
      (ζ i + ξ) ^ 3) / rOfMu f y ξ * (μ_u - μ_l) = -((∑ i, (b.repr (∇ f y) i) ^ 2 /
        (ζ i + ξ) ^ 3) / rOfMu f y ξ * (μ_u - μ_l)) by ring] at hmul; linarith
  have hκ_pos : 0 < κH + μ_u := add_pos hκH.κH_pos hμ_u_pos
  have hrξ_pos := rOfMu_pos hf_conv hf_cd hg hξ_pos
  have hsum3_lb : (rOfMu f y ξ) ^ 2 / (κH + μ_u) ≤
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        (b.repr (∇ f y) i) ^ 2 / (ζ i + ξ) ^ 3 := by
    rw [div_eq_mul_inv, mul_comm, rOfMu_def, resolventStepNorm_def,
      norm_sq_resolventCLM hH hξ_pos (∇ f y), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hζ_le := (eigenvalues_nonneg_and_le_opNorm hH i).2.trans (hκH.opNorm_le y)
    have hζξ_pos := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hξ_pos
    calc (κH + μ_u)⁻¹ * ((b.repr (∇ f y) i) ^ 2 / (ζ i + ξ) ^ 2)
        ≤ (ζ i + ξ)⁻¹ * ((b.repr (∇ f y) i) ^ 2 / (ζ i + ξ) ^ 2) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hζξ_pos (by linarith [hξ_mem.2])) (by positivity)
      _ = (b.repr (∇ f y) i) ^ 2 / (ζ i + ξ) ^ 3 := by field_simp [hζξ_pos.ne']
  have hslope_mu : rOfMu f y μ_u / (κH + μ_u) ≤
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          (b.repr (∇ f y) i) ^ 2 / (ζ i + ξ) ^ 3) / rOfMu f y ξ :=
    (div_le_div_of_nonneg_right (antitoneOn_rOfMu hf_conv hf_cd y hξ_pos hμ_u_pos hξ_mem.2.le)
      hκ_pos.le).trans ((le_of_eq (by field_simp [hrξ_pos.ne', hκ_pos.ne'])).trans
        (div_le_div_of_nonneg_right hsum3_lb hrξ_pos.le))
  have hru_lb : ‖∇ f y‖ / (κH + μ_u) ≤ rOfMu f y μ_u := by
    rw [rOfMu_def, resolventStepNorm_def]
    exact div_add_le_norm_resolventCLM_of_opNorm_le hH (hκH.opNorm_le y) hμ_u_pos (∇ f y)
  have hru_nn := rOfMu_nonneg f y μ_u
  have hsq_lb := sq_le_sq' (by linarith [div_nonneg (norm_nonneg (∇ f y)) hκ_pos.le]) hru_lb
  calc M * ‖∇ f y‖ ^ 2 / (2 * (κH + μ_u) ^ 3)
      = (M / (2 * (κH + μ_u))) * (‖∇ f y‖ / (κH + μ_u)) ^ 2 := by
          rw [div_pow]; field_simp [hκ_pos.ne']
    _ ≤ (M / (2 * (κH + μ_u))) * (rOfMu f y μ_u) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_lb (by positivity)
    _ = rOfMu f y μ_u / (κH + μ_u) * (M * rOfMu f y μ_u / 2) := by field_simp [hκ_pos.ne']
    _ ≤ rOfMu f y μ_l - rOfMu f y μ_u := by
          rw [hgap_eq]
          exact mul_le_mul hslope_mu hμ_gap (by positivity)
            ((by positivity : 0 ≤ rOfMu f y μ_u / (κH + μ_u)).trans hslope_mu)

private lemma rbRun_loop_invariant {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) (M : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {μLo μHi μ_l μ_u : ℝ}
    (hμLo : 0 < μLo) (hμ_l : μLo < μ_l) (hμ_lu : μ_l < μ_u) (hμ_u : μ_u < μHi)
    (hg_l : gOfMu f y μ_l = M) (hg_u : gOfMu f y μ_u = 2 * M)
    {d₀ : EuclideanSpace ℝ (Fin n)} {μ₀ : ℝ} :
    ∀ k : ℕ,
      let s₀ : RBBisectionState n := ⟨rOfMu f y μHi, rOfMu f y μLo, d₀, μ₀, false, 0⟩
      let s := rbRun f y M k s₀
      (s.done = false → s.rLo < rOfMu f y μ_u ∧ rOfMu f y μ_l < s.rHi ∧
        rOfMu f y μHi ≤ s.rLo ∧ s.rHi ≤ rOfMu f y μLo ∧
        s.rHi - s.rLo = (rOfMu f y μLo - rOfMu f y μHi) / (2 : ℝ) ^ k ∧ s.calls = k) ∧
      (s.done = true → 1 ≤ s.calls ∧ s.calls ≤ k ∧ 0 < s.mu ∧
        (gradHessian f y + s.mu • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) s.d =
          -∇ f y ∧ s.d = -resolventCLM (gradHessian f y) s.mu (∇ f y) ∧
        M * ‖s.d‖ ≤ s.mu ∧ s.mu ≤ 2 * M * ‖s.d‖) := by
  intro k
  induction k with
  | zero =>
      dsimp only; rw [rbRun_zero]
      have hanti := strictAntiOn_rOfMu hf_conv hf_cd hg
      have hμ_l_pos : 0 < μ_l := lt_trans hμLo hμ_l
      have hμ_u_pos : 0 < μ_u := lt_trans hμ_l_pos hμ_lu
      exact ⟨fun _ ↦ ⟨hanti hμ_u_pos (lt_trans hμ_u_pos hμ_u) hμ_u,
        hanti hμLo hμ_l_pos hμ_l, le_rfl, le_rfl, by simp, rfl⟩, fun h ↦ by simp at h⟩
  | succ k ih =>
      dsimp only
      set s₀ : RBBisectionState n := ⟨rOfMu f y μHi, rOfMu f y μLo, d₀, μ₀, false, 0⟩
      set s := rbRun f y M k s₀
      have hanti := strictAntiOn_rOfMu hf_conv hf_cd hg
      have hmono := strictMonoOn_gOfMu hf_conv hf_cd hg
      have hμ_l_pos : 0 < μ_l := lt_trans hμLo hμ_l
      have hμ_u_pos : 0 < μ_u := lt_trans hμ_l_pos hμ_lu
      have hrl_lt_ru := hanti hμ_l_pos hμ_u_pos hμ_lu
      cases hd : s.done
      · obtain ⟨hrLo_lt, hru_lt, hrLo_ge, hrHi_le, hlen, hcalls⟩ := ih.1 hd
        have hcalls' : s.calls = k := hcalls
        set rMid := (s.rLo + s.rHi) / 2
        have hrMid_mem : rMid ∈ Set.Icc (rOfMu f y μHi) (rOfMu f y μLo) := by
          dsimp only [rMid]; constructor <;> linarith
        obtain ⟨⟨μ, ⟨hμ_mem, hμ_eq⟩, _⟩, hPairEq⟩ := lem_oneToOne_correspondence hf_conv hf_cd hg
          hμLo (le_of_lt (lt_trans hμ_l (lt_trans hμ_lu hμ_u))) hrMid_mem
        have hμ_pos : 0 < μ := lt_of_lt_of_le hμLo hμ_mem.1
        have hpair := hPairEq μ hμ_mem hμ_eq
        set dNext := (trPlusPair f y 0 rMid).1; set muNext := (trPlusPair f y 0 rMid).2
        have hdNext_eq : dNext = -resolventCLM (gradHessian f y) μ (∇ f y) := by
          rw [show dNext = (trPlusPair f y 0 rMid).1 from rfl, hpair]
        have hmuNext_eq : muNext = μ := by
          rw [show muNext = (trPlusPair f y 0 rMid).2 from rfl, hpair]
        have hdNorm_eq : ‖dNext‖ = rOfMu f y μ := by
          rw [hdNext_eq, norm_neg, rOfMu_def, resolventStepNorm_def]
        have hdNorm_pos : 0 < ‖dNext‖ := hdNorm_eq ▸ rOfMu_pos hf_conv hf_cd hg hμ_pos
        have hratio_eq : muNext / ‖dNext‖ = gOfMu f y μ := by
          rw [hmuNext_eq, hdNorm_eq, gOfMu_eq_div]
        have hstep_eq : rbRun f y M (k + 1) s₀ =
            if muNext / ‖dNext‖ < M then ⟨s.rLo, rMid, dNext, muNext, false, s.calls + 1⟩
            else if 2 * M < muNext / ‖dNext‖ then ⟨rMid, s.rHi, dNext, muNext, false, s.calls + 1⟩
            else ⟨s.rLo, s.rHi, dNext, muNext, true, s.calls + 1⟩ := by
          classical rw [rbRun_succ, show rbRun f y M k s₀ = s from rfl, rbStep_def]
          simp only [hd, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hstep_eq]; split_ifs with hltM hgt2M
        · have hμ_lt_l : μ < μ_l := by
            by_contra hge; push Not at hge; linarith [hg_l ▸ hmono.monotoneOn hμ_l_pos hμ_pos hge]
          refine ⟨fun _ ↦ ⟨hrLo_lt, hμ_eq ▸ hanti hμ_pos hμ_l_pos hμ_lt_l, hrLo_ge,
            by dsimp only [rMid]; linarith, ?_, by dsimp only; omega⟩, fun h ↦ by simp at h⟩
          calc rMid - s.rLo = (s.rHi - s.rLo) / 2 := by dsimp only [rMid]; ring
            _ = (rOfMu f y μLo - rOfMu f y μHi) / (2 : ℝ) ^ (k + 1) := by
                rw [hlen, pow_succ]; ring
        · have hμ_gt_u : μ_u < μ := by
            by_contra hle; push Not at hle; linarith [hg_u ▸ hmono.monotoneOn hμ_pos hμ_u_pos hle]
          refine ⟨fun _ ↦ ⟨hμ_eq ▸ hanti hμ_u_pos hμ_pos hμ_gt_u, hru_lt,
            by dsimp only [rMid]; linarith, hrHi_le, ?_, by dsimp only; omega⟩,
            fun h ↦ by simp at h⟩
          calc s.rHi - rMid = (s.rHi - s.rLo) / 2 := by dsimp only [rMid]; ring
            _ = (rOfMu f y μLo - rOfMu f y μHi) / (2 : ℝ) ^ (k + 1) := by
                rw [hlen, pow_succ]; ring
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
          have hstat : (gradHessian f y + muNext • ContinuousLinearMap.id ℝ
              (EuclideanSpace ℝ (Fin n))) dNext = -∇ f y := by
            rw [hmuNext_eq, hdNext_eq, map_neg, apply_resolventCLM hH hμ_pos (∇ f y)]
          dsimp only
          exact ⟨by omega, by omega, hmuNext_eq ▸ hμ_pos, hstat, hmuNext_eq ▸ hdNext_eq,
            (le_div_iff₀ hdNorm_pos).mp (le_of_not_gt hltM),
            (div_le_iff₀ hdNorm_pos).mp (le_of_not_gt hgt2M)⟩
      · obtain ⟨hc1, hc2, hmu_pos, hstat, hd_eq, hlo_b, hhi_b⟩ := ih.2 hd
        rw [rbRun_succ, show rbRun f y M k s₀ = s from rfl, rbStep_of_done hd]
        exact ⟨fun h ↦ by simp [hd] at h,
          fun _ ↦ ⟨hc1, hc2.trans (Nat.le_succ k), hmu_pos, hstat, hd_eq, hlo_b, hhi_b⟩⟩

private lemma rbRun_bisection_core {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M κH : ℝ} (hM : 0 < M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (heps : 0 < epsG) (ht0 : ¬ track0Cond M κH epsG dPlus)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    (hgt : 2 * M < rbMuHi f M y / ‖dPlus‖) {N : ℕ}
    (hN : rbMaxIter M κH (rbMuHi f M y) epsG ≤ N) :
    let μPlus := rbMuHi f M y; let st := rbRun f y M N (rbInit f y M μPlus dPlus)
    (∃ μ_l μ_u, rbMuLo M dPlus < μ_l ∧ μ_l < μ_u ∧ μ_u < μPlus ∧
      gOfMu f y μ_l = M ∧ gOfMu f y μ_u = 2 * M ∧
      M * ‖∇ f y‖ ^ 2 / (2 * (κH + μ_u) ^ 3) ≤ rOfMu f y μ_l - rOfMu f y μ_u ∧
      ∀ k : ℕ, (rbRun f y M k (rbInit f y M μPlus dPlus)).done = false →
        Set.Icc (rOfMu f y μ_u) (rOfMu f y μ_l) ⊆
          Set.Icc (rbRun f y M k (rbInit f y M μPlus dPlus)).rLo
            (rbRun f y M k (rbInit f y M μPlus dPlus)).rHi ∧
        Set.Icc (rbRun f y M k (rbInit f y M μPlus dPlus)).rLo
          (rbRun f y M k (rbInit f y M μPlus dPlus)).rHi ⊆
          Set.Icc (rOfMu f y μPlus) (rOfMu f y (rbMuLo M dPlus))) ∧
    st.done = true ∧ 0 < st.mu ∧
    (gradHessian f y + st.mu • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) st.d =
      -∇ f y ∧ st.d = -resolventCLM (gradHessian f y) st.mu (∇ f y) ∧
    M * ‖st.d‖ ≤ st.mu ∧ st.mu ≤ 2 * M * ‖st.d‖ ∧
    (st.calls : ℝ) < Real.logb 2 (((κH + μPlus) ^ 3 / (4 * M ^ 3)) *
      max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))) + 1 := by
  set μPlus := rbMuHi f M y; have hκ := hκH.κH_pos
  have hd_gt_min : min (epsG / (2 * κH)) (Real.sqrt (epsG / M)) < ‖dPlus‖ :=
    lt_of_not_ge fun h ↦ ht0 ((track0Cond_iff _ _ _ _).mpr h)
  have hd_pos : 0 < ‖dPlus‖ := lt_trans (lt_min (div_pos heps (mul_pos two_pos hκ))
    (Real.sqrt_pos.mpr (div_pos heps hM))) hd_gt_min
  have hH := isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  obtain ⟨hμLo_pos, hμLo_lt, hg_ne, hg_lo, hg_hi⟩ :=
    lem_valid_bracketing hf_conv hf_cd hM hKKT hgt
  obtain ⟨μ_l, μ_u, hlt_lo, hlt_lu, hlt_hi, hg_l, hg_u, _, hμ_gap⟩ :=
    lem_bound_target_interval hf_conv hf_cd hM hg_ne hμLo_pos hμLo_lt.le hg_lo hg_hi
  have hμ_l_pos : 0 < μ_l := lt_trans hμLo_pos hlt_lo
  have hμ_u_pos : 0 < μ_u := lt_trans hμ_l_pos hlt_lu
  have hμPlus_pos : 0 < μPlus := lt_trans hμLo_pos hμLo_lt
  have hgap_r := r_target_gap_lower hf_conv hf_cd hM hκH hg_ne hμ_l_pos hlt_lu hμ_gap
  have hgn_pos : 0 < ‖∇ f y‖ := norm_pos_iff.mpr hg_ne
  have hgap_pos : 0 < rOfMu f y μ_l - rOfMu f y μ_u := lt_of_lt_of_le (by positivity) hgap_r
  have hrp := (rOfMu_eq_norm_of_isTRPlusKKT hf_conv hf_cd hμPlus_pos hKKT).2
  have hinit : rbInit f y M μPlus dPlus =
      ⟨rOfMu f y μPlus, rOfMu f y (rbMuLo M dPlus), dPlus, μPlus, false, 0⟩ := by
    rw [rbInit_of_gt hgt, hrp]
  set B : ℝ := ((κH + μPlus) ^ 3 / (4 * M ^ 3)) *
    max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))
  have hanti := strictAntiOn_rOfMu hf_conv hf_cd hg_ne
  have hwidth_gt : rOfMu f y μ_l - rOfMu f y μ_u <
      rOfMu f y (rbMuLo M dPlus) - rOfMu f y μPlus := by
    linarith [hanti hμ_u_pos hμPlus_pos hlt_hi, hanti hμLo_pos hμ_l_pos hlt_lo]
  set Rq : ℝ := (rOfMu f y (rbMuLo M dPlus) - rOfMu f y μPlus) / (rOfMu f y μ_l - rOfMu f y μ_u)
  have hratio_gt_one : 1 < Rq := (one_lt_div hgap_pos).mpr hwidth_gt
  have hratio_lt_B : Rq < B := by
    have hgn_lb : 8 * M * ‖dPlus‖ ^ 2 < ‖∇ f y‖ := by
      have hsq : (2 * M * ‖dPlus‖) ^ 2 < μPlus ^ 2 := by
        nlinarith [mul_pos hM hd_pos, (lt_div_iff₀ hd_pos).mp hgt]
      rw [rbMuHi_sq f hM.le y, show (2 * M * ‖dPlus‖) ^ 2 = (M / 2 : ℝ) * (8 * M * ‖dPlus‖ ^ 2) by
        field_simp [hM.ne']; ring] at hsq
      exact lt_of_mul_lt_mul_left hsq (by positivity)
    have hrHi_ub : rOfMu f y (rbMuLo M dPlus) ≤ ‖∇ f y‖ / (M * ‖dPlus‖) := by
      rw [rOfMu_def, resolventStepNorm_def, ← rbMuLo_def]
      exact norm_resolventCLM_le_div hH hμLo_pos _
    have hnum_lt : rOfMu f y (rbMuLo M dPlus) - rOfMu f y μPlus < ‖∇ f y‖ / (M * ‖dPlus‖) := by
      rw [hrp]; linarith
    have hdiv1 : Rq < 2 * (κH + μ_u) ^ 3 / (M ^ 2 * ‖dPlus‖ * ‖∇ f y‖) :=
      ((div_lt_div_of_pos_right hnum_lt hgap_pos).trans_le
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hgap_r)).trans_eq
        (by field_simp [hM.ne', hd_pos.ne', hgn_pos.ne'])
    have hden_gt : 8 * M ^ 3 * ‖dPlus‖ ^ 3 < M ^ 2 * ‖dPlus‖ * ‖∇ f y‖ := by
      nlinarith [mul_lt_mul_of_pos_left hgn_lb (by positivity : 0 < M ^ 2 * ‖dPlus‖)]
    have hdiv2 : 2 * (κH + μ_u) ^ 3 / (M ^ 2 * ‖dPlus‖ * ‖∇ f y‖) <
        2 * (κH + μPlus) ^ 3 / (8 * M ^ 3 * ‖dPlus‖ ^ 3) :=
      (div_lt_div_of_pos_left (by positivity : 0 < 2 * (κH + μ_u) ^ 3) (by positivity)
        hden_gt).trans_le (by gcongr)
    have hinv_le : 1 / ‖dPlus‖ ^ 3 ≤ max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2)) := by
      rcases le_total (epsG / (2 * κH)) (Real.sqrt (epsG / M)) with hmin | hmin
      · have hd_gt : epsG / (2 * κH) < ‖dPlus‖ := by rwa [min_eq_left hmin] at hd_gt_min
        have hrec : 1 / ‖dPlus‖ ≤ 2 * κH / epsG := by
          rw [div_le_div_iff₀ hd_pos heps]
          nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * κH)).mp hd_gt]
        have hpow := pow_le_pow_left₀ (by positivity) hrec 3
        rw [one_div, inv_pow, ← one_div] at hpow; exact hpow.trans (le_max_left _ _)
      · have hd_gt : Real.sqrt (epsG / M) < ‖dPlus‖ := by rwa [min_eq_right hmin] at hd_gt_min
        have hd_sq : epsG / M ≤ ‖dPlus‖ ^ 2 := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (epsG / M), hd_pos]) hd_gt.le
          rwa [Real.sq_sqrt (div_pos heps hM).le] at this
        have hrec_sq : 1 / ‖dPlus‖ ^ 2 ≤ M / epsG := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) heps]; nlinarith [(div_le_iff₀ hM).mp hd_sq]
        have hrpow := Real.rpow_le_rpow (by positivity) hrec_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hleft : (1 / ‖dPlus‖ ^ 2) ^ ((3 : ℝ) / 2) = 1 / ‖dPlus‖ ^ 3 := by
          rw [one_div, ← Real.rpow_natCast ‖dPlus‖ 2, ← Real.rpow_neg hd_pos.le,
            ← Real.rpow_mul hd_pos.le, show (-(2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = -(3 : ℕ) by norm_num,
            Real.rpow_neg hd_pos.le, Real.rpow_natCast, one_div]
        exact (hleft ▸ hrpow).trans (le_max_right _ _)
    calc Rq < 2 * (κH + μPlus) ^ 3 / (8 * M ^ 3 * ‖dPlus‖ ^ 3) := lt_trans hdiv1 hdiv2
      _ = ((κH + μPlus) ^ 3 / (4 * M ^ 3)) * (1 / ‖dPlus‖ ^ 3) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hinv_le (by positivity)
  set k₀ : ℕ := Nat.ceil (Real.logb 2 Rq)
  have hk₀_le_N : k₀ ≤ N := (Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (lt_trans zero_lt_one hratio_gt_one) hratio_lt_B.le)).trans hN
  have hk₀_done : (rbRun f y M k₀ (rbInit f y M μPlus dPlus)).done = true := by
    by_contra hfalse; have hf := Bool.eq_false_iff.mpr hfalse; rw [hinit] at hf
    obtain ⟨hrLo_lt, hru_lt, _, _, hlen, _⟩ := (rbRun_loop_invariant hf_conv hf_cd M hg_ne hμLo_pos
      hlt_lo hlt_lu hlt_hi hg_l hg_u (d₀ := dPlus) (μ₀ := μPlus) k₀).1 hf
    have hpow_lt : (2 : ℝ) ^ k₀ < Rq := by
      rw [lt_div_iff₀ hgap_pos, mul_comm]
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k₀)).mp (by linarith)
    have hpow_ge : Rq ≤ (2 : ℝ) ^ k₀ := by
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_ceil (Real.logb 2 Rq))
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (lt_trans zero_lt_one hratio_gt_one),
        Real.rpow_natCast] at hrpow
    linarith
  have hfreeze := rbRun_freeze hk₀_le_N hk₀_done
  have hinv_k₀ := (rbRun_loop_invariant hf_conv hf_cd M hg_ne hμLo_pos hlt_lo hlt_lu hlt_hi
    hg_l hg_u (d₀ := dPlus) (μ₀ := μPlus) k₀).2 (by simpa [hinit] using hk₀_done)
  have hcalls_lt : ((rbRun f y M N (rbInit f y M μPlus dPlus)).calls : ℝ) < Real.logb 2 B + 1 := by
    rw [hfreeze]
    have hc_le : ((rbRun f y M k₀ (rbInit f y M μPlus dPlus)).calls : ℝ) ≤ (k₀ : ℝ) := by
      rw [hinit]; exact Nat.cast_le.mpr hinv_k₀.2.1
    have hceil_lt :=
      Nat.ceil_lt_add_one (Real.logb_pos (by norm_num : (1 : ℝ) < 2) hratio_gt_one).le
    have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (lt_trans zero_lt_one hratio_gt_one) hratio_lt_B
    linarith
  refine ⟨⟨μ_l, μ_u, hlt_lo, hlt_lu, hlt_hi, hg_l, hg_u, hgap_r, fun k hfalse ↦ ?_⟩,
    hfreeze ▸ hk₀_done, ?_⟩
  · rw [hinit] at hfalse ⊢
    obtain ⟨h1, h2, h3, h4, _, _⟩ := (rbRun_loop_invariant hf_conv hf_cd M hg_ne hμLo_pos
      hlt_lo hlt_lu hlt_hi hg_l hg_u (d₀ := dPlus) (μ₀ := μPlus) k).1 hfalse
    exact ⟨fun r hr ↦ ⟨le_of_lt (lt_of_lt_of_le h1 hr.1), le_of_lt (lt_of_le_of_lt hr.2 h2)⟩,
      fun r hr ↦ ⟨le_trans h3 hr.1, le_trans hr.2 h4⟩⟩
  · have hμ_r : 0 < (rbRun f y M N (rbInit f y M μPlus dPlus)).mu ∧
        (gradHessian f y + (rbRun f y M N (rbInit f y M μPlus dPlus)).mu •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (rbRun f y M N (rbInit f y M μPlus dPlus)).d = -∇ f y ∧
        (rbRun f y M N (rbInit f y M μPlus dPlus)).d =
          -resolventCLM (gradHessian f y) (rbRun f y M N (rbInit f y M μPlus dPlus)).mu (∇ f y) ∧
        M * ‖(rbRun f y M N (rbInit f y M μPlus dPlus)).d‖ ≤
          (rbRun f y M N (rbInit f y M μPlus dPlus)).mu ∧
        (rbRun f y M N (rbInit f y M μPlus dPlus)).mu ≤
          2 * M * ‖(rbRun f y M N (rbInit f y M μPlus dPlus)).d‖ := by
      rw [hfreeze, hinit]; exact ⟨hinv_k₀.2.2.1, hinv_k₀.2.2.2.1, hinv_k₀.2.2.2.2.1,
        hinv_k₀.2.2.2.2.2.1, hinv_k₀.2.2.2.2.2.2⟩
    exact ⟨hμ_r.1, hμ_r.2.1, hμ_r.2.2.1, hμ_r.2.2.2.1, hμ_r.2.2.2.2, hcalls_lt⟩

/-- **Bisection correctness** for `rbRun`: whenever `N ≥ rbMaxIter`,
Track 2 terminates with `(d, μ)` satisfying the second-order update equation, `0 < μ`,
`M * ‖d‖ ≤ μ ≤ 2 * M * ‖d‖`, and `d = -resolventCLM (gradHessian f y) μ (∇ f y)`. -/
theorem lem_rboutput_rbRun {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M κH : ℝ} (hM : 0 < M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (heps : 0 < epsG) (ht0 : ¬ track0Cond M κH epsG dPlus)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    {N : ℕ} (hN : rbMaxIter M κH (rbMuHi f M y) epsG ≤ N) :
    let st := rbRun f y M N (rbInit f y M (rbMuHi f M y) dPlus)
    st.done = true ∧ 0 < st.mu ∧
      (gradHessian f y + st.mu • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) st.d =
        -∇ f y ∧ st.d = -resolventCLM (gradHessian f y) st.mu (∇ f y) ∧
      M * ‖st.d‖ ≤ st.mu ∧ st.mu ≤ 2 * M * ‖st.d‖ := by
  set μPlus := rbMuHi f M y
  by_cases hle : μPlus / ‖dPlus‖ ≤ 2 * M
  · have hd_gt_min : min (epsG / (2 * κH)) (Real.sqrt (epsG / M)) < ‖dPlus‖ :=
      lt_of_not_ge fun h ↦ ht0 ((track0Cond_iff _ _ _ _).mpr h)
    have hd_pos : 0 < ‖dPlus‖ := lt_trans (lt_min (div_pos heps (mul_pos two_pos hκH.κH_pos))
      (Real.sqrt_pos.mpr (div_pos heps hM))) hd_gt_min
    have hrun : rbRun f y M N (rbInit f y M μPlus dPlus) =
        ⟨‖dPlus‖, ‖dPlus‖, dPlus, μPlus, true, 0⟩ := by
      rw [rbInit_of_le hle]; exact rbRun_of_done N rfl
    rw [hrun]
    have hM_mul_le : M * ‖dPlus‖ ≤ μPlus :=
      (mul_le_mul_of_nonneg_left hKKT.norm_le hM.le).trans_eq (rbMuHi_eq_M_mul_radius f hM y)
    have hμPlus_pos : 0 < μPlus := lt_of_lt_of_le (mul_pos hM hd_pos) hM_mul_le
    exact ⟨rfl, hμPlus_pos, by simpa using hKKT.stationarity_add,
      (rOfMu_eq_norm_of_isTRPlusKKT hf_conv hf_cd hμPlus_pos hKKT).1, hM_mul_le,
      (div_le_iff₀ hd_pos).mp hle⟩
  · have hc := rbRun_bisection_core hf_conv hf_cd hM hκH heps ht0 hKKT (not_le.mp hle) hN
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩

/-- **Bisection correctness** for `localDetectionTrack2`. -/
theorem lem_rboutput {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M κH : ℝ} (hM : 0 < M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (heps : 0 < epsG) (ht0 : ¬ track0Cond M κH epsG dPlus)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0) :
    let st := localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG
    st.done = true ∧ 0 < st.mu ∧
      (gradHessian f y + st.mu • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) st.d =
        -∇ f y ∧ st.d = -resolventCLM (gradHessian f y) st.mu (∇ f y) ∧
      M * ‖st.d‖ ≤ st.mu ∧ st.mu ≤ 2 * M * ‖st.d‖ :=
  lem_rboutput_rbRun hf_conv hf_cd hM hκH heps ht0 hKKT le_rfl

/-- **R&B output guarantee** lifted to `localDetectionGlobal` when
early termination does not occur (`et = false`). -/
theorem lem_rboutput_localDetectionGlobal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M κH : ℝ} (hM : 0 < M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (heps : 0 < epsG) (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    (het : (localDetectionGlobal f M κH y (rbMuHi f M y) dPlus epsG).et = false) :
    let res := localDetectionGlobal f M κH y (rbMuHi f M y) dPlus epsG
    res.point = y + res.step ∧ 0 < res.mu ∧
      (gradHessian f y + res.mu • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) res.step =
        -∇ f y ∧ res.step = -resolventCLM (gradHessian f y) res.mu (∇ f y) ∧
      M * ‖res.step‖ ≤ res.mu ∧ res.mu ≤ 2 * M * ‖res.step‖ := by
  classical
  have ht0 : ¬ track0Cond M κH epsG dPlus := fun h0 ↦ by
    simp only [localDetectionGlobal_def, h0, ↓reduceIte] at het; simp at het
  have hrb := lem_rboutput hf_conv hf_cd hM hκH heps ht0 hKKT
  have hres : localDetectionGlobal f M κH y (rbMuHi f M y) dPlus epsG =
      let st := localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG
      ⟨y + st.d, st.d, st.mu, false, st.calls⟩ := by
    simp only [localDetectionGlobal_def, ht0, ↓reduceIte]
  rw [hres]; exact ⟨rfl, hrb.2⟩

/-- **R&B output guarantee** lifted to full `localDetection` whenever
`et = false`. -/
theorem lem_rboutput_localDetection {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M κH : ℝ} (hM : 0 < M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (heps : 0 < epsG) (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    (het : (localDetection f M κH y (rbMuHi f M y) dPlus epsG).et = false) :
    let res := localDetection f M κH y (rbMuHi f M y) dPlus epsG
    res.point = y + res.step ∧ 0 < res.mu ∧
      (gradHessian f y + res.mu • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) res.step =
        -∇ f y ∧ res.step = -resolventCLM (gradHessian f y) res.mu (∇ f y) ∧
      M * ‖res.step‖ ≤ res.mu ∧ res.mu ≤ 2 * M * ‖res.step‖ := by
  classical
  have ht0 : ¬ track0Cond M κH epsG dPlus := fun h0 ↦ by
    rw [localDetection_of_track0 h0] at het; simp at het
  have ht1 : (localDetectionTrack1 f y epsG).2.1 = false := by
    by_contra hnot
    rw [localDetection_of_track1_true ht0 (Bool.eq_true_of_not_eq_false hnot)] at het; simp at het
  have hrb := lem_rboutput hf_conv hf_cd hM hκH heps ht0 hKKT
  rw [localDetection_of_track1_false ht0 ht1]; exact ⟨rfl, hrb.2⟩

/-- **R&B bisection complexity** when bisection is invoked (`2 * M < μ_+ / ‖d_+‖`). -/
theorem lem_bound_initial_interval {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {M κH : ℝ} (hf : HasLipschitzHessian f M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ}
    (heps : 0 < epsG) (ht0 : ¬ track0Cond M κH epsG dPlus)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    (hgt : 2 * M < rbMuHi f M y / ‖dPlus‖) {N : ℕ}
    (hN : rbMaxIter M κH (rbMuHi f M y) epsG ≤ N) :
    let μPlus := rbMuHi f M y; let st := rbRun f y M N (rbInit f y M μPlus dPlus)
    (∃ μ_l μ_u, rbMuLo M dPlus < μ_l ∧ μ_l < μ_u ∧ μ_u < μPlus ∧
      gOfMu f y μ_l = M ∧ gOfMu f y μ_u = 2 * M ∧
      M * ‖∇ f y‖ ^ 2 / (2 * (κH + μ_u) ^ 3) ≤ rOfMu f y μ_l - rOfMu f y μ_u ∧
      ∀ k : ℕ, (rbRun f y M k (rbInit f y M μPlus dPlus)).done = false →
        Set.Icc (rOfMu f y μ_u) (rOfMu f y μ_l) ⊆
          Set.Icc (rbRun f y M k (rbInit f y M μPlus dPlus)).rLo
            (rbRun f y M k (rbInit f y M μPlus dPlus)).rHi ∧
        Set.Icc (rbRun f y M k (rbInit f y M μPlus dPlus)).rLo
          (rbRun f y M k (rbInit f y M μPlus dPlus)).rHi ⊆
          Set.Icc (rOfMu f y μPlus) (rOfMu f y (rbMuLo M dPlus))) ∧
    st.done = true ∧
    (st.calls : ℝ) < Real.logb 2 (((κH + μPlus) ^ 3 / (4 * M ^ 3)) *
      max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))) + 1 ∧
    (epsG < 1 → (st.calls : ℝ) ≤ 3 * Real.logb 2 ((κH + μPlus) / epsG) +
      (Real.logb 2 (max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2)))) + 1)) := by
  have hM := hf.M_pos; have hκ := hκH.κH_pos
  have hc := rbRun_bisection_core hf_conv hf.contDiff hM hκH heps ht0 hKKT hgt hN
  refine ⟨hc.1, hc.2.1, hc.2.2.2.2.2.2.2, fun heps1 ↦ ?_⟩
  set μPlus := rbMuHi f M y
  set B : ℝ := ((κH + μPlus) ^ 3 / (4 * M ^ 3)) *
    max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))
  have hvb := lem_valid_bracketing hf_conv hf.contDiff hM hKKT hgt
  have hμPlus_pos : 0 < μPlus := lt_trans hvb.1 hvb.2.1
  have hB_pos : 0 < B := by positivity
  have hB_le_O : B ≤ max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2))) *
      ((κH + μPlus) / epsG) ^ 3 := by
    have hb1 : ((κH + μPlus) ^ 3 / (4 * M ^ 3)) * (2 * κH / epsG) ^ 3 ≤
        max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2))) * ((κH + μPlus) / epsG) ^ 3 := by
      rw [show ((κH + μPlus) ^ 3 / (4 * M ^ 3)) * (2 * κH / epsG) ^ 3 =
        (2 * (κH / M) ^ 3) * ((κH + μPlus) / epsG) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hb2 : ((κH + μPlus) ^ 3 / (4 * M ^ 3)) * (M / epsG) ^ ((3 : ℝ) / 2) ≤
        max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2))) * ((κH + μPlus) / epsG) ^ 3 := by
      have hrpow_le : (1 / epsG) ^ ((3 : ℝ) / 2) ≤ (1 / epsG) ^ (3 : ℕ) := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
          ((one_le_div heps).mpr heps1.le) (by norm_num : ((3 : ℝ) / 2) ≤ ((3 : ℕ) : ℝ))
      have hsplit : (M / epsG) ^ ((3 : ℝ) / 2) =
          M ^ ((3 : ℝ) / 2) * (1 / epsG) ^ ((3 : ℝ) / 2) := by
        rw [div_eq_mul_one_div, Real.mul_rpow hM.le (by positivity)]
      have hM_rpow : M ^ ((3 : ℝ) / 2) / (4 * M ^ 3) = 1 / (4 * M ^ ((3 : ℝ) / 2)) := by
        have h3 : M ^ ((3 : ℕ) : ℝ) = M ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hM]; norm_num
        rw [← Real.rpow_natCast M 3, h3]
        have hmpos := Real.rpow_pos_of_pos hM ((3 : ℝ) / 2); field_simp [hmpos.ne']
      calc ((κH + μPlus) ^ 3 / (4 * M ^ 3)) * (M / epsG) ^ ((3 : ℝ) / 2)
          ≤ ((κH + μPlus) ^ 3 / (4 * M ^ 3)) * (M ^ ((3 : ℝ) / 2) * (1 / epsG) ^ 3) := by
            rw [hsplit]; gcongr
        _ = (1 / (4 * M ^ ((3 : ℝ) / 2))) * ((κH + μPlus) / epsG) ^ 3 := by rw [← hM_rpow]; ring
        _ ≤ max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2))) * ((κH + μPlus) / epsG) ^ 3 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [B]; rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le hb1 hb2
  have hlog_B_le : Real.logb 2 B ≤ 3 * Real.logb 2 ((κH + μPlus) / epsG) +
      Real.logb 2 (max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2)))) := by
    have hC_pos : 0 < max (2 * (κH / M) ^ 3) (1 / (4 * M ^ ((3 : ℝ) / 2))) := by positivity
    have hQ_pos : 0 < (κH + μPlus) / epsG := by positivity
    have hle1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB_pos hB_le_O
    rw [Real.logb_mul hC_pos.ne' (pow_ne_zero 3 hQ_pos.ne'), Real.logb_pow] at hle1; linarith
  linarith [hc.2.2.2.2.2.2.2]

/-- **Gradient bound at `λ = 0`**: under `HasBoundedHessian f κH` and `0 < M`, if
`(d, 0)` satisfies `IsTRPlusKKT` at `y` with `σ = rbMuHi f M y` and
`r = (1 / √(2 * M)) * ‖∇ f y‖ ^ (1 / 2)`, then `‖∇ f y‖ ≤ 2 * κH ^ 2 / M`. -/
theorem lem_upper_bound_zero_lambda {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {κH M : ℝ} (hκH : HasBoundedHessian f κH) (hM : 0 < M)
    {y d : EuclideanSpace ℝ (Fin n)} (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) d 0) :
    ‖∇ f y‖ ≤ 2 * κH ^ 2 / M := by
  have hκ := hκH.κH_pos
  by_cases hg : ‖∇ f y‖ = 0
  · rw [hg]; positivity
  · have hg_pos : 0 < ‖∇ f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
    have hstat : gradHessian f y d + (rbMuHi f M y) • d = -∇ f y := by
      simpa [add_apply, smul_apply] using hKKT.stationarity_add
    have htri : ‖∇ f y‖ ≤ ‖gradHessian f y d‖ + rbMuHi f M y * ‖d‖ := by
      have h1 : ‖∇ f y‖ = ‖gradHessian f y d + (rbMuHi f M y) • d‖ := by rw [hstat, norm_neg]
      rw [h1]; exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (rbMuHi_nonneg f M y)])
    have hd_le : ‖d‖ ≤ (1 / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖ := by
      rw [Real.sqrt_eq_rpow ‖∇ f y‖]; exact hKKT.norm_le
    have hmu_d : rbMuHi f M y * ‖d‖ ≤ (1 / 2 : ℝ) * ‖∇ f y‖ := by
      calc rbMuHi f M y * ‖d‖
          ≤ rbMuHi f M y * ((1 / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖) :=
            mul_le_mul_of_nonneg_left hd_le (rbMuHi_nonneg f M y)
        _ = (Real.sqrt (2 * M) / 2 * (1 / Real.sqrt (2 * M))) *
              (Real.sqrt ‖∇ f y‖ * Real.sqrt ‖∇ f y‖) := by rw [rbMuHi_eq_sqrt]; ring
        _ = (1 / 2 : ℝ) * ‖∇ f y‖ := by
            have hs2M : Real.sqrt (2 * M) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            rw [Real.mul_self_sqrt (norm_nonneg _)]; field_simp [hs2M]
    have hHd : ‖gradHessian f y d‖ ≤ κH * ((1 / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖) :=
      ((gradHessian f y).le_opNorm d).trans
        ((mul_le_mul_of_nonneg_right (hκH.opNorm_le y) (norm_nonneg d)).trans
          (mul_le_mul_of_nonneg_left hd_le hκ.le))
    have hhalf : (1 / 2 : ℝ) * ‖∇ f y‖ ≤ (κH / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖ := by
      linarith [show κH * ((1 / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖) =
        (κH / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖ by ring]
    have hsqrt_le : Real.sqrt ‖∇ f y‖ * Real.sqrt ‖∇ f y‖ ≤
        (2 * κH / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖ := by
      rw [Real.mul_self_sqrt (norm_nonneg _)]
      linarith [show 2 * ((κH / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖) =
        (2 * κH / Real.sqrt (2 * M)) * Real.sqrt ‖∇ f y‖ by ring]
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ‖∇ f y‖,
        show (0 : ℝ) ≤ 2 * κH / Real.sqrt (2 * M) by positivity])
      (le_of_mul_le_mul_right hsqrt_le (Real.sqrt_pos.mpr hg_pos))
    rw [Real.sq_sqrt (norm_nonneg _), div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq.trans_eq (by ring)

private lemma rbMuHi_le_of_isTRPlusKKT {f : EuclideanSpace ℝ (Fin n) → ℝ} {κH M : ℝ}
    (hκH : HasBoundedHessian f κH) (hM : 0 < M) {y d : EuclideanSpace ℝ (Fin n)}
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) d 0) :
    rbMuHi f M y ≤ κH := by
  have hgrad_ub := lem_upper_bound_zero_lambda hκH hM hKKT
  have hsq : (rbMuHi f M y) ^ 2 ≤ κH ^ 2 := by
    rw [rbMuHi_sq f hM.le y]
    have h1 := mul_le_mul_of_nonneg_left hgrad_ub (by positivity : 0 ≤ M / 2)
    have h2 : (M / 2 : ℝ) * (2 * κH ^ 2 / M) = κH ^ 2 := by field_simp [hM.ne']
    linarith
  nlinarith [rbMuHi_nonneg f M y, hκH.κH_pos]

/-- **Track 0 early termination**: under `HasLipschitzHessian f M`,
`HasBoundedHessian f κH`, `0 < epsG`, and the `λ = 0` KKT condition at `(y, rbMuHi f M y, r_k)`,
if `track0Cond M κH epsG dPlus` holds then `‖∇ f (y + dPlus)‖ ≤ epsG`. -/
theorem coro_second_et {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    (hf : HasLipschitzHessian f M) (hκH : HasBoundedHessian f κH)
    {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ} (heps : 0 < epsG)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    (ht0 : track0Cond M κH epsG dPlus) : ‖∇ f (y + dPlus)‖ ≤ epsG := by
  have hM := hf.M_pos; have hκ := hκH.κH_pos
  have hupd : (gradHessian f y + rbMuHi f M y •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) dPlus = -∇ f y := by
    simpa using hKKT.stationarity_add
  have hnext := norm_grad_add_le_of_second_order_update hf hupd (rbMuHi_nonneg f M y)
  have hmu_le := rbMuHi_le_of_isTRPlusKKT hκH hM hKKT
  have hd_le_min := (track0Cond_iff M κH epsG dPlus).mp ht0
  have hquad : (M / 2 : ℝ) * ‖dPlus‖ ^ 2 ≤ epsG / 2 := by
    have hsq : ‖dPlus‖ ^ 2 ≤ epsG / M := by
      have := sq_le_sq' (by linarith [norm_nonneg dPlus, Real.sqrt_nonneg (epsG / M)])
        (hd_le_min.trans (min_le_right _ _))
      rwa [Real.sq_sqrt (div_pos heps hM).le] at this
    calc (M / 2 : ℝ) * ‖dPlus‖ ^ 2 ≤ (M / 2 : ℝ) * (epsG / M) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = epsG / 2 := by field_simp [hM.ne']
  have hlin : rbMuHi f M y * ‖dPlus‖ ≤ epsG / 2 := by
    calc rbMuHi f M y * ‖dPlus‖ ≤ κH * (epsG / (2 * κH)) :=
          mul_le_mul hmu_le (hd_le_min.trans (min_le_left _ _)) (norm_nonneg dPlus) hκ.le
      _ = epsG / 2 := by field_simp [hκ.ne']
  linarith

/-- Whenever full `localDetection` triggers early termination (`et = true`), its output point
is an `epsG`-stationary solution (`IsEpsStatSol f epsG res.point`). -/
theorem localDetection_et_true_stat {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    (hf : HasLipschitzHessian f M) (hκH : HasBoundedHessian f κH)
    {y dPlus : EuclideanSpace ℝ (Fin n)} {epsG : ℝ} (heps : 0 < epsG)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0)
    (het : (localDetection f M κH y (rbMuHi f M y) dPlus epsG).et = true) :
    IsEpsStatSol f epsG (localDetection f M κH y (rbMuHi f M y) dPlus epsG).point := by
  classical rw [isEpsStatSol_iff]
  by_cases ht0 : track0Cond M κH epsG dPlus
  · rw [localDetection_of_track0 ht0]; exact coro_second_et hf hκH heps hKKT ht0
  · by_cases ht1 : (localDetectionTrack1 f y epsG).2.1 = true
    · rw [localDetection_of_track1_true ht0 ht1]; exact (localDetectionTrack1_of_true ht1).2.2
    · rw [localDetection_of_track1_false ht0 (Bool.eq_false_iff.mpr ht1)] at het; simp at het

/-- Combined worst-case oracle-call bound for Subroutine 1 (`localDetection`). -/
theorem localDetection_oracleCalls_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : HasLipschitzHessian f M)
    (hκH : HasBoundedHessian f κH) {y dPlus : EuclideanSpace ℝ (Fin n)}
    {epsG : ℝ} (heps : 0 < epsG)
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y)
      ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) dPlus 0) :
    (localDetection f M κH y (rbMuHi f M y) dPlus epsG).oracleCalls ≤
      track1MaxIter f y epsG + (localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG).calls ∧
    ((localDetection f M κH y (rbMuHi f M y) dPlus epsG).oracleCalls : ℝ) <
      max 0 (Real.logb 2 (2 * κH ^ 2 / (M * epsG))) + 1 +
        max 0 (Real.logb 2 (((κH + κH) ^ 3 / (4 * M ^ 3)) *
          max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))) + 1) := by
  classical
  have hM := hf.M_pos; have hκ := hκH.κH_pos
  have hle_sum : (localDetection f M κH y (rbMuHi f M y) dPlus epsG).oracleCalls ≤
      track1MaxIter f y epsG +
        (localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG).calls := by
    by_cases ht0 : track0Cond M κH epsG dPlus
    · rw [localDetection_of_track0 ht0]; exact Nat.zero_le _
    · by_cases ht1 : (localDetectionTrack1 f y epsG).2.1 = true
      · rw [localDetection_of_track1_true ht0 ht1]
        exact (localDetectionTrack1_calls_le f y epsG).trans (Nat.le_add_right _ _)
      · rw [localDetection_of_track1_false ht0 (Bool.eq_false_iff.mpr ht1)]
  have hgrad_ub := lem_upper_bound_zero_lambda hκH hM hKKT
  have hmu_le := rbMuHi_le_of_isTRPlusKKT hκH hM hKKT
  have ht1_lt : (track1MaxIter f y epsG : ℝ) <
      max 0 (Real.logb 2 (2 * κH ^ 2 / (M * epsG))) + 1 := by
    by_cases h1 : ‖∇ f y‖ / epsG ≤ 1
    · have hlog : Real.logb 2 (‖∇ f y‖ / epsG) ≤ 0 := by
        by_cases hz : ‖∇ f y‖ = 0
        · simp [hz]
        · exact Real.logb_nonpos (by norm_num)
            (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) heps).le h1
      rw [track1MaxIter_def, Nat.ceil_eq_zero.mpr hlog, Nat.cast_zero]
      linarith [le_max_left (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / (M * epsG)))]
    · push Not at h1
      have hceil_lt := Nat.ceil_lt_add_one (Real.logb_pos (by norm_num : (1 : ℝ) < 2) h1).le
      have hratio_le : ‖∇ f y‖ / epsG ≤ 2 * κH ^ 2 / (M * epsG) := by
        have := div_le_div_of_nonneg_right hgrad_ub heps.le; rwa [div_div] at this
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (lt_trans zero_lt_one h1) hratio_le
      rw [track1MaxIter_def]
      linarith [le_max_right (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / (M * epsG)))]
  refine ⟨hle_sum, ?_⟩
  by_cases ht0 : track0Cond M κH epsG dPlus
  · rw [localDetection_of_track0 ht0, Nat.cast_zero]
    linarith [le_max_left (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / (M * epsG))),
      le_max_left (0 : ℝ) (Real.logb 2 (((κH + κH) ^ 3 / (4 * M ^ 3)) *
        max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))) + 1)]
  · have ht2_le : ((localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG).calls : ℝ) ≤
        max 0 (Real.logb 2 (((κH + κH) ^ 3 / (4 * M ^ 3)) *
          max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))) + 1) := by
      by_cases hgt : 2 * M < rbMuHi f M y / ‖dPlus‖
      · have hbi := (lem_bound_initial_interval hf_conv hf hκH heps ht0 hKKT hgt le_rfl).2.2.1
        have hmono_B : ((κH + rbMuHi f M y) ^ 3 / (4 * M ^ 3)) *
              max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2)) ≤
            ((κH + κH) ^ 3 / (4 * M ^ 3)) *
              max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2)) := by
          have h0 := rbMuHi_nonneg f M y; gcongr
        have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by have := rbMuHi_nonneg f M y; positivity) hmono_B
        rw [localDetectionTrack2_def]; exact (le_of_lt (by linarith)).trans (le_max_right _ _)
      · have hcalls0 : (localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG).calls = 0 := by
          rw [localDetectionTrack2_def, rbInit_of_le (not_lt.mp hgt), rbRun_of_done _ rfl]
        rw [hcalls0, Nat.cast_zero]; exact le_max_left _ _
    have hcast : ((localDetection f M κH y (rbMuHi f M y) dPlus epsG).oracleCalls : ℝ) ≤
        (track1MaxIter f y epsG : ℝ) +
          ((localDetectionTrack2 f M κH y (rbMuHi f M y) dPlus epsG).calls : ℝ) := by
      exact_mod_cast hle_sum
    exact lt_of_le_of_lt hcast (add_lt_add_of_lt_of_le ht1_lt ht2_le)

end BisectionAndComplexity

end Papers.arxiv_2511_00680
