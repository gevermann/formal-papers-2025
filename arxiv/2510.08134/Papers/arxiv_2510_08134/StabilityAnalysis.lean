module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Linear Stability Analysis of the CS-EBT2 Semi-Implicit Central Scheme

Formalization of the first part of Section 4.2 (Stability Analysis) of S. Sahu, E. Macca, and
R. Samala, *Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
Source Term* (`arXiv:2510.08134`, `manuscript.tex`): the semi-discrete
predictor–corrector ODE method `\eqref{27}`, its linear reduction `\eqref{28}`, complex
amplification factors `csEbt2Amp` and `csEbt2PdeAmp`, stability regions `S_A`, `S_1`, and
`\partial S_1`, $A$/$L$-stability and the exact Figure 1(a) exterior-disk characterization
`{z₂ | 2 ≤ ‖z₂ - 2‖}` at `z₁ = 0` (`\eqref{st_region}`, `\label{(fig:s1)}`), non-inclusion of
`\mathbb{C}^- \times \mathbb{C}^-`, the Phragmén–Lindelöf imaginary-axis maximum modulus lemma,
and the imaginary-axis characterization of `S_1` (`\eqref{S1}`) and `\partial S_1`.

## Main declarations

- **Semi-discrete CS-EBT2 ODE method (`\eqref{27}`, `\eqref{28}`)**: `IsCsEbt2OdePredictor`,
  `IsCsEbt2OdeCorrector`, `IsCsEbt2OdeCorrectorPde`, `linear_csEbt2_predictor_eq`,
  `linear_csEbt2_step_eq_csEbt2Amp`, `csEbt2Amp_of_isCsEbt2Ode_complex`,
  `csEbt2Amp_of_isCsEbt2Ode_real`, `linear_csEbt2Pde_step_eq_csEbt2PdeAmp`,
  `csEbt2PdeAmp_of_isCsEbt2Ode_complex`, `csEbt2PdeAmp_of_isCsEbt2Ode_real`,
  `csEbt2Ode_linear_step_witness_real`, `csEbt2Ode_linear_step_witness_complex`.
- **Amplification factors and stability regions**: `csEbt2Amp`, `csEbt2Amp_zero_left`,
  `csEbt2Amp_zero_right`, `csEbt2Amp_eq_div`, `csEbt2Amp_zero_left_eq_inv_sq`, `csEbt2PdeAmp`,
  `csEbt2PdeAmp_zero_left`, `csEbt2PdeAmp_zero_right`, `stabilityRegionSA`, `stabilityRegionS1`,
  `stabilityBoundaryS1`.
- **$A$/$L$-stability, exact exterior-disk characterization at `z₁ = 0`, and non-inclusion**:
  `re_nonpos_sub_two_ne_zero`, `re_nonpos_denom_ne_zero`, `norm_csEbt2Amp_zero_eq`,
  `norm_csEbt2Amp_zero_le_one_iff`, `norm_csEbt2Amp_zero_lt_one_iff`,
  `mem_stabilityRegionSA_zero_left_iff`, `csEbt2Amp_zero_lt_one_of_re_neg`,
  `norm_csEbt2Amp_zero_imag_lt_one`, `norm_csEbt2Amp_zero_le_one`,
  `isAStableAmplification_csEbt2Amp_zero`, `tendsto_csEbt2Amp_zero_cobounded`,
  `not_lhp_prod_subset_stabilityRegionSA`.
- **Imaginary-axis maximum modulus and characterization of `S_1` (`\eqref{S1}`)**:
  `exists_isMaxOn_imagAxis_of_differentiableOn_lhp`, `norm_amp_num_le`,
  `differentiableOn_csEbt2Amp`, `tendsto_csEbt2Amp_cobounded`,
  `exists_isMaxOn_imagAxis_csEbt2Amp`, `mem_stabilityRegionS1_iff_imagAxis`,
  `stabilityRegionS1_prod_lhp_subset`, `subset_stabilityRegionS1_of_prod_lhp_subset`,
  `prod_lhp_subset_stabilityRegionSA_iff`, `stabilityBoundaryS1_subset_stabilityRegionS1`.

## Source correspondence

- `manuscript.tex` (Section 4.2, Stability Analysis):
  - `\eqref{26}`, `\eqref{27}`: `IsCsEbt2OdePredictor`, `IsCsEbt2OdeCorrector`,
    `IsCsEbt2OdeCorrectorPde`.
  - `\eqref{28}`: `linear_csEbt2_predictor_eq`, `linear_csEbt2_step_eq_csEbt2Amp`,
    `csEbt2Amp_of_isCsEbt2Ode_complex`, `csEbt2Amp_of_isCsEbt2Ode_real`, `csEbt2Amp`,
    `csEbt2PdeAmp`, `linear_csEbt2Pde_step_eq_csEbt2PdeAmp`,
    `csEbt2PdeAmp_of_isCsEbt2Ode_complex`, `csEbt2PdeAmp_of_isCsEbt2Ode_real`,
    `csEbt2Ode_linear_step_witness_real`, `csEbt2Ode_linear_step_witness_complex`,
    `stabilityRegionSA`.
  - `\eqref{st_region}` and Figure 1(a) (`\label{(fig:s1)}`, `stability_region_csEbt2.eps`):
    `csEbt2Amp_zero_left`, `csEbt2Amp_zero_left_eq_inv_sq`, `re_nonpos_sub_two_ne_zero`,
    `re_nonpos_denom_ne_zero`, `norm_csEbt2Amp_zero_eq`, `norm_csEbt2Amp_zero_le_one_iff`,
    `norm_csEbt2Amp_zero_lt_one_iff`, `mem_stabilityRegionSA_zero_left_iff`,
    `csEbt2Amp_zero_lt_one_of_re_neg`, `norm_csEbt2Amp_zero_imag_lt_one`,
    `norm_csEbt2Amp_zero_le_one`, `isAStableAmplification_csEbt2Amp_zero`,
    `tendsto_csEbt2Amp_zero_cobounded`, `not_lhp_prod_subset_stabilityRegionSA`.
  - Imaginary-axis maximum modulus Lemma: `exists_isMaxOn_imagAxis_of_differentiableOn_lhp`,
    `norm_amp_num_le`, `differentiableOn_csEbt2Amp`, `tendsto_csEbt2Amp_cobounded`,
    `exists_isMaxOn_imagAxis_csEbt2Amp`.
  - `\eqref{S1}` and boundary `\partial S_1`: `stabilityRegionS1`, `stabilityBoundaryS1`,
    `mem_stabilityRegionS1_iff_imagAxis`, `stabilityRegionS1_prod_lhp_subset`,
    `subset_stabilityRegionS1_of_prod_lhp_subset`, `prod_lhp_subset_stabilityRegionSA_iff`,
    `stabilityBoundaryS1_subset_stabilityRegionS1`.
-/

public section

namespace Papers.arxiv_2510_08134

open scoped Topology Filter

/-! ### Semi-Discrete CS-EBT2 ODE Method -/

section OdeScheme

section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Predictor step of the semi-discrete CS-EBT2 ODE method for `y' = f y + g y`:
`yHalf = y₀ + (dt / 2) • f y₀ + (dt / 2) • g yHalf`. -/
def IsCsEbt2OdePredictor (f g : E → E) (dt : ℝ) (y₀ yHalf : E) : Prop :=
  yHalf = y₀ + (dt / 2 : ℝ) • f y₀ + (dt / 2 : ℝ) • g yHalf

lemma isCsEbt2OdePredictor_def (f g : E → E) (dt : ℝ) (y₀ yHalf : E) :
    IsCsEbt2OdePredictor f g dt y₀ yHalf =
      (yHalf = y₀ + (dt / 2 : ℝ) • f y₀ + (dt / 2 : ℝ) • g yHalf) := by rfl

@[simp, grind =] lemma isCsEbt2OdePredictor_iff {f g : E → E} {dt : ℝ} {y₀ yHalf : E} :
    IsCsEbt2OdePredictor f g dt y₀ yHalf ↔
      yHalf = y₀ + (dt / 2 : ℝ) • f y₀ + (dt / 2 : ℝ) • g yHalf := by rfl

end Module

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Corrector step of the semi-discrete CS-EBT2 ODE method for `y' = f y + g y`:
`y₁ = y₀ + dt • f yHalf + dt • g y₁ - (dt ^ 2 / 4) • fderiv ℝ g y₀ (g y₁ + f y₀)`. -/
def IsCsEbt2OdeCorrector (f g : E → E) (dt : ℝ) (y₀ yHalf y₁ : E) : Prop :=
  y₁ = y₀ + dt • f yHalf + dt • g y₁ - (dt ^ 2 / 4 : ℝ) • fderiv ℝ g y₀ (g y₁ + f y₀)

lemma isCsEbt2OdeCorrector_def (f g : E → E) (dt : ℝ) (y₀ yHalf y₁ : E) :
    IsCsEbt2OdeCorrector f g dt y₀ yHalf y₁ =
      (y₁ = y₀ + dt • f yHalf + dt • g y₁ -
        (dt ^ 2 / 4 : ℝ) • fderiv ℝ g y₀ (g y₁ + f y₀)) := by rfl

@[simp, grind =] lemma isCsEbt2OdeCorrector_iff {f g : E → E} {dt : ℝ} {y₀ yHalf y₁ : E} :
    IsCsEbt2OdeCorrector f g dt y₀ yHalf y₁ ↔
      y₁ = y₀ + dt • f yHalf + dt • g y₁ -
        (dt ^ 2 / 4 : ℝ) • fderiv ℝ g y₀ (g y₁ + f y₀) := by rfl

/-- Spatially-constant PDE specialization of the CS-EBT2 corrector step (`dt ^ 2 / 2`):
`y₁ = y₀ + dt • f yHalf + dt • g y₁ - (dt ^ 2 / 2) • fderiv ℝ g y₀ (g y₁ + f y₀)`. -/
def IsCsEbt2OdeCorrectorPde (f g : E → E) (dt : ℝ) (y₀ yHalf y₁ : E) : Prop :=
  y₁ = y₀ + dt • f yHalf + dt • g y₁ - (dt ^ 2 / 2 : ℝ) • fderiv ℝ g y₀ (g y₁ + f y₀)

lemma isCsEbt2OdeCorrectorPde_def (f g : E → E) (dt : ℝ) (y₀ yHalf y₁ : E) :
    IsCsEbt2OdeCorrectorPde f g dt y₀ yHalf y₁ =
      (y₁ = y₀ + dt • f yHalf + dt • g y₁ -
        (dt ^ 2 / 2 : ℝ) • fderiv ℝ g y₀ (g y₁ + f y₀)) := by rfl

@[simp, grind =] lemma isCsEbt2OdeCorrectorPde_iff {f g : E → E} {dt : ℝ} {y₀ yHalf y₁ : E} :
    IsCsEbt2OdeCorrectorPde f g dt y₀ yHalf y₁ ↔
      y₁ = y₀ + dt • f yHalf + dt • g y₁ -
        (dt ^ 2 / 2 : ℝ) • fderiv ℝ g y₀ (g y₁ + f y₀) := by rfl

end Normed

end OdeScheme

/-! ### Amplification Factors and Stability Regions -/

section Amplification

/-- Two-parameter complex linear stability amplification function of the CS-EBT2 ODE method:
`Φ(z₁, z₂) = (1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 4) * (1 - z₂ + z₂ ^ 2 / 4)⁻¹`. -/
noncomputable def csEbt2Amp (z₁ z₂ : ℂ) : ℂ :=
  (1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 4) * (1 - z₂ + z₂ ^ 2 / 4)⁻¹

lemma csEbt2Amp_def (z₁ z₂ : ℂ) :
    csEbt2Amp z₁ z₂ =
      (1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 4) * (1 - z₂ + z₂ ^ 2 / 4)⁻¹ := by rfl

/-- Specialization of `csEbt2Amp` to the purely stiff source axis `z₁ = 0`. -/
@[simp, grind =] lemma csEbt2Amp_zero_left (z₂ : ℂ) :
    csEbt2Amp 0 z₂ = (1 - z₂ + z₂ ^ 2 / 4)⁻¹ := by rw [csEbt2Amp_def]; simp

/-- Specialization of `csEbt2Amp` to the explicit axis `z₂ = 0`. -/
@[simp, grind =] lemma csEbt2Amp_zero_right (z₁ : ℂ) :
    csEbt2Amp z₁ 0 = 1 + z₁ + z₁ ^ 2 / 2 := by rw [csEbt2Amp_def]; ring

/-- Factored algebraic form of `csEbt2Amp` away from the pole `z₂ = 2`. -/
theorem csEbt2Amp_eq_div {z₁ z₂ : ℂ} (hz₂ : z₂ ≠ 2) :
    csEbt2Amp z₁ z₂ =
      (4 * (2 - z₂) + 4 * z₁ * (2 + z₁) - z₁ * z₂ * (2 - z₂)) / (2 - z₂) ^ 3 := by
  have hsub : (2 - z₂ : ℂ) ≠ 0 := sub_ne_zero.mpr hz₂.symm
  have hden : (1 - z₂ + z₂ ^ 2 / 4 : ℂ) = (2 - z₂) ^ 2 / 4 := by ring
  rw [csEbt2Amp_def, hden]; field_simp [hsub]

/-- Factored expression `((1 - z₂ / 2) ^ 2)⁻¹` for `csEbt2Amp 0 z₂`. -/
theorem csEbt2Amp_zero_left_eq_inv_sq (z₂ : ℂ) :
    csEbt2Amp 0 z₂ = ((1 - z₂ / 2) ^ 2)⁻¹ := by rw [csEbt2Amp_zero_left]; congr 1; ring

/-- Spatially-constant PDE-consistent (`Δt^2 / 2`) amplification function:
`Φ_pde(z₁, z₂) = (1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 2) * (1 - z₂ + z₂ ^ 2 / 2)⁻¹`. -/
noncomputable def csEbt2PdeAmp (z₁ z₂ : ℂ) : ℂ :=
  (1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 2) * (1 - z₂ + z₂ ^ 2 / 2)⁻¹

lemma csEbt2PdeAmp_def (z₁ z₂ : ℂ) :
    csEbt2PdeAmp z₁ z₂ =
      (1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 2) * (1 - z₂ + z₂ ^ 2 / 2)⁻¹ := by rfl

/-- Specialization of `csEbt2PdeAmp` to `z₁ = 0`. -/
@[simp, grind =] lemma csEbt2PdeAmp_zero_left (z₂ : ℂ) :
    csEbt2PdeAmp 0 z₂ = (1 - z₂ + z₂ ^ 2 / 2)⁻¹ := by rw [csEbt2PdeAmp_def]; simp

/-- Specialization of `csEbt2PdeAmp` to `z₂ = 0`. -/
@[simp, grind =] lemma csEbt2PdeAmp_zero_right (z₁ : ℂ) :
    csEbt2PdeAmp z₁ 0 = 1 + z₁ + z₁ ^ 2 / 2 := by rw [csEbt2PdeAmp_def]; ring

/-- Two-parameter absolute stability region `S_A` of the CS-EBT2 ODE method, excluding the
pole `z₂ = 2`. -/
def stabilityRegionSA : Set (ℂ × ℂ) := {p | p.2 ≠ 2 ∧ ‖csEbt2Amp p.1 p.2‖ ≤ 1}

lemma stabilityRegionSA_def :
    stabilityRegionSA = {p : ℂ × ℂ | p.2 ≠ 2 ∧ ‖csEbt2Amp p.1 p.2‖ ≤ 1} := by rfl

@[simp, grind =] lemma mem_stabilityRegionSA_iff {p : ℂ × ℂ} :
    p ∈ stabilityRegionSA ↔ p.2 ≠ 2 ∧ ‖csEbt2Amp p.1 p.2‖ ≤ 1 := by rfl

/-- Maximal explicit stability domain `S₁` compatible with the entire closed left half-plane
`ℂ⁻` in the stiff parameter `z₂`. -/
def stabilityRegionS1 : Set ℂ := {z₁ | ∀ z₂ : ℂ, z₂.re ≤ 0 → ‖csEbt2Amp z₁ z₂‖ ≤ 1}

lemma stabilityRegionS1_def :
    stabilityRegionS1 = {z₁ : ℂ | ∀ z₂ : ℂ, z₂.re ≤ 0 → ‖csEbt2Amp z₁ z₂‖ ≤ 1} := by rfl

@[simp, grind =] lemma mem_stabilityRegionS1_iff {z₁ : ℂ} :
    z₁ ∈ stabilityRegionS1 ↔ ∀ z₂ : ℂ, z₂.re ≤ 0 → ‖csEbt2Amp z₁ z₂‖ ≤ 1 := by rfl

/-- Boundary `∂S₁` defined by unit maximum modulus along the imaginary axis `z₂ = i y`. -/
def stabilityBoundaryS1 : Set ℂ :=
  {z₁ | (∀ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ ≤ 1) ∧
    ∃ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ = 1}

lemma stabilityBoundaryS1_def :
    stabilityBoundaryS1 =
      {z₁ : ℂ | (∀ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ ≤ 1) ∧
        ∃ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ = 1} := by rfl

@[simp, grind =] lemma mem_stabilityBoundaryS1_iff {z₁ : ℂ} :
    z₁ ∈ stabilityBoundaryS1 ↔
      (∀ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ ≤ 1) ∧
        ∃ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ = 1 := by rfl

end Amplification

/-! ### Linear Test ODE Reduction -/

section LinearTestReduction

private lemma fderiv_real_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (lam y₀ v : 𝕜) : fderiv ℝ (fun y : 𝕜 ↦ lam * y) y₀ v = lam * v := by
  have hf : HasFDerivAt (fun y : 𝕜 ↦ lam * y) (ContinuousLinearMap.mul ℝ 𝕜 lam) y₀ :=
    (ContinuousLinearMap.mul ℝ 𝕜 lam).hasFDerivAt
  simpa using DFunLike.congr_fun hf.fderiv v

/-- Closed form for the complex linear CS-EBT2 predictor step when `lam₂ * dt ≠ 2`. -/
theorem linear_csEbt2_predictor_eq {lam₁ lam₂ dt y₀ yHalf : ℂ}
    (hp : yHalf = y₀ + (dt / 2) * (lam₁ * y₀) + (dt / 2) * (lam₂ * yHalf))
    (hz₂ : lam₂ * dt ≠ 2) :
    yHalf = ((2 + lam₁ * dt) / (2 - lam₂ * dt)) * y₀ := by
  have hsub : (2 - lam₂ * dt : ℂ) ≠ 0 := sub_ne_zero.mpr hz₂.symm
  have hmul : (2 - lam₂ * dt) * yHalf = (2 + lam₁ * dt) * y₀ := calc
    (2 - lam₂ * dt) * yHalf = 2 * (yHalf - (dt / 2) * (lam₂ * yHalf)) := by ring
    _ = 2 * (y₀ + (dt / 2) * (lam₁ * y₀)) := by congr 1; nth_rw 1 [hp]; ring
    _ = (2 + lam₁ * dt) * y₀ := by ring
  calc
    yHalf = ((2 - lam₂ * dt) * yHalf) / (2 - lam₂ * dt) := (mul_div_cancel_left₀ yHalf hsub).symm
    _ = ((2 + lam₁ * dt) * y₀) / (2 - lam₂ * dt) := by rw [hmul]
    _ = ((2 + lam₁ * dt) / (2 - lam₂ * dt)) * y₀ := by ring

/-- Algebraic reduction helper for linear test ODEs with parameter `c` (`1 / 4` or `1 / 2`). -/
private lemma linear_csEbt2_gen_eq {c lam₁ lam₂ dt y₀ yHalf y₁ : ℂ}
    (hp : yHalf = y₀ + (dt / 2) * (lam₁ * y₀) + (dt / 2) * (lam₂ * yHalf))
    (hc : y₁ = y₀ + dt * (lam₁ * yHalf) + dt * (lam₂ * y₁) -
      (dt ^ 2 * c) * lam₂ * (lam₂ * y₁ + lam₁ * y₀))
    (hz₂ : lam₂ * dt ≠ 2)
    (hden : 1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c ≠ 0) :
    y₁ = (1 + (lam₁ * dt) * ((2 + lam₁ * dt) / (2 - lam₂ * dt)) -
      (lam₁ * dt) * (lam₂ * dt) * c) * (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c)⁻¹ * y₀ := by
  have hyHalf := linear_csEbt2_predictor_eq hp hz₂
  have hmul : (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c) * y₁ =
      (1 + (lam₁ * dt) * ((2 + lam₁ * dt) / (2 - lam₂ * dt)) -
        (lam₁ * dt) * (lam₂ * dt) * c) * y₀ := calc
    (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c) * y₁
        = y₁ - dt * (lam₂ * y₁) + (dt ^ 2 * c) * lam₂ * (lam₂ * y₁) := by ring
    _ = y₀ + dt * (lam₁ * yHalf) - (dt ^ 2 * c) * lam₂ * (lam₁ * y₀) := by nth_rw 1 [hc]; ring
    _ = y₀ + dt * (lam₁ * (((2 + lam₁ * dt) / (2 - lam₂ * dt)) * y₀)) -
          (dt ^ 2 * c) * lam₂ * (lam₁ * y₀) := by rw [hyHalf]
    _ = (1 + (lam₁ * dt) * ((2 + lam₁ * dt) / (2 - lam₂ * dt)) -
          (lam₁ * dt) * (lam₂ * dt) * c) * y₀ := by ring
  calc
    y₁ = (y₁ * (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c)) *
          (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c)⁻¹ := (mul_inv_cancel_right₀ hden y₁).symm
    _ = ((1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c) * y₁) *
          (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c)⁻¹ := by ring
    _ = (1 + (lam₁ * dt) * ((2 + lam₁ * dt) / (2 - lam₂ * dt)) -
          (lam₁ * dt) * (lam₂ * dt) * c) * (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * c)⁻¹ * y₀ := by
          rw [hmul]; ring

/-- Reduction of the complex linear test ODE to the amplification factor
`csEbt2Amp (lam₁ * dt) (lam₂ * dt)` when `lam₂ * dt ≠ 2`. -/
theorem linear_csEbt2_step_eq_csEbt2Amp {lam₁ lam₂ dt y₀ yHalf y₁ : ℂ}
    (hp : yHalf = y₀ + (dt / 2) * (lam₁ * y₀) + (dt / 2) * (lam₂ * yHalf))
    (hc : y₁ = y₀ + dt * (lam₁ * yHalf) + dt * (lam₂ * y₁) -
      (dt ^ 2 / 4) * lam₂ * (lam₂ * y₁ + lam₁ * y₀))
    (hz₂ : lam₂ * dt ≠ 2) :
    y₁ = csEbt2Amp (lam₁ * dt) (lam₂ * dt) * y₀ := by
  have hden : (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * (1 / 4 : ℂ) : ℂ) ≠ 0 := by
    have hfac : (1 - lam₂ * dt + (lam₂ * dt) ^ 2 * (1 / 4 : ℂ) : ℂ) =
        (2 - lam₂ * dt) ^ 2 / 4 := by ring
    rw [hfac]
    exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz₂.symm)) (by norm_num)
  simpa [csEbt2Amp_def, div_eq_mul_inv] using
    linear_csEbt2_gen_eq (c := (1 / 4 : ℂ)) hp (by simpa [div_eq_mul_inv] using hc) hz₂ hden

/-- Bridge from `IsCsEbt2OdePredictor` / `IsCsEbt2OdeCorrector` on `E = ℂ` (real time step `dt`)
to `csEbt2Amp`. -/
theorem csEbt2Amp_of_isCsEbt2Ode_complex {lam₁ lam₂ : ℂ} {dt : ℝ} {y₀ yHalf y₁ : ℂ}
    (hp : IsCsEbt2OdePredictor (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf)
    (hc : IsCsEbt2OdeCorrector (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf y₁)
    (hz₂ : lam₂ * (dt : ℂ) ≠ 2) :
    y₁ = csEbt2Amp (lam₁ * dt) (lam₂ * dt) * y₀ := by
  rw [isCsEbt2OdePredictor_iff] at hp; rw [isCsEbt2OdeCorrector_iff, fderiv_real_mul] at hc
  refine linear_csEbt2_step_eq_csEbt2Amp (dt := (dt : ℂ)) (yHalf := yHalf) ?_ ?_ hz₂
  · simpa [Complex.real_smul] using hp
  · simpa [Complex.real_smul, mul_assoc] using hc

/-- Bridge from real-scalar `IsCsEbt2OdePredictor` / `IsCsEbt2OdeCorrector` to `csEbt2Amp`. -/
theorem csEbt2Amp_of_isCsEbt2Ode_real {lam₁ lam₂ dt y₀ yHalf y₁ : ℝ}
    (hp : IsCsEbt2OdePredictor (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf)
    (hc : IsCsEbt2OdeCorrector (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf y₁)
    (hz₂ : lam₂ * dt ≠ 2) :
    (y₁ : ℂ) = csEbt2Amp ((lam₁ * dt : ℝ) : ℂ) ((lam₂ * dt : ℝ) : ℂ) * (y₀ : ℂ) := by
  rw [isCsEbt2OdePredictor_iff, smul_eq_mul, smul_eq_mul] at hp
  rw [isCsEbt2OdeCorrector_iff, fderiv_real_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hc
  have hc' : y₁ = y₀ + dt * (lam₁ * yHalf) + dt * (lam₂ * y₁) -
      (dt ^ 2 / 4) * lam₂ * (lam₂ * y₁ + lam₁ * y₀) := by linarith
  simpa [Complex.ofReal_mul] using linear_csEbt2_step_eq_csEbt2Amp
    (yHalf := (yHalf : ℂ)) (by exact_mod_cast hp) (by exact_mod_cast hc') (by exact_mod_cast hz₂)

/-- Reduction of the complex linear test ODE with PDE-consistent (`Δt^2 / 2`) corrector
to `csEbt2PdeAmp`. -/
theorem linear_csEbt2Pde_step_eq_csEbt2PdeAmp {lam₁ lam₂ dt y₀ yHalf y₁ : ℂ}
    (hp : yHalf = y₀ + (dt / 2) * (lam₁ * y₀) + (dt / 2) * (lam₂ * yHalf))
    (hc : y₁ = y₀ + dt * (lam₁ * yHalf) + dt * (lam₂ * y₁) -
      (dt ^ 2 / 2) * lam₂ * (lam₂ * y₁ + lam₁ * y₀))
    (hz₂ : lam₂ * dt ≠ 2) (hden : 1 - lam₂ * dt + (lam₂ * dt) ^ 2 / 2 ≠ 0) :
    y₁ = csEbt2PdeAmp (lam₁ * dt) (lam₂ * dt) * y₀ := by
  simpa [csEbt2PdeAmp_def, div_eq_mul_inv] using linear_csEbt2_gen_eq (c := (1 / 2 : ℂ)) hp
    (by simpa [div_eq_mul_inv] using hc) hz₂ (by simpa [div_eq_mul_inv] using hden)

/-- Bridge from `IsCsEbt2OdePredictor` / `IsCsEbt2OdeCorrectorPde` on `E = ℂ` to
`csEbt2PdeAmp`. -/
theorem csEbt2PdeAmp_of_isCsEbt2Ode_complex {lam₁ lam₂ : ℂ} {dt : ℝ} {y₀ yHalf y₁ : ℂ}
    (hp : IsCsEbt2OdePredictor (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf)
    (hc : IsCsEbt2OdeCorrectorPde (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf y₁)
    (hz₂ : lam₂ * (dt : ℂ) ≠ 2)
    (hden : 1 - lam₂ * (dt : ℂ) + (lam₂ * (dt : ℂ)) ^ 2 / 2 ≠ 0) :
    y₁ = csEbt2PdeAmp (lam₁ * dt) (lam₂ * dt) * y₀ := by
  rw [isCsEbt2OdePredictor_iff] at hp; rw [isCsEbt2OdeCorrectorPde_iff, fderiv_real_mul] at hc
  refine linear_csEbt2Pde_step_eq_csEbt2PdeAmp (dt := (dt : ℂ)) (yHalf := yHalf) ?_ ?_ hz₂ hden
  · simpa [Complex.real_smul] using hp
  · simpa [Complex.real_smul, mul_assoc] using hc

/-- Bridge from real-scalar `IsCsEbt2OdePredictor` / `IsCsEbt2OdeCorrectorPde` to
`csEbt2PdeAmp`. -/
theorem csEbt2PdeAmp_of_isCsEbt2Ode_real {lam₁ lam₂ dt y₀ yHalf y₁ : ℝ}
    (hp : IsCsEbt2OdePredictor (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf)
    (hc : IsCsEbt2OdeCorrectorPde (fun y ↦ lam₁ * y) (fun y ↦ lam₂ * y) dt y₀ yHalf y₁)
    (hz₂ : lam₂ * dt ≠ 2) (hden : 1 - lam₂ * dt + (lam₂ * dt) ^ 2 / 2 ≠ 0) :
    (y₁ : ℂ) = csEbt2PdeAmp ((lam₁ * dt : ℝ) : ℂ) ((lam₂ * dt : ℝ) : ℂ) * (y₀ : ℂ) := by
  rw [isCsEbt2OdePredictor_iff, smul_eq_mul, smul_eq_mul] at hp
  rw [isCsEbt2OdeCorrectorPde_iff, fderiv_real_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hc
  have hc' : y₁ = y₀ + dt * (lam₁ * yHalf) + dt * (lam₂ * y₁) -
      (dt ^ 2 / 2) * lam₂ * (lam₂ * y₁ + lam₁ * y₀) := by linarith
  simpa [Complex.ofReal_mul] using linear_csEbt2Pde_step_eq_csEbt2PdeAmp
    (yHalf := (yHalf : ℂ)) (by exact_mod_cast hp) (by exact_mod_cast hc')
    (by exact_mod_cast hz₂) (by exact_mod_cast hden)

/-- Unconditional non-degenerate real-scalar joint-hypothesis witness for `IsCsEbt2OdePredictor`,
`IsCsEbt2OdeCorrector`, and `IsCsEbt2OdeCorrectorPde` on the coupled linear test ODE
`y' = (-1) * y + (-2) * y` with `dt = 1`, `y₀ = 1`, `yHalf = 1 / 4`, `y₁ = 1 / 16`, and
`y₁Pde = -1 / 20`. -/
theorem csEbt2Ode_linear_step_witness_real :
    IsCsEbt2OdePredictor (fun y : ℝ ↦ (-1 : ℝ) * y) (fun y : ℝ ↦ (-2 : ℝ) * y) 1 1 (1 / 4) ∧
      IsCsEbt2OdeCorrector (fun y : ℝ ↦ (-1 : ℝ) * y) (fun y : ℝ ↦ (-2 : ℝ) * y)
        1 1 (1 / 4) (1 / 16) ∧
      IsCsEbt2OdeCorrectorPde (fun y : ℝ ↦ (-1 : ℝ) * y) (fun y : ℝ ↦ (-2 : ℝ) * y)
        1 1 (1 / 4) (-1 / 20) ∧
      (-2 : ℝ) * 1 ≠ 2 ∧ 1 - (-2 : ℝ) * 1 + ((-2 : ℝ) * 1) ^ 2 / 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [isCsEbt2OdePredictor_iff]; norm_num
  · rw [isCsEbt2OdeCorrector_iff, fderiv_real_mul]; norm_num
  · rw [isCsEbt2OdeCorrectorPde_iff, fderiv_real_mul]; norm_num

/-- Unconditional non-degenerate complex-scalar joint-hypothesis witness for
`IsCsEbt2OdePredictor`, `IsCsEbt2OdeCorrector`, and `IsCsEbt2OdeCorrectorPde` on the coupled
linear test ODE `y' = (-1) * y + (-2) * y` with `dt = 1`, `y₀ = 1`, `yHalf = 1 / 4`,
`y₁ = 1 / 16`, and `y₁Pde = -1 / 20`. -/
theorem csEbt2Ode_linear_step_witness_complex :
    IsCsEbt2OdePredictor (fun y : ℂ ↦ (-1 : ℂ) * y) (fun y : ℂ ↦ (-2 : ℂ) * y) 1 1 (1 / 4) ∧
      IsCsEbt2OdeCorrector (fun y : ℂ ↦ (-1 : ℂ) * y) (fun y : ℂ ↦ (-2 : ℂ) * y)
        1 1 (1 / 4) (1 / 16) ∧
      IsCsEbt2OdeCorrectorPde (fun y : ℂ ↦ (-1 : ℂ) * y) (fun y : ℂ ↦ (-2 : ℂ) * y)
        1 1 (1 / 4) (-1 / 20) ∧
      (-2 : ℂ) * (1 : ℝ) ≠ 2 ∧ 1 - (-2 : ℂ) * (1 : ℝ) + ((-2 : ℂ) * (1 : ℝ)) ^ 2 / 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [isCsEbt2OdePredictor_iff, Complex.real_smul, Complex.real_smul]; norm_num
  · rw [isCsEbt2OdeCorrector_iff, fderiv_real_mul, Complex.real_smul, Complex.real_smul,
      Complex.real_smul]; norm_num
  · rw [isCsEbt2OdeCorrectorPde_iff, fderiv_real_mul, Complex.real_smul, Complex.real_smul,
      Complex.real_smul]; norm_num

end LinearTestReduction

/-! ### $A$-Stability, $L$-Stability, and Exterior-Disk Characterization at `z₁ = 0` -/

section StiffAxisStability

/-- No point in the closed left half-plane `z₂.re ≤ 0` equals the pole `2`. -/
theorem re_nonpos_sub_two_ne_zero {z₂ : ℂ} (hz₂ : z₂.re ≤ 0) : z₂ ≠ 2 := by
  intro h; rw [h] at hz₂; norm_num at hz₂

/-- For `z₂.re ≤ 0`, `1 ≤ ‖1 - z₂ / 2‖`. -/
private lemma one_le_norm_one_sub_half {z₂ : ℂ} (hz₂ : z₂.re ≤ 0) : 1 ≤ ‖1 - z₂ / 2‖ := by
  have hre : (1 : ℝ) ≤ (1 - z₂ / 2).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  exact hre.trans (Complex.re_le_norm _)

/-- The denominator `1 - z₂ + z₂ ^ 2 / 4` is nonzero on the closed left half-plane `z₂.re ≤ 0`. -/
theorem re_nonpos_denom_ne_zero {z₂ : ℂ} (hz₂ : z₂.re ≤ 0) :
    1 - z₂ + z₂ ^ 2 / 4 ≠ 0 := by
  have hfac : (1 - z₂ + z₂ ^ 2 / 4 : ℂ) = (1 - z₂ / 2) ^ 2 := by ring
  rw [hfac]
  exact pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le one_pos (one_le_norm_one_sub_half hz₂)))

/-- Exact modulus formula `‖csEbt2Amp 0 z₂‖ = 4 / ‖z₂ - 2‖ ^ 2`. -/
theorem norm_csEbt2Amp_zero_eq (z₂ : ℂ) :
    ‖csEbt2Amp 0 z₂‖ = 4 / ‖z₂ - 2‖ ^ 2 := by
  have hsub : (1 - z₂ / 2 : ℂ) = -((z₂ - 2) / 2) := by ring
  have hsq : (‖z₂ - 2‖ / 2) ^ 2 = ‖z₂ - 2‖ ^ 2 / 4 := by ring
  rw [csEbt2Amp_zero_left_eq_inv_sq, norm_inv, norm_pow, hsub, norm_neg, norm_div,
    Complex.norm_ofNat, hsq, inv_div]

/-- Exact Figure 1(a) exterior-disk stability characterization at `z₁ = 0`: away from the pole
`z₂ = 2`, `‖csEbt2Amp 0 z₂‖ ≤ 1 ↔ 2 ≤ ‖z₂ - 2‖`. -/
theorem norm_csEbt2Amp_zero_le_one_iff {z₂ : ℂ} (hz₂ : z₂ ≠ 2) :
    ‖csEbt2Amp 0 z₂‖ ≤ 1 ↔ 2 ≤ ‖z₂ - 2‖ := by
  have hpos : 0 < ‖z₂ - 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₂)
  rw [norm_csEbt2Amp_zero_eq, div_le_one (sq_pos_of_pos hpos),
    show (4 : ℝ) = 2 ^ 2 by norm_num, sq_le_sq,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos]

/-- Strict exterior-disk damping characterization at `z₁ = 0`: away from the pole `z₂ = 2`,
`‖csEbt2Amp 0 z₂‖ < 1 ↔ 2 < ‖z₂ - 2‖`. -/
theorem norm_csEbt2Amp_zero_lt_one_iff {z₂ : ℂ} (hz₂ : z₂ ≠ 2) :
    ‖csEbt2Amp 0 z₂‖ < 1 ↔ 2 < ‖z₂ - 2‖ := by
  have hpos : 0 < ‖z₂ - 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₂)
  rw [norm_csEbt2Amp_zero_eq, div_lt_one (sq_pos_of_pos hpos),
    show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos]

/-- Exact Figure 1(a) characterization of the `z₁ = 0` slice of `stabilityRegionSA`:
`((0 : ℂ), z₂) ∈ stabilityRegionSA ↔ 2 ≤ ‖z₂ - 2‖` for all `z₂ : ℂ`. -/
theorem mem_stabilityRegionSA_zero_left_iff (z₂ : ℂ) :
    ((0 : ℂ), z₂) ∈ stabilityRegionSA ↔ 2 ≤ ‖z₂ - 2‖ := by
  rw [mem_stabilityRegionSA_iff]
  constructor
  · rintro ⟨hz₂, hle⟩
    exact (norm_csEbt2Amp_zero_le_one_iff hz₂).mp hle
  · intro hle
    have hz₂ : z₂ ≠ 2 := by
      intro h
      rw [h, sub_self, norm_zero] at hle
      norm_num at hle
    exact ⟨hz₂, (norm_csEbt2Amp_zero_le_one_iff hz₂).mpr hle⟩

/-- Strict damping in the open left half-plane along `z₁ = 0`: if `z₂.re < 0`, then
`‖csEbt2Amp 0 z₂‖ < 1`. -/
theorem csEbt2Amp_zero_lt_one_of_re_neg {z₂ : ℂ} (hz₂ : z₂.re < 0) :
    ‖csEbt2Amp 0 z₂‖ < 1 := by
  have hz₂_ne : z₂ ≠ 2 := re_nonpos_sub_two_ne_zero hz₂.le
  refine (norm_csEbt2Amp_zero_lt_one_iff hz₂_ne).mpr ?_
  have hre : (2 : ℝ) < (2 - z₂).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  calc
    (2 : ℝ) < (2 - z₂).re := hre
    _ ≤ ‖2 - z₂‖ := Complex.re_le_norm _
    _ = ‖z₂ - 2‖ := norm_sub_rev 2 z₂

/-- Along the nonzero imaginary axis (`y ≠ 0`), `csEbt2Amp 0 (y * I)` has strict contraction
`‖csEbt2Amp 0 (y * I)‖ < 1`. -/
theorem norm_csEbt2Amp_zero_imag_lt_one {y : ℝ} (hy : y ≠ 0) :
    ‖csEbt2Amp 0 (y * Complex.I)‖ < 1 := by
  have hz₂_ne : (y : ℂ) * Complex.I ≠ 2 := re_nonpos_sub_two_ne_zero (by simp)
  refine (norm_csEbt2Amp_zero_lt_one_iff hz₂_ne).mpr ?_
  have hnorm_sq : ‖(y : ℂ) * Complex.I - 2‖ ^ 2 = 4 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq : (2 : ℝ) ^ 2 < ‖(y : ℂ) * Complex.I - 2‖ ^ 2 := by
    rw [hnorm_sq]; linarith [sq_pos_iff.mpr hy]
  rwa [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (norm_nonneg _)] at hsq

/-- Along `z₁ = 0`, the amplification factor satisfies `‖Φ(0, z₂)‖ ≤ 1` on the closed left
half-plane `z₂.re ≤ 0`. -/
theorem norm_csEbt2Amp_zero_le_one : ∀ z₂ : ℂ, z₂.re ≤ 0 → ‖csEbt2Amp 0 z₂‖ ≤ 1 := by
  intro z₂ hz₂
  rw [csEbt2Amp_zero_left_eq_inv_sq, norm_inv, norm_pow]
  have h1 : 1 ≤ ‖1 - z₂ / 2‖ := one_le_norm_one_sub_half hz₂
  exact inv_le_one_of_one_le₀ (by nlinarith)

/-- `csEbt2Amp 0` is an $A$-stable amplification function in the sense of
`Dahlquist.IsAStableAmplification`. -/
theorem isAStableAmplification_csEbt2Amp_zero :
    Dahlquist.IsAStableAmplification (csEbt2Amp 0) :=
  Dahlquist.isAStableAmplification_iff.mpr norm_csEbt2Amp_zero_le_one

/-- `csEbt2Amp 0` vanishes at infinity (`L`-stability along the stiff axis `z₁ = 0`). -/
theorem tendsto_csEbt2Amp_zero_cobounded :
    Filter.Tendsto (csEbt2Amp 0) (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Filter.Tendsto (fun z₂ : ℂ ↦ 16 / ‖z₂‖ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    have hinv : Filter.Tendsto (fun z₂ : ℂ ↦ ‖z₂‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
    simpa [sq, div_eq_mul_inv, mul_inv] using tendsto_const_nhds.mul (hinv.mul hinv)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_cobounded_le_norm 4] with z₂ (hz₂ : 4 ≤ ‖z₂‖)
  rw [csEbt2Amp_zero_left_eq_inv_sq, norm_inv, norm_pow]
  have h := norm_sub_norm_le (z₂ / 2) (1 : ℂ)
  rw [norm_sub_rev (z₂ / 2) (1 : ℂ), norm_div, Complex.norm_ofNat, norm_one] at h
  have hhalf : ‖z₂‖ / 4 ≤ ‖1 - z₂ / 2‖ := by linarith
  have hpos : 0 < ‖z₂‖ / 4 := by linarith
  calc
    (‖1 - z₂ / 2‖ ^ 2)⁻¹ ≤ ((‖z₂‖ / 4) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hpos) (by nlinarith)
    _ = 16 / ‖z₂‖ ^ 2 := by ring

/-- The product of left half-planes `ℂ⁻ ×ˢ ℂ⁻` is not contained in `stabilityRegionSA`, witnessed
explicitly by `(-3, 0)`. -/
theorem not_lhp_prod_subset_stabilityRegionSA :
    ¬ ({z : ℂ | z.re ≤ 0} ×ˢ {z : ℂ | z.re ≤ 0} ⊆ stabilityRegionSA) := by
  intro hsub
  have hmem : ((-3 : ℂ), (0 : ℂ)) ∈ {z : ℂ | z.re ≤ 0} ×ˢ {z : ℂ | z.re ≤ 0} := by
    simp only [Set.mem_prod, Set.mem_ofPred_eq, Complex.neg_re, Complex.re_ofNat,
      Complex.zero_re]; norm_num
  have hSA := hsub hmem
  rw [mem_stabilityRegionSA_iff, csEbt2Amp_zero_right] at hSA
  have hval : (1 + (-3 : ℂ) + (-3 : ℂ) ^ 2 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by norm_num
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hSA
  norm_num at hSA

end StiffAxisStability

/-! ### Imaginary-Axis Maximum Modulus Principle and `S₁` Characterization -/

section MaximumModulusS1

/-- Shared Phragmén–Lindelöf reduction on the closed left half-plane for a function `F : ℂ → ℂ`
differentiable on `{z | z.re ≤ 0}` and vanishing at infinity. -/
theorem exists_isMaxOn_imagAxis_of_differentiableOn_lhp {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | z.re ≤ 0})
    (htend : Filter.Tendsto F (Bornology.cobounded ℂ) (𝓝 0)) :
    ∃ y₀ : ℝ, ∀ z₂ : ℂ, z₂.re ≤ 0 → ‖F z₂‖ ≤ ‖F (y₀ * Complex.I)‖ := by
  have hcont_imag : Continuous (fun y : ℝ ↦ ‖F (y * Complex.I)‖) :=
    (hdiff.continuousOn.comp_continuous (Complex.continuous_ofReal.mul continuous_const)
      fun y ↦ by simp).norm
  have htend_imag : Filter.Tendsto (fun y : ℝ ↦ ‖F (y * Complex.I)‖)
      (Filter.cocompact ℝ) (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp htend).comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : (fun y : ℝ ↦ ‖(y : ℂ) * Complex.I‖) = (fun y : ℝ ↦ ‖y‖) := by
      ext y; simp [Real.norm_eq_abs]
    rw [hnorm]; exact tendsto_norm_cocompact_atTop
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, ∀ y : ℝ, ‖F (y * Complex.I)‖ ≤ ‖F (y₀ * Complex.I)‖ := by
    by_cases hzero : ∀ y : ℝ, ‖F (y * Complex.I)‖ = 0
    · exact ⟨0, fun y ↦ by rw [hzero y, hzero 0]⟩
    · push Not at hzero
      obtain ⟨y₁, hy₁_ne⟩ := hzero
      have hy₁_pos : 0 < ‖F (y₁ * Complex.I)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy₁_ne)
      have hev : ∀ᶠ y : ℝ in Filter.cocompact ℝ, ‖F (y * Complex.I)‖ ≤ ‖F (y₁ * Complex.I)‖ :=
        htend_imag.eventually (ge_mem_nhds hy₁_pos)
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup,
        Filter.eventually_atBot, Filter.eventually_atTop] at hev
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hev
      let R : ℝ := max (max (-a) b) |y₁|
      have hy₁_mem : y₁ ∈ Set.Icc (-R) R :=
        Set.mem_Icc.mpr (abs_le.mp (le_max_right (max (-a) b) |y₁|))
      obtain ⟨y₀, _, hy₀_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨y₁, hy₁_mem⟩ hcont_imag.continuousOn
      refine ⟨y₀, fun y ↦ ?_⟩
      by_cases hy : y ∈ Set.Icc (-R) R
      · exact hy₀_max hy
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        have hle_y₁ : ‖F (y * Complex.I)‖ ≤ ‖F (y₁ * Complex.I)‖ := by
          rcases hy with _ | _
          · exact ha y (by linarith [le_max_left (-a) b, le_max_left (max (-a) b) |y₁|])
          · exact hb y (by linarith [le_max_right (-a) b, le_max_left (max (-a) b) |y₁|])
        exact hle_y₁.trans (hy₀_max hy₁_mem)
  refine ⟨y₀, fun z₂ hz₂ ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ F (-w)
  have hmaps_cl : Set.MapsTo Neg.neg {w : ℂ | 0 ≤ w.re} {z : ℂ | z.re ≤ 0} := fun w hw ↦ by
    simpa only [Set.mem_ofPred_eq, Complex.neg_re, neg_nonpos] using hw
  have hdiff_neg : DifferentiableOn ℂ g {w : ℂ | 0 ≤ w.re} :=
    hdiff.comp differentiable_neg.differentiableOn hmaps_cl
  have hcl_sub : closure {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} :=
    (isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.mpr
      fun _ (hw : 0 < _) ↦ le_of_lt hw
  have hd : DiffContOnCl ℂ g {w : ℂ | 0 < w.re} :=
    ⟨hdiff_neg.mono (fun _ (hw : 0 < _) ↦ le_of_lt hw), hdiff_neg.continuousOn.mono hcl_sub⟩
  have hlim_neg : Filter.Tendsto g (Bornology.cobounded ℂ) (𝓝 0) :=
    htend.comp Filter.tendsto_neg_cobounded
  have hexp : ∃ c < (2 : ℝ), ∃ B : ℝ,
      g =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}] fun w ↦ Real.exp (B * ‖w‖ ^ c) :=
    ⟨0, by norm_num, 0, by simpa using (hlim_neg.isBigO_one ℝ).mono inf_le_left⟩
  have hre : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun x : ℝ ↦ ‖g x‖ := by
    have hto : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine Filter.tendsto_atTop_mono (f := fun x : ℝ ↦ x) (fun x ↦ ?_) Filter.tendsto_id
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self x
    exact (hlim_neg.norm.comp hto).isBoundedUnder_le
  have him : ∀ y : ℝ, ‖g (y * Complex.I)‖ ≤ ‖F (y₀ * Complex.I)‖ := fun y ↦ by
    have heq : -((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simpa only [g, heq] using hy₀ (-y)
  have hbound := PhragmenLindelof.right_half_plane_of_bounded_on_real hd hexp hre him
    (show 0 ≤ (-z₂).re by simpa [Complex.neg_re] using hz₂)
  simpa [g] using hbound

/-- Linear-in-`‖z₂‖` numerator bound shared by `csEbt2Amp` and `csEbt2PdeAmp` when
`6 ≤ ‖z₂‖`. -/
theorem norm_amp_num_le {k : ℂ} (z₁ z₂ : ℂ) (hz₂ : 6 ≤ ‖z₂‖) :
    ‖1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / k‖ ≤
      (1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖k‖) * ‖z₂‖ := by
  have hsub2 : 4 ≤ ‖2 - z₂‖ := by
    have h := norm_sub_norm_le z₂ (2 : ℂ)
    rw [norm_sub_rev z₂ (2 : ℂ), Complex.norm_ofNat] at h; linarith
  have hdiv_le : ‖(2 + z₁) / (2 - z₂)‖ ≤ ‖2 + z₁‖ / 4 := by
    rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hsub2
  have h16 : (1 : ℝ) ≤ ‖z₂‖ / 6 := by linarith
  calc
    ‖1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / k‖
        ≤ ‖1 + z₁ * ((2 + z₁) / (2 - z₂))‖ + ‖z₁ * z₂ / k‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖z₁ * ((2 + z₁) / (2 - z₂))‖) + ‖z₁ * z₂ / k‖ := by
          gcongr; exact norm_add_le _ _
    _ = 1 + ‖z₁‖ * ‖(2 + z₁) / (2 - z₂)‖ + ‖z₁‖ * ‖z₂‖ / ‖k‖ := by simp
    _ ≤ 1 + ‖z₁‖ * (‖2 + z₁‖ / 4) + ‖z₁‖ * ‖z₂‖ / ‖k‖ := by gcongr
    _ ≤ ‖z₂‖ / 6 + ‖z₁‖ * (‖2 + z₁‖ / 4) * (‖z₂‖ / 6) + ‖z₁‖ * ‖z₂‖ / ‖k‖ := by
          nlinarith [mul_nonneg (norm_nonneg z₁)
            (div_nonneg (norm_nonneg (2 + z₁)) (by norm_num : (0 : ℝ) ≤ 4))]
    _ = (1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖k‖) * ‖z₂‖ := by ring

/-- For every fixed `z₁ : ℂ`, `csEbt2Amp z₁` is complex-differentiable on `{z₂ | z₂ ≠ 2}`. -/
theorem differentiableOn_csEbt2Amp :
    ∀ z₁ : ℂ, DifferentiableOn ℂ (csEbt2Amp z₁) {z₂ : ℂ | z₂ ≠ 2} := by
  intro z₁
  have hsub : DifferentiableOn ℂ (fun z₂ : ℂ ↦ (2 : ℂ) - z₂) {z₂ : ℂ | z₂ ≠ 2} :=
    (differentiableOn_const 2).sub differentiableOn_id
  have hnum : DifferentiableOn ℂ
      (fun z₂ : ℂ ↦ 1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 4) {z₂ : ℂ | z₂ ≠ 2} :=
    (((differentiableOn_const 1).add ((differentiableOn_const z₁).mul
      ((differentiableOn_const (2 + z₁)).div hsub fun _ hz₂ ↦ sub_ne_zero.mpr hz₂.symm))).sub
      (((differentiableOn_const z₁).mul differentiableOn_id).div_const 4))
  have hden : DifferentiableOn ℂ (fun z₂ : ℂ ↦ (1 - z₂ + z₂ ^ 2 / 4)⁻¹) {z₂ : ℂ | z₂ ≠ 2} := by
    refine DifferentiableOn.inv
      (((differentiableOn_const 1).sub differentiableOn_id).add
        ((differentiableOn_id.pow 2).div_const 4)) fun z₂ hz₂ ↦ ?_
    have hfac : (1 - z₂ + z₂ ^ 2 / 4 : ℂ) = (2 - z₂) ^ 2 / 4 := by ring
    rw [hfac]; exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz₂.symm)) (by norm_num)
  exact (hnum.mul hden).congr fun z₂ _ ↦ csEbt2Amp_def z₁ z₂

/-- For every fixed `z₁ : ℂ`, `csEbt2Amp z₁ z₂ → 0` as `z₂ → ∞`. -/
theorem tendsto_csEbt2Amp_cobounded :
    ∀ z₁ : ℂ, Filter.Tendsto (csEbt2Amp z₁) (Bornology.cobounded ℂ) (𝓝 0) := by
  intro z₁
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Filter.Tendsto
      (fun z₂ : ℂ ↦ (16 * (1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖(4 : ℂ)‖)) / ‖z₂‖)
      (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_cobounded_le_norm 6] with z₂ (hz₂ : 6 ≤ ‖z₂‖)
  have hnum_le := norm_amp_num_le (k := 4) z₁ z₂ hz₂
  have hhalf : ‖z₂‖ / 4 ≤ ‖1 - z₂ / 2‖ := by
    have h := norm_sub_norm_le (z₂ / 2) (1 : ℂ)
    rw [norm_sub_rev (z₂ / 2) (1 : ℂ), norm_div, Complex.norm_ofNat, norm_one] at h; linarith
  have hinv_le : ‖(1 - z₂ + z₂ ^ 2 / 4)⁻¹‖ ≤ 16 / ‖z₂‖ ^ 2 := by
    have hfac : (1 - z₂ + z₂ ^ 2 / 4 : ℂ) = (1 - z₂ / 2) ^ 2 := by ring
    rw [hfac, norm_inv, norm_pow]
    calc
      (‖1 - z₂ / 2‖ ^ 2)⁻¹ ≤ ((‖z₂‖ / 4) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (by linarith)) (by nlinarith)
      _ = 16 / ‖z₂‖ ^ 2 := by ring
  calc
    ‖csEbt2Amp z₁ z₂‖
        = ‖1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 4‖ *
            ‖(1 - z₂ + z₂ ^ 2 / 4)⁻¹‖ := by rw [csEbt2Amp_def, norm_mul]
    _ ≤ ((1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖(4 : ℂ)‖) * ‖z₂‖) * (16 / ‖z₂‖ ^ 2) :=
          mul_le_mul hnum_le hinv_le (norm_nonneg _) (by positivity)
    _ = (16 * (1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖(4 : ℂ)‖)) / ‖z₂‖ := by
          have hz_ne : ‖z₂‖ ≠ 0 := by linarith
          field_simp [hz_ne]

/-- Imaginary-axis maximum modulus lemma: for every fixed `z₁ : ℂ`, the modulus
`‖csEbt2Amp z₁ z₂‖` over `z₂.re ≤ 0` attains its maximum on the imaginary axis `z₂ = y₀ * I`. -/
theorem exists_isMaxOn_imagAxis_csEbt2Amp :
    ∀ z₁ : ℂ, ∃ y₀ : ℝ, ∀ z₂ : ℂ, z₂.re ≤ 0 →
      ‖csEbt2Amp z₁ z₂‖ ≤ ‖csEbt2Amp z₁ (y₀ * Complex.I)‖ := fun z₁ ↦
  exists_isMaxOn_imagAxis_of_differentiableOn_lhp
    ((differentiableOn_csEbt2Amp z₁).mono fun _ hz ↦ re_nonpos_sub_two_ne_zero hz)
    (tendsto_csEbt2Amp_cobounded z₁)

/-- Imaginary-axis characterization of `stabilityRegionS1`. -/
theorem mem_stabilityRegionS1_iff_imagAxis {z₁ : ℂ} :
    z₁ ∈ stabilityRegionS1 ↔ ∀ y : ℝ, ‖csEbt2Amp z₁ (y * Complex.I)‖ ≤ 1 :=
  ⟨fun hz₁ y ↦ (mem_stabilityRegionS1_iff.mp hz₁) (y * Complex.I) (by simp),
    fun himag ↦ mem_stabilityRegionS1_iff.mpr fun z₂ hz₂ ↦ by
      obtain ⟨y₀, hy₀⟩ := exists_isMaxOn_imagAxis_csEbt2Amp z₁
      exact (hy₀ z₂ hz₂).trans (himag y₀)⟩

/-- `stabilityRegionS1 ×ˢ ℂ⁻` is contained in `stabilityRegionSA`. -/
theorem stabilityRegionS1_prod_lhp_subset :
    stabilityRegionS1 ×ˢ {z₂ : ℂ | z₂.re ≤ 0} ⊆ stabilityRegionSA := fun p ⟨hp1, hp2⟩ ↦
  mem_stabilityRegionSA_iff.mpr
    ⟨re_nonpos_sub_two_ne_zero hp2, (mem_stabilityRegionS1_iff.mp hp1) p.2 hp2⟩

/-- `stabilityRegionS1` is the largest subset `S ⊆ ℂ` satisfying `S ×ˢ ℂ⁻ ⊆ stabilityRegionSA`. -/
theorem subset_stabilityRegionS1_of_prod_lhp_subset {S : Set ℂ}
    (hS : S ×ˢ {z₂ : ℂ | z₂.re ≤ 0} ⊆ stabilityRegionSA) :
    S ⊆ stabilityRegionS1 := fun _ hz₁ ↦
  mem_stabilityRegionS1_iff.mpr fun _ hz₂ ↦
    (mem_stabilityRegionSA_iff.mp (hS (Set.mk_mem_prod hz₁ hz₂))).2

/-- Equivalence characterization: `S ×ˢ ℂ⁻ ⊆ stabilityRegionSA ↔ S ⊆ stabilityRegionS1`. -/
theorem prod_lhp_subset_stabilityRegionSA_iff {S : Set ℂ} :
    S ×ˢ {z₂ : ℂ | z₂.re ≤ 0} ⊆ stabilityRegionSA ↔ S ⊆ stabilityRegionS1 :=
  ⟨subset_stabilityRegionS1_of_prod_lhp_subset,
    fun h ↦ (Set.prod_mono_left h).trans stabilityRegionS1_prod_lhp_subset⟩

/-- Every boundary point in `stabilityBoundaryS1` belongs to `stabilityRegionS1`. -/
theorem stabilityBoundaryS1_subset_stabilityRegionS1 :
    stabilityBoundaryS1 ⊆ stabilityRegionS1 := fun _ hz ↦
  mem_stabilityRegionS1_iff_imagAxis.mpr (mem_stabilityBoundaryS1_iff.mp hz).1

end MaximumModulusS1

end Papers.arxiv_2510_08134
