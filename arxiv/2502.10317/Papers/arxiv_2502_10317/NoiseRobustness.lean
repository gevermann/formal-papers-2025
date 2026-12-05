module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.InformationTheory.FisherInformation.StamInequality

/-!
# Noise Robustness of Covariate-Adjusted Conditional Generative Exposure Mappings

This module formalizes the theoretical noise-contamination robustness analysis for
covariate-adjusted conditional generative exposure mappings (CGEMs) and collider detection on
genuine Borel probability measures `Measure ℝ`, proved under standard Lean axioms. Given conditional
outcome laws `P_Y : Z → Measure ℝ` and Gaussian noise variance `σ : ℝ` for `Y* = Y + √σ ε`, the
contaminated law is `noisyCondMeasure P_Y σ z = P_Y z ∗ gaussianReal 0 σ.toNNReal`.

## Main declarations

- `noisyCondMeasure`, `map_add_sqrt_mul_eq_noisyCondMeasure`, `measureCondEntropy`,
  `noisyMeasureCondEntropy`, `diffEntropy_map_add_sqrt_mul_eq`, `measureCondFisherInfo`,
  `noisyMeasureCondFisherInfo`: noise-perturbed conditional law, random-variable bridges for
  `Y* = Y + √σ ε`, conditional differential entropy, and conditional nonparametric location Fisher
  information.
- `measurePointwiseAsymmetry`, `measureCondAsymmetry`, `measureCondAsymmetryStar`,
  `noisyMeasurePointwiseAsymmetry`, `noisyMeasureCondAsymmetry`, `noisyMeasureCondAsymmetryStar`:
  pointwise and population conditional asymmetry coefficients before and after noise contamination.
- `hasDerivAt_noisyMeasureCondEntropy`, `noisyMeasureCondFisherInfo_le`,
  `noisyMeasureCondEntropy_sub_le`, `pointwiseNoiseThreshold`, `popNoiseThreshold`,
  `pointwiseNoiseThreshold_pos`, `noisyMeasureCondEntropy_lt_of_lt_pointwiseNoiseThreshold`,
  `noisyMeasureCondEntropy_lt_of_lt_popNoiseThreshold`,
  `noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_fisherInfo_ge`,
  `noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_isCompact`,
  `noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold`: conditional de Bruijn identity,
  Blachman–Stam Fisher convolution bound, entropy-increase upper bound, and SNR thresholds for
  contracting dynamics on general supports, compact supports, and finite grids.
- `exp_two_mul_measureCondEntropy_add_noise_le`, `measureCondEntropy_le_noisyMeasureCondEntropy`,
  `measureCondEntropy_lt_noisyMeasureCondEntropy`,
  `measureCondEntropy_lt_noisyMeasureCondEntropy_of_expanding`, `noisyMeasureCondAsymmetryStar_le`,
  `noisyMeasureCondAsymmetryStar_neg_of_expanding`: conditional Entropy Power Inequality, entropy
  monotonicity, and unconditional noise robustness for expanding dynamics.
- `colliderNoiseThreshold`, `collider_noisyMeasureCondEntropy_lt`,
  `collider_noisyMeasurePointwiseAsymmetry_pos`,
  `collider_noisyMeasureCondAsymmetry_pos_of_fisherInfo_ge`,
  `collider_noisyMeasureCondAsymmetry_pos_of_isCompact`, `collider_noisyMeasureCondAsymmetry_pos`,
  `collider_expanding_noisyMeasureCondEntropy_lt`: joint collider noise tolerance threshold and
  simultaneous pathway preservation (`X → COL ← Y`), plus concrete covariate-varying Gaussian
  non-vacuity witnesses on `[0, 1]`.

## Source correspondence

- `01_manuscript.tex`, Section 4 (`\label{sec:noise_tol}`,
  lines 201–206): conditional entropy, Fisher information, and asymmetry under Gaussian noise.
- Section 4.1 (lines 207–215): conditional de Bruijn identity, Blachman–Stam bound, logarithmic
  entropy-increase bound, and contracting SNR thresholds (`pointwiseNoiseThreshold`,
  `popNoiseThreshold`).
- Section 4.2 (lines 216–222): conditional Entropy Power Inequality and unconditional expanding
  noise robustness (`measureCondEntropy_lt_noisyMeasureCondEntropy_of_expanding`).
- Section 6.3 (lines 336–340): joint collider noise tolerance (`colliderNoiseThreshold`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_10317

/-! ### Noise-Perturbed Conditional Laws and Entropy / Fisher Functionals -/

/-- The noise-perturbed conditional outcome law `P_Y z ∗ gaussianReal 0 σ.toNNReal` under additive
independent Gaussian contamination `Y* = Y + √σ ε` (`ε ~ N(0, 1)`). -/
noncomputable def noisyCondMeasure {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    Measure ℝ := P_Y z ∗ gaussianReal 0 σ.toNNReal
/-- Definitional unfolding of `noisyCondMeasure`. -/
theorem noisyCondMeasure_def {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    noisyCondMeasure P_Y σ z = P_Y z ∗ gaussianReal 0 σ.toNNReal := rfl
/-- Pointwise evaluation of `noisyCondMeasure`. -/
@[simp, grind =] theorem noisyCondMeasure_apply {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    noisyCondMeasure P_Y σ z = P_Y z ∗ gaussianReal 0 σ.toNNReal := rfl
/-- Convolving a probability measure with a centered Gaussian preserves total probability mass. -/
instance isProbabilityMeasure_noisyCondMeasure {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] : IsProbabilityMeasure (noisyCondMeasure P_Y σ z) :=
  inferInstanceAs (IsProbabilityMeasure (P_Y z ∗ gaussianReal 0 σ.toNNReal))
/-- For `σ ≤ 0`, `noisyCondMeasure P_Y σ z` coincides with `P_Y z`. -/
theorem noisyCondMeasure_of_nonpos {Z : Type*} (P_Y : Z → Measure ℝ) {σ : ℝ} (hσ : σ ≤ 0) (z : Z)
    [IsProbabilityMeasure (P_Y z)] : noisyCondMeasure P_Y σ z = P_Y z := by
  rw [noisyCondMeasure_def, Real.toNNReal_of_nonpos hσ, gaussianReal_zero_var,
    Measure.conv_comm (P_Y z) (Measure.dirac 0), Measure.dirac_conv]; simp
/-- At zero noise variance `σ = 0`, `noisyCondMeasure P_Y 0 z = P_Y z`. -/
@[grind =] theorem noisyCondMeasure_zero {Z : Type*} (P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] : noisyCondMeasure P_Y 0 z = P_Y z :=
  noisyCondMeasure_of_nonpos P_Y le_rfl z
/-- Semigroup property of additive Gaussian contamination across nonnegative variances. -/
theorem noisyCondMeasure_add {Z : Type*} (P_Y : Z → Measure ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hσ₂ : 0 ≤ σ₂) (z : Z) :
    noisyCondMeasure (noisyCondMeasure P_Y σ₁) σ₂ z = noisyCondMeasure P_Y (σ₁ + σ₂) z := by
  rw [noisyCondMeasure_def, noisyCondMeasure_def, noisyCondMeasure_def, Measure.conv_assoc,
    gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hσ₁ hσ₂]
/-- Random-variable bridge for additive independent Gaussian contamination `Y* = Y + √σ ε` with
`ε ~ N(0, 1)` independent of `Y`: the pushforward law equals `noisyCondMeasure P_Y σ z`. -/
theorem map_add_sqrt_mul_eq_noisyCondMeasure {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P_Y : Z → Measure ℝ} {z : Z} {Y ε : Ω → ℝ}
    (hY_meas : Measurable Y) (hε_meas : Measurable ε) (hindep : IndepFun Y ε μ)
    (hY_law : μ.map Y = P_Y z) (hε_law : μ.map ε = gaussianReal 0 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    μ.map (fun ω ↦ Y ω + √σ * ε ω) = noisyCondMeasure P_Y σ z := by
  have hmul_meas : Measurable (fun x : ℝ ↦ √σ * x) := measurable_const.mul measurable_id
  have h_ind : IndepFun Y ((fun x : ℝ ↦ √σ * x) ∘ ε) μ := hindep.comp measurable_id hmul_meas
  have h_eq : (fun ω ↦ Y ω + √σ * ε ω) = Y + (fun x : ℝ ↦ √σ * x) ∘ ε := rfl
  have h_var : NNReal.mk (√σ ^ 2) (sq_nonneg _) * 1 = σ.toNNReal := by
    rw [mul_one]
    apply NNReal.eq
    rw [NNReal.coe_mk, Real.sq_sqrt hσ, Real.coe_toNNReal σ hσ]
  rw [h_eq, h_ind.map_add_eq_map_conv_map hY_meas (hmul_meas.comp hε_meas),
    ← Measure.map_map hmul_meas hε_meas, hY_law, hε_law, gaussianReal_map_const_mul √σ,
    mul_zero, h_var, noisyCondMeasure_def]
/-- Finite second moment (`MemLp id 2`) is preserved under `noisyCondMeasure`. -/
theorem memLp_id_two_noisyCondMeasure {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] (h2 : MemLp id 2 (P_Y z)) :
    MemLp id 2 (noisyCondMeasure P_Y σ z) := memLp_id_two_conv_gaussianReal h2 σ.toNNReal
/-- For `0 < σ`, `noisyCondMeasure P_Y σ z` admits the Gaussian-smoothed Stein location score. -/
theorem hasLocationScore_noisyCondMeasure_of_pos {Z : Type*} (P_Y : Z → Measure ℝ) {σ : ℝ}
    (hσ : 0 < σ) (z : Z) [IsProbabilityMeasure (P_Y z)] :
    HasLocationScore (noisyCondMeasure P_Y σ z)
      (gaussianSmoothedScore (P_Y z) (Real.toNNReal_pos.mpr hσ).ne') :=
  hasLocationScore_gaussianSmoothedScore (P_Y z) (Real.toNNReal_pos.mpr hσ).ne'
/-- Convolution Stein location score preservation under `noisyCondMeasure`. -/
theorem HasLocationScore.noisyCondMeasure {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (σ : ℝ) :
    HasLocationScore (noisyCondMeasure P_Y σ z)
      (convLocationScore hρ (gaussianReal 0 σ.toNNReal)) := hρ.conv (gaussianReal 0 σ.toNNReal)
/-- Real-valued conditional differential entropy `H(X | Z = z) = (diffEntropy (P z)).toReal`. -/
noncomputable def measureCondEntropy {Z : Type*} (P : Z → Measure ℝ) (z : Z) : ℝ :=
  (diffEntropy (P z)).toReal
/-- Definitional unfolding of `measureCondEntropy`. -/
theorem measureCondEntropy_def {Z : Type*} (P : Z → Measure ℝ) (z : Z) :
    measureCondEntropy P z = (diffEntropy (P z)).toReal := rfl
/-- Pointwise evaluation of `measureCondEntropy`. -/
@[simp, grind =] theorem measureCondEntropy_apply {Z : Type*} (P : Z → Measure ℝ) (z : Z) :
    measureCondEntropy P z = (diffEntropy (P z)).toReal := rfl
private lemma measureCondEntropy_eq_of_ne_bot_ne_top {Z : Type*} (P : Z → Measure ℝ) (z : Z)
    (h_ne_bot : diffEntropy (P z) ≠ ⊥) (h_ne_top : diffEntropy (P z) ≠ ⊤) :
    measureCondEntropy P z = (diffEntropy (P z)).toReal := by
  rw [measureCondEntropy_def, ← EReal.toReal_coe (diffEntropy (P z)).toReal,
    EReal.coe_toReal h_ne_top h_ne_bot]
/-- Closed-form conditional differential entropy for a Gaussian conditional family (`v z ≠ 0`). -/
theorem measureCondEntropy_gaussianReal {Z : Type*} (m : Z → ℝ) (v : Z → ℝ≥0) (z : Z)
    (hv : v z ≠ 0) : measureCondEntropy (fun w ↦ gaussianReal (m w) (v w)) z =
      2⁻¹ * log (2 * π * exp 1 * (v z : ℝ)) := by
  rw [measureCondEntropy_def, diffEntropy_gaussianReal (m z) hv, EReal.toReal_coe]
/-- Real-valued conditional differential entropy `H(Y* | Z = z)` of `noisyCondMeasure P_Y σ z`. -/
noncomputable def noisyMeasureCondEntropy {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) : ℝ :=
  measureCondEntropy (noisyCondMeasure P_Y σ) z
/-- Definitional unfolding of `noisyMeasureCondEntropy`. -/
theorem noisyMeasureCondEntropy_def {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    noisyMeasureCondEntropy P_Y σ z = measureCondEntropy (noisyCondMeasure P_Y σ) z := rfl
/-- Pointwise evaluation of `noisyMeasureCondEntropy` in terms of `diffEntropy`. -/
@[simp, grind =] theorem noisyMeasureCondEntropy_apply {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ)
    (z : Z) : noisyMeasureCondEntropy P_Y σ z =
      (diffEntropy (P_Y z ∗ gaussianReal 0 σ.toNNReal)).toReal := rfl
/-- When `σ ≤ 0`, `noisyMeasureCondEntropy P_Y σ z = measureCondEntropy P_Y z`. -/
theorem noisyMeasureCondEntropy_of_nonpos {Z : Type*} (P_Y : Z → Measure ℝ) {σ : ℝ} (hσ : σ ≤ 0)
    (z : Z) [IsProbabilityMeasure (P_Y z)] :
    noisyMeasureCondEntropy P_Y σ z = measureCondEntropy P_Y z := by
  rw [noisyMeasureCondEntropy_def, measureCondEntropy_def, noisyCondMeasure_of_nonpos P_Y hσ z,
    measureCondEntropy_def]
/-- At zero noise variance `σ = 0`, `noisyMeasureCondEntropy P_Y 0 z = measureCondEntropy P_Y z`. -/
@[grind =] theorem noisyMeasureCondEntropy_zero {Z : Type*} (P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] : noisyMeasureCondEntropy P_Y 0 z = measureCondEntropy P_Y z :=
  noisyMeasureCondEntropy_of_nonpos P_Y le_rfl z
/-- Random-variable differential-entropy bridge for `Y* = Y + √σ ε` with `ε ~ N(0, 1)`
independent of `Y`: `(diffEntropy (μ.map (Y + √σ ε))).toReal = noisyMeasureCondEntropy P_Y σ z`. -/
theorem diffEntropy_map_add_sqrt_mul_eq {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P_Y : Z → Measure ℝ} {z : Z} {Y ε : Ω → ℝ}
    (hY_meas : Measurable Y) (hε_meas : Measurable ε) (hindep : IndepFun Y ε μ)
    (hY_law : μ.map Y = P_Y z) (hε_law : μ.map ε = gaussianReal 0 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    (InformationTheory.diffEntropy (μ.map fun ω ↦ Y ω + √σ * ε ω)).toReal =
      noisyMeasureCondEntropy P_Y σ z := by
  rw [map_add_sqrt_mul_eq_noisyCondMeasure hY_meas hε_meas hindep hY_law hε_law hσ,
    noisyMeasureCondEntropy_def, measureCondEntropy_def]
/-- Right-continuity of `noisyMeasureCondEntropy P_Y s z` as `s → 0⁺`. -/
theorem tendsto_noisyMeasureCondEntropy_nhdsWithin_zero {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z)) :
    Tendsto (fun s : ℝ ↦ noisyMeasureCondEntropy P_Y s z) (𝓝[>] 0)
      (𝓝 (measureCondEntropy P_Y z)) := hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2
/-- Real-valued conditional location Fisher information `I(Y | Z = z)`. -/
noncomputable def measureCondFisherInfo {Z : Type*} (P : Z → Measure ℝ) (z : Z) : ℝ :=
  (locationFisherInfo (P z)).toReal
/-- Definitional unfolding of `measureCondFisherInfo`. -/
theorem measureCondFisherInfo_def {Z : Type*} (P : Z → Measure ℝ) (z : Z) :
    measureCondFisherInfo P z = (locationFisherInfo (P z)).toReal := rfl
/-- Pointwise evaluation of `measureCondFisherInfo`. -/
@[simp, grind =] theorem measureCondFisherInfo_apply {Z : Type*} (P : Z → Measure ℝ) (z : Z) :
    measureCondFisherInfo P z = (locationFisherInfo (P z)).toReal := rfl
/-- Nonnegativity of `measureCondFisherInfo P z`. -/
theorem measureCondFisherInfo_nonneg {Z : Type*} (P : Z → Measure ℝ) (z : Z) :
    0 ≤ measureCondFisherInfo P z := ENNReal.toReal_nonneg
/-- Strict positivity `0 < measureCondFisherInfo P z` under `HasLocationScore (P z) ρ`. -/
theorem measureCondFisherInfo_pos {Z : Type*} {P : Z → Measure ℝ} {z : Z} {ρ : Lp ℝ 2 (P z)}
    (hρ : HasLocationScore (P z) ρ) : 0 < measureCondFisherInfo P z :=
  hρ.toReal_locationFisherInfo_pos
/-- Closed-form conditional location Fisher information for a Gaussian conditional family
(`v z ≠ 0`). -/
theorem measureCondFisherInfo_gaussianReal {Z : Type*} (m : Z → ℝ) (v : Z → ℝ≥0) (z : Z)
    (hv : v z ≠ 0) :
    measureCondFisherInfo (fun w ↦ gaussianReal (m w) (v w)) z = ((v z : ℝ))⁻¹ := by
  rw [measureCondFisherInfo_def, locationFisherInfo_gaussianReal, ← ENNReal.coe_inv hv,
    ENNReal.coe_toReal, NNReal.coe_inv]
/-- Real-valued conditional location Fisher information `I(Y + √σ ε | Z = z)`. -/
noncomputable def noisyMeasureCondFisherInfo {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    ℝ := measureCondFisherInfo (noisyCondMeasure P_Y σ) z
/-- Definitional unfolding of `noisyMeasureCondFisherInfo`. -/
theorem noisyMeasureCondFisherInfo_def {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    noisyMeasureCondFisherInfo P_Y σ z = measureCondFisherInfo (noisyCondMeasure P_Y σ) z := rfl
/-- Pointwise evaluation of `noisyMeasureCondFisherInfo` in terms of `locationFisherInfo`. -/
@[simp, grind =] theorem noisyMeasureCondFisherInfo_apply {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ)
    (z : Z) : noisyMeasureCondFisherInfo P_Y σ z =
      (locationFisherInfo (P_Y z ∗ gaussianReal 0 σ.toNNReal)).toReal := rfl
/-- Nonnegativity of `noisyMeasureCondFisherInfo P_Y σ z`. -/
theorem noisyMeasureCondFisherInfo_nonneg {Z : Type*} (P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    0 ≤ noisyMeasureCondFisherInfo P_Y σ z := ENNReal.toReal_nonneg
/-- When `σ ≤ 0`, `noisyMeasureCondFisherInfo P_Y σ z = measureCondFisherInfo P_Y z`. -/
theorem noisyMeasureCondFisherInfo_of_nonpos {Z : Type*} (P_Y : Z → Measure ℝ) {σ : ℝ}
    (hσ : σ ≤ 0) (z : Z) [IsProbabilityMeasure (P_Y z)] :
    noisyMeasureCondFisherInfo P_Y σ z = measureCondFisherInfo P_Y z := by
  rw [noisyMeasureCondFisherInfo_def, measureCondFisherInfo_def,
    noisyCondMeasure_of_nonpos P_Y hσ z, measureCondFisherInfo_def]
/-- At `σ = 0`, `noisyMeasureCondFisherInfo` reduces to `measureCondFisherInfo`. -/
@[grind =] theorem noisyMeasureCondFisherInfo_zero {Z : Type*} (P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] :
    noisyMeasureCondFisherInfo P_Y 0 z = measureCondFisherInfo P_Y z :=
  noisyMeasureCondFisherInfo_of_nonpos P_Y le_rfl z
/-- Strict positivity of `noisyMeasureCondFisherInfo P_Y σ z` under `HasLocationScore (P_Y z) ρ`. -/
theorem noisyMeasureCondFisherInfo_pos {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (σ : ℝ) :
    0 < noisyMeasureCondFisherInfo P_Y σ z :=
  (HasLocationScore.noisyCondMeasure hρ σ).toReal_locationFisherInfo_pos

/-! ### Measure-Level Pointwise and Population Conditional Asymmetry Coefficients -/

/-- Measure-level pointwise conditional asymmetry `C_{X → Y | Z = z} = H(X | z) - H(Y | z)`. -/
noncomputable def measurePointwiseAsymmetry {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) : ℝ :=
  measureCondEntropy P_X z - measureCondEntropy P_Y z
/-- Definitional unfolding of `measurePointwiseAsymmetry`. -/
theorem measurePointwiseAsymmetry_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) :
    measurePointwiseAsymmetry P_X P_Y z = measureCondEntropy P_X z - measureCondEntropy P_Y z := rfl
/-- Pointwise evaluation of `measurePointwiseAsymmetry`. -/
@[simp, grind =] theorem measurePointwiseAsymmetry_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (z : Z) : measurePointwiseAsymmetry P_X P_Y z =
      measureCondEntropy P_X z - measureCondEntropy P_Y z := rfl
/-- Anti-symmetry of `measurePointwiseAsymmetry` under swapping `P_X` and `P_Y`. -/
theorem measurePointwiseAsymmetry_skew {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) :
    measurePointwiseAsymmetry P_Y P_X z = -measurePointwiseAsymmetry P_X P_Y z :=
  (neg_sub (measureCondEntropy P_X z) (measureCondEntropy P_Y z)).symm
/-- Vanishing of `measurePointwiseAsymmetry P P z`. -/
@[grind =] theorem measurePointwiseAsymmetry_self {Z : Type*} (P : Z → Measure ℝ) (z : Z) :
    measurePointwiseAsymmetry P P z = 0 := sub_self _
/-- Positivity of `measurePointwiseAsymmetry P_X P_Y z` characterizes `H(Y | z) < H(X | z)`. -/
theorem measurePointwiseAsymmetry_pos_iff {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) :
    0 < measurePointwiseAsymmetry P_X P_Y z ↔ measureCondEntropy P_Y z < measureCondEntropy P_X z :=
  sub_pos
/-- Negativity of `measurePointwiseAsymmetry P_X P_Y z` characterizes `H(X | z) < H(Y | z)`. -/
theorem measurePointwiseAsymmetry_neg_iff {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) :
    measurePointwiseAsymmetry P_X P_Y z < 0 ↔ measureCondEntropy P_X z < measureCondEntropy P_Y z :=
  sub_neg
/-- Population conditional asymmetry for contracting dynamics: `inf_{z ∈ Z_supp} C_{X → Y | z}`. -/
noncomputable def measureCondAsymmetry {Z : Type*} (P_X P_Y : Z → Measure ℝ) (Z_supp : Set Z) :
    ℝ := sInf (measurePointwiseAsymmetry P_X P_Y '' Z_supp)
/-- Definitional unfolding of `measureCondAsymmetry`. -/
theorem measureCondAsymmetry_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (Z_supp : Set Z) :
    measureCondAsymmetry P_X P_Y Z_supp = sInf (measurePointwiseAsymmetry P_X P_Y '' Z_supp) := rfl
/-- Pointwise evaluation of `measureCondAsymmetry`. -/
@[simp, grind =] theorem measureCondAsymmetry_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (Z_supp : Set Z) :
    measureCondAsymmetry P_X P_Y Z_supp = sInf (measurePointwiseAsymmetry P_X P_Y '' Z_supp) := rfl
/-- `measureCondAsymmetry` is a lower bound on `measurePointwiseAsymmetry` over `Z_supp`. -/
theorem measureCondAsymmetry_le_of_mem {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hbdd : BddBelow (measurePointwiseAsymmetry P_X P_Y '' Z_supp)) {z : Z} (hz : z ∈ Z_supp) :
    measureCondAsymmetry P_X P_Y Z_supp ≤ measurePointwiseAsymmetry P_X P_Y z :=
  csInf_le hbdd ⟨z, hz, rfl⟩
/-- Greatest-lower-bound property of `measureCondAsymmetry` on a nonempty support `Z_supp`. -/
theorem le_measureCondAsymmetry {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hne : Z_supp.Nonempty) {c : ℝ} (hc : ∀ z ∈ Z_supp, c ≤ measurePointwiseAsymmetry P_X P_Y z) :
    c ≤ measureCondAsymmetry P_X P_Y Z_supp :=
  le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz)
/-- Population conditional asymmetry for expanding dynamics: `sup_{z ∈ Z_supp} C_{X → Y | z}`. -/
noncomputable def measureCondAsymmetryStar {Z : Type*} (P_X P_Y : Z → Measure ℝ) (Z_supp : Set Z) :
    ℝ := sSup (measurePointwiseAsymmetry P_X P_Y '' Z_supp)
/-- Definitional unfolding of `measureCondAsymmetryStar`. -/
theorem measureCondAsymmetryStar_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (Z_supp : Set Z) :
    measureCondAsymmetryStar P_X P_Y Z_supp =
      sSup (measurePointwiseAsymmetry P_X P_Y '' Z_supp) := rfl
/-- Pointwise evaluation of `measureCondAsymmetryStar`. -/
@[simp, grind =] theorem measureCondAsymmetryStar_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (Z_supp : Set Z) : measureCondAsymmetryStar P_X P_Y Z_supp =
      sSup (measurePointwiseAsymmetry P_X P_Y '' Z_supp) := rfl
/-- `measureCondAsymmetryStar` upper-bounds `measurePointwiseAsymmetry` over `Z_supp`. -/
theorem le_measureCondAsymmetryStar_of_mem {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hbdd : BddAbove (measurePointwiseAsymmetry P_X P_Y '' Z_supp)) {z : Z} (hz : z ∈ Z_supp) :
    measurePointwiseAsymmetry P_X P_Y z ≤ measureCondAsymmetryStar P_X P_Y Z_supp :=
  le_csSup hbdd ⟨z, hz, rfl⟩
/-- Least-upper-bound property of `measureCondAsymmetryStar` on a nonempty support `Z_supp`. -/
theorem measureCondAsymmetryStar_le {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hne : Z_supp.Nonempty) {c : ℝ} (hc : ∀ z ∈ Z_supp, measurePointwiseAsymmetry P_X P_Y z ≤ c) :
    measureCondAsymmetryStar P_X P_Y Z_supp ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz)
/-- Noise-perturbed pointwise conditional asymmetry `C_{X → Y* | Z = z} = H(X | z) - H(Y* | z)`. -/
noncomputable def noisyMeasurePointwiseAsymmetry {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (z : Z) : ℝ := measurePointwiseAsymmetry P_X (noisyCondMeasure P_Y σ) z
/-- Definitional unfolding of `noisyMeasurePointwiseAsymmetry`. -/
theorem noisyMeasurePointwiseAsymmetry_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) :
    noisyMeasurePointwiseAsymmetry P_X P_Y σ z =
      measurePointwiseAsymmetry P_X (noisyCondMeasure P_Y σ) z := rfl
/-- Pointwise evaluation of `noisyMeasurePointwiseAsymmetry`. -/
@[simp, grind =] theorem noisyMeasurePointwiseAsymmetry_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (σ : ℝ) (z : Z) : noisyMeasurePointwiseAsymmetry P_X P_Y σ z =
      measureCondEntropy P_X z - noisyMeasureCondEntropy P_Y σ z := rfl
/-- Decomposition of `noisyMeasurePointwiseAsymmetry` via noise-induced entropy increase. -/
theorem noisyMeasurePointwiseAsymmetry_eq_sub_entropy_increase {Z : Type*}
    (P_X P_Y : Z → Measure ℝ) (σ : ℝ) (z : Z) : noisyMeasurePointwiseAsymmetry P_X P_Y σ z =
      measurePointwiseAsymmetry P_X P_Y z -
        (noisyMeasureCondEntropy P_Y σ z - measureCondEntropy P_Y z) := by
  simp only [noisyMeasurePointwiseAsymmetry_apply, measurePointwiseAsymmetry_apply]; ring
/-- When `σ ≤ 0`, `noisyMeasurePointwiseAsymmetry` coincides with `measurePointwiseAsymmetry`. -/
theorem noisyMeasurePointwiseAsymmetry_of_nonpos {Z : Type*} (P_X P_Y : Z → Measure ℝ) {σ : ℝ}
    (hσ : σ ≤ 0) (z : Z) [IsProbabilityMeasure (P_Y z)] :
    noisyMeasurePointwiseAsymmetry P_X P_Y σ z = measurePointwiseAsymmetry P_X P_Y z := by
  rw [noisyMeasurePointwiseAsymmetry_apply, noisyMeasureCondEntropy_of_nonpos P_Y hσ z,
    measurePointwiseAsymmetry_apply]
/-- At `σ = 0`, `noisyMeasurePointwiseAsymmetry` reduces to `measurePointwiseAsymmetry`. -/
@[grind =] theorem noisyMeasurePointwiseAsymmetry_zero {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (z : Z) [IsProbabilityMeasure (P_Y z)] :
    noisyMeasurePointwiseAsymmetry P_X P_Y 0 z = measurePointwiseAsymmetry P_X P_Y z :=
  noisyMeasurePointwiseAsymmetry_of_nonpos P_X P_Y le_rfl z
/-- Positivity of `noisyMeasurePointwiseAsymmetry` is equivalent to `H(Y* | z) < H(X | z)`. -/
theorem noisyMeasurePointwiseAsymmetry_pos_iff {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (z : Z) : 0 < noisyMeasurePointwiseAsymmetry P_X P_Y σ z ↔
      noisyMeasureCondEntropy P_Y σ z < measureCondEntropy P_X z := sub_pos
/-- Negativity of `noisyMeasurePointwiseAsymmetry` is equivalent to `H(X | z) < H(Y* | z)`. -/
theorem noisyMeasurePointwiseAsymmetry_neg_iff {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (z : Z) : noisyMeasurePointwiseAsymmetry P_X P_Y σ z < 0 ↔
      measureCondEntropy P_X z < noisyMeasureCondEntropy P_Y σ z := sub_neg
/-- Noise-perturbed population conditional asymmetry `C_{X → Y* | Z}` for contracting dynamics. -/
noncomputable def noisyMeasureCondAsymmetry {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (Z_supp : Set Z) : ℝ := measureCondAsymmetry P_X (noisyCondMeasure P_Y σ) Z_supp
/-- Definitional unfolding of `noisyMeasureCondAsymmetry`. -/
theorem noisyMeasureCondAsymmetry_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (Z_supp : Set Z) : noisyMeasureCondAsymmetry P_X P_Y σ Z_supp =
      measureCondAsymmetry P_X (noisyCondMeasure P_Y σ) Z_supp := rfl
/-- Pointwise evaluation of `noisyMeasureCondAsymmetry` as an infimum over `Z_supp`. -/
@[simp, grind =] theorem noisyMeasureCondAsymmetry_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (σ : ℝ) (Z_supp : Set Z) : noisyMeasureCondAsymmetry P_X P_Y σ Z_supp =
      sInf (noisyMeasurePointwiseAsymmetry P_X P_Y σ '' Z_supp) := rfl
/-- Noise-perturbed population conditional asymmetry `C*_{X → Y* | Z}` for expanding dynamics. -/
noncomputable def noisyMeasureCondAsymmetryStar {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (Z_supp : Set Z) : ℝ := measureCondAsymmetryStar P_X (noisyCondMeasure P_Y σ) Z_supp
/-- Definitional unfolding of `noisyMeasureCondAsymmetryStar`. -/
theorem noisyMeasureCondAsymmetryStar_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (σ : ℝ)
    (Z_supp : Set Z) : noisyMeasureCondAsymmetryStar P_X P_Y σ Z_supp =
      measureCondAsymmetryStar P_X (noisyCondMeasure P_Y σ) Z_supp := rfl
/-- Pointwise evaluation of `noisyMeasureCondAsymmetryStar` as a supremum over `Z_supp`. -/
@[simp, grind =] theorem noisyMeasureCondAsymmetryStar_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (σ : ℝ) (Z_supp : Set Z) : noisyMeasureCondAsymmetryStar P_X P_Y σ Z_supp =
      sSup (noisyMeasurePointwiseAsymmetry P_X P_Y σ '' Z_supp) := rfl

/-! ### Contamination for Generative Functions with Contracting Dynamics -/

/-- **Conditional de Bruijn's identity**: for `P_Y z` with finite second moment and `t > 0`,
`∂/∂t H(Y + √t ε | Z = z) = I(Y + √t ε | Z = z) / 2`. -/
theorem hasDerivAt_noisyMeasureCondEntropy {Z : Type*} (P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] (h2 : MemLp id 2 (P_Y z)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ noisyMeasureCondEntropy P_Y s z)
      (noisyMeasureCondFisherInfo P_Y t z / 2) t := by
  simpa only [noisyMeasureCondEntropy_apply, noisyMeasureCondFisherInfo_apply,
    div_eq_inv_mul] using hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 ht
/-- Pointwise `deriv` form of the conditional de Bruijn identity for `t > 0`. -/
theorem deriv_noisyMeasureCondEntropy {Z : Type*} (P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_Y z)] (h2 : MemLp id 2 (P_Y z)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ noisyMeasureCondEntropy P_Y s z) t =
      noisyMeasureCondFisherInfo P_Y t z / 2 :=
  (hasDerivAt_noisyMeasureCondEntropy P_Y z h2 ht).deriv
/-- **Conditional Fisher information convolution inequality** for `t > 0`:
`I(Y + √t ε | Z = z) ≤ I(Y | Z = z) / (1 + I(Y | Z = z) * t)`. -/
theorem noisyMeasureCondFisherInfo_le {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) {t : ℝ} (ht : 0 < t) :
    noisyMeasureCondFisherInfo P_Y t z ≤
      measureCondFisherInfo P_Y z / (1 + measureCondFisherInfo P_Y z * t) := by
  have hbs := hρ.toReal_locationFisherInfo_conv_le
    (hasLocationScore_gaussianReal 0 (Real.toNNReal_pos.mpr ht).ne')
  rw [locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal,
    Real.coe_toNNReal _ ht.le] at hbs
  set J := measureCondFisherInfo P_Y z; have hJ_pos : 0 < J := measureCondFisherInfo_pos hρ
  have hfrac : (J * t⁻¹) / (J + t⁻¹) = J / (1 + J * t) := by
    rw [div_eq_div_iff (add_pos hJ_pos (inv_pos.mpr ht)).ne' (by positivity)]
    field_simp [ht.ne']; ring
  exact hbs.trans_eq hfrac
/-- **Conditional Fisher information convolution inequality** for all `t ≥ 0`. -/
theorem noisyMeasureCondFisherInfo_le_of_nonneg {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) {t : ℝ} (ht : 0 ≤ t) :
    noisyMeasureCondFisherInfo P_Y t z ≤
      measureCondFisherInfo P_Y z / (1 + measureCondFisherInfo P_Y z * t) := by
  let _ := hρ.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact noisyMeasureCondFisherInfo_le hρ ht_pos
/-- Derivative of `u ↦ 2⁻¹ * log (1 + I(Y | z) * u) - H(Y + √u ε | z)` for `u > 0`. -/
private lemma hasDerivAt_condStamGap {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {s : ℝ} (hs : 0 < s) : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * log (1 + measureCondFisherInfo P_Y z * u) -
        noisyMeasureCondEntropy P_Y u z)
      (2⁻¹ * (measureCondFisherInfo P_Y z / (1 + measureCondFisherInfo P_Y z * s) -
        noisyMeasureCondFisherInfo P_Y s z)) s := by
  let _ := hρ.isProbabilityMeasure; set J := measureCondFisherInfo P_Y z
  have h1Js : 0 < 1 + J * s := by linarith [mul_pos (measureCondFisherInfo_pos hρ) hs]
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 + J * u) J s := by
    simpa using ((hasDerivAt_id s).const_mul J).const_add 1
  exact (((hlin.log h1Js.ne').const_mul 2⁻¹).sub
    (hasDerivAt_noisyMeasureCondEntropy P_Y z h2 hs)).congr_deriv (by ring)
/-- Monotonicity of `u ↦ 2⁻¹ * log (1 + I(Y | z) * u) - H(Y + √u ε | z)` on `(0, ∞)`. -/
private lemma monotoneOn_condStamGap {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z)) :
    MonotoneOn (fun u : ℝ ↦ 2⁻¹ * log (1 + measureCondFisherInfo P_Y z * u) -
        noisyMeasureCondEntropy P_Y u z) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun s (hs : 0 < s) ↦ (hasDerivAt_condStamGap hρ h2 hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_condStamGap hρ h2 (by rwa [interior_Ioi] at hs)).differentiableAt
      |>.differentiableWithinAt) fun s hs ↦ ?_
  have hs_pos : 0 < s := by rwa [interior_Ioi] at hs
  rw [(hasDerivAt_condStamGap hρ h2 hs_pos).deriv]
  linarith [noisyMeasureCondFisherInfo_le hρ hs_pos]
/-- **Upper bound on conditional entropy increase due to Gaussian noise** (`σ ≥ 0`):
`H(Y* | Z = z) - H(Y | Z = z) ≤ 2⁻¹ * log (σ * I(Y | Z = z) + 1)`. -/
theorem noisyMeasureCondEntropy_sub_le {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 ≤ σ) : noisyMeasureCondEntropy P_Y σ z - measureCondEntropy P_Y z ≤
      2⁻¹ * log (σ * measureCondFisherInfo P_Y z + 1) := by
  let _ := hρ.isProbabilityMeasure
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp
  · set J := measureCondFisherInfo P_Y z
    let Φ : ℝ → ℝ := fun u ↦ 2⁻¹ * log (1 + J * u) - noisyMeasureCondEntropy P_Y u z
    have hcont_log : ContinuousAt (fun u : ℝ ↦ 2⁻¹ * log (1 + J * u)) 0 := by
      have hne : (1 + J * 0 : ℝ) ≠ 0 := by norm_num
      fun_prop (disch := exact hne)
    have hlim_log : Tendsto (fun u : ℝ ↦ 2⁻¹ * log (1 + J * u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont_log.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_Φ : Tendsto Φ (𝓝[>] 0) (𝓝 (-measureCondEntropy P_Y z)) := by
      simpa [Φ] using hlim_log.sub (tendsto_noisyMeasureCondEntropy_nhdsWithin_zero hρ h2)
    have hle : -measureCondEntropy P_Y z ≤ Φ σ := by
      refine le_of_tendsto hlim_Φ ?_
      filter_upwards [Ioo_mem_nhdsGT hσ_pos] with u hu using
        monotoneOn_condStamGap hρ h2 hu.1 hσ_pos hu.2.le
    dsimp only [Φ] at hle; rw [show σ * J + 1 = 1 + J * σ by ring]; linarith
/-- Additive upper bound `H(Y* | z) ≤ H(Y | z) + 2⁻¹ * log (σ * I(Y | z) + 1)`. -/
theorem noisyMeasureCondEntropy_le_add_half_log {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 ≤ σ) : noisyMeasureCondEntropy P_Y σ z ≤
      measureCondEntropy P_Y z + 2⁻¹ * log (σ * measureCondFisherInfo P_Y z + 1) := by
  linarith [noisyMeasureCondEntropy_sub_le hρ h2 hσ]
/-- Lower bound `C_{X → Y | z} - 2⁻¹ * log (σ * I(Y | z) + 1) ≤ C_{X → Y* | z}`. -/
theorem sub_half_log_le_noisyMeasurePointwiseAsymmetry {Z : Type*} (P_X : Z → Measure ℝ)
    {P_Y : Z → Measure ℝ} {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥)
    (hX_ne_top : diffEntropy (P_X z) ≠ ⊤) {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ)
    (h2 : MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ) :
    measurePointwiseAsymmetry P_X P_Y z - 2⁻¹ * log (σ * measureCondFisherInfo P_Y z + 1) ≤
      noisyMeasurePointwiseAsymmetry P_X P_Y σ z := by
  rw [noisyMeasurePointwiseAsymmetry_eq_sub_entropy_increase, measurePointwiseAsymmetry_apply,
    measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top]
  linarith [noisyMeasureCondEntropy_sub_le hρ h2 hσ]
/-- Pointwise SNR threshold `(exp (2 * C_{X → Y | z}) - 1) / I(Y | z)` for contracting dynamics. -/
noncomputable def pointwiseNoiseThreshold {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) : ℝ :=
  (exp (2 * measurePointwiseAsymmetry P_X P_Y z) - 1) / measureCondFisherInfo P_Y z
/-- Definitional unfolding of `pointwiseNoiseThreshold`. -/
theorem pointwiseNoiseThreshold_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z) :
    pointwiseNoiseThreshold P_X P_Y z =
      (exp (2 * measurePointwiseAsymmetry P_X P_Y z) - 1) / measureCondFisherInfo P_Y z := rfl
/-- Pointwise evaluation of `pointwiseNoiseThreshold`. -/
@[simp, grind =] theorem pointwiseNoiseThreshold_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (z : Z) : pointwiseNoiseThreshold P_X P_Y z =
      (exp (2 * measurePointwiseAsymmetry P_X P_Y z) - 1) / measureCondFisherInfo P_Y z := rfl
/-- Population SNR threshold `inf_{z ∈ Z_supp} (exp (2 * C_{X → Y | z}) - 1) / I(Y | z)`. -/
noncomputable def popNoiseThreshold {Z : Type*} (P_X P_Y : Z → Measure ℝ) (Z_supp : Set Z) : ℝ :=
  sInf (pointwiseNoiseThreshold P_X P_Y '' Z_supp)
/-- Definitional unfolding of `popNoiseThreshold`. -/
theorem popNoiseThreshold_def {Z : Type*} (P_X P_Y : Z → Measure ℝ) (Z_supp : Set Z) :
    popNoiseThreshold P_X P_Y Z_supp = sInf (pointwiseNoiseThreshold P_X P_Y '' Z_supp) := rfl
/-- Pointwise evaluation of `popNoiseThreshold`. -/
@[simp, grind =] theorem popNoiseThreshold_apply {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (Z_supp : Set Z) :
    popNoiseThreshold P_X P_Y Z_supp = sInf (pointwiseNoiseThreshold P_X P_Y '' Z_supp) := rfl
/-- `popNoiseThreshold` is bounded above by `pointwiseNoiseThreshold` at every `z ∈ Z_supp`. -/
theorem popNoiseThreshold_le_of_mem {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hbdd : BddBelow (pointwiseNoiseThreshold P_X P_Y '' Z_supp)) {z : Z} (hz : z ∈ Z_supp) :
    popNoiseThreshold P_X P_Y Z_supp ≤ pointwiseNoiseThreshold P_X P_Y z :=
  csInf_le hbdd ⟨z, hz, rfl⟩
/-- Greatest-lower-bound property of `popNoiseThreshold` on a nonempty support `Z_supp`. -/
theorem le_popNoiseThreshold {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hne : Z_supp.Nonempty) {c : ℝ} (hc : ∀ z ∈ Z_supp, c ≤ pointwiseNoiseThreshold P_X P_Y z) :
    c ≤ popNoiseThreshold P_X P_Y Z_supp :=
  le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz)
/-- Strict positivity of `pointwiseNoiseThreshold P_X P_Y z` when `0 < C_{X → Y | z}`. -/
theorem pointwiseNoiseThreshold_pos {Z : Type*} {P_X P_Y : Z → Measure ℝ} {z : Z}
    (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥) (hX_ne_top : diffEntropy (P_X z) ≠ ⊤)
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ)
    (hC : 0 < measurePointwiseAsymmetry P_X P_Y z) : 0 < pointwiseNoiseThreshold P_X P_Y z := by
  rw [pointwiseNoiseThreshold_def, measurePointwiseAsymmetry_apply,
    measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top]
  rw [measurePointwiseAsymmetry_apply,
    measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top] at hC
  exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))) (measureCondFisherInfo_pos hρ)
/-- Under a Stein location score on `P_Y z`, `0 < pointwiseNoiseThreshold ↔ H(Y | z) < H(X | z)`. -/
theorem pointwiseNoiseThreshold_pos_iff {Z : Type*} {P_X P_Y : Z → Measure ℝ} {z : Z}
    (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥) (hX_ne_top : diffEntropy (P_X z) ≠ ⊤)
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) :
    0 < pointwiseNoiseThreshold P_X P_Y z ↔
      measureCondEntropy P_Y z < measureCondEntropy P_X z := by
  rw [pointwiseNoiseThreshold_def, div_pos_iff_of_pos_right (measureCondFisherInfo_pos hρ),
    sub_pos, one_lt_exp_iff, mul_pos_iff_of_pos_left two_pos, measurePointwiseAsymmetry_apply,
    measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top, sub_pos]
/-- Equivalence between `σ < pointwiseNoiseThreshold` and `2⁻¹ * log (σ * I(Y | z) + 1) < C`. -/
theorem lt_pointwiseNoiseThreshold_iff {Z : Type*} {P_X P_Y : Z → Measure ℝ} {z : Z}
    (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥) (hX_ne_top : diffEntropy (P_X z) ≠ ⊤)
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) {σ : ℝ} (hσ : 0 ≤ σ) :
    σ < pointwiseNoiseThreshold P_X P_Y z ↔
      2⁻¹ * log (σ * measureCondFisherInfo P_Y z + 1) < measurePointwiseAsymmetry P_X P_Y z := by
  have hX_eq := measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top
  rw [pointwiseNoiseThreshold_def, measurePointwiseAsymmetry_apply, hX_eq]
  set J := measureCondFisherInfo P_Y z
  set C := (diffEntropy (P_X z)).toReal - measureCondEntropy P_Y z
  have hJ : 0 < J := measureCondFisherInfo_pos hρ
  have h1 : 0 < σ * J + 1 := by linarith [mul_nonneg hσ hJ.le]
  rw [lt_div_iff₀ hJ, lt_sub_iff_add_lt, ← log_lt_log_iff h1 (exp_pos (2 * C)), log_exp]
  constructor <;> intro h <;> linarith
/-- **Pointwise noise robustness for contracting dynamics** (`0 ≤ σ < pointwiseNoiseThreshold`):
`H(Y* | Z = z) < H(X | Z = z)`. -/
theorem noisyMeasureCondEntropy_lt_of_lt_pointwiseNoiseThreshold {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥)
    (hX_ne_top : diffEntropy (P_X z) ≠ ⊤) {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ)
    (h2 : MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < pointwiseNoiseThreshold P_X P_Y z) :
    noisyMeasureCondEntropy P_Y σ z < measureCondEntropy P_X z := by
  have hlog := (lt_pointwiseNoiseThreshold_iff hX_ne_bot hX_ne_top hρ hσ).mp h_lt
  have hub := noisyMeasureCondEntropy_sub_le hρ h2 hσ
  rw [measurePointwiseAsymmetry_def] at hlog; linarith
/-- **Pointwise causal asymmetry preservation for contracting dynamics**:
`0 ≤ σ < pointwiseNoiseThreshold P_X P_Y z → 0 < C_{X → Y* | Z = z}`. -/
theorem noisyMeasurePointwiseAsymmetry_pos_of_lt_pointwiseNoiseThreshold {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥)
    (hX_ne_top : diffEntropy (P_X z) ≠ ⊤) {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ)
    (h2 : MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < pointwiseNoiseThreshold P_X P_Y z) :
    0 < noisyMeasurePointwiseAsymmetry P_X P_Y σ z :=
  (noisyMeasurePointwiseAsymmetry_pos_iff P_X P_Y σ z).mpr
    (noisyMeasureCondEntropy_lt_of_lt_pointwiseNoiseThreshold hX_ne_bot hX_ne_top hρ h2 hσ h_lt)
/-- **Uniform population noise robustness for contracting dynamics**: under
`0 ≤ σ < popNoiseThreshold P_X P_Y Z_supp`, `∀ z ∈ Z_supp, H(Y* | Z = z) < H(X | Z = z)`. -/
theorem noisyMeasureCondEntropy_lt_of_lt_popNoiseThreshold {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hbdd : BddBelow (pointwiseNoiseThreshold P_X P_Y '' Z_supp))
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < popNoiseThreshold P_X P_Y Z_supp) :
    ∀ z ∈ Z_supp, noisyMeasureCondEntropy P_Y σ z < measureCondEntropy P_X z := fun z hz ↦
  (hρ z hz).elim fun _ hρ_z ↦
    noisyMeasureCondEntropy_lt_of_lt_pointwiseNoiseThreshold (hPX_ne_bot z hz)
      (hPX_ne_top z hz) hρ_z (h2 z hz) hσ (h_lt.trans_le (popNoiseThreshold_le_of_mem hbdd hz))
/-- Under `0 ≤ σ < popNoiseThreshold P_X P_Y Z_supp`, `0 < C_{X → Y* | z}` for all `z ∈ Z_supp`. -/
theorem noisyMeasurePointwiseAsymmetry_pos_of_lt_popNoiseThreshold {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hbdd : BddBelow (pointwiseNoiseThreshold P_X P_Y '' Z_supp))
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < popNoiseThreshold P_X P_Y Z_supp) :
    ∀ z ∈ Z_supp, 0 < noisyMeasurePointwiseAsymmetry P_X P_Y σ z := fun z hz ↦
  (noisyMeasurePointwiseAsymmetry_pos_iff P_X P_Y σ z).mpr
    (noisyMeasureCondEntropy_lt_of_lt_popNoiseThreshold hbdd hPX_ne_bot hPX_ne_top hρ h2
      hσ h_lt z hz)
/-- **Population conditional asymmetry positivity under noise for contracting dynamics** on a
finite nonempty covariate support or evaluation grid `Z_supp`. -/
theorem noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z} (hfin : Z_supp.Finite) (hne : Z_supp.Nonempty)
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < popNoiseThreshold P_X P_Y Z_supp) :
    0 < noisyMeasureCondAsymmetry P_X P_Y σ Z_supp := by
  rw [noisyMeasureCondAsymmetry_apply, (hfin.image _).lt_csInf_iff (hne.image _)]
  rintro _ ⟨z, hz, rfl⟩
  exact noisyMeasurePointwiseAsymmetry_pos_of_lt_popNoiseThreshold (hfin.image _).bddBelow
    hPX_ne_bot hPX_ne_top hρ h2 hσ h_lt z hz
/-- **Quantitative population conditional asymmetry positivity under noise** on an arbitrary
nonempty covariate support `Z_supp` (in particular continuous compact supports) whenever the
conditional Fisher information admits a uniform positive lower bound `I_min ≤ I(Y | z)`:
`2⁻¹ * log ((1 + T * I_min) / (1 + σ * I_min)) ≤ C_{X → Y* | Z}` and `0 < C_{X → Y* | Z}`. -/
theorem noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_fisherInfo_ge {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z} (hne : Z_supp.Nonempty)
    (hbdd : BddBelow (pointwiseNoiseThreshold P_X P_Y '' Z_supp))
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z)) {I_min : ℝ} (hI_pos : 0 < I_min)
    (hI_ge : ∀ z ∈ Z_supp, I_min ≤ measureCondFisherInfo P_Y z) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < popNoiseThreshold P_X P_Y Z_supp) :
    2⁻¹ * log ((1 + popNoiseThreshold P_X P_Y Z_supp * I_min) / (1 + σ * I_min)) ≤
        noisyMeasureCondAsymmetry P_X P_Y σ Z_supp ∧
      0 < noisyMeasureCondAsymmetry P_X P_Y σ Z_supp := by
  set T := popNoiseThreshold P_X P_Y Z_supp
  have hT_pos : 0 < T := lt_of_le_of_lt hσ h_lt
  have hden_min : 0 < 1 + σ * I_min := by linarith [mul_nonneg hσ hI_pos.le]
  have hnum_min : 0 < 1 + T * I_min := by linarith [mul_pos hT_pos hI_pos]
  have hratio_gt : 1 < (1 + T * I_min) / (1 + σ * I_min) := by
    rw [one_lt_div hden_min]; linarith [mul_lt_mul_of_pos_right h_lt hI_pos]
  have hmargin_pos : 0 < 2⁻¹ * log ((1 + T * I_min) / (1 + σ * I_min)) :=
    mul_pos (by norm_num) (log_pos hratio_gt)
  have hmargin : 2⁻¹ * log ((1 + T * I_min) / (1 + σ * I_min)) ≤
      noisyMeasureCondAsymmetry P_X P_Y σ Z_supp := by
    rw [noisyMeasureCondAsymmetry_apply]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ρ, hρ_z⟩ := hρ z hz
    set J := measureCondFisherInfo P_Y z
    set C := measurePointwiseAsymmetry P_X P_Y z
    have hJ_pos : 0 < J := measureCondFisherInfo_pos hρ_z
    have hT_le : T ≤ (exp (2 * C) - 1) / J := popNoiseThreshold_le_of_mem hbdd hz
    have h1TJ_le : 1 + T * J ≤ exp (2 * C) := by
      have := (le_div_iff₀ hJ_pos).mp hT_le; linarith
    have h1TJ_pos : 0 < 1 + T * J := by linarith [mul_pos hT_pos hJ_pos]
    have h1σJ_pos : 0 < 1 + σ * J := by linarith [mul_nonneg hσ hJ_pos.le]
    have hC_ge : 2⁻¹ * log (1 + T * J) ≤ C := by
      have hlog := (log_le_log_iff h1TJ_pos (exp_pos (2 * C))).mpr h1TJ_le
      rw [log_exp] at hlog; linarith
    have hlb := sub_half_log_le_noisyMeasurePointwiseAsymmetry P_X
      (hPX_ne_bot z hz) (hPX_ne_top z hz) hρ_z (h2 z hz) hσ
    have hratio_le : (1 + T * I_min) / (1 + σ * I_min) ≤ (1 + T * J) / (1 + σ * J) := by
      rw [div_le_div_iff₀ hden_min h1σJ_pos]
      have hI := hI_ge z hz
      nlinarith
    have hlog_le : log ((1 + T * I_min) / (1 + σ * I_min)) ≤
        log (1 + T * J) - log (σ * J + 1) := by
      rw [← log_div h1TJ_pos.ne' (by linarith : σ * J + 1 ≠ 0),
        show σ * J + 1 = 1 + σ * J by ring]
      exact log_le_log (div_pos hnum_min hden_min) hratio_le
    linarith
  exact ⟨hmargin, lt_of_lt_of_le hmargin_pos hmargin⟩
/-- **Population conditional asymmetry positivity under noise on a nonempty compact covariate
support `Z_supp`** when `noisyMeasurePointwiseAsymmetry P_X P_Y σ` is continuous on `Z_supp`. -/
theorem noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_isCompact {Z : Type*}
    [TopologicalSpace Z] {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z} (hcomp : IsCompact Z_supp)
    (hne : Z_supp.Nonempty) (hbdd : BddBelow (pointwiseNoiseThreshold P_X P_Y '' Z_supp))
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hcont : ContinuousOn (noisyMeasurePointwiseAsymmetry P_X P_Y σ) Z_supp)
    (h_lt : σ < popNoiseThreshold P_X P_Y Z_supp) :
    0 < noisyMeasureCondAsymmetry P_X P_Y σ Z_supp := by
  rw [noisyMeasureCondAsymmetry_apply]
  obtain ⟨z, hz, hmin⟩ := (hcomp.image_of_continuousOn hcont).sInf_mem (hne.image _)
  rw [← hmin]
  exact noisyMeasurePointwiseAsymmetry_pos_of_lt_popNoiseThreshold hbdd hPX_ne_bot
    hPX_ne_top hρ h2 hσ h_lt z hz

/-! ### Contamination for Generative Functions with Expanding Dynamics -/

/-- Derivative of `u ↦ exp (2 * H(Y + √u ε | z)) - 2 * π * e * u` for `u > 0`. -/
private lemma hasDerivAt_epiGap {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    [IsProbabilityMeasure (P_Y z)] (h2 : MemLp id 2 (P_Y z)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ exp (2 * noisyMeasureCondEntropy P_Y u z) - 2 * π * exp 1 * u)
      (exp (2 * noisyMeasureCondEntropy P_Y s z) * noisyMeasureCondFisherInfo P_Y s z -
        2 * π * exp 1) s := by
  have h1 := ((hasDerivAt_noisyMeasureCondEntropy P_Y z h2 hs).const_mul 2).exp
  have h2' : HasDerivAt (fun u : ℝ ↦ 2 * π * exp 1 * u) (2 * π * exp 1) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π * exp 1)
  exact (h1.sub h2').congr_deriv (by ring)
/-- Monotonicity of `u ↦ exp (2 * H(Y + √u ε | z)) - 2 * π * e * u` on `(0, ∞)` via the
de Bruijn identity and the isoperimetric inequality for entropies (`two_pi_exp_one_le_...`). -/
private lemma monotoneOn_epiGap {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    [IsProbabilityMeasure (P_Y z)] (h2 : MemLp id 2 (P_Y z)) :
    MonotoneOn (fun u : ℝ ↦ exp (2 * noisyMeasureCondEntropy P_Y u z) - 2 * π * exp 1 * u)
      (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun s (hs : 0 < s) ↦ (hasDerivAt_epiGap h2 hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_epiGap h2 (by rwa [interior_Ioi] at hs)).differentiableAt
      |>.differentiableWithinAt) fun s hs ↦ ?_
  have hs_pos : 0 < s := by rwa [interior_Ioi] at hs
  rw [(hasDerivAt_epiGap h2 hs_pos).deriv]
  have hloc := hasLocationScore_noisyCondMeasure_of_pos P_Y hs_pos z
  have hisop := hloc.two_pi_exp_one_le_exp_mul_locationFisherInfo
    (memLp_id_two_noisyCondMeasure P_Y s z h2)
  change 2 * π * exp 1 ≤
    exp (2 * noisyMeasureCondEntropy P_Y s z) * noisyMeasureCondFisherInfo P_Y s z at hisop
  linarith
/-- **Conditional Entropy Power Inequality under Gaussian noise contamination**: for `σ > 0`,
`exp (2 * H(Y | Z = z)) + 2 * π * exp 1 * σ ≤ exp (2 * H(Y* | Z = z))`. -/
theorem exp_two_mul_measureCondEntropy_add_noise_le {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 < σ) : exp (2 * measureCondEntropy P_Y z) + 2 * π * exp 1 * σ ≤
      exp (2 * noisyMeasureCondEntropy P_Y σ z) := by
  let _ := hρ.isProbabilityMeasure
  let Ψ : ℝ → ℝ := fun u ↦ exp (2 * noisyMeasureCondEntropy P_Y u z) - 2 * π * exp 1 * u
  have hlim_exp : Tendsto (fun u : ℝ ↦ exp (2 * noisyMeasureCondEntropy P_Y u z)) (𝓝[>] 0)
      (𝓝 (exp (2 * measureCondEntropy P_Y z))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_noisyMeasureCondEntropy_nhdsWithin_zero hρ h2).const_mul 2)
  have hlim_lin : Tendsto (fun u : ℝ ↦ 2 * π * exp 1 * u) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ 2 * π * exp 1 * u) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_Ψ : Tendsto Ψ (𝓝[>] 0) (𝓝 (exp (2 * measureCondEntropy P_Y z))) := by
    simpa [Ψ] using hlim_exp.sub hlim_lin
  have hle : exp (2 * measureCondEntropy P_Y z) ≤ Ψ σ := by
    refine le_of_tendsto hlim_Ψ ?_
    filter_upwards [Ioo_mem_nhdsGT hσ] with u hu using
      monotoneOn_epiGap h2 hu.1 hσ hu.2.le
  dsimp only [Ψ] at hle; linarith
/-- **Conditional Entropy Power Inequality under Gaussian noise contamination** for all `σ ≥ 0`. -/
theorem exp_two_mul_measureCondEntropy_add_noise_le_of_nonneg {Z : Type*} {P_Y : Z → Measure ℝ}
    {z : Z} {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 ≤ σ) : exp (2 * measureCondEntropy P_Y z) + 2 * π * exp 1 * σ ≤
      exp (2 * noisyMeasureCondEntropy P_Y σ z) := by
  let _ := hρ.isProbabilityMeasure
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp
  · exact exp_two_mul_measureCondEntropy_add_noise_le hρ h2 hσ_pos
/-- **Monotonicity of conditional differential entropy under independent Gaussian noise** (`σ ≥ 0`):
`H(Y | Z = z) ≤ H(Y* | Z = z)`. -/
theorem measureCondEntropy_le_noisyMeasureCondEntropy {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 ≤ σ) : measureCondEntropy P_Y z ≤ noisyMeasureCondEntropy P_Y σ z := by
  have hepi := exp_two_mul_measureCondEntropy_add_noise_le_of_nonneg hρ h2 hσ
  have h_add : exp (2 * measureCondEntropy P_Y z) ≤
      exp (2 * measureCondEntropy P_Y z) + 2 * π * exp 1 * σ :=
    le_add_of_nonneg_right (by positivity)
  linarith [exp_le_exp.mp (h_add.trans hepi)]
/-- **Strict increase of conditional differential entropy under Gaussian noise** (`σ > 0`):
`H(Y | Z = z) < H(Y* | Z = z)`. -/
theorem measureCondEntropy_lt_noisyMeasureCondEntropy {Z : Type*} {P_Y : Z → Measure ℝ} {z : Z}
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 < σ) : measureCondEntropy P_Y z < noisyMeasureCondEntropy P_Y σ z := by
  have hepi := exp_two_mul_measureCondEntropy_add_noise_le hρ h2 hσ
  have h_add : exp (2 * measureCondEntropy P_Y z) <
      exp (2 * measureCondEntropy P_Y z) + 2 * π * exp 1 * σ :=
    lt_add_of_pos_right _ (by positivity)
  linarith [exp_lt_exp.mp (h_add.trans_le hepi)]
/-- Adding independent Gaussian noise decreases `C_{X → Y* | z} ≤ C_{X → Y | z}` (`σ ≥ 0`). -/
theorem noisyMeasurePointwiseAsymmetry_le {Z : Type*} (P_X : Z → Measure ℝ) {P_Y : Z → Measure ℝ}
    {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥) (hX_ne_top : diffEntropy (P_X z) ≠ ⊤)
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 ≤ σ) :
    noisyMeasurePointwiseAsymmetry P_X P_Y σ z ≤ measurePointwiseAsymmetry P_X P_Y z := by
  rw [noisyMeasurePointwiseAsymmetry_apply, measurePointwiseAsymmetry_apply,
    measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top]
  exact sub_le_sub_left (measureCondEntropy_le_noisyMeasureCondEntropy hρ h2 hσ) _
/-- Adding Gaussian noise (`σ > 0`) strictly decreases `C_{X → Y* | z} < C_{X → Y | z}`. -/
theorem noisyMeasurePointwiseAsymmetry_lt {Z : Type*} (P_X : Z → Measure ℝ) {P_Y : Z → Measure ℝ}
    {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥) (hX_ne_top : diffEntropy (P_X z) ≠ ⊤)
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    {σ : ℝ} (hσ : 0 < σ) :
    noisyMeasurePointwiseAsymmetry P_X P_Y σ z < measurePointwiseAsymmetry P_X P_Y z := by
  rw [noisyMeasurePointwiseAsymmetry_apply, measurePointwiseAsymmetry_apply,
    measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top]
  exact sub_lt_sub_left (measureCondEntropy_lt_noisyMeasureCondEntropy hρ h2 hσ) _
/-- **Unconditional noise robustness chain for expanding dynamics** (`σ ≥ 0`):
`H(X | Z = z) < H(Y | Z = z) ∧ H(Y | Z = z) ≤ H(Y* | Z = z)`. -/
theorem measureCondEntropy_lt_noisyMeasureCondEntropy_of_expanding {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥)
    (hX_ne_top : diffEntropy (P_X z) ≠ ⊤) {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ)
    (h2 : MemLp id 2 (P_Y z)) (h_exp : measureCondEntropy P_X z < measureCondEntropy P_Y z)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    measureCondEntropy P_X z < measureCondEntropy P_Y z ∧
      measureCondEntropy P_Y z ≤ noisyMeasureCondEntropy P_Y σ z := by
  rw [measureCondEntropy_eq_of_ne_bot_ne_top P_X z hX_ne_bot hX_ne_top] at h_exp ⊢
  exact ⟨h_exp, measureCondEntropy_le_noisyMeasureCondEntropy hρ h2 hσ⟩
/-- **Transitive conditional entropy ordering for expanding dynamics** (`σ ≥ 0`):
`H(X | Z = z) < H(Y | Z = z) → H(X | Z = z) < H(Y* | Z = z)`. -/
theorem measureCondEntropy_lt_noisyMeasureCondEntropy_trans_of_expanding {Z : Type*}
    {P_X P_Y : Z → Measure ℝ} {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥)
    (hX_ne_top : diffEntropy (P_X z) ≠ ⊤) {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ)
    (h2 : MemLp id 2 (P_Y z)) (h_exp : measureCondEntropy P_X z < measureCondEntropy P_Y z)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    measureCondEntropy P_X z < noisyMeasureCondEntropy P_Y σ z :=
  have h_chain := measureCondEntropy_lt_noisyMeasureCondEntropy_of_expanding
    hX_ne_bot hX_ne_top hρ h2 h_exp hσ
  h_chain.1.trans_le h_chain.2
/-- **Unconditional preservation of negative pointwise conditional asymmetry** for expanding
dynamics (`C_{X → Y | z} < 0 → C_{X → Y* | z} < 0` for all `σ ≥ 0`). -/
theorem noisyMeasurePointwiseAsymmetry_neg_of_expanding {Z : Type*} {P_X P_Y : Z → Measure ℝ}
    {z : Z} (hX_ne_bot : diffEntropy (P_X z) ≠ ⊥) (hX_ne_top : diffEntropy (P_X z) ≠ ⊤)
    {ρ : Lp ℝ 2 (P_Y z)} (hρ : HasLocationScore (P_Y z) ρ) (h2 : MemLp id 2 (P_Y z))
    (h_neg : measurePointwiseAsymmetry P_X P_Y z < 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    noisyMeasurePointwiseAsymmetry P_X P_Y σ z < 0 :=
  (noisyMeasurePointwiseAsymmetry_le P_X hX_ne_bot hX_ne_top hρ h2 hσ).trans_lt h_neg
/-- **Population conditional asymmetry monotonic decrease under Gaussian noise** for expanding
dynamics (`C*_{X → Y* | Z} ≤ C*_{X → Y | Z}` for all `σ ≥ 0`). -/
theorem noisyMeasureCondAsymmetryStar_le {Z : Type*} {P_X P_Y : Z → Measure ℝ} {Z_supp : Set Z}
    (hne : Z_supp.Nonempty) (hbdd : BddAbove (measurePointwiseAsymmetry P_X P_Y '' Z_supp))
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z)) {σ : ℝ} (hσ : 0 ≤ σ) :
    noisyMeasureCondAsymmetryStar P_X P_Y σ Z_supp ≤ measureCondAsymmetryStar P_X P_Y Z_supp :=
  measureCondAsymmetryStar_le hne fun z hz ↦ (hρ z hz).elim fun _ hρ_z ↦
    (noisyMeasurePointwiseAsymmetry_le P_X (hPX_ne_bot z hz) (hPX_ne_top z hz) hρ_z
      (h2 z hz) hσ).trans (le_measureCondAsymmetryStar_of_mem hbdd hz)
/-- **Unconditional population noise robustness for expanding dynamics**: if
`C*_{X → Y | Z} < 0`, then for every noise variance `σ ≥ 0`, `C*_{X → Y* | Z} < 0`. -/
theorem noisyMeasureCondAsymmetryStar_neg_of_expanding {Z : Type*} {P_X P_Y : Z → Measure ℝ}
    {Z_supp : Set Z} (hne : Z_supp.Nonempty)
    (hbdd : BddAbove (measurePointwiseAsymmetry P_X P_Y '' Z_supp))
    (hPX_ne_bot : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (hPX_ne_top : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤)
    (hρ : ∀ z ∈ Z_supp, ∃ ρ : Lp ℝ 2 (P_Y z), HasLocationScore (P_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (P_Y z))
    (h_neg : measureCondAsymmetryStar P_X P_Y Z_supp < 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    noisyMeasureCondAsymmetryStar P_X P_Y σ Z_supp < 0 :=
  (noisyMeasureCondAsymmetryStar_le hne hbdd hPX_ne_bot hPX_ne_top hρ h2 hσ).trans_lt h_neg

/-! ### Joint Noise Robustness for Collider Detection (`X → COL ← Y`) -/

/-- Joint signal-to-noise tolerance threshold for detecting a collider structure `X → COL ← Y`. -/
noncomputable def colliderNoiseThreshold {X Y : Type*}
    (P_X_given_Y P_COL_given_Y : Y → Measure ℝ) (Y_supp : Set Y)
    (P_Y_given_X P_COL_given_X : X → Measure ℝ) (X_supp : Set X) : ℝ :=
  min (popNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp)
    (popNoiseThreshold P_Y_given_X P_COL_given_X X_supp)
/-- Definitional unfolding of `colliderNoiseThreshold`. -/
theorem colliderNoiseThreshold_def {X Y : Type*} (P_X_given_Y P_COL_given_Y : Y → Measure ℝ)
    (Y_supp : Set Y) (P_Y_given_X P_COL_given_X : X → Measure ℝ) (X_supp : Set X) :
    colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp P_Y_given_X P_COL_given_X X_supp =
      min (popNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp)
        (popNoiseThreshold P_Y_given_X P_COL_given_X X_supp) := rfl
/-- Pointwise evaluation of `colliderNoiseThreshold`. -/
@[simp, grind =] theorem colliderNoiseThreshold_apply {X Y : Type*}
    (P_X_given_Y P_COL_given_Y : Y → Measure ℝ) (Y_supp : Set Y)
    (P_Y_given_X P_COL_given_X : X → Measure ℝ) (X_supp : Set X) :
    colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp P_Y_given_X P_COL_given_X X_supp =
      min (popNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp)
        (popNoiseThreshold P_Y_given_X P_COL_given_X X_supp) := rfl
/-- `colliderNoiseThreshold` is bounded above by the `X → COL | Y` population noise threshold. -/
theorem colliderNoiseThreshold_le_left {X Y : Type*} (P_X_given_Y P_COL_given_Y : Y → Measure ℝ)
    (Y_supp : Set Y) (P_Y_given_X P_COL_given_X : X → Measure ℝ) (X_supp : Set X) :
    colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp P_Y_given_X P_COL_given_X X_supp ≤
      popNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp := min_le_left _ _
/-- `colliderNoiseThreshold` is bounded above by the `Y → COL | X` population noise threshold. -/
theorem colliderNoiseThreshold_le_right {X Y : Type*} (P_X_given_Y P_COL_given_Y : Y → Measure ℝ)
    (Y_supp : Set Y) (P_Y_given_X P_COL_given_X : X → Measure ℝ) (X_supp : Set X) :
    colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp P_Y_given_X P_COL_given_X X_supp ≤
      popNoiseThreshold P_Y_given_X P_COL_given_X X_supp := min_le_right _ _
/-- `σ < colliderNoiseThreshold ...` holds iff `σ` is strictly below both pathway thresholds. -/
theorem lt_colliderNoiseThreshold_iff {X Y : Type*} (P_X_given_Y P_COL_given_Y : Y → Measure ℝ)
    (Y_supp : Set Y) (P_Y_given_X P_COL_given_X : X → Measure ℝ) (X_supp : Set X) (σ : ℝ) :
    σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp P_Y_given_X P_COL_given_X X_supp ↔
      σ < popNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp ∧
        σ < popNoiseThreshold P_Y_given_X P_COL_given_X X_supp := lt_min_iff
/-- Strict positivity of `colliderNoiseThreshold` when both pathway thresholds are positive. -/
theorem colliderNoiseThreshold_pos {X Y : Type*} {P_X_given_Y P_COL_given_Y : Y → Measure ℝ}
    {Y_supp : Set Y} {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hY : 0 < popNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp)
    (hX : 0 < popNoiseThreshold P_Y_given_X P_COL_given_X X_supp) :
    0 < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp P_Y_given_X P_COL_given_X X_supp :=
  lt_min hY hX
/-- **Joint noise robustness for collider detection under contracting dynamics** across `Y_supp`
and `X_supp` whenever `0 ≤ σ < colliderNoiseThreshold ...`. -/
theorem collider_noisyMeasureCondEntropy_lt {X Y : Type*}
    {P_X_given_Y P_COL_given_Y : Y → Measure ℝ} {Y_supp : Set Y}
    {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hbddY : BddBelow (pointwiseNoiseThreshold P_X_given_Y P_COL_given_Y '' Y_supp))
    (hPXY_ne_bot : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊥)
    (hPXY_ne_top : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊤)
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_Y y), HasLocationScore (P_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (P_COL_given_Y y))
    (hbddX : BddBelow (pointwiseNoiseThreshold P_Y_given_X P_COL_given_X '' X_supp))
    (hPYX_ne_bot : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊥)
    (hPYX_ne_top : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊤)
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_X x), HasLocationScore (P_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (P_COL_given_X x)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp
                  P_Y_given_X P_COL_given_X X_supp) :
    (∀ y ∈ Y_supp, noisyMeasureCondEntropy P_COL_given_Y σ y < measureCondEntropy P_X_given_Y y) ∧
    (∀ x ∈ X_supp, noisyMeasureCondEntropy P_COL_given_X σ x < measureCondEntropy P_Y_given_X x) :=
  ⟨noisyMeasureCondEntropy_lt_of_lt_popNoiseThreshold hbddY hPXY_ne_bot hPXY_ne_top
      hρY h2Y hσ ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).1,
    noisyMeasureCondEntropy_lt_of_lt_popNoiseThreshold hbddX hPYX_ne_bot hPYX_ne_top
      hρX h2X hσ ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).2⟩
/-- **Joint pointwise asymmetry positivity for collider detection under contracting dynamics**
whenever `0 ≤ σ < colliderNoiseThreshold ...`. -/
theorem collider_noisyMeasurePointwiseAsymmetry_pos {X Y : Type*}
    {P_X_given_Y P_COL_given_Y : Y → Measure ℝ} {Y_supp : Set Y}
    {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hbddY : BddBelow (pointwiseNoiseThreshold P_X_given_Y P_COL_given_Y '' Y_supp))
    (hPXY_ne_bot : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊥)
    (hPXY_ne_top : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊤)
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_Y y), HasLocationScore (P_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (P_COL_given_Y y))
    (hbddX : BddBelow (pointwiseNoiseThreshold P_Y_given_X P_COL_given_X '' X_supp))
    (hPYX_ne_bot : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊥)
    (hPYX_ne_top : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊤)
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_X x), HasLocationScore (P_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (P_COL_given_X x)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp
                  P_Y_given_X P_COL_given_X X_supp) :
    (∀ y ∈ Y_supp, 0 < noisyMeasurePointwiseAsymmetry P_X_given_Y P_COL_given_Y σ y) ∧
    (∀ x ∈ X_supp, 0 < noisyMeasurePointwiseAsymmetry P_Y_given_X P_COL_given_X σ x) :=
  ⟨noisyMeasurePointwiseAsymmetry_pos_of_lt_popNoiseThreshold hbddY hPXY_ne_bot
      hPXY_ne_top hρY h2Y hσ ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).1,
    noisyMeasurePointwiseAsymmetry_pos_of_lt_popNoiseThreshold hbddX hPYX_ne_bot
      hPYX_ne_top hρX h2X hσ ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).2⟩
/-- **Joint population asymmetry positivity for collider detection on finite evaluation grids**:
`0 < C_{X → COL* | Y} ∧ 0 < C_{Y → COL* | X}` when `0 ≤ σ < colliderNoiseThreshold ...`. -/
theorem collider_noisyMeasureCondAsymmetry_pos {X Y : Type*}
    {P_X_given_Y P_COL_given_Y : Y → Measure ℝ} {Y_supp : Set Y}
    {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hfinY : Y_supp.Finite) (hneY : Y_supp.Nonempty)
    (hPXY_ne_bot : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊥)
    (hPXY_ne_top : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊤)
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_Y y), HasLocationScore (P_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (P_COL_given_Y y))
    (hfinX : X_supp.Finite) (hneX : X_supp.Nonempty)
    (hPYX_ne_bot : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊥)
    (hPYX_ne_top : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊤)
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_X x), HasLocationScore (P_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (P_COL_given_X x)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp
                  P_Y_given_X P_COL_given_X X_supp) :
    0 < noisyMeasureCondAsymmetry P_X_given_Y P_COL_given_Y σ Y_supp ∧
      0 < noisyMeasureCondAsymmetry P_Y_given_X P_COL_given_X σ X_supp :=
  ⟨noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold hfinY hneY hPXY_ne_bot
      hPXY_ne_top hρY h2Y hσ ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).1,
    noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold hfinX hneX hPYX_ne_bot
      hPYX_ne_top hρX h2X hσ ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).2⟩
/-- **Joint population asymmetry positivity for collider detection on arbitrary nonempty supports**
(including continuous compact supports) under uniform positive Fisher information lower bounds
`0 < I_minY ≤ I(COL | y)` and `0 < I_minX ≤ I(COL | x)`. -/
theorem collider_noisyMeasureCondAsymmetry_pos_of_fisherInfo_ge {X Y : Type*}
    {P_X_given_Y P_COL_given_Y : Y → Measure ℝ} {Y_supp : Set Y}
    {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hneY : Y_supp.Nonempty)
    (hbddY : BddBelow (pointwiseNoiseThreshold P_X_given_Y P_COL_given_Y '' Y_supp))
    (hPXY_ne_bot : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊥)
    (hPXY_ne_top : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊤)
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_Y y), HasLocationScore (P_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (P_COL_given_Y y)) {I_minY : ℝ} (hIY_pos : 0 < I_minY)
    (hIY_ge : ∀ y ∈ Y_supp, I_minY ≤ measureCondFisherInfo P_COL_given_Y y)
    (hneX : X_supp.Nonempty)
    (hbddX : BddBelow (pointwiseNoiseThreshold P_Y_given_X P_COL_given_X '' X_supp))
    (hPYX_ne_bot : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊥)
    (hPYX_ne_top : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊤)
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_X x), HasLocationScore (P_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (P_COL_given_X x)) {I_minX : ℝ} (hIX_pos : 0 < I_minX)
    (hIX_ge : ∀ x ∈ X_supp, I_minX ≤ measureCondFisherInfo P_COL_given_X x)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp
                  P_Y_given_X P_COL_given_X X_supp) :
    0 < noisyMeasureCondAsymmetry P_X_given_Y P_COL_given_Y σ Y_supp ∧
      0 < noisyMeasureCondAsymmetry P_Y_given_X P_COL_given_X σ X_supp :=
  ⟨(noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_fisherInfo_ge hneY hbddY
      hPXY_ne_bot hPXY_ne_top hρY h2Y hIY_pos hIY_ge hσ
      ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).1).2,
    (noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_fisherInfo_ge hneX hbddX
      hPYX_ne_bot hPYX_ne_top hρX h2X hIX_pos hIX_ge hσ
      ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).2).2⟩
/-- **Joint population asymmetry positivity for collider detection on nonempty compact supports**
`Y_supp` and `X_supp` when both noise-contaminated pointwise asymmetries are continuous. -/
theorem collider_noisyMeasureCondAsymmetry_pos_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {P_X_given_Y P_COL_given_Y : Y → Measure ℝ} {Y_supp : Set Y}
    {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hcompY : IsCompact Y_supp) (hneY : Y_supp.Nonempty)
    (hbddY : BddBelow (pointwiseNoiseThreshold P_X_given_Y P_COL_given_Y '' Y_supp))
    (hPXY_ne_bot : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊥)
    (hPXY_ne_top : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊤)
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_Y y), HasLocationScore (P_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (P_COL_given_Y y))
    (hcompX : IsCompact X_supp) (hneX : X_supp.Nonempty)
    (hbddX : BddBelow (pointwiseNoiseThreshold P_Y_given_X P_COL_given_X '' X_supp))
    (hPYX_ne_bot : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊥)
    (hPYX_ne_top : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊤)
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_X x), HasLocationScore (P_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (P_COL_given_X x)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hcontY : ContinuousOn (noisyMeasurePointwiseAsymmetry P_X_given_Y P_COL_given_Y σ) Y_supp)
    (hcontX : ContinuousOn (noisyMeasurePointwiseAsymmetry P_Y_given_X P_COL_given_X σ) X_supp)
    (h_lt : σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y Y_supp
                  P_Y_given_X P_COL_given_X X_supp) :
    0 < noisyMeasureCondAsymmetry P_X_given_Y P_COL_given_Y σ Y_supp ∧
      0 < noisyMeasureCondAsymmetry P_Y_given_X P_COL_given_X σ X_supp :=
  ⟨noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_isCompact hcompY hneY hbddY
      hPXY_ne_bot hPXY_ne_top hρY h2Y hσ hcontY
      ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).1,
    noisyMeasureCondAsymmetry_pos_of_lt_popNoiseThreshold_of_isCompact hcompX hneX hbddX
      hPYX_ne_bot hPYX_ne_top hρX h2X hσ hcontX
      ((lt_colliderNoiseThreshold_iff _ _ _ _ _ _ _).mp h_lt).2⟩
/-- **Unconditional joint noise robustness for collider detection under expanding dynamics** across
all noise variances `σ ≥ 0`. -/
theorem collider_expanding_noisyMeasureCondEntropy_lt {X Y : Type*}
    {P_X_given_Y P_COL_given_Y : Y → Measure ℝ} {Y_supp : Set Y}
    {P_Y_given_X P_COL_given_X : X → Measure ℝ} {X_supp : Set X}
    (hPXY_ne_bot : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊥)
    (hPXY_ne_top : ∀ y ∈ Y_supp, diffEntropy (P_X_given_Y y) ≠ ⊤)
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_Y y), HasLocationScore (P_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (P_COL_given_Y y))
    (h_expY : ∀ y ∈ Y_supp, measureCondEntropy P_X_given_Y y < measureCondEntropy P_COL_given_Y y)
    (hPYX_ne_bot : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊥)
    (hPYX_ne_top : ∀ x ∈ X_supp, diffEntropy (P_Y_given_X x) ≠ ⊤)
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (P_COL_given_X x), HasLocationScore (P_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (P_COL_given_X x))
    (h_expX : ∀ x ∈ X_supp, measureCondEntropy P_Y_given_X x < measureCondEntropy P_COL_given_X x)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    (∀ y ∈ Y_supp, measureCondEntropy P_X_given_Y y < noisyMeasureCondEntropy P_COL_given_Y σ y) ∧
    (∀ x ∈ X_supp, measureCondEntropy P_Y_given_X x < noisyMeasureCondEntropy P_COL_given_X σ x) :=
  ⟨fun y hy ↦ (hρY y hy).elim fun _ hρ ↦
      measureCondEntropy_lt_noisyMeasureCondEntropy_trans_of_expanding
        (hPXY_ne_bot y hy) (hPXY_ne_top y hy) hρ (h2Y y hy) (h_expY y hy) hσ,
    fun x hx ↦ (hρX x hx).elim fun _ hρ ↦
      measureCondEntropy_lt_noisyMeasureCondEntropy_trans_of_expanding
        (hPYX_ne_bot x hx) (hPYX_ne_top x hx) hρ (h2X x hx) (h_expX x hx) hσ⟩

/-! ### Concrete Non-Vacuity Gaussian Witnesses -/

/-- Exact evaluation `pointwiseNoiseThreshold = 3` for `P_X z = N(0, 4)` and `P_Y z = N(0, 1)`. -/
theorem pointwiseNoiseThreshold_gaussianReal_four_one {Z : Type*} (z : Z) :
    pointwiseNoiseThreshold (fun _ : Z ↦ gaussianReal 0 4)
      (fun _ : Z ↦ gaussianReal 0 1) z = 3 := by
  have h4 : (4 : ℝ≥0) ≠ 0 := by norm_num
  rw [pointwiseNoiseThreshold_def, measurePointwiseAsymmetry_def,
    measureCondEntropy_gaussianReal (fun _ ↦ 0) (fun _ ↦ 4) z h4,
    measureCondEntropy_gaussianReal (fun _ ↦ 0) (fun _ ↦ 1) z one_ne_zero,
    measureCondFisherInfo_gaussianReal (fun _ ↦ 0) (fun _ ↦ 1) z one_ne_zero]
  simp only [NNReal.coe_ofNat, NNReal.coe_one, mul_one, inv_one, div_one]
  have hlog_sub : 2 * (2⁻¹ * log (2 * π * exp 1 * 4) - 2⁻¹ * log (2 * π * exp 1)) = log 4 := by
    rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      ← log_div (by positivity) (by positivity), mul_div_cancel_left₀ (4 : ℝ) (by positivity)]
  rw [hlog_sub, exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
/-- Non-vacuity witness for contracting noise robustness (`P_X z = N(0, 4)`, `P_Y z = N(0, 1)`). -/
theorem exists_gaussian_contracting_noise_robustness_witness :
    ∃ (P_X P_Y : ℝ → Measure ℝ) (ρ : Lp ℝ 2 (P_Y 0)) (σ : ℝ),
      HasLocationScore (P_Y 0) ρ ∧ MemLp id 2 (P_Y 0) ∧ 0 < σ ∧
        σ < pointwiseNoiseThreshold P_X P_Y 0 ∧
        noisyMeasureCondEntropy P_Y σ 0 < measureCondEntropy P_X 0 ∧
        0 < noisyMeasurePointwiseAsymmetry P_X P_Y σ 0 := by
  let P_X : ℝ → Measure ℝ := fun _ ↦ gaussianReal 0 4
  let P_Y : ℝ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have h4 : (4 : ℝ≥0) ≠ 0 := by norm_num
  have hX_ne_bot : diffEntropy (P_X 0) ≠ ⊥ := by
    dsimp only [P_X]; rw [diffEntropy_gaussianReal 0 h4]; exact EReal.coe_ne_bot _
  have hX_ne_top : diffEntropy (P_X 0) ≠ ⊤ := by
    dsimp only [P_X]; rw [diffEntropy_gaussianReal 0 h4]; exact EReal.coe_ne_top _
  have hρ : HasLocationScore (P_Y 0) (gaussianLocationScore 0 1) :=
    hasLocationScore_gaussianReal 0 one_ne_zero
  have h2 : MemLp id 2 (P_Y 0) := memLp_id_gaussianReal' 2 (by norm_num)
  have hthresh : (1 : ℝ) < pointwiseNoiseThreshold P_X P_Y 0 := by
    dsimp only [P_X, P_Y]; rw [pointwiseNoiseThreshold_gaussianReal_four_one]; norm_num
  exact ⟨P_X, P_Y, gaussianLocationScore 0 1, 1, hρ, h2, one_pos, hthresh,
    noisyMeasureCondEntropy_lt_of_lt_pointwiseNoiseThreshold hX_ne_bot hX_ne_top hρ h2 zero_le_one
      hthresh,
    noisyMeasurePointwiseAsymmetry_pos_of_lt_pointwiseNoiseThreshold hX_ne_bot hX_ne_top hρ h2
      zero_le_one hthresh⟩
/-- Non-vacuity witness for expanding noise robustness (`P_X z = N(0, 1)`, `P_Y z = N(0, 4)`). -/
theorem exists_gaussian_expanding_noise_robustness_witness :
    ∃ (P_X P_Y : ℝ → Measure ℝ) (ρ : Lp ℝ 2 (P_Y 0)),
      HasLocationScore (P_Y 0) ρ ∧ MemLp id 2 (P_Y 0) ∧
        measureCondEntropy P_X 0 < measureCondEntropy P_Y 0 ∧
        ∀ σ : ℝ, 0 ≤ σ → measureCondEntropy P_X 0 < noisyMeasureCondEntropy P_Y σ 0 ∧
          noisyMeasurePointwiseAsymmetry P_X P_Y σ 0 < 0 := by
  let P_X : ℝ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P_Y : ℝ → Measure ℝ := fun _ ↦ gaussianReal 0 4
  have h4 : (4 : ℝ≥0) ≠ 0 := by norm_num
  have hX_ne_bot : diffEntropy (P_X 0) ≠ ⊥ := by
    dsimp only [P_X]; rw [diffEntropy_gaussianReal 0 one_ne_zero]; exact EReal.coe_ne_bot _
  have hX_ne_top : diffEntropy (P_X 0) ≠ ⊤ := by
    dsimp only [P_X]; rw [diffEntropy_gaussianReal 0 one_ne_zero]; exact EReal.coe_ne_top _
  have hρ : HasLocationScore (P_Y 0) (gaussianLocationScore 0 4) :=
    hasLocationScore_gaussianReal 0 h4
  have h2 : MemLp id 2 (P_Y 0) := memLp_id_gaussianReal' 2 (by norm_num)
  have hlt : measureCondEntropy P_X 0 < measureCondEntropy P_Y 0 := by
    dsimp only [P_X, P_Y]
    rw [measureCondEntropy_gaussianReal (fun _ ↦ 0) (fun _ ↦ 1) 0 one_ne_zero,
      measureCondEntropy_gaussianReal (fun _ ↦ 0) (fun _ ↦ 4) 0 h4]
    simp only [NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    refine mul_lt_mul_of_pos_left (log_lt_log (by positivity) ?_) (by positivity)
    linarith [show (0 : ℝ) < 2 * π * exp 1 by positivity]
  exact ⟨P_X, P_Y, gaussianLocationScore 0 4, hρ, h2, hlt, fun σ hσ ↦
    ⟨measureCondEntropy_lt_noisyMeasureCondEntropy_trans_of_expanding hX_ne_bot hX_ne_top hρ h2 hlt
        hσ,
      noisyMeasurePointwiseAsymmetry_neg_of_expanding hX_ne_bot hX_ne_top hρ h2
        ((measurePointwiseAsymmetry_neg_iff P_X P_Y 0).mpr hlt) hσ⟩⟩
/-- Non-degenerate, covariate-varying non-vacuity witness for joint collider noise robustness on
the compact interval `[0, 1]`, with `P_cause z = N(z, 4(1 + z))` and `P_col z = N(z/2, 1 + z)`. -/
theorem exists_gaussian_collider_noise_robustness_witness :
    ∃ (P_X_given_Y P_COL_given_Y : ℝ → Measure ℝ)
      (P_Y_given_X P_COL_given_X : ℝ → Measure ℝ) (σ : ℝ),
      measureCondFisherInfo P_COL_given_Y 0 ≠ measureCondFisherInfo P_COL_given_Y 1 ∧
      0 < σ ∧
      σ < colliderNoiseThreshold P_X_given_Y P_COL_given_Y (Set.Icc 0 1)
            P_Y_given_X P_COL_given_X (Set.Icc 0 1) ∧
      0 < noisyMeasureCondAsymmetry P_X_given_Y P_COL_given_Y σ (Set.Icc 0 1) ∧
      0 < noisyMeasureCondAsymmetry P_Y_given_X P_COL_given_X σ (Set.Icc 0 1) := by
  let v_col : ℝ → ℝ≥0 := fun z ↦ 1 + z.toNNReal
  let v_cause : ℝ → ℝ≥0 := fun z ↦ 4 * (1 + z.toNNReal)
  let P_cause : ℝ → Measure ℝ := fun z ↦ gaussianReal z (v_cause z)
  let P_col : ℝ → Measure ℝ := fun z ↦ gaussianReal (z / 2) (v_col z)
  have hv_col_ne : ∀ z : ℝ, v_col z ≠ 0 := fun z ↦ by
    dsimp only [v_col]; positivity
  have hv_cause_ne : ∀ z : ℝ, v_cause z ≠ 0 := fun z ↦ by
    dsimp only [v_cause]; exact mul_ne_zero (by norm_num) (hv_col_ne z)
  have hPcause_ne_bot : ∀ z ∈ Set.Icc (0 : ℝ) 1, diffEntropy (P_cause z) ≠ ⊥ := fun z _ ↦ by
    dsimp only [P_cause]; rw [diffEntropy_gaussianReal z (hv_cause_ne z)]; exact EReal.coe_ne_bot _
  have hPcause_ne_top : ∀ z ∈ Set.Icc (0 : ℝ) 1, diffEntropy (P_cause z) ≠ ⊤ := fun z _ ↦ by
    dsimp only [P_cause]; rw [diffEntropy_gaussianReal z (hv_cause_ne z)]; exact EReal.coe_ne_top _
  have hthresh_val : ∀ z ∈ Set.Icc (0 : ℝ) 1, pointwiseNoiseThreshold P_cause P_col z =
      3 * (1 + z) := fun z hz ↦ by
    have hvz : (v_col z : ℝ) = 1 + z := by
      simp [v_col, Real.coe_toNNReal z hz.1]
    have h4z : (v_cause z : ℝ) = 4 * (1 + z) := by
      simp [v_cause, Real.coe_toNNReal z hz.1]
    have h1z : 0 < 1 + z := by linarith [hz.1]
    rw [pointwiseNoiseThreshold_def, measurePointwiseAsymmetry_def,
      measureCondEntropy_gaussianReal (fun w ↦ w) v_cause z (hv_cause_ne z),
      measureCondEntropy_gaussianReal (fun w ↦ w / 2) v_col z (hv_col_ne z),
      measureCondFisherInfo_gaussianReal (fun w ↦ w / 2) v_col z (hv_col_ne z), hvz, h4z]
    have hlog_sub : 2 * (2⁻¹ * log (2 * π * exp 1 * (4 * (1 + z))) -
        2⁻¹ * log (2 * π * exp 1 * (1 + z))) = log 4 := by
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
        ← log_div (by positivity) (by positivity)]
      congr 1; field_simp [h1z.ne']
    rw [hlog_sub, exp_log (by norm_num : (0 : ℝ) < 4), div_inv_eq_mul]; norm_num
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hbdd : BddBelow (pointwiseNoiseThreshold P_cause P_col '' Set.Icc 0 1) :=
    ⟨3, by rintro _ ⟨z, hz, rfl⟩; rw [hthresh_val z hz]; linarith [hz.1]⟩
  have hpop_ge : (3 : ℝ) ≤ popNoiseThreshold P_cause P_col (Set.Icc 0 1) :=
    le_popNoiseThreshold hne fun z hz ↦ by rw [hthresh_val z hz]; linarith [hz.1]
  have hcol_thresh : (1 : ℝ) < colliderNoiseThreshold P_cause P_col (Set.Icc 0 1)
      P_cause P_col (Set.Icc 0 1) := by
    rw [colliderNoiseThreshold_def, min_self]; linarith
  have hρ : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∃ ρ : Lp ℝ 2 (P_col z), HasLocationScore (P_col z) ρ :=
    fun z _ ↦ ⟨gaussianLocationScore (z / 2) (v_col z),
      hasLocationScore_gaussianReal (z / 2) (hv_col_ne z)⟩
  have h2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, MemLp id 2 (P_col z) :=
    fun z _ ↦ memLp_id_gaussianReal' 2 (by norm_num)
  have hI_ge : ∀ z ∈ Set.Icc (0 : ℝ) 1, (2⁻¹ : ℝ) ≤ measureCondFisherInfo P_col z := fun z hz ↦ by
    rw [measureCondFisherInfo_gaussianReal (fun w ↦ w / 2) v_col z (hv_col_ne z)]
    have hvz : (v_col z : ℝ) = 1 + z := by simp [v_col, Real.coe_toNNReal z hz.1]
    rw [hvz, inv_le_inv₀ zero_lt_two (by linarith [hz.1])]; linarith [hz.2]
  have hfish_ne : measureCondFisherInfo P_col 0 ≠ measureCondFisherInfo P_col 1 := by
    rw [measureCondFisherInfo_gaussianReal (fun w ↦ w / 2) v_col 0 (hv_col_ne 0),
      measureCondFisherInfo_gaussianReal (fun w ↦ w / 2) v_col 1 (hv_col_ne 1)]
    simp only [v_col, Real.toNNReal_zero, add_zero, NNReal.coe_one, inv_one,
      Real.toNNReal_one, NNReal.coe_add]
    norm_num
  obtain ⟨hposY, hposX⟩ := collider_noisyMeasureCondAsymmetry_pos_of_fisherInfo_ge
    hne hbdd hPcause_ne_bot hPcause_ne_top hρ h2 (by norm_num : (0 : ℝ) < 2⁻¹) hI_ge
    hne hbdd hPcause_ne_bot hPcause_ne_top hρ h2 (by norm_num : (0 : ℝ) < 2⁻¹) hI_ge
    zero_le_one hcol_thresh
  exact ⟨P_cause, P_col, P_cause, P_col, 1, hfish_ne, one_pos, hcol_thresh, hposY, hposX⟩

end Papers.arxiv_2502_10317
