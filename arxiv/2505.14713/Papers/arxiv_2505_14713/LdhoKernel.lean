module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Papers.arxiv_2505_14713.QuantileFitAndSpatialKernels

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Bochner.Fourier.Convention

/-!
# Linear Damped Harmonic Oscillator (LDHO) Correlation and Covariance Kernel

Formalization of Section 6.3 Eq. (57) of `arXiv:2505.14713v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Correlation, covariance kernel, and spectral density**: `ldhoCorr`, `ldhoCovKernel`, and the
   normalized angular spectral density `ldhoSpectralDensity`, with algebraic symmetry, continuity,
   strict positivity, uniform Cauchy-type upper bound, and `L¹` integrability on `ℝ`.
2. **Exact Fourier transform**: half-line exponential-trig integrals and the closed-form identity
   `𝓕 (fun τ : ℝ ↦ (ldhoCorr τ_c ω_d τ : ℂ)) ξ = ((2 * π) * ldhoSpectralDensity ...)`.
3. **Bochner spectral representation and strict positive definiteness**: Fourier inversion via
   `Continuous.fourierInv_fourier_eq` expresses `ldhoCorr` as the Fourier-atom transform of the
   probability measure `ldhoSpectralMeasure`, yielding `TauCeti.IsStrictlyPositiveDefiniteSub`,
   `Matrix.IsStrictlyPosDef`, `Matrix.IsStrictlyPosDefKernel`, `Matrix.PosSemidef`, `PosDef` Gram
   matrices (with or without nugget `σ_ε^2 • 1`), MVN simulation of `IsKappaLogNormalProcess`, and
   a non-vacuity witness at `(σ, τ_c, ω_d) = (1, 30, 2 * π / 50)`.

## Main declarations

* `Papers.arxiv_2505_14713.ldhoCorr`, `Papers.arxiv_2505_14713.ldhoCovKernel`: LDHO
  correlation function and covariance kernel (Eq. 57).
* `Papers.arxiv_2505_14713.ldhoSpectralDensity`,
  `Papers.arxiv_2505_14713.ldhoSpectralMeasure`: normalized angular spectral density and
  cycles-frequency spectral measure on `ℝ`.
* `Papers.arxiv_2505_14713.integral_Ioi_exp_neg_mul_cos`,
  `Papers.arxiv_2505_14713.integral_Ioi_exp_neg_mul_sin`,
  `Papers.arxiv_2505_14713.fourier_ldhoCorr`: half-line exponential-trig integrals and exact
  Fourier transform of `ldhoCorr`.
* `Papers.arxiv_2505_14713.integral_fourierAtom_ldhoSpectralMeasure`,
  `Papers.arxiv_2505_14713.isStrictlyPositiveDefiniteSub_ldhoCorr`,
  `Papers.arxiv_2505_14713.isStrictlyPosDef_ldhoCovKernel`,
  `Papers.arxiv_2505_14713.isStrictlyPosDefKernel_ldhoCovKernel`,
  `Papers.arxiv_2505_14713.posSemidef_ldhoCovKernel`,
  `Papers.arxiv_2505_14713.posDef_ldhoCovKernel_gram`,
  `Papers.arxiv_2505_14713.mvnSimulation_ldho_isKappaLogNormalProcess`,
  `Papers.arxiv_2505_14713.ldhoCovKernel_witness`.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Section 6.3, Study design item 1 and Eq. (57) (`\label{eq:ldho-kernel}`, L1572–1577).

## Formalization Notes

None for the results in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal FourierTransform InnerProductSpace Matrix MatrixOrder NNReal
  Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. LDHO correlation, covariance kernel, and spectral density (Eq. 57) -/

/-- Linear damped harmonic oscillator (LDHO) correlation function on `ℝ` (Eq. 57):
`exp (-|τ| / (2 * τ_c)) * (cos (ω_d * τ) + (1 / (2 * ω_d * τ_c)) * sin (ω_d * |τ|))`. -/
def ldhoCorr (τ_c ω_d τ : ℝ) : ℝ :=
  Real.exp (-|τ| / (2 * τ_c)) *
    (Real.cos (ω_d * τ) + (1 / (2 * ω_d * τ_c)) * Real.sin (ω_d * |τ|))

/-- Definitional unfolding of `ldhoCorr`. -/
theorem ldhoCorr_def (τ_c ω_d τ : ℝ) :
    ldhoCorr τ_c ω_d τ = Real.exp (-|τ| / (2 * τ_c)) *
      (Real.cos (ω_d * τ) + (1 / (2 * ω_d * τ_c)) * Real.sin (ω_d * |τ|)) := by rfl

/-- Value of `ldhoCorr` at zero lag. -/
@[simp] theorem ldhoCorr_zero (τ_c ω_d : ℝ) : ldhoCorr τ_c ω_d 0 = 1 := by
  simp [ldhoCorr_def]

/-- Evenness of `ldhoCorr`. -/
@[simp] theorem ldhoCorr_neg (τ_c ω_d τ : ℝ) : ldhoCorr τ_c ω_d (-τ) = ldhoCorr τ_c ω_d τ := by
  simp [ldhoCorr_def, abs_neg, mul_neg, Real.cos_neg]

/-- Explicit form of `ldhoCorr` for nonnegative lag `0 ≤ τ`. -/
theorem ldhoCorr_of_nonneg (τ_c ω_d : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ldhoCorr τ_c ω_d τ = Real.exp (-τ / (2 * τ_c)) *
      (Real.cos (ω_d * τ) + (1 / (2 * ω_d * τ_c)) * Real.sin (ω_d * τ)) := by
  rw [ldhoCorr_def, abs_of_nonneg hτ]

/-- LDHO covariance kernel `C_Y(s, t) = σ² * ldhoCorr τ_c ω_d (s - t)` (Eq. 57). -/
def ldhoCovKernel (σ τ_c ω_d s t : ℝ) : ℝ := σ ^ 2 * ldhoCorr τ_c ω_d (s - t)

/-- Definitional unfolding of `ldhoCovKernel`. -/
theorem ldhoCovKernel_def (σ τ_c ω_d s t : ℝ) :
    ldhoCovKernel σ τ_c ω_d s t = σ ^ 2 * ldhoCorr τ_c ω_d (s - t) := by rfl

/-- Diagonal variance `ldhoCovKernel σ τ_c ω_d s s = σ²`. -/
@[simp] theorem ldhoCovKernel_diag (σ τ_c ω_d s : ℝ) :
    ldhoCovKernel σ τ_c ω_d s s = σ ^ 2 := by
  simp [ldhoCovKernel_def]

/-- Symmetry of `ldhoCovKernel`. -/
theorem ldhoCovKernel_symm (σ τ_c ω_d s t : ℝ) :
    ldhoCovKernel σ τ_c ω_d s t = ldhoCovKernel σ τ_c ω_d t s := by
  rw [ldhoCovKernel_def, ldhoCovKernel_def, ← neg_sub s t, ldhoCorr_neg]

/-- Continuity of `ldhoCorr τ_c ω_d` on `ℝ`. -/
theorem continuous_ldhoCorr (τ_c ω_d : ℝ) : Continuous (ldhoCorr τ_c ω_d) := by
  rw [show ldhoCorr τ_c ω_d = _ from funext (ldhoCorr_def τ_c ω_d)]; fun_prop

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun τ : ℝ ↦ Real.exp (-α * |τ|)) := by
  have hIic : IntegrableOn (fun τ : ℝ ↦ Real.exp (-α * |τ|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hα 0).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [abs_of_nonpos hτ]; ring_nf) measurableSet_Iic
  have hIoi : IntegrableOn (fun τ : ℝ ↦ Real.exp (-α * |τ|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun τ hτ ↦ by rw [abs_of_pos hτ]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- `L¹` integrability of `ldhoCorr τ_c ω_d` on `ℝ` for `0 < τ_c`. -/
theorem integrable_ldhoCorr {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d : ℝ) :
    Integrable (ldhoCorr τ_c ω_d) := by
  set α : ℝ := 1 / (2 * τ_c); have hα : 0 < α := by positivity
  set C : ℝ := 1 + |1 / (2 * ω_d * τ_c)|
  refine ((integrable_exp_neg_mul_abs hα).const_mul C).mono'
    (continuous_ldhoCorr τ_c ω_d).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
  rw [ldhoCorr_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |Real.cos (ω_d * τ) + 1 / (2 * ω_d * τ_c) * Real.sin (ω_d * |τ|)| ≤ C :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul]
      exact add_le_add (Real.abs_cos_le_one _)
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  calc Real.exp (-|τ| / (2 * τ_c)) *
          |Real.cos (ω_d * τ) + 1 / (2 * ω_d * τ_c) * Real.sin (ω_d * |τ|)|
      ≤ Real.exp (-α * |τ|) * C := by
        rw [show -|τ| / (2 * τ_c) = -α * |τ| by dsimp [α]; ring]
        exact mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = C * Real.exp (-α * |τ|) := mul_comm _ _

/-- Normalized angular spectral density of the LDHO correlation function (`α = 1 / (2 * τ_c)`). -/
def ldhoSpectralDensity (τ_c ω_d ω : ℝ) : ℝ :=
  let α := 1 / (2 * τ_c)
  (2 * α * (α ^ 2 + ω_d ^ 2) / Real.pi) /
    ((α ^ 2 + (ω - ω_d) ^ 2) * (α ^ 2 + (ω + ω_d) ^ 2))

/-- Definitional unfolding of `ldhoSpectralDensity`. -/
theorem ldhoSpectralDensity_def (τ_c ω_d ω : ℝ) :
    ldhoSpectralDensity τ_c ω_d ω =
      let α := 1 / (2 * τ_c)
      (2 * α * (α ^ 2 + ω_d ^ 2) / Real.pi) /
        ((α ^ 2 + (ω - ω_d) ^ 2) * (α ^ 2 + (ω + ω_d) ^ 2)) := by rfl

/-- Strict positivity of `ldhoSpectralDensity` for `0 < τ_c`. -/
theorem ldhoSpectralDensity_pos {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d ω : ℝ) :
    0 < ldhoSpectralDensity τ_c ω_d ω := by
  rw [ldhoSpectralDensity_def]
  have : 0 < 1 / (2 * τ_c) := by positivity
  have : 0 < (1 / (2 * τ_c)) ^ 2 + (ω - ω_d) ^ 2 := by positivity
  have : 0 < (1 / (2 * τ_c)) ^ 2 + (ω + ω_d) ^ 2 := by positivity
  positivity

/-- Evenness of `ldhoSpectralDensity`. -/
@[simp] theorem ldhoSpectralDensity_neg (τ_c ω_d ω : ℝ) :
    ldhoSpectralDensity τ_c ω_d (-ω) = ldhoSpectralDensity τ_c ω_d ω := by
  simp only [ldhoSpectralDensity_def]; ring

/-- Continuity of `ldhoSpectralDensity τ_c ω_d` for `0 < τ_c`. -/
theorem continuous_ldhoSpectralDensity {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d : ℝ) :
    Continuous (ldhoSpectralDensity τ_c ω_d) := by
  rw [show ldhoSpectralDensity τ_c ω_d = _ from funext (ldhoSpectralDensity_def τ_c ω_d)]
  refine continuous_const.div (by fun_prop) fun ω ↦ ?_
  have : 0 < 1 / (2 * τ_c) := by positivity
  have : 0 < (1 / (2 * τ_c)) ^ 2 + (ω - ω_d) ^ 2 := by positivity
  have : 0 < (1 / (2 * τ_c)) ^ 2 + (ω + ω_d) ^ 2 := by positivity
  positivity

private lemma continuous_ldhoSpectralDensity_fourier {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d : ℝ) :
    Continuous (fun ξ : ℝ ↦ (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)) :=
  continuous_const.mul
    ((continuous_ldhoSpectralDensity hτ ω_d).comp (continuous_const.mul continuous_id))

private lemma ldhoSpectralDensity_le_cauchy {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d u : ℝ) :
    let α := 1 / (2 * τ_c)
    ldhoSpectralDensity τ_c ω_d u ≤
      (2 * (α ^ 2 + ω_d ^ 2) / (Real.pi * α ^ 3)) * (1 + (u / α) ^ 2)⁻¹ := by
  intro α
  have hα : 0 < α := by positivity
  have hdiff : (α ^ 2 + (u - ω_d) ^ 2) * (α ^ 2 + (u + ω_d) ^ 2) - α ^ 2 * (α ^ 2 + u ^ 2) =
      2 * (α * ω_d) ^ 2 + (α * u) ^ 2 + (u ^ 2 - ω_d ^ 2) ^ 2 := by ring
  have hdenom : α ^ 2 * (α ^ 2 + u ^ 2) ≤ (α ^ 2 + (u - ω_d) ^ 2) * (α ^ 2 + (u + ω_d) ^ 2) := by
    linarith [sq_nonneg (α * ω_d), sq_nonneg (α * u), sq_nonneg (u ^ 2 - ω_d ^ 2)]
  have hle : ldhoSpectralDensity τ_c ω_d u ≤
      (2 * α * (α ^ 2 + ω_d ^ 2) / Real.pi) / (α ^ 2 * (α ^ 2 + u ^ 2)) := by
    rw [ldhoSpectralDensity_def]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
  refine hle.trans_eq ?_
  have h1u : 1 + (u / α) ^ 2 ≠ 0 := by positivity
  field_simp [hα.ne', Real.pi_ne_zero, h1u]

/-- `L¹` integrability of the cycles-frequency spectral density `ξ ↦ 2π f_LDHO(2π ξ)`. -/
theorem integrable_ldhoSpectralDensity_fourier {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d : ℝ) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)) := by
  set α : ℝ := 1 / (2 * τ_c)
  have hα : 0 < α := by positivity
  set C : ℝ := (2 * Real.pi) * (2 * (α ^ 2 + ω_d ^ 2) / (Real.pi * α ^ 3))
  have hinv : Integrable (fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ / α) ^ 2)⁻¹) := by
    have hc : 2 * Real.pi / α ≠ 0 := by positivity
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      integrable_inv_one_add_sq.comp_mul_left' hc
  refine (hinv.const_mul C).mono'
    (continuous_ldhoSpectralDensity_fourier hτ ω_d).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ) :=
    mul_pos (by positivity) (ldhoSpectralDensity_pos hτ ω_d _)
  rw [Real.norm_of_nonneg hpos.le]
  calc (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)
      ≤ (2 * Real.pi) *
          ((2 * (α ^ 2 + ω_d ^ 2) / (Real.pi * α ^ 3)) * (1 + (2 * Real.pi * ξ / α) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (ldhoSpectralDensity_le_cauchy hτ ω_d _) (by positivity)
    _ = C * (1 + (2 * Real.pi * ξ / α) ^ 2)⁻¹ := by dsimp [C]; ring

/-- `L¹` integrability of `ldhoSpectralDensity τ_c ω_d` on `ℝ` for `0 < τ_c`. -/
theorem integrable_ldhoSpectralDensity {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d : ℝ) :
    Integrable (ldhoSpectralDensity τ_c ω_d) := by
  have h := (integrable_ldhoSpectralDensity_fourier hτ ω_d).const_mul (2 * Real.pi)⁻¹
  have heq : (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ * ((2 * Real.pi) *
      ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ))) =
      fun ξ ↦ ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ) := by
    ext ξ; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [heq] at h
  exact (integrable_comp_mul_left_iff (ldhoSpectralDensity τ_c ω_d) (by positivity)).mp h

/-! ### 2. Half-line exponential-trig integrals and Fourier transform -/

private lemma integrableOn_exp_neg_mul_cos {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * Real.cos (ξ * t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integrableOn_exp_neg_mul_sin {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * Real.sin (ξ * t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma tendsto_exp_neg_mul_trig {α a b c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {f g : ℝ → ℝ} (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ -Real.exp (-α * t) * (a * f t + b * g t) / c) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set B : ℝ := (|a| + |b|) / c
  have hB : Tendsto (fun t : ℝ ↦ Real.exp (-α * t) * B) atTop (𝓝 (0 * B)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hα) tendsto_id)).mul_const B
  rw [zero_mul] at hB
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hB
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hc]
  have htri : |a * f t + b * g t| ≤ |a| + |b| :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      simpa [mul_one] using add_le_add
        (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hg t) (abs_nonneg _))
  calc Real.exp (-α * t) * |a * f t + b * g t| / c
      ≤ Real.exp (-α * t) * (|a| + |b|) / c := by gcongr
    _ = Real.exp (-α * t) * B := by dsimp [B]; ring

/-- Half-line cosine Laplace transform `∫_{0}^∞ exp (-α t) cos (ξ t) dt = α / (α² + ξ²)`
for `0 < α`. -/
theorem integral_Ioi_exp_neg_mul_cos {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * Real.cos (ξ * t) = α / (α ^ 2 + ξ ^ 2) := by
  let F : ℝ → ℝ := fun t ↦
    -Real.exp (-α * t) * (α * Real.cos (ξ * t) - ξ * Real.sin (ξ * t)) / (α ^ 2 + ξ ^ 2)
  have hden : 0 < α ^ 2 + ξ ^ 2 := by positivity
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-α * t) * Real.cos (ξ * t)) t := fun t _ ↦ by
    have he := ((hasDerivAt_id t).const_mul (-α)).exp
    have hc := ((hasDerivAt_id t).const_mul ξ).cos
    have hs := ((hasDerivAt_id t).const_mul ξ).sin
    simp only [id_eq] at he hc hs
    refine (((he.neg).mul ((hc.const_mul α).sub (hs.const_mul ξ))).div_const
      (α ^ 2 + ξ ^ 2)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.neg_apply]; field_simp [hden.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [F, neg_mul, sub_eq_add_neg] using
      tendsto_exp_neg_mul_trig hα hden (a := α) (b := -ξ)
        (fun t ↦ Real.abs_cos_le_one (ξ * t)) (fun t ↦ Real.abs_sin_le_one (ξ * t))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_cos hα ξ) hlim]
  simp [F, neg_div]

/-- Half-line sine Laplace transform `∫_{0}^∞ exp (-α t) sin (ξ t) dt = ξ / (α² + ξ²)`
for `0 < α`. -/
theorem integral_Ioi_exp_neg_mul_sin {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * Real.sin (ξ * t) = ξ / (α ^ 2 + ξ ^ 2) := by
  let F : ℝ → ℝ := fun t ↦
    -Real.exp (-α * t) * (α * Real.sin (ξ * t) + ξ * Real.cos (ξ * t)) / (α ^ 2 + ξ ^ 2)
  have hden : 0 < α ^ 2 + ξ ^ 2 := by positivity
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-α * t) * Real.sin (ξ * t)) t := fun t _ ↦ by
    have he := ((hasDerivAt_id t).const_mul (-α)).exp
    have hc := ((hasDerivAt_id t).const_mul ξ).cos
    have hs := ((hasDerivAt_id t).const_mul ξ).sin
    simp only [id_eq] at he hc hs
    refine (((he.neg).mul ((hs.const_mul α).add (hc.const_mul ξ))).div_const
      (α ^ 2 + ξ ^ 2)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]; field_simp [hden.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) :=
    tendsto_exp_neg_mul_trig hα hden (a := α) (b := ξ)
      (fun t ↦ Real.abs_sin_le_one (ξ * t)) (fun t ↦ Real.abs_cos_le_one (ξ * t))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_sin hα ξ) hlim]
  simp [F, neg_div]

/-- Exact Mathlib Fourier transform of `ldhoCorr` (`0 < τ_c`, `0 < ω_d`):
`𝓕 (fun τ : ℝ ↦ (ldhoCorr τ_c ω_d τ : ℂ)) ξ =
  ((2 * π) * ldhoSpectralDensity τ_c ω_d (2 * π * ξ) : ℂ)`. -/
theorem fourier_ldhoCorr {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) (ξ : ℝ) :
    𝓕 (fun τ : ℝ ↦ (ldhoCorr τ_c ω_d τ : ℂ)) ξ =
      ((2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ) : ℂ) := by
  rw [TauCeti.fourier_eq_integral_fourierAtom_mul]
  let g : ℝ → ℂ := fun τ ↦ TauCeti.fourierAtom ξ τ * (ldhoCorr τ_c ω_d τ : ℂ)
  have hg_cont : Continuous g :=
    (TauCeti.continuous_fourierAtom ξ).mul
      (Complex.continuous_ofReal.comp (continuous_ldhoCorr τ_c ω_d))
  have hg_int : Integrable g := (integrable_ldhoCorr hτ ω_d).norm.mono' hg_cont.aestronglyMeasurable
    (ae_of_all _ fun τ ↦ by rw [norm_mul, TauCeti.norm_fourierAtom, one_mul, Complex.norm_real])
  have hsplit : ∫ τ : ℝ, g τ = ∫ τ in Ioi (0 : ℝ), (g τ + g (-τ)) := by
    rw [← integral_add_compl measurableSet_Ioi hg_int, Set.compl_Ioi,
      ← integral_comp_neg_Ioi 0 g, neg_zero,
      ← integral_add hg_int.integrableOn hg_int.comp_neg.integrableOn]
  have hfold : ∫ τ in Ioi (0 : ℝ), (g τ + g (-τ)) =
      ((∫ τ in Ioi (0 : ℝ),
        2 * Real.cos (2 * Real.pi * ξ * τ) * ldhoCorr τ_c ω_d τ : ℝ) : ℂ) := by
    have hpt : ∀ τ : ℝ, g τ + g (-τ) =
        ((2 * Real.cos (2 * Real.pi * ξ * τ) * ldhoCorr τ_c ω_d τ : ℝ) : ℂ) := fun τ ↦ by
      dsimp only [g]; rw [ldhoCorr_neg, ← add_mul]
      have hatom : TauCeti.fourierAtom ξ τ + TauCeti.fourierAtom ξ (-τ) =
          ((2 * Real.cos (2 * Real.pi * ξ * τ) : ℝ) : ℂ) := by
        simp only [TauCeti.fourierAtom_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        set θ : ℝ := 2 * Real.pi * ξ * τ
        have h1 : -2 * (Real.pi : ℂ) * Complex.I * ((ξ * τ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I :=
          by dsimp [θ]; push_cast; ring
        have h2 : -2 * (Real.pi : ℂ) * Complex.I * ((ξ * -τ : ℝ) : ℂ) = ((θ : ℝ) : ℂ) * Complex.I :=
          by dsimp [θ]; push_cast; ring
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
          Complex.sin_neg]
        push_cast; ring
      rw [hatom, ← Complex.ofReal_mul]
    simp_rw [hpt, integral_complex_ofReal]
  rw [hsplit, hfold, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  set u : ℝ := 2 * Real.pi * ξ; set α : ℝ := 1 / (2 * τ_c); have hα : 0 < α := by positivity
  have htrig : ∀ τ ∈ Ioi (0 : ℝ),
      2 * Real.cos (u * τ) * ldhoCorr τ_c ω_d τ =
        (Real.exp (-α * τ) * Real.cos ((u - ω_d) * τ) +
          Real.exp (-α * τ) * Real.cos ((u + ω_d) * τ)) +
        ((α / ω_d) * (Real.exp (-α * τ) * Real.sin ((u + ω_d) * τ)) -
          (α / ω_d) * (Real.exp (-α * τ) * Real.sin ((u - ω_d) * τ))) := fun τ hτ_pos ↦ by
    rw [ldhoCorr_of_nonneg τ_c ω_d (le_of_lt hτ_pos)]
    have hc : 2 * Real.cos (u * τ) * Real.cos (ω_d * τ) =
        Real.cos ((u - ω_d) * τ) + Real.cos ((u + ω_d) * τ) := by
      rw [Real.two_mul_cos_mul_cos, sub_mul, add_mul]
    have hs : 2 * Real.cos (u * τ) * Real.sin (ω_d * τ) =
        Real.sin ((u + ω_d) * τ) - Real.sin ((u - ω_d) * τ) := by
      rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    rw [show -τ / (2 * τ_c) = -α * τ by dsimp [α]; ring,
      show 1 / (2 * ω_d * τ_c) = α / ω_d by dsimp [α]; ring]
    linear_combination Real.exp (-α * τ) * hc + (α / ω_d) * Real.exp (-α * τ) * hs
  rw [setIntegral_congr_fun measurableSet_Ioi htrig]
  have hc1 := integrableOn_exp_neg_mul_cos hα (u - ω_d)
  have hc2 := integrableOn_exp_neg_mul_cos hα (u + ω_d)
  have hs1 := (integrableOn_exp_neg_mul_sin hα (u + ω_d)).const_mul (α / ω_d)
  have hs2 := (integrableOn_exp_neg_mul_sin hα (u - ω_d)).const_mul (α / ω_d)
  have hc_add : IntegrableOn (fun τ : ℝ ↦ Real.exp (-α * τ) * Real.cos ((u - ω_d) * τ) +
      Real.exp (-α * τ) * Real.cos ((u + ω_d) * τ)) (Ioi 0) := hc1.add hc2
  have hs_sub : IntegrableOn (fun τ : ℝ ↦
      (α / ω_d) * (Real.exp (-α * τ) * Real.sin ((u + ω_d) * τ)) -
      (α / ω_d) * (Real.exp (-α * τ) * Real.sin ((u - ω_d) * τ))) (Ioi 0) := hs1.sub hs2
  rw [integral_add hc_add hs_sub, integral_add hc1 hc2, integral_sub hs1 hs2,
    integral_const_mul, integral_const_mul,
    integral_Ioi_exp_neg_mul_cos hα (u - ω_d), integral_Ioi_exp_neg_mul_cos hα (u + ω_d),
    integral_Ioi_exp_neg_mul_sin hα (u + ω_d), integral_Ioi_exp_neg_mul_sin hα (u - ω_d),
    ldhoSpectralDensity_def]
  have hd1 : α ^ 2 + (u - ω_d) ^ 2 ≠ 0 := by positivity
  have hd2 : α ^ 2 + (u + ω_d) ^ 2 ≠ 0 := by positivity
  dsimp [α, u] at hd1 hd2 ⊢
  field_simp [hω.ne', hτ.ne', Real.pi_ne_zero, hd1, hd2]; ring

/-! ### 3. Spectral representation and strict positive definiteness -/

/-- Spectral measure on cycles-frequency `ξ : ℝ` whose Fourier-atom transform recovers
`ldhoCorr τ_c ω_d`. -/
def ldhoSpectralMeasure (τ_c ω_d : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ : ℝ ↦
    ENNReal.ofReal ((2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ))

/-- Definitional unfolding of `ldhoSpectralMeasure`. -/
theorem ldhoSpectralMeasure_def (τ_c ω_d : ℝ) :
    ldhoSpectralMeasure τ_c ω_d = volume.withDensity fun ξ : ℝ ↦
      ENNReal.ofReal ((2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)) := by rfl

/-- `ldhoSpectralMeasure τ_c ω_d` is a finite Borel measure for `0 < τ_c`. -/
theorem isFiniteMeasure_ldhoSpectralMeasure {τ_c : ℝ} (hτ : 0 < τ_c) (ω_d : ℝ) :
    IsFiniteMeasure (ldhoSpectralMeasure τ_c ω_d) := by
  rw [ldhoSpectralMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_ldhoSpectralDensity_fourier hτ ω_d).hasFiniteIntegral

/-- Exact Fourier-atom representation `∫ ξ, fourierAtom τ ξ ∂(ldhoSpectralMeasure τ_c ω_d) =
ldhoCorr τ_c ω_d τ` for `0 < τ_c`, `0 < ω_d`, proved by Fourier inversion. -/
theorem integral_fourierAtom_ldhoSpectralMeasure {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d)
    (τ : ℝ) :
    ∫ ξ : ℝ, TauCeti.fourierAtom τ ξ ∂(ldhoSpectralMeasure τ_c ω_d) =
      (ldhoCorr τ_c ω_d τ : ℂ) := by
  let g : ℝ → ℝ := fun ξ ↦ (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)
  have hg_pos : ∀ ξ : ℝ, 0 < g ξ := fun ξ ↦
    mul_pos (by positivity) (ldhoSpectralDensity_pos hτ ω_d _)
  have hg_cont : Continuous g := continuous_ldhoSpectralDensity_fourier hτ ω_d
  have hg_int : Integrable g := integrable_ldhoSpectralDensity_fourier hτ ω_d
  let f : ℝ → ℂ := fun x ↦ (ldhoCorr τ_c ω_d x : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_ldhoCorr τ_c ω_d)
  have hf_int : Integrable f := (integrable_ldhoCorr hτ ω_d).ofReal
  have hFf_eq : 𝓕 f = fun ξ : ℝ ↦ (g ξ : ℂ) := funext fun ξ ↦ by
    simpa [f, g, Complex.ofReal_mul] using fourier_ldhoCorr hτ hω ξ
  have hFf_int : Integrable (𝓕 f) := hFf_eq ▸ hg_int.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (-τ)
  rw [Real.fourierInv_eq, hFf_eq] at hinv
  have hmeas : AEMeasurable (fun ξ : ℝ ↦ ENNReal.ofReal (g ξ)) volume :=
    (hg_cont.measurable.ennreal_ofReal).aemeasurable
  rw [ldhoSpectralMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrewrite :
      (∫ ξ : ℝ, (ENNReal.ofReal (g ξ)).toReal • TauCeti.fourierAtom τ ξ) =
        ∫ ξ : ℝ, Real.fourierChar ⟪ξ, -τ⟫_ℝ • (g ξ : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_pos ξ).le, Complex.real_smul, Circle.smul_def, smul_eq_mul,
      TauCeti.fourierAtom_eq_fourierChar, inner_neg_right, mul_comm]
  rw [hrewrite, hinv]
  simp [f, ldhoCorr_neg]

/-- `ldhoSpectralMeasure τ_c ω_d` is a probability measure for `0 < τ_c`, `0 < ω_d`. -/
theorem isProbabilityMeasure_ldhoSpectralMeasure {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) :
    IsProbabilityMeasure (ldhoSpectralMeasure τ_c ω_d) := by
  have _ : IsFiniteMeasure (ldhoSpectralMeasure τ_c ω_d) :=
    isFiniteMeasure_ldhoSpectralMeasure hτ ω_d
  have h0 := integral_fourierAtom_ldhoSpectralMeasure hτ hω 0
  simp only [TauCeti.fourierAtom_zero_left, ldhoCorr_zero, Complex.ofReal_one, integral_const,
    Complex.real_smul, mul_one, Complex.ofReal_eq_one] at h0
  exact isProbabilityMeasure_iff_real.mpr h0

/-- Normalization `∫ ω, ldhoSpectralDensity τ_c ω_d ω = 1` for `0 < τ_c`, `0 < ω_d`. -/
@[simp] theorem integral_ldhoSpectralDensity {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) :
    ∫ ω : ℝ, ldhoSpectralDensity τ_c ω_d ω = 1 := by
  let g : ℝ → ℝ := fun ξ ↦ (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)
  have hg_pos : ∀ ξ : ℝ, 0 < g ξ := fun ξ ↦
    mul_pos (by positivity) (ldhoSpectralDensity_pos hτ ω_d _)
  have _ : IsProbabilityMeasure (ldhoSpectralMeasure τ_c ω_d) :=
    isProbabilityMeasure_ldhoSpectralMeasure hτ hω
  have h1 : (∫ _ : ℝ, (1 : ℝ) ∂ldhoSpectralMeasure τ_c ω_d) = 1 := by simp
  rw [ldhoSpectralMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      ((continuous_ldhoSpectralDensity_fourier hτ ω_d).measurable.ennreal_ofReal).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  have h2 : (∫ ξ : ℝ, (ENNReal.ofReal (g ξ)).toReal • (1 : ℝ)) =
      ∫ ω : ℝ, ldhoSpectralDensity τ_c ω_d ω := by
    have hpt : (fun ξ : ℝ ↦ (ENNReal.ofReal (g ξ)).toReal • (1 : ℝ)) = g := funext fun ξ ↦ by
      rw [ENNReal.toReal_ofReal (hg_pos ξ).le, smul_eq_mul, mul_one]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [hpt, show g = fun ξ ↦ (2 * Real.pi) * ldhoSpectralDensity τ_c ω_d (2 * Real.pi * ξ)
        from rfl,
      integral_const_mul,
      Measure.integral_comp_mul_left (ldhoSpectralDensity τ_c ω_d) (2 * Real.pi),
      smul_eq_mul, abs_of_pos (inv_pos.mpr h2pi), mul_inv_cancel_left₀ h2pi.ne']
  exact h2.symm.trans h1

/-- **Strict difference-positive-definiteness of `ldhoCorr`** (`0 < τ_c`, `0 < ω_d`) via Bochner's
open-support theorem applied to `ldhoSpectralMeasure`. -/
theorem isStrictlyPositiveDefiniteSub_ldhoCorr {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) :
    TauCeti.IsStrictlyPositiveDefiniteSub (fun τ : ℝ ↦ (ldhoCorr τ_c ω_d τ : ℂ)) := by
  let μ : Measure ℝ := ldhoSpectralMeasure τ_c ω_d
  have _ : IsFiniteMeasure μ := isFiniteMeasure_ldhoSpectralMeasure hτ ω_d
  have hac : volume ≪ μ := withDensity_absolutelyContinuous'
    ((continuous_ldhoSpectralDensity_fourier hτ ω_d).measurable.ennreal_ofReal).aemeasurable
    (ae_of_all _ fun ξ ↦ (ENNReal.ofReal_pos.mpr
      (mul_pos (by positivity) (ldhoSpectralDensity_pos hτ ω_d _))).ne')
  have hopen_pos : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set ℝ, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0 :=
    ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ 0⟩, fun W hW hWne _ h0 ↦
      hW.measure_ne_zero volume hWne (hac h0)⟩
  have hstrict := TauCeti.isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ hopen_pos
  exact (funext (integral_fourierAtom_ldhoSpectralMeasure hτ hω)) ▸ hstrict

/-- **Strict positive definiteness of the LDHO correlation kernel** (`0 < τ_c`, `0 < ω_d`) in the
sense of `Matrix.IsStrictlyPosDef`. -/
theorem isStrictlyPosDef_ldhoCorr {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) :
    Matrix.IsStrictlyPosDef (fun s t : ℝ ↦ ldhoCorr τ_c ω_d (s - t)) :=
  (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
    (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp (isStrictlyPositiveDefiniteSub_ldhoCorr hτ hω))

/-- **Strict positive definiteness of the LDHO covariance kernel** (`σ ≠ 0`, `0 < τ_c`, `0 < ω_d`)
in the sense of `Matrix.IsStrictlyPosDef`. -/
theorem isStrictlyPosDef_ldhoCovKernel {σ τ_c ω_d : ℝ} (hσ : σ ≠ 0) (hτ : 0 < τ_c)
    (hω : 0 < ω_d) : Matrix.IsStrictlyPosDef (ldhoCovKernel σ τ_c ω_d) :=
  (show ldhoCovKernel σ τ_c ω_d = fun s t : ℝ ↦ σ ^ 2 * ldhoCorr τ_c ω_d (s - t) from rfl) ▸
    (isStrictlyPosDef_ldhoCorr hτ hω).const_mul_of_pos (sq_pos_of_ne_zero hσ)

/-- **Strict positive definiteness of `ldhoCovKernel`** (`σ ≠ 0`, `0 < τ_c`, `0 < ω_d`) in the
sense of `Matrix.IsStrictlyPosDefKernel`. -/
theorem isStrictlyPosDefKernel_ldhoCovKernel {σ τ_c ω_d : ℝ} (hσ : σ ≠ 0) (hτ : 0 < τ_c)
    (hω : 0 < ω_d) : Matrix.IsStrictlyPosDefKernel (ldhoCovKernel σ τ_c ω_d) :=
  Matrix.isStrictlyPosDefKernel_iff_forall_posDef.mpr
    (Matrix.isStrictlyPosDef_iff.mp (isStrictlyPosDef_ldhoCovKernel hσ hτ hω)).2

/-- **Positive semidefiniteness of `ldhoCorr` and `ldhoCovKernel`** for all `σ : ℝ`, `0 < τ_c`,
`0 < ω_d`. -/
theorem posSemidef_ldhoCovKernel (σ : ℝ) {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) :
    Matrix.PosSemidef (fun s t : ℝ ↦ ldhoCorr τ_c ω_d (s - t)) ∧
      Matrix.PosSemidef (ldhoCovKernel σ τ_c ω_d) := by
  have hcorr := (isStrictlyPosDef_ldhoCorr hτ hω).posSemidef
  have hcov : ldhoCovKernel σ τ_c ω_d = σ ^ 2 • fun s t : ℝ ↦ ldhoCorr τ_c ω_d (s - t) := by
    ext s t; simp [ldhoCovKernel_def]
  exact ⟨hcorr, hcov ▸ hcorr.smul (sq_nonneg σ)⟩

/-- For any injective sampling schedule `t : ι → ℝ` (`σ ≠ 0`, `0 < τ_c`, `0 < ω_d`), the LDHO
covariance Gram matrix and its nugget-regularized perturbation `+ σ_ε² • 1` are `Matrix.PosDef`. -/
theorem posDef_ldhoCovKernel_gram {σ τ_c ω_d : ℝ} (hσ : σ ≠ 0) (hτ : 0 < τ_c) (hω : 0 < ω_d)
    {ι : Type*} [DecidableEq ι] {t : ι → ℝ} (ht : Function.Injective t) (σ_ε : ℝ) :
    (Matrix.of fun i j ↦ ldhoCovKernel σ τ_c ω_d (t i) (t j)).PosDef ∧
      ((Matrix.of fun i j ↦ ldhoCovKernel σ τ_c ω_d (t i) (t j)) +
        σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := by
  have hpd := (isStrictlyPosDefKernel_ldhoCovKernel hσ hτ hω).posDef_of_injective ht
  exact ⟨hpd, hpd.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg σ_ε))⟩

/-- MVN `CFC.sqrt` simulation (Section 6.3, L1565–1577) with LDHO covariance matrix `C_Y` at
times `t : Fin N → ℝ` yields a valid `IsKappaLogNormalProcess` realization. -/
theorem mvnSimulation_ldho_isKappaLogNormalProcess {N : ℕ} (t : Fin N → ℝ) (σ : ℝ)
    {τ_c ω_d : ℝ} (hτ : 0 < τ_c) (hω : 0 < ω_d) (μ κ : ℝ) :
    let C_Y : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ ldhoCovKernel σ τ_c ω_d (t i) (t j)
    let P := stdGaussian (EuclideanSpace ℝ (Fin N))
    let X : Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun i z ↦ Real.kappaExp κ (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C_Y) z i)
    C_Y.PosSemidef ∧ IsKappaLogNormalProcess X P (fun _ ↦ μ) C_Y κ := by
  intro C_Y P X
  have hpsd : C_Y.PosSemidef := (posSemidef_ldhoCovKernel σ hτ hω).2.submatrix t
  exact ⟨hpsd, (mvnSimulation_sqrt_and_corr hpsd μ 1 κ).1⟩

/-- Non-vacuity witness for the Section 6.3 study design parameters `(μ, σ, κ, τ_c, ω_d) =
(1, 1, 3, 30, 2 * π / 50)` on `![0, 25]`: the LDHO covariance matrix is `PosDef` despite
strictly negative correlation `ldhoCovKernel 1 30 (2 * π / 50) 0 25 = -exp (-5 / 12) < 0`,
and `CFC.sqrt` MVN simulation produces a valid `κ`-lognormal process. -/
theorem ldhoCovKernel_witness :
    let t : Fin 2 → ℝ := ![0, 25]
    let ω_d : ℝ := 2 * Real.pi / 50
    let C_Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ ldhoCovKernel 1 30 ω_d (t i) (t j)
    C_Y.PosDef ∧ ldhoCovKernel 1 30 ω_d 0 25 = -Real.exp (-5 / 12) ∧
      ldhoCovKernel 1 30 ω_d 0 25 < 0 ∧ IsKappaLogNormalProcess
        (fun i z ↦ Real.kappaExp 3 (1 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C_Y) z i))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 1) C_Y 3 := by
  intro t ω_d C_Y
  have hinj : Function.Injective t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
  have hpd := (posDef_ldhoCovKernel_gram (σ := 1) (τ_c := 30) (ω_d := ω_d)
    one_ne_zero (by norm_num) (by dsimp [ω_d]; positivity) hinj 0).1
  have hneg_val : ldhoCovKernel 1 30 ω_d 0 25 = -Real.exp (-5 / 12) := by
    rw [ldhoCovKernel_def, ldhoCorr_def]
    have hcos : Real.cos (ω_d * ((0 : ℝ) - 25)) = -1 := by
      rw [show ω_d * ((0 : ℝ) - 25) = -Real.pi by dsimp [ω_d]; ring, Real.cos_neg, Real.cos_pi]
    have hsin : Real.sin (ω_d * |(0 : ℝ) - 25|) = 0 := by
      rw [show |(0 : ℝ) - 25| = 25 by norm_num,
        show ω_d * 25 = Real.pi by dsimp [ω_d]; ring, Real.sin_pi]
    rw [hcos, hsin]
    norm_num [show (-(25 : ℝ) / (2 * 30)) = -5 / 12 by norm_num]
  have hneg : ldhoCovKernel 1 30 ω_d 0 25 < 0 := hneg_val ▸ neg_lt_zero.mpr (Real.exp_pos _)
  have hsim := (mvnSimulation_ldho_isKappaLogNormalProcess t 1 (τ_c := 30) (ω_d := ω_d)
    (by norm_num) (by positivity) 1 3).2
  exact ⟨hpd, hneg_val, hneg, hsim⟩

end Papers.arxiv_2505_14713
