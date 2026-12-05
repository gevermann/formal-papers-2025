module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Jaech, Alan Joseph, "Further
   Improvements to the Lower Bound for an Autoconvolution Inequality", arXiv:2508.02803 (v2),
   https://arxiv.org/abs/2508.02803v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Autoconvolution Inequality and Its Trivial Upper Bound

This module formalizes the $L^2 / (L^\infty L^1)$ ratio, the autoconvolution constant $c$,
and the elementary Hölder upper bound $c \le 1$ together with the indicator-function equality
characterization from Section 1 of Aaron Jaech and Alan Joseph,
*Further Improvements to the Lower Bound for an Autoconvolution Inequality* (`arXiv:2508.02803v2`).

## Main declarations

- `Papers.«arxiv-2508.02803».l2ToL1LInfRatio`: the scale-invariant functional
  $\|F\|_{L^2(\mu)}^2 / (\|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)})$.
- `Papers.«arxiv-2508.02803».autoconvolution`: the self-convolution $f * f$ on $\mathbb{R}$
  with respect to Lebesgue measure.
- `Papers.«arxiv-2508.02803».autoconvolutionRatio`: the functional evaluated at $F = f * f$.
- `Papers.«arxiv-2508.02803».autoconvolutionConstant`: the supremum $c$ over nonnegative
  $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$.
- `Papers.«arxiv-2508.02803».eLpNorm_sq_le_top_mul_one`: extended-real inequality
  $\|F\|_{L^2(\mu)}^2 \le \|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)}$.
- `Papers.«arxiv-2508.02803».l2ToL1LInfRatio_le_one`: real upper bound
  $\|F\|_{L^2(\mu)}^2 / (\|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)}) \le 1$.
- `Papers.«arxiv-2508.02803».l2ToL1LInfRatio_indicator_eq_one` and
  `Papers.«arxiv-2508.02803».l2ToL1LInfRatio_eq_one_iff`: equality holds if and only if
  $|F|$ is almost everywhere a nonzero scalar multiple of an indicator function.
- `Papers.«arxiv-2508.02803».autoconvolutionConstant_le_one` and
  `Papers.«arxiv-2508.02803».le_autoconvolutionConstant`: upper and lower bounds for $c$.

## Source correspondence

- Section 1 (`main.tex`, lines 85–95): upper bound $1$,
  equality characterization for indicator functions, definition of $c$, and $c \le 1$.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02803

section GeneralMeasure

variable {α : Type*} [MeasurableSpace α]

/-- The scale-invariant ratio $\|F\|_{L^2(\mu)}^2 / (\|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)})$
for a real-valued function `F` on a measure space `(α, μ)`. -/
noncomputable def l2ToL1LInfRatio (F : α → ℝ) (μ : Measure α) : ℝ :=
  (eLpNorm F 2 μ).toReal ^ 2 / ((eLpNorm F ⊤ μ).toReal * (eLpNorm F 1 μ).toReal)

theorem l2ToL1LInfRatio_def (F : α → ℝ) (μ : Measure α) :
    l2ToL1LInfRatio F μ =
      (eLpNorm F 2 μ).toReal ^ 2 / ((eLpNorm F ⊤ μ).toReal * (eLpNorm F 1 μ).toReal) := by
  unfold l2ToL1LInfRatio
  rfl

@[simp]
theorem l2ToL1LInfRatio_zero (μ : Measure α) :
    l2ToL1LInfRatio (0 : α → ℝ) μ = 0 := by
  simp [l2ToL1LInfRatio]

/-- Extended-real Hölder bound $\|F\|_{L^2(\mu)}^2 \le \|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)}$
for any function `F : α → ℝ`. -/
theorem eLpNorm_sq_le_top_mul_one (μ : Measure α) (F : α → ℝ) :
    eLpNorm F 2 μ ^ 2 ≤ eLpNorm F ⊤ μ * eLpNorm F 1 μ := by
  by_cases hF : AEStronglyMeasurable F μ
  · rw [eLpNorm_exponent_top hF]
    by_cases htop : eLpNormEssSup F μ = ∞
    · rw [htop]
      by_cases h1 : eLpNorm F 1 μ = 0
      · have hzero : F =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff one_ne_zero).mp h1
        rw [eLpNorm_congr_ae hzero]
        simp
      · rw [ENNReal.top_mul h1]
        exact le_top
    · have h2 : eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ := by
        have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        have hpt : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hF]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [h2, eLpNorm_one_eq_lintegral_eNorm hF, ← lintegral_const_mul' _ _ htop]
      refine lintegral_mono_ae ?_
      filter_upwards [eNorm_ae_le_eLpNormEssSup F μ] with x hx
      rw [ENNReal.rpow_two, sq]
      exact mul_le_mul_left hx ‖F x‖ₑ
  · simp [eLpNorm_of_not_aestronglyMeasurable hF]

/-- Real-valued Hölder upper bound
$\|F\|_{L^2(\mu)}^2 / (\|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)}) \le 1$
for every function `F : α → ℝ`. -/
theorem l2ToL1LInfRatio_le_one (μ : Measure α) (F : α → ℝ) :
    l2ToL1LInfRatio F μ ≤ 1 := by
  rw [l2ToL1LInfRatio_def]
  have hden_nonneg : 0 ≤ (eLpNorm F ⊤ μ).toReal * (eLpNorm F 1 μ).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  by_cases hden : (eLpNorm F ⊤ μ).toReal * (eLpNorm F 1 μ).toReal = 0
  · simp [hden]
  · have hden_pos : 0 < (eLpNorm F ⊤ μ).toReal * (eLpNorm F 1 μ).toReal :=
      lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    have htop_ne : eLpNorm F ⊤ μ ≠ ∞ := by
      intro h
      simp [h] at hden
    have hone_ne : eLpNorm F 1 μ ≠ ∞ := by
      intro h
      simp [h] at hden
    have h2_ne : eLpNorm F 2 μ ^ 2 ≠ ∞ := by
      have hlt : eLpNorm F 2 μ ^ 2 < ∞ :=
        lt_of_le_of_lt (eLpNorm_sq_le_top_mul_one μ F)
          (ENNReal.mul_lt_top htop_ne.lt_top hone_ne.lt_top)
      exact hlt.ne
    rw [div_le_one hden_pos, ← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
    exact (ENNReal.toReal_le_toReal h2_ne (ENNReal.mul_ne_top htop_ne hone_ne)).mpr
      (eLpNorm_sq_le_top_mul_one μ F)

/-- An indicator function $\mathbf{1}_E$ of a measurable set $E$ with $0 < \mu(E) < \infty$
attains equality in the $L^2 / (L^\infty L^1)$ bound. -/
theorem l2ToL1LInfRatio_indicator_eq_one (μ : Measure α) {E : Set α}
    (hE : MeasurableSet E) (hE0 : μ E ≠ 0) (hEt : μ E ≠ ∞) :
    l2ToL1LInfRatio (E.indicator (fun _ ↦ (1 : ℝ))) μ = 1 := by
  have h1 : eLpNorm (E.indicator (fun _ ↦ (1 : ℝ))) 1 μ = μ E := by
    rw [eLpNorm_indicator_const hE.nullMeasurableSet one_ne_zero ENNReal.coe_ne_top]
    simp
  have h2 : eLpNorm (E.indicator (fun _ ↦ (1 : ℝ))) 2 μ = μ E ^ ((1 : ℝ) / 2) := by
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [eLpNorm_indicator_const hE.nullMeasurableSet hp0 ENNReal.coe_ne_top]
    simp
  have htop : eLpNorm (E.indicator (fun _ ↦ (1 : ℝ))) ⊤ μ = 1 := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_const.indicator hE),
      eLpNormEssSup_indicator_const_eq E (1 : ℝ) hE0]
    simp
  rw [l2ToL1LInfRatio_def, h1, h2, htop]
  simp only [ENNReal.toReal_one, one_mul]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hhalf : ((1 : ℝ) / 2) * (2 : ℕ) = 1 := by norm_num
  rw [hhalf, ENNReal.rpow_one]
  have hpos : 0 < (μ E).toReal := ENNReal.toReal_pos hE0 hEt
  exact div_self hpos.ne'

/-- Equality characterization for the $L^2 / (L^\infty L^1)$ ratio: for an `AEStronglyMeasurable`
function `F` with positive finite $L^1$ and $L^\infty$ norms, the ratio equals `1` if and only
if $|F|$ takes values in $\{0, \|F\|_{L^\infty}\}$ almost everywhere (i.e., $|F|$ is a scalar
multiple of an indicator function almost everywhere). -/
theorem l2ToL1LInfRatio_eq_one_iff (μ : Measure α) {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ)
    (h1_pos : eLpNorm F 1 μ ≠ 0) (h1_fin : eLpNorm F 1 μ ≠ ∞)
    (htop_pos : eLpNorm F ⊤ μ ≠ 0) (htop_fin : eLpNorm F ⊤ μ ≠ ∞) :
    l2ToL1LInfRatio F μ = 1 ↔
      ∀ᵐ x ∂μ, |F x| = 0 ∨ |F x| = (eLpNorm F ⊤ μ).toReal := by
  have h1_rpos : 0 < (eLpNorm F 1 μ).toReal := ENNReal.toReal_pos h1_pos h1_fin
  have htop_rpos : 0 < (eLpNorm F ⊤ μ).toReal := ENNReal.toReal_pos htop_pos htop_fin
  have hden_pos : 0 < (eLpNorm F ⊤ μ).toReal * (eLpNorm F 1 μ).toReal :=
    mul_pos htop_rpos h1_rpos
  have h2_enorm : eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ := by
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.coe_ne_top hF]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2_sq_eq : (eLpNorm F 2 μ).toReal ^ 2 = ∫ x, |F x| ^ 2 ∂μ := by
    have hae2 : AEStronglyMeasurable (fun x ↦ |F x| ^ 2) μ := hF.norm.pow 2
    rw [← ENNReal.toReal_pow, h2_enorm, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hae2]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, sq, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← sq]
  have h1_eq : (eLpNorm F 1 μ).toReal = ∫ x, |F x| ∂μ := by
    have hae1 : AEStronglyMeasurable (fun x ↦ |F x|) μ := hF.norm
    rw [eLpNorm_one_eq_lintegral_eNorm hF, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ abs_nonneg _) hae1]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
  have hint1 : Integrable (fun x ↦ |F x|) μ :=
    (memLp_one_iff_integrable.mp (lt_top_iff_ne_top.mpr h1_fin)).norm
  have h2_fin : eLpNorm F 2 μ ≠ ∞ := by
    have hlt : eLpNorm F 2 μ ^ 2 < ∞ :=
      lt_of_le_of_lt (eLpNorm_sq_le_top_mul_one μ F)
        (ENNReal.mul_lt_top htop_fin.lt_top h1_fin.lt_top)
    intro h2
    rw [h2] at hlt
    simp at hlt
  have hint2 : Integrable (fun x ↦ |F x| ^ 2) μ := by
    have hae2 : AEStronglyMeasurable (fun x ↦ |F x| ^ 2) μ := hF.norm.pow 2
    refine ⟨hae2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h2_eq : ∫⁻ x, ‖|F x| ^ 2‖ₑ ∂μ = eLpNorm F 2 μ ^ 2 := by
      rw [h2_enorm]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, abs_pow, abs_abs,
        ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    rw [h2_eq]
    exact ENNReal.pow_lt_top h2_fin.lt_top
  set M := (eLpNorm F ⊤ μ).toReal
  have hae_le : ∀ᵐ x ∂μ, |F x| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup F μ] with x hx
    rw [← eLpNorm_exponent_top hF] at hx
    have hle := (ENNReal.toReal_le_toReal eNorm_ne_top htop_fin).mpr hx
    simpa [M, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hle
  have hdiff_nonneg : ∀ᵐ x ∂μ, 0 ≤ |F x| * (M - |F x|) := by
    filter_upwards [hae_le] with x hx
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hx)
  have hint_diff : Integrable (fun x ↦ |F x| * (M - |F x|)) μ := by
    have : (fun x ↦ |F x| * (M - |F x|)) = (fun x ↦ M * |F x| - |F x| ^ 2) := by
      ext x; ring
    rw [this]
    exact (hint1.const_mul M).sub hint2
  have hint_diff_eq :
      ∫ x, |F x| * (M - |F x|) ∂μ = M * (eLpNorm F 1 μ).toReal - (eLpNorm F 2 μ).toReal ^ 2 := by
    have : (fun x ↦ |F x| * (M - |F x|)) = (fun x ↦ M * |F x| - |F x| ^ 2) := by
      ext x; ring
    rw [this, integral_sub (hint1.const_mul M) hint2, integral_const_mul, h1_eq, h2_sq_eq]
  rw [l2ToL1LInfRatio_def, div_eq_one_iff_eq hden_pos.ne', eq_comm, ← sub_eq_zero,
    ← hint_diff_eq, integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hint_diff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with x hx
    rcases mul_eq_zero.mp hx with h0 | hM
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hM).symm
  · filter_upwards [h] with x hx
    rcases hx with h0 | hM
    · simp [h0]
    · simp [hM]

end GeneralMeasure

section Autoconvolution

/-- The autoconvolution $f * f$ of a real-valued function $f : \mathbb{R} \to \mathbb{R}$
with respect to Lebesgue measure. -/
noncomputable def autoconvolution (f : ℝ → ℝ) : ℝ → ℝ :=
  MeasureTheory.convolution f f (ContinuousLinearMap.mul ℝ ℝ) volume

theorem autoconvolution_def (f : ℝ → ℝ) (t : ℝ) :
    autoconvolution f t = ∫ x, f x * f (t - x) := by
  unfold autoconvolution
  rfl

@[simp]
theorem autoconvolution_zero :
    autoconvolution (0 : ℝ → ℝ) = 0 := by
  simp [autoconvolution]

/-- The autoconvolution objective functional
$\|f * f\|_{L^2(\mathbb{R})}^2 / (\|f * f\|_{L^\infty(\mathbb{R})} \|f * f\|_{L^1(\mathbb{R})})$. -/
noncomputable def autoconvolutionRatio (f : ℝ → ℝ) : ℝ :=
  l2ToL1LInfRatio (autoconvolution f) volume

theorem autoconvolutionRatio_def (f : ℝ → ℝ) :
    autoconvolutionRatio f = l2ToL1LInfRatio (autoconvolution f) volume := by
  unfold autoconvolutionRatio
  rfl

@[simp]
theorem autoconvolutionRatio_zero :
    autoconvolutionRatio (0 : ℝ → ℝ) = 0 := by
  simp [autoconvolutionRatio]

/-- For every function $f : \mathbb{R} \to \mathbb{R}$, its autoconvolution ratio is at most $1$. -/
theorem autoconvolutionRatio_le_one (f : ℝ → ℝ) :
    autoconvolutionRatio f ≤ 1 :=
  l2ToL1LInfRatio_le_one volume (autoconvolution f)

/-- The set of achievable autoconvolution ratios over nonnegative functions in
$L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
def autoconvolutionRatioSet : Set ℝ :=
  { r : ℝ | ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ MemLp f 1 volume ∧ MemLp f 2 volume ∧
    r = autoconvolutionRatio f }

theorem zero_mem_autoconvolutionRatioSet :
    (0 : ℝ) ∈ autoconvolutionRatioSet :=
  ⟨0, fun _ ↦ le_rfl, MemLp.zero, MemLp.zero, autoconvolutionRatio_zero.symm⟩

theorem autoconvolutionRatioSet_nonempty :
    autoconvolutionRatioSet.Nonempty :=
  ⟨0, zero_mem_autoconvolutionRatioSet⟩

theorem autoconvolutionRatioSet_bddAbove :
    BddAbove autoconvolutionRatioSet := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, -, -, -, rfl⟩
  exact autoconvolutionRatio_le_one f

/-- The autoconvolution constant
$c = \sup_{f \ge 0,\, f \in L^1 \cap L^2} \|f * f\|_{L^2}^2 /
(\|f * f\|_{L^\infty} \|f * f\|_{L^1})$. -/
noncomputable def autoconvolutionConstant : ℝ :=
  sSup autoconvolutionRatioSet

theorem autoconvolutionConstant_def :
    autoconvolutionConstant = sSup autoconvolutionRatioSet := by
  unfold autoconvolutionConstant
  rfl

/-- Trivial upper bound $c \le 1$ on the autoconvolution constant. -/
theorem autoconvolutionConstant_le_one :
    autoconvolutionConstant ≤ 1 :=
  csSup_le autoconvolutionRatioSet_nonempty (fun _ hr ↦ by
    rcases hr with ⟨f, -, -, -, rfl⟩
    exact autoconvolutionRatio_le_one f)

/-- Any nonnegative function $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ yields a lower bound
`autoconvolutionRatio f ≤ autoconvolutionConstant`. -/
theorem le_autoconvolutionConstant {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf1 : MemLp f 1 volume) (hf2 : MemLp f 2 volume) :
    autoconvolutionRatio f ≤ autoconvolutionConstant :=
  le_csSup autoconvolutionRatioSet_bddAbove ⟨f, hf_nonneg, hf1, hf2, rfl⟩

end Autoconvolution

end Papers.arxiv_2508_02803
