module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2502_08274.MixedPoissonDefs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Normal Variance Mixtures and Point Masses at Zero

This module defines the centered normal variance mixture $\mathcal{N}(0, X)$ associated with a
nonnegative mixing distribution $\mu_X$, establishes its characteristic function
$\mathbb{E}[e^{-t^2 X / 2}]$, moment-generating function $\mathbb{E}[e^{t^2 X / 2}]$, and even/odd
raw moments, and proves the atom-at-zero lower bounds for both $\sqrt{\rho}(Y / \rho - X)$ and
$\mathcal{N}(0, X)$.

## Main declarations

- `Papers.arxiv_2502_08274.normalVarianceMixture`,
  `Papers.arxiv_2502_08274.normalVarianceMixture_def`,
  `Papers.arxiv_2502_08274.normalVarianceMixture_dirac_zero`,
  `Papers.arxiv_2502_08274.normalVarianceMixture_dirac_of_nonneg`.
- `Papers.arxiv_2502_08274.charFun_normalVarianceMixture`,
  `Papers.arxiv_2502_08274.charFun_normalVarianceMixture_map`,
  `Papers.arxiv_2502_08274.integrable_exp_mul_normalVarianceMixture_iff`,
  `Papers.arxiv_2502_08274.mgf_normalVarianceMixture`,
  `Papers.arxiv_2502_08274.mgf_normalVarianceMixture_map`.
- `Papers.arxiv_2502_08274.integrable_pow_two_mul_normalVarianceMixture`,
  `Papers.arxiv_2502_08274.integral_pow_two_mul_normalVarianceMixture`,
  `Papers.arxiv_2502_08274.integrable_pow_two_mul_add_one_normalVarianceMixture`,
  `Papers.arxiv_2502_08274.integral_pow_two_mul_add_one_normalVarianceMixture`.
- `Papers.arxiv_2502_08274.probReal_eq_zero_le_of_hasCondDistrib_poissonRateKernel`,
  `Papers.arxiv_2502_08274.probReal_eq_zero_le_normalVarianceMixture_singleton_zero`,
  `Papers.arxiv_2502_08274.normalVarianceMixture_map_real_singleton_zero`.

## Source correspondence

Source file: `MomSeqLimit.tex` (`arXiv:2502.08274v1`).

- Section 2, Remark 3 on point masses at zero (lines 209–217):
  `probReal_eq_zero_le_of_hasCondDistrib_poissonRateKernel`,
  `probReal_eq_zero_le_normalVarianceMixture_singleton_zero`,
  `normalVarianceMixture_map_real_singleton_zero`.
- Section 2, normal variance mixture $\mathcal{N}(0, X)$ in Theorem 1 (lines 186–188, 304–308) and
  its moments in Theorem 2 (lines 225–231):
  `normalVarianceMixture`, `charFun_normalVarianceMixture`, `mgf_normalVarianceMixture`,
  `integral_pow_two_mul_normalVarianceMixture`,
  `integral_pow_two_mul_add_one_normalVarianceMixture`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2502_08274

/-! ### Centered normal variance mixture `N(0, X)` and point masses at zero -/

private lemma measurable_gaussianReal_zero_toNNReal :
    Measurable fun x : ℝ ↦ gaussianReal 0 (Real.toNNReal x) :=
  measurable_gaussianReal.comp (f := fun x : ℝ ↦ ((0 : ℝ), Real.toNNReal x))
    (measurable_const.prodMk measurable_real_toNNReal)

private noncomputable def normalVarianceKernel : Kernel ℝ ℝ where
  toFun x := gaussianReal 0 (Real.toNNReal x)
  measurable' := measurable_gaussianReal_zero_toNNReal

private lemma normalVarianceKernel_apply (x : ℝ) :
    normalVarianceKernel x = gaussianReal 0 (Real.toNNReal x) := by
  rfl

private instance : IsMarkovKernel normalVarianceKernel where
  isProbabilityMeasure x := by rw [normalVarianceKernel_apply]; infer_instance

/-- Centered normal variance mixture `μX.bind (fun x ↦ gaussianReal 0 (Real.toNNReal x))` on `ℝ`
associated with a mixing measure `μX : Measure ℝ`. -/
def normalVarianceMixture (μX : Measure ℝ) : Measure ℝ :=
  μX.bind fun x : ℝ ↦ gaussianReal 0 (Real.toNNReal x)

/-- Unfolding identity for `Papers.arxiv_2502_08274.normalVarianceMixture`. -/
theorem normalVarianceMixture_def (μX : Measure ℝ) :
    normalVarianceMixture μX = μX.bind fun x : ℝ ↦ gaussianReal 0 (Real.toNNReal x) := by
  rfl

private lemma normalVarianceMixture_eq_comp (μX : Measure ℝ) :
    normalVarianceMixture μX = normalVarianceKernel ∘ₘ μX := by
  rw [normalVarianceMixture_def]
  rfl

/-- `Papers.arxiv_2502_08274.normalVarianceMixture μX` is a finite measure whenever `μX` is
finite. -/
instance instIsFiniteMeasureNormalVarianceMixture (μX : Measure ℝ) [IsFiniteMeasure μX] :
    IsFiniteMeasure (normalVarianceMixture μX) := by
  rw [normalVarianceMixture_eq_comp]
  infer_instance

/-- `Papers.arxiv_2502_08274.normalVarianceMixture μX` is a probability measure whenever `μX` is
a probability measure. -/
instance instIsProbabilityMeasureNormalVarianceMixture (μX : Measure ℝ)
    [IsProbabilityMeasure μX] : IsProbabilityMeasure (normalVarianceMixture μX) := by
  rw [normalVarianceMixture_eq_comp]
  infer_instance

/-- Degenerate zero variance mixing `Measure.dirac 0` gives the point mass `Measure.dirac 0`. -/
@[simp]
theorem normalVarianceMixture_dirac_zero :
    normalVarianceMixture (Measure.dirac 0) = Measure.dirac 0 := by
  rw [normalVarianceMixture_def, Measure.dirac_bind measurable_gaussianReal_zero_toNNReal]
  simp

/-- Mixing against a Dirac mass `Measure.dirac x` at `0 ≤ x` yields
`gaussianReal 0 (⟨x, hx⟩ : ℝ≥0)`. -/
theorem normalVarianceMixture_dirac_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    normalVarianceMixture (Measure.dirac x) = gaussianReal 0 (⟨x, hx⟩ : ℝ≥0) := by
  rw [normalVarianceMixture_def, Measure.dirac_bind measurable_gaussianReal_zero_toNNReal]
  congr 1
  ext
  exact Real.coe_toNNReal x hx

/-- Characteristic function of `normalVarianceMixture μX` for a probability mixing measure `μX`:
`charFun (normalVarianceMixture μX) t = ∫ x, exp (-(t ^ 2 * Real.toNNReal x) / 2) ∂μX`. -/
theorem charFun_normalVarianceMixture (μX : Measure ℝ) [IsProbabilityMeasure μX] (t : ℝ) :
    charFun (normalVarianceMixture μX) t =
      ∫ x : ℝ, Complex.exp (-((t : ℂ) ^ 2 * (Real.toNNReal x : ℂ)) / 2) ∂μX := by
  let f : ℝ → ℂ := fun z ↦ Complex.exp (⟪z, t⟫ * Complex.I)
  have hf_int : Integrable f (normalVarianceKernel ∘ₘ μX) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    simp only [f]
    have hexp : ⟪z, t⟫ * Complex.I = ((⟪z, t⟫ : ℝ) : ℂ) * Complex.I := rfl
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hcomp : ∫ z : ℝ, f z ∂(normalVarianceKernel ∘ₘ μX) =
      ∫ x : ℝ, (∫ z : ℝ, f z ∂normalVarianceKernel x) ∂μX := by
    rw [Measure.comp_eq_comp_const_apply] at hf_int ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hf_int
  rw [charFun_apply, normalVarianceMixture_eq_comp]
  change ∫ z : ℝ, f z ∂(normalVarianceKernel ∘ₘ μX) = _
  rw [hcomp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [normalVarianceKernel_apply]
  change charFun (gaussianReal 0 (Real.toNNReal x)) t = _
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- Characteristic function of `normalVarianceMixture (P.map X)` when `X` is `P`-a.e. measurable
and nonnegative:
`charFun (normalVarianceMixture (P.map X)) t = ∫ ω, exp (-(t ^ 2 * X ω) / 2) ∂P`. -/
theorem charFun_normalVarianceMixture_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X) (t : ℝ) :
    charFun (normalVarianceMixture (P.map X)) t =
      ∫ ω, Complex.exp (-((t : ℂ) ^ 2 * (X ω : ℂ)) / 2) ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  rw [charFun_normalVarianceMixture (P.map X) t, integral_map hX (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [hX_nn] with ω hω
  rw [Real.coe_toNNReal (X ω) hω]

/-- Exponential-integrability characterization for `normalVarianceMixture μX`: `z ↦ exp (t * z)`
is integrable under `normalVarianceMixture μX` if and only if
`x ↦ exp (t ^ 2 * Real.toNNReal x / 2)` is integrable under `μX`. -/
theorem integrable_exp_mul_normalVarianceMixture_iff (μX : Measure ℝ) (t : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (t * z)) (normalVarianceMixture μX) ↔
      Integrable (fun x : ℝ ↦ Real.exp (t ^ 2 * (Real.toNNReal x : ℝ) / 2)) μX := by
  rw [normalVarianceMixture_eq_comp, Measure.integrable_comp_iff (by fun_prop)]
  have h1 : ∀ x : ℝ, Integrable (fun z : ℝ ↦ Real.exp (t * z)) (normalVarianceKernel x) :=
    fun x ↦ by
      rw [normalVarianceKernel_apply]
      exact integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal x) t
  have h2 : (fun x : ℝ ↦ ∫ z : ℝ, ‖Real.exp (t * z)‖ ∂normalVarianceKernel x) =
      fun x : ℝ ↦ Real.exp (t ^ 2 * (Real.toNNReal x : ℝ) / 2) := by
    ext x
    simp only [Real.norm_of_nonneg (Real.exp_nonneg _), normalVarianceKernel_apply]
    change mgf id (gaussianReal 0 (Real.toNNReal x)) t = _
    rw [mgf_id_gaussianReal]
    dsimp only
    congr 1
    ring
  rw [h2]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ae_of_all _ h1, h⟩⟩

/-- Moment-generating function of `normalVarianceMixture μX`: whenever
`x ↦ exp (t ^ 2 * Real.toNNReal x / 2)` is `μX`-integrable,
`mgf id (normalVarianceMixture μX) t = ∫ x, exp (t ^ 2 * Real.toNNReal x / 2) ∂μX`. -/
theorem mgf_normalVarianceMixture {μX : Measure ℝ} {t : ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (t ^ 2 * (Real.toNNReal x : ℝ) / 2)) μX) :
    mgf id (normalVarianceMixture μX) t =
      ∫ x : ℝ, Real.exp (t ^ 2 * (Real.toNNReal x : ℝ) / 2) ∂μX := by
  have hf_int : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (normalVarianceKernel ∘ₘ μX) := by
    rw [← normalVarianceMixture_eq_comp]
    exact (integrable_exp_mul_normalVarianceMixture_iff μX t).mpr hint
  rw [mgf, normalVarianceMixture_eq_comp]
  simp only [id_eq]
  rw [Measure.comp_eq_comp_const_apply] at hf_int ⊢
  rw [Kernel.integral_comp hf_int]
  simp only [Kernel.const_apply, normalVarianceKernel_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change mgf id (gaussianReal 0 (Real.toNNReal x)) t = _
  rw [mgf_id_gaussianReal]
  dsimp only
  congr 1
  ring

/-- Moment-generating function of `normalVarianceMixture (P.map X)` for `0 ≤ᵐ[P] X` when
`ω ↦ exp (t ^ 2 * X ω / 2)` is `P`-integrable. -/
theorem mgf_normalVarianceMixture_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X) {t : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (t ^ 2 * X ω / 2)) P) :
    mgf id (normalVarianceMixture (P.map X)) t =
      ∫ ω, Real.exp (t ^ 2 * X ω / 2) ∂P := by
  have hint_nn : Integrable (fun ω ↦ Real.exp (t ^ 2 * (Real.toNNReal (X ω) : ℝ) / 2)) P := by
    refine hint.congr ?_
    filter_upwards [hX_nn] with ω hω
    rw [Real.coe_toNNReal (X ω) hω]
  have hint_map : Integrable (fun x : ℝ ↦ Real.exp (t ^ 2 * (Real.toNNReal x : ℝ) / 2))
      (P.map X) :=
    (integrable_map_measure (by fun_prop) hX).mpr hint_nn
  rw [mgf_normalVarianceMixture hint_map, integral_map hX (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [hX_nn] with ω hω
  rw [Real.coe_toNNReal (X ω) hω]

/-- Even-order moment integrability for `normalVarianceMixture μX`: if `x ↦ x ^ m` is
`μX`-integrable, then `z ↦ z ^ (2 * m)` is integrable under `normalVarianceMixture μX`. -/
theorem integrable_pow_two_mul_normalVarianceMixture {μX : Measure ℝ} {m : ℕ}
    (hm : Integrable (fun x : ℝ ↦ x ^ m) μX) :
    Integrable (fun z : ℝ ↦ z ^ (2 * m)) (normalVarianceMixture μX) := by
  rw [normalVarianceMixture_eq_comp, Measure.integrable_comp_iff (by fun_prop)]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · rw [normalVarianceKernel_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hLp : MemLp id ((2 * m : ℕ) : ℝ≥0) (gaussianReal 0 (Real.toNNReal x)) :=
        memLp_id_gaussianReal ((2 * m : ℕ) : ℝ≥0)
      have hnorm : Integrable (fun z : ℝ ↦ ‖id z‖ ^ (2 * m))
          (gaussianReal 0 (Real.toNNReal x)) :=
        hLp.integrable_norm_pow (by omega : 2 * m ≠ 0)
      exact hnorm.mono' (by fun_prop) (ae_of_all _ fun z ↦ by simp)
  · have hval : (fun x : ℝ ↦ ∫ z : ℝ, ‖z ^ (2 * m)‖ ∂normalVarianceKernel x) =
        fun x : ℝ ↦ (Real.toNNReal x : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) := by
      ext x
      rw [normalVarianceKernel_apply]
      have hnn : ∀ z : ℝ, ‖z ^ (2 * m)‖ = (z - 0) ^ (2 * m) := fun z ↦ by
        rw [sub_zero, pow_mul, Real.norm_of_nonneg (pow_nonneg (sq_nonneg z) m), ← pow_mul]
      simp_rw [hnn]
      exact TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (Real.toNNReal x) m
    rw [hval]
    refine (hm.norm.mul_const ((2 * m - 1)‼ : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) m) (Nat.cast_nonneg _)),
      Real.norm_eq_abs, abs_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg _) ?_ m)
      (Nat.cast_nonneg _)
    rw [Real.coe_toNNReal']
    exact max_le (le_abs_self x) (abs_nonneg x)

/-- Even raw moments of `normalVarianceMixture μX` for a nonnegative mixing measure `0 ≤ᵐ[μX] id`:
when `x ↦ x ^ m` is `μX`-integrable,
`∫ z, z ^ (2 * m) ∂normalVarianceMixture μX = (2 * m - 1)‼ * ∫ x, x ^ m ∂μX`. -/
theorem integral_pow_two_mul_normalVarianceMixture {μX : Measure ℝ}
    (hμX_nn : 0 ≤ᵐ[μX] (id : ℝ → ℝ)) {m : ℕ} (hm : Integrable (fun x : ℝ ↦ x ^ m) μX) :
    ∫ z, z ^ (2 * m) ∂normalVarianceMixture μX =
      ((2 * m - 1)‼ : ℝ) * ∫ x, x ^ m ∂μX := by
  have hf_int : Integrable (fun z : ℝ ↦ z ^ (2 * m)) (normalVarianceKernel ∘ₘ μX) := by
    rw [← normalVarianceMixture_eq_comp]
    exact integrable_pow_two_mul_normalVarianceMixture hm
  rw [normalVarianceMixture_eq_comp]
  rw [Measure.comp_eq_comp_const_apply] at hf_int ⊢
  rw [Kernel.integral_comp hf_int, ← integral_const_mul]
  simp only [Kernel.const_apply, normalVarianceKernel_apply]
  refine integral_congr_ae ?_
  filter_upwards [hμX_nn] with x hx
  simp only [id_eq] at hx
  have hgauss := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (Real.toNNReal x) m
  simp only [sub_zero, Real.coe_toNNReal x hx] at hgauss
  rw [hgauss, mul_comm]

/-- Odd-order moment integrability for `normalVarianceMixture μX` on a finite mixing space: if
`x ↦ x ^ (m + 1)` is `μX`-integrable, then `z ↦ z ^ (2 * m + 1)` is integrable under
`normalVarianceMixture μX`. -/
theorem integrable_pow_two_mul_add_one_normalVarianceMixture {μX : Measure ℝ}
    [IsFiniteMeasure μX] {m : ℕ} (hm : Integrable (fun x : ℝ ↦ x ^ (m + 1)) μX) :
    Integrable (fun z : ℝ ↦ z ^ (2 * m + 1)) (normalVarianceMixture μX) := by
  rw [normalVarianceMixture_eq_comp, Measure.integrable_comp_iff (by fun_prop)]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · rw [normalVarianceKernel_apply]
    have hLp : MemLp id ((2 * m + 1 : ℕ) : ℝ≥0) (gaussianReal 0 (Real.toNNReal x)) :=
      memLp_id_gaussianReal ((2 * m + 1 : ℕ) : ℝ≥0)
    have hnorm : Integrable (fun z : ℝ ↦ ‖id z‖ ^ (2 * m + 1))
        (gaussianReal 0 (Real.toNNReal x)) :=
      hLp.integrable_norm_pow (by omega : 2 * m + 1 ≠ 0)
    exact hnorm.mono' (by fun_prop) (ae_of_all _ fun z ↦ by simp)
  · let C : ℝ := (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) *
      Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      have harg_pos : 0 < (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.Gamma_pos_of_pos harg_pos).le) (Real.sqrt_nonneg _)
    have hval : (fun x : ℝ ↦ ∫ z : ℝ, ‖z ^ (2 * m + 1)‖ ∂normalVarianceKernel x) =
        fun x : ℝ ↦ C * (Real.toNNReal x : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
      ext x
      rw [normalVarianceKernel_apply]
      have habs : ∀ z : ℝ, ‖z ^ (2 * m + 1)‖ = |z - 0| ^ (2 * m + 1) := fun z ↦ by
        rw [sub_zero, Real.norm_eq_abs, abs_pow]
      simp_rw [habs]
      rw [TauCeti.Probability.integral_abs_sub_pow_gaussianReal,
        Real.mul_rpow zero_le_two (NNReal.coe_nonneg _)]
      dsimp only [C]
      ring
    rw [hval]
    refine (((integrable_const (1 : ℝ)).add hm.norm).const_mul C).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    have hpow_nn : 0 ≤ (Real.toNNReal x : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_nonneg (NNReal.coe_nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg hC_nn hpow_nn)]
    refine mul_le_mul_of_nonneg_left ?_ hC_nn
    rw [Real.norm_eq_abs, abs_pow]
    rcases le_total (Real.toNNReal x : ℝ) 1 with hle1 | hge1
    · have h1 : (Real.toNNReal x : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (NNReal.coe_nonneg _) hle1 (by positivity)
      linarith [pow_nonneg (abs_nonneg x) (m + 1)]
    · have hexp_le : (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have h1 : (Real.toNNReal x : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤
          (Real.toNNReal x : ℝ) ^ (m + 1) := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hge1 hexp_le
      have h2 : (Real.toNNReal x : ℝ) ≤ |x| := by
        rw [Real.coe_toNNReal']
        exact max_le (le_abs_self x) (abs_nonneg x)
      have h3 : (Real.toNNReal x : ℝ) ^ (m + 1) ≤ |x| ^ (m + 1) :=
        pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 (m + 1)
      linarith

/-- Odd raw moments of `normalVarianceMixture μX` vanish whenever `μX` is finite and
`x ↦ x ^ (m + 1)` is `μX`-integrable: `∫ z, z ^ (2 * m + 1) ∂normalVarianceMixture μX = 0`. -/
theorem integral_pow_two_mul_add_one_normalVarianceMixture {μX : Measure ℝ}
    [IsFiniteMeasure μX] {m : ℕ} (hm : Integrable (fun x : ℝ ↦ x ^ (m + 1)) μX) :
    ∫ z, z ^ (2 * m + 1) ∂normalVarianceMixture μX = 0 := by
  have hf_int : Integrable (fun z : ℝ ↦ z ^ (2 * m + 1)) (normalVarianceKernel ∘ₘ μX) := by
    rw [← normalVarianceMixture_eq_comp]
    exact integrable_pow_two_mul_add_one_normalVarianceMixture hm
  rw [normalVarianceMixture_eq_comp]
  rw [Measure.comp_eq_comp_const_apply] at hf_int ⊢
  rw [Kernel.integral_comp hf_int]
  simp only [Kernel.const_apply, normalVarianceKernel_apply]
  have hzero :
      ∀ x : ℝ, ∫ z : ℝ, z ^ (2 * m + 1) ∂gaussianReal 0 (Real.toNNReal x) = 0 := fun x ↦ by
    have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal
      0 (Real.toNNReal x) m
    simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] using hodd
  simp [hzero]

/-- Point-mass-at-zero preservation along the centered mixed Poisson family: under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P` and `0 < ρ`,
`P.real {ω | X ω = 0} ≤ P.real {ω | Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω) = 0}`. -/
theorem probReal_eq_zero_le_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) :
    P.real {ω | X ω = 0} ≤ P.real {ω | Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω) = 0} := by
  have hfin : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst .univ]; exact measure_lt_top P _⟩
  let S : Set (ℝ × ℕ) := {p | Real.sqrt ρ * ((p.2 : ℝ) / ρ - p.1) = 0}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hslice_zero : Prod.mk (0 : ℝ) ⁻¹' S = ({0} : Set ℕ) := by
    ext ℓ
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_zero,
      mul_eq_zero, Real.sqrt_ne_zero'.mpr hρ, false_or, div_eq_zero_iff, hρ.ne', or_false,
      Nat.cast_eq_zero]
  have hle_meas : P {ω | X ω = 0} ≤ P {ω | Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω) = 0} := by
    calc P {ω | X ω = 0}
      _ = (P.map X) {0} :=
          (Measure.map_apply_of_aemeasurable h.aemeasurable_fst (measurableSet_singleton 0)).symm
      _ = ∫⁻ x : ℝ, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) x ∂(P.map X) :=
          (lintegral_indicator_one (measurableSet_singleton (0 : ℝ))).symm
      _ ≤ ∫⁻ x : ℝ, poissonRateKernel ρ.toNNReal x (Prod.mk x ⁻¹' S) ∂(P.map X) := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x = 0
          · subst hx
            rw [Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply, hslice_zero,
              poissonRateKernel_apply, Real.toNNReal_zero, mul_zero,
              TauCeti.Probability.poissonMeasure_zero,
              Measure.dirac_apply' _ (measurableSet_singleton 0)]
            simp
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
      _ = ((P.map X) ⊗ₘ poissonRateKernel ρ.toNNReal) S := (Measure.compProd_apply hS_meas).symm
      _ = (P.map fun ω ↦ (X ω, Y ω)) S := by rw [← h.map_eq]
      _ = P {ω | Real.sqrt ρ * ((Y ω : ℝ) / ρ - X ω) = 0} :=
          Measure.map_apply_of_aemeasurable h.aemeasurable hS_meas
  exact ENNReal.toReal_mono (measure_ne_top P _) hle_meas

/-- Point-mass-at-zero lower bound for the limit normal variance mixture: for any finite measure
`P` and `P`-a.e. measurable `X : Ω → ℝ`,
`P.real {ω | X ω = 0} ≤ (normalVarianceMixture (P.map X)).real {0}`. -/
theorem probReal_eq_zero_le_normalVarianceMixture_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    P.real {ω | X ω = 0} ≤ (normalVarianceMixture (P.map X)).real {0} := by
  have hfin : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ]; exact measure_lt_top P _⟩
  have hle_meas : P {ω | X ω = 0} ≤ (normalVarianceMixture (P.map X)) {0} := by
    calc P {ω | X ω = 0}
      _ = (P.map X) {0} :=
          (Measure.map_apply_of_aemeasurable hX (measurableSet_singleton 0)).symm
      _ = ∫⁻ x : ℝ, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) x ∂(P.map X) :=
          (lintegral_indicator_one (measurableSet_singleton (0 : ℝ))).symm
      _ ≤ ∫⁻ x : ℝ, gaussianReal 0 (Real.toNNReal x) {0} ∂(P.map X) := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x = 0
          · subst hx
            simp
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
      _ = (normalVarianceMixture (P.map X)) {0} := by
          rw [normalVarianceMixture_def, Measure.bind_apply (measurableSet_singleton 0)
            measurable_gaussianReal_zero_toNNReal.aemeasurable]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_meas

/-- Exact point-mass-at-zero identity for `normalVarianceMixture (P.map X)` when `0 ≤ᵐ[P] X`:
`(normalVarianceMixture (P.map X)).real {0} = P.real {ω | X ω = 0}` because positive-variance
Gaussian components are atomless. -/
theorem normalVarianceMixture_map_real_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) :
    (normalVarianceMixture (P.map X)).real {0} = P.real {ω | X ω = 0} := by
  have hfin : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ]; exact measure_lt_top P _⟩
  have hmap_nn : 0 ≤ᵐ[P.map X] (id : ℝ → ℝ) :=
    (ae_map_iff hX measurableSet_Ici).mpr hX_nn
  have heq_meas : (normalVarianceMixture (P.map X)) {0} = P {ω | X ω = 0} := by
    rw [normalVarianceMixture_def, Measure.bind_apply (measurableSet_singleton 0)
        measurable_gaussianReal_zero_toNNReal.aemeasurable,
      show P {ω | X ω = 0} = (P.map X) {0} from
        (Measure.map_apply_of_aemeasurable hX (measurableSet_singleton 0)).symm,
      ← lintegral_indicator_one (measurableSet_singleton (0 : ℝ))]
    refine lintegral_congr_ae ?_
    filter_upwards [hmap_nn] with x hx
    simp only [Pi.zero_apply, id_eq] at hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hv_ne : Real.toNNReal x ≠ 0 := by
        intro h0
        have := congrArg (NNReal.toReal) h0
        simp only [Real.coe_toNNReal x hx, NNReal.coe_zero] at this
        linarith
      have _ : NullSingletonClass (gaussianReal 0 (Real.toNNReal x)) :=
        nullSingletonClass_gaussianReal hv_ne
      rw [measure_singleton, Set.indicator_of_notMem hx_pos.ne']
  exact congrArg ENNReal.toReal heq_meas

end Papers.arxiv_2502_08274
