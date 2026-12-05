module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, "Gabor frames
   for functions supported on a semi-axis", arXiv:2505.14207, https://arxiv.org/abs/2505.14207,
   DOI: https://doi.org/10.1016/j.acha.2026.101892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_14207/README.md.
-/

public import Papers.arxiv_2505_14207.RegularFrames

/-!
# Cauchy Transforms of Measures on $[a, \infty)$ ($a > 0$) (`arXiv:2505.14207`)

Regular Gabor frame characterization for Cauchy transforms
$$g(x) = \int_{[a, \infty)} \frac{d\mu(t)}{x - i t}$$
of nonzero finite nonnegative Borel measures $\mu$ supported on $[a, \infty)$ ($a > 0$), via their
one-sided Laplace--Stieltjes duals
$$\xi \mapsto \mathbf{1}_{[0, \infty)}(\xi) \int_{\mathbb{R}} e^{-2\pi t \xi}\,d\mu(t)$$
and the Fubini--Fourier identity
$\mathcal{F}(\mathrm{laplaceStieltjesReal}\,\mu)(x) =
  (2\pi i)^{-1}\,\mathrm{cauchyTransformMeasure}\,\mu\,x$,
formalizing Corollary `\label{Fcor}` and its finite/infinite atomic and continuous-density
examples from Yurii Belov and Aleksei Kulikov, *Gabor frames for functions supported on a
semi-axis* (`GF_on_semiaxis.tex`).

## Main declarations

- Transforms and API (`Papers.arxiv_2505_14207`): `cauchyTransformMeasure`,
  `cauchyTransformMeasure_def`, `cauchyTransformMeasure_apply`,
  `cauchyTransformMeasure_eq_setIntegral`, `laplaceStieltjesReal`, `laplaceStieltjesReal_def`,
  `laplaceStieltjesReal_apply_of_nonneg`, `laplaceStieltjesReal_apply_of_neg`,
  `laplaceStieltjesReal_eq_setIntegral`.
- Laplace--Stieltjes dual properties (`Papers.arxiv_2505_14207`):
  `laplaceStieltjesReal_isStablyDecreasing`, `laplaceStieltjesReal_pos_of_nonneg`,
  `laplaceStieltjesReal_posSupportSup_eq_top`, `laplaceStieltjesReal_memWienerShiftSpace`,
  `laplaceStieltjesReal_integrable`, `laplaceStieltjesReal_memLp_two`.
- Fourier relation (`Papers.arxiv_2505_14207`): `fourier_laplaceStieltjesReal_eq`.
- Cauchy-transform frame theorems (`Papers.arxiv_2505_14207`):
  `gaborFrame_cauchyTransformMeasure`, `gaborFrame_cauchyTransformMeasure_iff`,
  `mem_gaborFrameSet_cauchyTransformMeasure_iff`, `gaborFrame_cauchyTransform_setIntegral`.
- Concrete witnesses (`Papers.arxiv_2505_14207`): `gaborFrame_cauchyKernel_dirac`,
  `isGaborFrame_cauchyKernel_one_one`, `not_isGaborFrame_cauchyKernel_two_one`,
  `gaborFrame_cauchyTransform_weighted_sum_dirac`, `gaborFrame_cauchyTransform_tsum_dirac`,
  `gaborFrame_cauchyTransform_sum_dirac`, `gaborFrame_cauchyTransform_series_dirac`,
  `gaborFrame_cauchyTransform_finset_dirac`, `gaborFrame_cauchyTransform_withDensity`,
  `gaborFrame_cauchyTransform_exp_density`.

## Source correspondence

From `GF_on_semiaxis.tex`:
- `\label{Fcor}` (lines 256--260, with explicit `μ ≠ 0`): `gaborFrame_cauchyTransformMeasure`,
  `gaborFrame_cauchyTransformMeasure_iff`, `mem_gaborFrameSet_cauchyTransformMeasure_iff`,
  `gaborFrame_cauchyTransform_setIntegral`.
- Section 3 proof of `\label{Fcor}` (lines 333--336): `laplaceStieltjesReal_isStablyDecreasing`,
  `laplaceStieltjesReal_posSupportSup_eq_top`, `laplaceStieltjesReal_memWienerShiftSpace`,
  `laplaceStieltjesReal_integrable`, `laplaceStieltjesReal_memLp_two`,
  `fourier_laplaceStieltjesReal_eq`.
- Section 1 atomic pole-series benchmarks (line 261): `gaborFrame_cauchyKernel_dirac`,
  `gaborFrame_cauchyTransform_finset_dirac`, `gaborFrame_cauchyTransform_weighted_sum_dirac`,
  `gaborFrame_cauchyTransform_tsum_dirac`, `gaborFrame_cauchyTransform_sum_dirac`,
  `gaborFrame_cauchyTransform_series_dirac`, `gaborFrame_cauchyTransform_withDensity`,
  `gaborFrame_cauchyTransform_exp_density`.

## Formalization Notes

One statement discrepancy and one proof-exposition note in the source presentation of
`\label{Fcor}` (`GF_on_semiaxis.tex`, lines 256--260 and 333--336) are addressed here:
1. **Omitted non-vanishing hypothesis `μ ≠ 0`**: `\label{Fcor}` assumes only that `μ` is a
   positive finite measure on `[a, ∞)` (`a > 0`), without requiring `μ ≠ 0`. When `μ = 0`, the
   Cauchy transform vanishes identically (`g = 0`), which never generates a Gabor frame even for
   `α * β ≤ 1` (witnessed by `not_fcor_zero_measure` in
   `Papers.arxiv_2505_14207.ErrataWitnesses`). Every Cauchy-transform frame theorem in this
   module explicitly includes `μ ≠ 0` (respectively `μ (Set.Ici a) ≠ 0`).
2. **Proof exposition (`(2π i)⁻¹` scaling and `L¹` integrability)**: lines 333--336 write
   `\hat{g}(\xi) = \int_a^\infty e^{-2\pi \xi t}\,d\mu(t)` directly for `\xi ≥ 0`, omitting a
   `(2π i)⁻¹` scaling factor and noting that `g` itself need not belong to `L¹(ℝ)`. Here we
   compute the forward Fourier integral of `laplaceStieltjesReal μ ∈ L¹(ℝ) ∩ L²(ℝ)`
   (`fourier_laplaceStieltjesReal_eq`) to obtain `(2π i)⁻¹ * cauchyTransformMeasure μ` and strip
   the nonzero prefactor via `isGaborFrame_const_mul_iff`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2505_14207

open Gabor

/-! ### Cauchy transform and Laplace--Stieltjes dual definitions -/

/-- The Cauchy transform of a positive Borel measure `μ` on `ℝ`, evaluated on the real axis:
`cauchyTransformMeasure μ x = ∫ t : ℝ, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ`. -/
def cauchyTransformMeasure (μ : Measure ℝ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ

/-- Definitional unfolding of `cauchyTransformMeasure`. -/
theorem cauchyTransformMeasure_def (μ : Measure ℝ) :
    cauchyTransformMeasure μ = fun x : ℝ ↦ ∫ t : ℝ, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ := by
  rfl

@[simp, grind =] theorem cauchyTransformMeasure_apply (μ : Measure ℝ) (x : ℝ) :
    cauchyTransformMeasure μ x = ∫ t : ℝ, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ := by
  rfl

/-- When `μ` is supported on `[a, ∞)` (`μ (Set.Ici a)ᶜ = 0`), `cauchyTransformMeasure μ x`
equals the set integral over `Set.Ici a`. -/
theorem cauchyTransformMeasure_eq_setIntegral {a : ℝ} {μ : Measure ℝ}
    (hμ_supp : μ (Set.Ici a)ᶜ = 0) (x : ℝ) :
    cauchyTransformMeasure μ x =
      ∫ t in Set.Ici a, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ := by
  rw [cauchyTransformMeasure_apply, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)]

/-- The real Laplace--Stieltjes transform `ξ ↦ ∫ t : ℝ, exp (-2π t ξ) dμ(t)` for `ξ ≥ 0`,
extended by `0` for `ξ < 0`. -/
def laplaceStieltjesReal (μ : Measure ℝ) (ξ : ℝ) : ℝ :=
  if 0 ≤ ξ then ∫ t : ℝ, Real.exp (-2 * Real.pi * t * ξ) ∂μ else 0

/-- Definitional unfolding of `laplaceStieltjesReal`. -/
theorem laplaceStieltjesReal_def (μ : Measure ℝ) :
    laplaceStieltjesReal μ =
      fun ξ : ℝ ↦ if 0 ≤ ξ then ∫ t : ℝ, Real.exp (-2 * Real.pi * t * ξ) ∂μ else 0 := by
  rfl

@[simp, grind =] theorem laplaceStieltjesReal_apply_of_nonneg (μ : Measure ℝ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    laplaceStieltjesReal μ ξ = ∫ t : ℝ, Real.exp (-2 * Real.pi * t * ξ) ∂μ := by
  simp [laplaceStieltjesReal, hξ]

@[simp, grind =] theorem laplaceStieltjesReal_apply_of_neg (μ : Measure ℝ) {ξ : ℝ}
    (hξ : ξ < 0) :
    laplaceStieltjesReal μ ξ = 0 := by
  simp [laplaceStieltjesReal, hξ.not_ge]

/-- When `μ` is supported on `[a, ∞)` (`μ (Set.Ici a)ᶜ = 0`) and `0 ≤ ξ`,
`laplaceStieltjesReal μ ξ` equals the set integral over `Set.Ici a`. -/
theorem laplaceStieltjesReal_eq_setIntegral {a : ℝ} {μ : Measure ℝ}
    (hμ_supp : μ (Set.Ici a)ᶜ = 0) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    laplaceStieltjesReal μ ξ = ∫ t in Set.Ici a, Real.exp (-2 * Real.pi * t * ξ) ∂μ := by
  rw [laplaceStieltjesReal_apply_of_nonneg μ hξ,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)]

/-! ### Stably decreasing, support, and `L¹ ∩ L²` properties of `laplaceStieltjesReal` -/

private lemma integrable_exp_neg_two_pi_mul {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Integrable (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t * ξ)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * Real.pi * t * ξ)).aestronglyMeasurable
    ?_
  filter_upwards [ae_iff.mpr hμ_supp] with t ht
  have ht_pos : 0 ≤ t := ha.le.trans (Set.mem_Ici.mp ht)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, mul_nonneg ht_pos hξ]

/-- For a finite measure `μ` supported on `[a, ∞)` with `a > 0`, `laplaceStieltjesReal μ` is
stably decreasing on `[0, ∞)` with contraction factor `q(s) = exp (-2π a s)`. -/
theorem laplaceStieltjesReal_isStablyDecreasing {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) :
    IsStablyDecreasing (laplaceStieltjesReal μ) := by
  rw [isStablyDecreasing_iff]
  refine ⟨fun ξ hξ ↦ ?_, fun s hs ↦ ?_⟩
  · rw [laplaceStieltjesReal_apply_of_nonneg μ hξ]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  · refine ⟨Real.exp (-2 * Real.pi * a * s), Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos ha hs]), fun ξ hξ ↦ ?_⟩
    rw [laplaceStieltjesReal_apply_of_nonneg μ (add_nonneg hξ hs.le),
      laplaceStieltjesReal_apply_of_nonneg μ hξ, ← integral_const_mul]
    refine integral_mono_ae (integrable_exp_neg_two_pi_mul ha hμ_supp (add_nonneg hξ hs.le))
      ((integrable_exp_neg_two_pi_mul ha hμ_supp hξ).const_mul _) ?_
    filter_upwards [ae_iff.mpr hμ_supp] with t ht
    rw [← Real.exp_add, Real.exp_le_exp]
    have hpi : 0 ≤ 2 * Real.pi * s := by positivity
    nlinarith [Set.mem_Ici.mp ht]

/-- If `μ ≠ 0` is a finite measure supported on `[a, ∞)` (`a > 0`), then
`laplaceStieltjesReal μ ξ > 0` for every `ξ ≥ 0`. -/
theorem laplaceStieltjesReal_pos_of_nonneg {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) (hμ_ne : μ ≠ 0)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 < laplaceStieltjesReal μ ξ := by
  rw [laplaceStieltjesReal_apply_of_nonneg μ hξ,
    integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_neg_two_pi_mul ha hμ_supp hξ)]
  have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t * ξ)) = Set.univ := by
    ext t; simp [Real.exp_ne_zero]
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr hμ_ne

/-- If `μ ≠ 0` is a finite measure supported on `[a, ∞)` (`a > 0`), then
`posSupportSup (laplaceStieltjesReal μ) = ⊤`. -/
theorem laplaceStieltjesReal_posSupportSup_eq_top {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) (hμ_ne : μ ≠ 0) :
    posSupportSup (laplaceStieltjesReal μ) = ⊤ := by
  rw [posSupportSup_eq_top_iff]
  have hset : {ξ : ℝ | 0 ≤ ξ ∧ 0 < laplaceStieltjesReal μ ξ} = Set.Ici (0 : ℝ) := by
    ext ξ
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, laplaceStieltjesReal_pos_of_nonneg ha hμ_supp hμ_ne h⟩⟩
  rw [hset]
  exact not_bddAbove_Ici 0

private lemma laplaceStieltjesReal_measurable {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) :
    Measurable (laplaceStieltjesReal μ) := by
  have hant : Antitone (fun ξ : ℝ ↦ laplaceStieltjesReal μ (max ξ 0)) := by
    intro ξ₁ ξ₂ hξ
    exact (laplaceStieltjesReal_isStablyDecreasing ha hμ_supp).antitoneOn
      (le_max_right ξ₁ 0) (le_max_right ξ₂ 0) (max_le_max hξ le_rfl)
  have heq : laplaceStieltjesReal μ =
      Set.indicator (Set.Ici (0 : ℝ)) (fun ξ : ℝ ↦ laplaceStieltjesReal μ (max ξ 0)) := by
    ext ξ
    by_cases hξ : 0 ≤ ξ
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hξ), max_eq_left hξ]
    · rw [Set.indicator_of_notMem (show ξ ∉ Set.Ici (0 : ℝ) from hξ),
        laplaceStieltjesReal_apply_of_neg μ (not_le.mp hξ)]
  rw [heq]
  exact hant.measurable.indicator measurableSet_Ici

/-- For a finite measure `μ` supported on `[a, ∞)` (`a > 0`), the complexified dual
`ξ ↦ (laplaceStieltjesReal μ ξ : ℂ)` lies in the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem laplaceStieltjesReal_memWienerShiftSpace {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) :
    MemWienerShiftSpace (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ)) :=
  (laplaceStieltjesReal_isStablyDecreasing ha hμ_supp).memWienerShiftSpace
    (laplaceStieltjesReal_measurable ha hμ_supp).aestronglyMeasurable
    fun _ hξ ↦ laplaceStieltjesReal_apply_of_neg μ hξ

/-- For a finite measure `μ` supported on `[a, ∞)` (`a > 0`), the complexified dual
`ξ ↦ (laplaceStieltjesReal μ ξ : ℂ)` is Lebesgue integrable on `ℝ`. -/
theorem laplaceStieltjesReal_integrable {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) :
    Integrable (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ)) volume :=
  (laplaceStieltjesReal_memWienerShiftSpace ha hμ_supp).integrable

/-- For a finite measure `μ` supported on `[a, ∞)` (`a > 0`), the complexified dual
`ξ ↦ (laplaceStieltjesReal μ ξ : ℂ)` belongs to `L²(ℝ, ℂ)`. -/
theorem laplaceStieltjesReal_memLp_two {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) :
    MemLp (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ)) 2 volume :=
  (laplaceStieltjesReal_memWienerShiftSpace ha hμ_supp).memLp_two

/-! ### Fubini--Fourier relation between `laplaceStieltjesReal` and `cauchyTransformMeasure` -/

/-- Exact Fourier identity connecting `laplaceStieltjesReal μ` and `cauchyTransformMeasure μ`:
`𝓕 (fun ξ ↦ (laplaceStieltjesReal μ ξ : ℂ)) x = (2 * π * i)⁻¹ * cauchyTransformMeasure μ x`. -/
theorem fourier_laplaceStieltjesReal_eq {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) (x : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ)) x =
      (2 * Real.pi * Complex.I)⁻¹ * cauchyTransformMeasure μ x := by
  rw [Real.fourier_eq']
  have hzero : ∫ ξ : ℝ, Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
        (laplaceStieltjesReal μ ξ : ℂ) =
      ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
        (laplaceStieltjesReal μ ξ : ℂ) := by
    have hind : (fun ξ : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
          (laplaceStieltjesReal μ ξ : ℂ)) =
        (Set.Ici (0 : ℝ)).indicator (fun ξ : ℝ ↦
          Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
            (laplaceStieltjesReal μ ξ : ℂ)) := by
      ext ξ
      by_cases hξ : 0 ≤ ξ
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hξ)]
      · rw [Set.indicator_of_notMem (show ξ ∉ Set.Ici (0 : ℝ) from hξ),
          laplaceStieltjesReal_apply_of_neg μ (not_le.mp hξ), Complex.ofReal_zero, smul_zero]
    calc ∫ ξ : ℝ, Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
          (laplaceStieltjesReal μ ξ : ℂ)
        = ∫ ξ : ℝ, (Set.Ici (0 : ℝ)).indicator (fun ξ : ℝ ↦
            Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
              (laplaceStieltjesReal μ ξ : ℂ)) ξ := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          exact congrFun hind ξ
      _ = ∫ ξ in Set.Ici (0 : ℝ),
            Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
              (laplaceStieltjesReal μ ξ : ℂ) := integral_indicator measurableSet_Ici
      _ = ∫ ξ in Set.Ioi (0 : ℝ),
            Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
              (laplaceStieltjesReal μ ξ : ℂ) := setIntegral_congr_set Ioi_ae_eq_Ici.symm
  rw [hzero]
  let F : ℝ → ℝ → ℂ := fun ξ t ↦
    Complex.exp ((-2 * Real.pi * Complex.I * (x : ℂ) - 2 * Real.pi * (t : ℂ)) * (ξ : ℂ))
  have hinner_eq : ∀ ξ ∈ Set.Ioi (0 : ℝ),
      Complex.exp ((↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I) •
        (laplaceStieltjesReal μ ξ : ℂ) = ∫ t : ℝ, F ξ t ∂μ := fun ξ hξ ↦ by
    rw [laplaceStieltjesReal_apply_of_nonneg μ (Set.mem_Ioi.mp hξ).le,
      ← integral_complex_ofReal, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [F]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_eq]
  have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-2 * Real.pi * a * p.1) * (1 : ℝ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) :=
    (integrableOn_exp_mul_Ioi (a := -2 * Real.pi * a) (by nlinarith [Real.pi_pos]) 0).mul_prod
      (integrable_const (1 : ℝ))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2).aestronglyMeasurable
  have hprod_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod μ =
      (volume.prod μ).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ici a) := by
    rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)]
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
    refine hdom.mono' hF_meas ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ici)] with p hp
    rcases hp with ⟨hp1, hp2⟩
    dsimp only [Function.uncurry, F]
    rw [Complex.norm_exp, show ((-2 * Real.pi * Complex.I * (x : ℂ) -
        2 * Real.pi * (p.2 : ℂ)) * (p.1 : ℂ)).re = -2 * Real.pi * p.2 * p.1 by
      simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]]
    rw [mul_one, Real.exp_le_exp]
    have hp1_pos : 0 < p.1 := hp1
    have hp2_ge : a ≤ p.2 := hp2
    have hle : a * p.1 ≤ p.2 * p.1 := mul_le_mul_of_nonneg_right hp2_ge hp1_pos.le
    nlinarith [Real.pi_pos]
  rw [integral_integral_swap hF_int]
  have heval_ae : ∀ᵐ t ∂μ,
      (∫ ξ in Set.Ioi (0 : ℝ), F ξ t) =
        (2 * Real.pi * Complex.I)⁻¹ * ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ := by
    filter_upwards [ae_iff.mpr hμ_supp] with t ht
    have ht_pos : 0 < t := ha.trans_le ht
    let b : ℂ := -2 * Real.pi * Complex.I * (x : ℂ) - 2 * Real.pi * (t : ℂ)
    have hb_re : b.re < 0 := by
      have : b.re = -2 * Real.pi * t := by
        simp [b, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [this]
      nlinarith [Real.pi_pos]
    have hint_exp := integral_exp_mul_complex_Ioi (a := b) hb_re 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint_exp
    have hF_eq : (fun ξ : ℝ ↦ F ξ t) = fun ξ : ℝ ↦ Complex.exp (b * (ξ : ℂ)) := rfl
    rw [hF_eq, hint_exp]
    have hfac : -b = (2 * Real.pi * Complex.I) * ((x : ℂ) - Complex.I * (t : ℂ)) := by
      dsimp only [b]
      rw [mul_sub]
      linear_combination 2 * Real.pi * (t : ℂ) * Complex.I_sq
    rw [neg_div, one_div, ← inv_neg, hfac, mul_inv]
  rw [integral_congr_ae heval_ae, integral_const_mul, cauchyTransformMeasure_apply]

/-! ### Repaired Cauchy-transform Gabor frame theorems -/

/-- **Repaired Cauchy-transform Gabor frame theorem**: if `μ ≠ 0` is a finite nonnegative measure
on `ℝ` supported on `[a, ∞)` (`μ (Set.Ici a)ᶜ = 0`) with `a > 0`, and `α, β > 0` satisfy
`α * β ≤ 1`, then `cauchyTransformMeasure μ` generates a Gabor frame at `(α, β)`.

Explicitly includes the non-vanishing hypothesis `μ ≠ 0` omitted from the source statement and
eliminates the `(2π i)⁻¹` scaling factor arising in `fourier_laplaceStieltjesReal_eq` via
`isGaborFrame_const_mul_iff`. -/
theorem gaborFrame_cauchyTransformMeasure {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) (hμ_ne : μ ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame (cauchyTransformMeasure μ) α β := by
  have hst := laplaceStieltjesReal_isStablyDecreasing ha hμ_supp
  have hsup := laplaceStieltjesReal_posSupportSup_eq_top ha hμ_supp hμ_ne
  have hg1 := laplaceStieltjesReal_integrable ha hμ_supp
  have hg2 := laplaceStieltjesReal_memLp_two ha hμ_supp
  have hsupp : ∀ ξ < 0, laplaceStieltjesReal μ ξ = 0 :=
    fun ξ hξ ↦ laplaceStieltjesReal_apply_of_neg μ hξ
  have hframe_lap : IsGaborFrame (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ)) β α :=
    (gaborFrame_stablyDecreasing_iff_unbounded hg2 hsupp hst hsup hβ hα).mpr
      (by simpa only [mul_comm α β] using hαβ)
  have hframe_F : IsGaborFrame (𝓕 (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ))) α β :=
    (isGaborFrame_fourier_iff hg1 hg2 β α).mp hframe_lap
  rw [show 𝓕 (fun ξ : ℝ ↦ (laplaceStieltjesReal μ ξ : ℂ)) =
      fun x : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ * cauchyTransformMeasure μ x from
    funext (fourier_laplaceStieltjesReal_eq ha hμ_supp)] at hframe_F
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact (isGaborFrame_const_mul_iff hc (cauchyTransformMeasure μ) α β).mp hframe_F

/-- Full Gabor frame characterization for `cauchyTransformMeasure μ` at `α, β > 0`: when `μ ≠ 0`
is a finite measure supported on `[a, ∞)` (`a > 0`), `IsGaborFrame (cauchyTransformMeasure μ) α β`
holds if and only if `α * β ≤ 1`. -/
theorem gaborFrame_cauchyTransformMeasure_iff {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) (hμ_ne : μ ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame (cauchyTransformMeasure μ) α β ↔ α * β ≤ 1 :=
  ⟨fun hf ↦ hf.mul_le_one, gaborFrame_cauchyTransformMeasure ha hμ_supp hμ_ne hα hβ⟩

/-- Full Gabor frame-set characterization for `cauchyTransformMeasure μ`: when `μ ≠ 0` is a
finite measure supported on `[a, ∞)` (`a > 0`), `p ∈ gaborFrameSet (cauchyTransformMeasure μ)` if
and only if `0 < p.1`, `0 < p.2`, and `p.1 * p.2 ≤ 1`. -/
theorem mem_gaborFrameSet_cauchyTransformMeasure_iff {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Ici a)ᶜ = 0) (hμ_ne : μ ≠ 0) {p : ℝ × ℝ} :
    p ∈ gaborFrameSet (cauchyTransformMeasure μ) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 := by
  rw [mem_gaborFrameSet_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  exact gaborFrame_cauchyTransformMeasure_iff ha hμ_supp hμ_ne h1 h2

/-- Set-integral formulation of the repaired Cauchy-transform Gabor frame theorem: for any finite
measure `μ` on `ℝ` with `μ (Set.Ici a) ≠ 0` (`a > 0`), the set integral
`x ↦ ∫ t in Set.Ici a, ((x : ℂ) - i t)⁻¹ ∂μ` generates a Gabor frame whenever `α, β > 0` and
`α * β ≤ 1`. -/
theorem gaborFrame_cauchyTransform_setIntegral {a : ℝ} (ha : 0 < a) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ_ne : μ (Set.Ici a) ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame (fun x : ℝ ↦ ∫ t in Set.Ici a, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ) α β := by
  have hsupp : (μ.restrict (Set.Ici a)) (Set.Ici a)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ici.compl, Set.compl_inter_self, measure_empty]
  have hne : μ.restrict (Set.Ici a) ≠ 0 := mt Measure.restrict_eq_zero.mp hμ_ne
  simpa only [cauchyTransformMeasure_def] using
    gaborFrame_cauchyTransformMeasure ha hsupp hne hα hβ hαβ

/-! ### Concrete atomic and continuous-density witnesses -/

/-- One-pole Cauchy kernel witness: for `a > 0` and `α, β > 0` with `α * β ≤ 1`,
`x ↦ ((x : ℂ) - i a)⁻¹` generates a Gabor frame at `(α, β)`. -/
theorem gaborFrame_cauchyKernel_dirac {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) :
    IsGaborFrame (fun x : ℝ ↦ ((x : ℂ) - Complex.I * (a : ℂ))⁻¹) α β := by
  have hsupp : (Measure.dirac a) (Set.Ici a)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ici.compl]
    simp
  have hne : Measure.dirac a ≠ 0 := Measure.dirac_ne_zero
  have heq : cauchyTransformMeasure (Measure.dirac a) =
      fun x : ℝ ↦ ((x : ℂ) - Complex.I * (a : ℂ))⁻¹ := by
    ext x
    rw [cauchyTransformMeasure_apply, integral_dirac]
  rw [← heq]
  exact gaborFrame_cauchyTransformMeasure ha hsupp hne hα hβ hαβ

/-- Positive critical-density witness: `x ↦ ((x : ℂ) - i)⁻¹` generates a Gabor frame at
`(1, 1)`. -/
theorem isGaborFrame_cauchyKernel_one_one :
    IsGaborFrame (fun x : ℝ ↦ ((x : ℂ) - Complex.I)⁻¹) 1 1 := by
  simpa using gaborFrame_cauchyKernel_dirac zero_lt_one zero_lt_one zero_lt_one (by norm_num)

/-- Negative supercritical-density witness: `x ↦ ((x : ℂ) - i)⁻¹` does not generate a Gabor
frame at `(2, 1)`. -/
theorem not_isGaborFrame_cauchyKernel_two_one :
    ¬ IsGaborFrame (fun x : ℝ ↦ ((x : ℂ) - Complex.I)⁻¹) 2 1 :=
  not_isGaborFrame_of_one_lt_mul (by norm_num)

/-- General countable atomic Cauchy-transform witness: for `a > 0`, a nonnegative summable weight
sequence `w : ℕ → ℝ` with at least one positive term `w k₀ > 0`, and pole locations `t : ℕ → ℝ`
bounded below by `a`, the weighted Dirac sum measure yields a Gabor frame for all `α, β > 0` with
`α * β ≤ 1`. -/
theorem gaborFrame_cauchyTransform_weighted_sum_dirac {a : ℝ} (ha : 0 < a)
    {w : ℕ → ℝ} (hw_nn : ∀ k : ℕ, 0 ≤ w k) (hw_sum : Summable w)
    (hw_pos : ∃ k : ℕ, 0 < w k) {t : ℕ → ℝ} (ht_ge : ∀ k : ℕ, a ≤ t k)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame (cauchyTransformMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (t k))) α β := by
  let μ : Measure ℝ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (t k)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
    exact ENNReal.ofReal_lt_top
  have hsupp : μ (Set.Ici a)ᶜ = 0 := by
    rw [Measure.sum_apply _ measurableSet_Ici.compl]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici.compl]
    exact tsum_congr (fun k ↦ by
      rw [Set.indicator_of_notMem (by simp [ht_ge k]), mul_zero]) |>.trans tsum_zero
  have hne : μ ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := hw_pos
    intro hzero
    have h0 : μ Set.univ = 0 := by rw [hzero]; simp
    have hle : ENNReal.ofReal (w k₀) ≤ μ Set.univ := by
      calc ENNReal.ofReal (w k₀)
          = (ENNReal.ofReal (w k₀) • Measure.dirac (t k₀)) Set.univ := by simp
        _ ≤ μ Set.univ :=
            Measure.le_sum (fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (t k)) k₀ Set.univ
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact hk₀.not_ge hle
  exact gaborFrame_cauchyTransformMeasure ha hsupp hne hα hβ hαβ

/-- Infinite atomic pole-series witness: for `a > 0` and `α, β > 0` with `α * β ≤ 1`, the
geometric Dirac series `μ = ∑' k : ℕ, (1 / 2) ^ k • δ_{a + k}` yields a Gabor frame via its
Cauchy transform. -/
theorem gaborFrame_cauchyTransform_sum_dirac {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) :
    IsGaborFrame (cauchyTransformMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) • Measure.dirac (a + k))) α β :=
  gaborFrame_cauchyTransform_weighted_sum_dirac ha (fun _ ↦ by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    ⟨0, by norm_num⟩ (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hα hβ hαβ

/-- Explicit infinite series witness: for `a > 0` and `α, β > 0` with `α * β ≤ 1`, the rational
series `x ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ k : ℂ) * ((x : ℂ) - i (a + k))⁻¹` generates a Gabor
frame at `(α, β)`. -/
theorem gaborFrame_cauchyTransform_series_dirac {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame (fun x : ℝ ↦
      ∑' k : ℕ, ((1 / 2 : ℝ) ^ k : ℂ) * ((x : ℂ) - Complex.I * ((a + k : ℝ) : ℂ))⁻¹) α β := by
  have heq : cauchyTransformMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) • Measure.dirac (a + k)) =
      fun x : ℝ ↦ ∑' k : ℕ,
        ((1 / 2 : ℝ) ^ k : ℂ) * ((x : ℂ) - Complex.I * ((a + k : ℝ) : ℂ))⁻¹ := by
    ext x
    rw [cauchyTransformMeasure_apply]
    have hfin : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
    have hsum : Summable fun k : ℕ ↦
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)).toReal *
          ‖((x : ℂ) - Complex.I * ((a + (k : ℝ) : ℝ) : ℂ))⁻¹‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
        (fun k ↦ ?_) ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_right a⁻¹)
      rw [ENNReal.toReal_ofReal (by positivity), norm_inv]
      have hge : a ≤ ‖(x : ℂ) - Complex.I * ((a + (k : ℝ) : ℝ) : ℂ)‖ := by
        have him : |((x : ℂ) - Complex.I * ((a + (k : ℝ) : ℝ) : ℂ)).im| = a + k := by
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, abs_neg]
          rw [abs_of_pos (by positivity)]
        calc a ≤ a + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
          _ = |((x : ℂ) - Complex.I * ((a + (k : ℝ) : ℝ) : ℂ)).im| := him.symm
          _ ≤ ‖(x : ℂ) - Complex.I * ((a + (k : ℝ) : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hge) (by positivity)
    rw [integral_sum_dirac_eq_tsum (f := fun t : ℝ ↦ ((x : ℂ) - Complex.I * (t : ℂ))⁻¹) hfin hsum]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_pow]
  rw [← heq]
  exact gaborFrame_cauchyTransform_sum_dirac ha hα hβ hαβ

/-- General infinite atomic pole-series witness: for `a > 0`, nonnegative summable weights
`w : ℕ → ℝ` with at least one positive weight `w k₀ > 0`, and pole locations `t : ℕ → ℝ` bounded
below by `a`, the Cauchy-kernel series `x ↦ ∑' k : ℕ, (w k : ℂ) * ((x : ℂ) - i (t k))⁻¹`
generates a Gabor frame whenever `α, β > 0` and `α * β ≤ 1`. -/
theorem gaborFrame_cauchyTransform_tsum_dirac {a : ℝ} (ha : 0 < a)
    {w : ℕ → ℝ} (hw_nn : ∀ k : ℕ, 0 ≤ w k) (hw_sum : Summable w)
    (hw_pos : ∃ k : ℕ, 0 < w k) {t : ℕ → ℝ} (ht_ge : ∀ k : ℕ, a ≤ t k)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame
      (fun x : ℝ ↦ ∑' k : ℕ, (w k : ℂ) * ((x : ℂ) - Complex.I * (t k : ℂ))⁻¹) α β := by
  have heq : cauchyTransformMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (t k)) =
      fun x : ℝ ↦ ∑' k : ℕ, (w k : ℂ) * ((x : ℂ) - Complex.I * (t k : ℂ))⁻¹ := by
    ext x
    rw [cauchyTransformMeasure_apply]
    have hfin : ∀ k : ℕ, ENNReal.ofReal (w k) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
    have hsum : Summable fun k : ℕ ↦
        (ENNReal.ofReal (w k)).toReal * ‖((x : ℂ) - Complex.I * (t k : ℂ))⁻¹‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
        (fun k ↦ ?_) (hw_sum.mul_right a⁻¹)
      rw [ENNReal.toReal_ofReal (hw_nn k), norm_inv]
      have hge : a ≤ ‖(x : ℂ) - Complex.I * (t k : ℂ)‖ := by
        have him : |((x : ℂ) - Complex.I * (t k : ℂ)).im| = t k := by
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, abs_neg]
          rw [abs_of_pos (ha.trans_le (ht_ge k))]
        calc a ≤ t k := ht_ge k
          _ = |((x : ℂ) - Complex.I * (t k : ℂ)).im| := him.symm
          _ ≤ ‖(x : ℂ) - Complex.I * (t k : ℂ)‖ := Complex.abs_im_le_norm _
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hge) (hw_nn k)
    rw [integral_sum_dirac_eq_tsum
      (f := fun s : ℝ ↦ ((x : ℂ) - Complex.I * (s : ℂ))⁻¹) hfin hsum]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (hw_nn k), Complex.real_smul]
  rw [← heq]
  exact gaborFrame_cauchyTransform_weighted_sum_dirac ha hw_nn hw_sum hw_pos ht_ge hα hβ hαβ

/-- Finite linear combination of positive-pole Cauchy kernels witness: for `N > 0`, weights
`w : Fin N → ℝ` with `w k > 0`, and poles `t : Fin N → ℝ` with `t k > 0`, the finite sum
`x ↦ ∑ k : Fin N, (w k : ℂ) * ((x : ℂ) - i (t k))⁻¹` generates a Gabor frame whenever `α, β > 0`
and `α * β ≤ 1`. -/
theorem gaborFrame_cauchyTransform_finset_dirac {N : ℕ} (hN : 0 < N)
    {w t : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k) (ht : ∀ k : Fin N, 0 < t k)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame (fun x : ℝ ↦ ∑ k : Fin N, (w k : ℂ) * ((x : ℂ) - Complex.I * (t k : ℂ))⁻¹)
      α β := by
  have hne_fin : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty t
  have ha : 0 < a := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ ht k
  have ht_ge : ∀ k : Fin N, a ≤ t k := fun k ↦ Finset.inf'_le t (Finset.mem_univ k)
  let μ : Measure ℝ := Measure.sum fun k : Fin N ↦ ENNReal.ofReal (w k) • Measure.dirac (t k)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ by simp [ENNReal.ofReal_lt_top]
  have hsupp : μ (Set.Ici a)ᶜ = 0 := by
    rw [Measure.sum_apply _ measurableSet_Ici.compl, tsum_fintype]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici.compl]
    rw [Set.indicator_of_notMem (by simp [ht_ge k]), mul_zero]
  have hne : μ ≠ 0 := by
    let k₀ : Fin N := ⟨0, hN⟩
    intro hzero
    have h0 : μ Set.univ = 0 := by rw [hzero]; simp
    have hle : ENNReal.ofReal (w k₀) ≤ μ Set.univ := by
      calc ENNReal.ofReal (w k₀)
          = (ENNReal.ofReal (w k₀) • Measure.dirac (t k₀)) Set.univ := by simp
        _ ≤ μ Set.univ :=
            Measure.le_sum (fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (t k)) k₀ Set.univ
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact (hw k₀).not_ge hle
  have heq : cauchyTransformMeasure μ =
      fun x : ℝ ↦ ∑ k : Fin N, (w k : ℂ) * ((x : ℂ) - Complex.I * (t k : ℂ))⁻¹ := by
    ext x
    rw [cauchyTransformMeasure_apply,
      integral_sum_dirac_eq_tsum (f := fun s : ℝ ↦ ((x : ℂ) - Complex.I * (s : ℂ))⁻¹)
        (fun _ ↦ ENNReal.ofReal_ne_top) (Summable.of_finite),
      tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hw k).le, Complex.real_smul]
  rw [← heq]
  exact gaborFrame_cauchyTransformMeasure ha hsupp hne hα hβ hαβ

/-- Continuous non-atomic density witness: for `a > 0` and `α, β > 0` with `α * β ≤ 1`, the
exponential-density measure
`(volume.restrict (Set.Ici a)).withDensity (fun t ↦ ENNReal.ofReal (exp (-t)))` yields a Gabor
frame via its Cauchy transform. -/
theorem gaborFrame_cauchyTransform_withDensity {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame (cauchyTransformMeasure
      ((volume.restrict (Set.Ici a)).withDensity fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))))
      α β := by
  let μ : Measure ℝ :=
    (volume.restrict (Set.Ici a)).withDensity fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici a) volume := by
    simpa only [neg_one_mul] using
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) a)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hsupp : μ (Set.Ici a)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ici.compl,
      Measure.restrict_restrict measurableSet_Ici.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hne : μ ≠ 0 := by
    intro hzero
    have h0 : μ (Set.Icc a (a + 1)) = 0 := by rw [hzero]; simp
    have hpos : 0 < ∫ t in Set.Icc a (a + 1), Real.exp (-t) ∂volume := by
      have hint_Icc : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Icc a (a + 1)) volume :=
        hint_exp.mono_set Set.Icc_subset_Ici_self
      rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) hint_Icc]
      have hsupp_f : Function.support (fun t : ℝ ↦ Real.exp (-t)) = Set.univ := by
        ext t; simp [Real.exp_ne_zero]
      rw [hsupp_f, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      simp
    have heq_lint : μ (Set.Icc a (a + 1)) =
        ENNReal.ofReal (∫ t in Set.Icc a (a + 1), Real.exp (-t) ∂volume) := by
      have hint_Icc : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Icc a (a + 1)) volume :=
        hint_exp.mono_set Set.Icc_subset_Ici_self
      rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr Set.Icc_subset_Ici_self,
        ofReal_integral_eq_lintegral_ofReal hint_Icc (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    rw [h0, eq_comm, ENNReal.ofReal_eq_zero] at heq_lint
    exact hpos.not_ge heq_lint
  exact gaborFrame_cauchyTransformMeasure ha hsupp hne hα hβ hαβ

/-- Explicit continuous-density integral witness: for `a > 0` and `α, β > 0` with `α * β ≤ 1`,
`x ↦ ∫ t in Set.Ici a, (Real.exp (-t) : ℂ) * ((x : ℂ) - i t)⁻¹ ∂volume` generates a Gabor
frame at `(α, β)`. -/
theorem gaborFrame_cauchyTransform_exp_density {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    IsGaborFrame
      (fun x : ℝ ↦ ∫ t in Set.Ici a,
        (Real.exp (-t) : ℂ) * ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂volume) α β := by
  have heq : cauchyTransformMeasure
      ((volume.restrict (Set.Ici a)).withDensity fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) =
      fun x : ℝ ↦ ∫ t in Set.Ici a,
        (Real.exp (-t) : ℂ) * ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂volume := by
    ext x
    rw [cauchyTransformMeasure_apply,
      integral_withDensity_eq_integral_toReal_smul
        (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t)))
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  rw [← heq]
  exact gaborFrame_cauchyTransform_withDensity ha hα hβ hαβ

end Papers.arxiv_2505_14207
