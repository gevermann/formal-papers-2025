module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02342.Picard
public import Papers.arxiv_2509_02342.Segmentation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Smoothing, Morphological Closing, Region Growing, and Histogram Equalization

This module formalizes under standard Lean axioms the Gaussian presegmentation smoothing operator
and the second-stage image enhancement operators used in the basic and modified multi-stage PDE
pipelines for noisy MRI scan processing.

First, we formalize the normalized $n$-dimensional Gaussian kernel `gaussianKernel` on
`EuclideanSpace ℝ (Fin n)` and the planar two-dimensional kernel `gaussianKernel2D` on `ℝ × ℝ`,
proving radial symmetry, strict positivity, integrability, agreement at $n = 2$, and exact unit
mass $\int \mathcal{G} = 1$ in both `ℝ × ℝ` and `EuclideanSpace ℝ (Fin n)`. Alongside the
normalized kernel, we formalize the literally printed formula `printedGaussianKernel` with
prefactor $(1 / (\sqrt{2\pi}\,\sigma_f)^{n/2})$ and prove that at $n = 2$ its planar integral equals
$\sqrt{2\pi}\,\sigma_f$ rather than $1$, yielding a strictly non-unit mass ($> 2$) at the
experimental parameter $\sigma_f = 1$. We then establish constant preservation, monotonicity, and
$[a, b]$ / $[0, 1]$ intensity-range preservation for both continuous 2D Gaussian convolution
(`gaussianSmooth2D`) and normalized discrete 2D Gaussian smoothing (`discreteGaussianSmooth`) on
`PixelGrid2D H W`, as well as conductance validity of the modified presegmented conductance matrix
(`presegmentedConductanceMatrix`).

Second, we formalize the three optional second-stage enhancement operators:
1. Binary mathematical morphology (`morphDilation`, `morphErosion`, `morphClosing`) over a finite
   pixel domain, proving complement duality, the Galois adjunction under symmetric structuring
   neighborhoods, extensivity, monotonicity, idempotence of closing, and instantiating the concrete
   Chebyshev patch `chebyshevPatch nb` on `PixelGrid2D H W` (including identity at radius $n_b = 0$
   and strict interior hole filling on `PixelGrid2D 3 3` at radius $n_b = 1$).
2. Seeded region growing (`intensityAdmissible`, `seededRegionGrow`) and background removal
   (`removeBackground`) on `PixelGrid2D H W` under four-neighbor cardinal connectivity, proving
   admissibility containment, seed inclusion, connected neighbor closure, idempotence, and a
   `PixelGrid2D 3 3` barrier-separation benchmark.
3. Global empirical-CDF histogram equalization (`intensitySublevel`, `histEqualize`), proving
   $[0, 1]$ bounds, monotonicity, strict order equivalence on the finite pixel domain, invariance
   under strictly increasing intensity transforms, and exact invariance of `thresholdCluster` under
   any `StrictMono` transformation and under empirical-CDF equalization at pixel breakpoints.

## Main declarations

* `Papers.arxiv_2509_02342.gaussianKernel`, `Papers.arxiv_2509_02342.gaussianKernel2D`,
  `Papers.arxiv_2509_02342.gaussianKernel_two_eq_gaussianKernel2D`,
  `Papers.arxiv_2509_02342.integrable_gaussianKernel2D`,
  `Papers.arxiv_2509_02342.integral_gaussianKernel2D`,
  `Papers.arxiv_2509_02342.integral_gaussianKernel`: normalized $n$-D and 2D Gaussian kernels and
  exact unit-integral normalization.
* `Papers.arxiv_2509_02342.printedGaussianKernel`,
  `Papers.arxiv_2509_02342.printedGaussianKernel2D`,
  `Papers.arxiv_2509_02342.printedGaussianKernel2D_eq`,
  `Papers.arxiv_2509_02342.integral_printedGaussianKernel2D`,
  `Papers.arxiv_2509_02342.integral_printedGaussianKernel2D_eq_one_iff`,
  `Papers.arxiv_2509_02342.integral_printedGaussianKernel2D_one_ne_one`: printed Gaussian kernel
  prefactor analysis and non-unit integral at $\sigma_f = 1$.
* `Papers.arxiv_2509_02342.gaussianSmooth2D`,
  `Papers.arxiv_2509_02342.gaussianSmooth2D_const`,
  `Papers.arxiv_2509_02342.gaussianSmooth2D_mem_Icc`,
  `Papers.arxiv_2509_02342.discreteGaussianWeight`,
  `Papers.arxiv_2509_02342.discreteGaussianSmooth`,
  `Papers.arxiv_2509_02342.discreteGaussianSmooth_mem_Icc`,
  `Papers.arxiv_2509_02342.presegmentedConductanceMatrix`: continuous and discrete 2D Gaussian
  smoothing, maximum/minimum principle, and modified presegmented conductance matrix.
* `Papers.arxiv_2509_02342.morphDilation`, `Papers.arxiv_2509_02342.morphErosion`,
  `Papers.arxiv_2509_02342.morphClosing`, `Papers.arxiv_2509_02342.IsStructuringNeighborhood`,
  `Papers.arxiv_2509_02342.morphDilation_subset_iff_subset_morphErosion`,
  `Papers.arxiv_2509_02342.subset_morphClosing`, `Papers.arxiv_2509_02342.morphClosing_idem`,
  `Papers.arxiv_2509_02342.chebyshevPatch`,
  `Papers.arxiv_2509_02342.morphClosing_chebyshevPatch_zero`,
  `Papers.arxiv_2509_02342.morphClosing_chebyshevPatch_one_erase_center`: binary morphological
  operators, Galois closure properties, and Chebyshev patch benchmarks.
* `Papers.arxiv_2509_02342.intensityAdmissible`, `Papers.arxiv_2509_02342.seededRegionGrow`,
  `Papers.arxiv_2509_02342.removeBackground`, `Papers.arxiv_2509_02342.seededRegionGrow_idem`:
  four-neighbor seeded region growing and background removal.
* `Papers.arxiv_2509_02342.intensitySublevel`, `Papers.arxiv_2509_02342.histEqualize`,
  `Papers.arxiv_2509_02342.lt_iff_histEqualize_lt`,
  `Papers.arxiv_2509_02342.thresholdCluster_comp_strictMono`,
  `Papers.arxiv_2509_02342.thresholdCluster_histEqualize`: global empirical-CDF histogram
  equalization and order/threshold invariance.

## Source correspondence

* `slepova_jcam.tex`:
  - Section 1.3 (line 270) and Section 3.5 (, lines 460–472) —
    `morphDilation`, `morphErosion`, `morphClosing`, `seededRegionGrow`, `removeBackground`,
    `histEqualize`, `thresholdCluster_comp_strictMono`, `thresholdCluster_histEqualize`
  - Section 4 (, lines 771–783) — `gaussianSmooth2D`, `discreteGaussianSmooth`,
    `presegmentedConductanceMatrix`, `isConductanceMatrix_presegmentedConductanceMatrix`
  - Appendix A (, lines 1025–1057, Table 1 ) — `chebyshevPatch`,
    `morphClosing_chebyshevPatch_zero`, `morphClosing_chebyshevPatch_one_erase_center`,
    `integral_printedGaussianKernel2D_one_ne_one`
  - Appendix B (, lines 1059–1069) — `gaussianKernel`, `gaussianKernel2D`,
    `integral_gaussianKernel2D`, `integral_gaussianKernel`, `printedGaussianKernel`,
    `printedGaussianKernel2D`, `integral_printedGaussianKernel2D`

## Formalization Notes

* In Appendix B (, line 1067 of `arXiv:2509.02342v1`), the 2D Gaussian smoothing
  operator is displayed as
  $\mathcal{G}(x, y) = \frac{1}{(\sqrt{2\pi}\,\sigma_f)^{n/2}} \exp(-(x^2 + y^2)/(2\sigma_f^2))$
  with $n = 2$. Because the square root is already written inside the base $\sqrt{2\pi}\,\sigma_f$,
  raising that base to $n / 2 = 1$ at $n = 2$ yields prefactor $(2\pi\sigma_f^2)^{-1/2}$ rather
  than the normalized $n$-dimensional Gaussian prefactor
  $(2\pi\sigma_f^2)^{-n/2} = (\sqrt{2\pi}\,\sigma_f)^{-n}$, which equals $(2\pi\sigma_f^2)^{-1}$ at
  $n = 2$. Consequently, `printedGaussianKernel2D σ` integrates over `ℝ × ℝ` to
  $\sqrt{2\pi}\,\sigma$ (`integral_printedGaussianKernel2D`), which equals $1$ if and only if
  $\sigma = 1 / \sqrt{2\pi}$ (`integral_printedGaussianKernel2D_eq_one_iff`) and exceeds $2$ at the
  experimental setting $\sigma_f = 1.0$ from Appendix A line 1057
  (`two_lt_integral_printedGaussianKernel2D_one`, `integral_printedGaussianKernel2D_one_ne_one`).
  The repaired normalized kernels `gaussianKernel` and `gaussianKernel2D` integrate to $1$ for all
  $\sigma > 0$ (`integral_gaussianKernel`, `integral_gaussianKernel2D`).
-/

@[expose] public section

namespace Papers.arxiv_2509_02342

/-! ### Continuous and discrete Gaussian smoothing -/

section GaussianSmoothing

/-- Normalized $n$-dimensional isotropic Gaussian kernel
$(1 / (\sqrt{2\pi}\,\sigma)^n) \exp(-\|x\|^2 / (2\sigma^2))$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gaussianKernel (n : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ) ^ n) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
/-- Unfolding lemma for `gaussianKernel`. -/
theorem gaussianKernel_def (n : ℕ) (σ : ℝ) :
    gaussianKernel n σ = fun x ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ) ^ n) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := rfl
@[simp, grind =]
theorem gaussianKernel_apply (n : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel n σ x =
      (1 / (Real.sqrt (2 * Real.pi) * σ) ^ n) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Normalized planar two-dimensional Gaussian kernel
$(1 / (2\pi\sigma^2)) \exp(-(x^2 + y^2) / (2\sigma^2))$ on `ℝ × ℝ`. -/
noncomputable def gaussianKernel2D (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2))
/-- Unfolding lemma for `gaussianKernel2D`. -/
theorem gaussianKernel2D_def (σ : ℝ) :
    gaussianKernel2D σ = fun p : ℝ × ℝ ↦
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2)) := rfl
@[simp, grind =]
theorem gaussianKernel2D_apply (σ : ℝ) (p : ℝ × ℝ) :
    gaussianKernel2D σ p =
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2)) := rfl

/-- Radial symmetry `gaussianKernel n σ (-x) = gaussianKernel n σ x`. -/
theorem gaussianKernel_neg (n : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel n σ (-x) = gaussianKernel n σ x := by simp [gaussianKernel_apply]
/-- Reflection symmetry `gaussianKernel2D σ (-p) = gaussianKernel2D σ p`. -/
theorem gaussianKernel2D_neg (σ : ℝ) (p : ℝ × ℝ) :
    gaussianKernel2D σ (-p) = gaussianKernel2D σ p := by simp [gaussianKernel2D_apply]
/-- Coordinate-swap symmetry of `gaussianKernel2D`. -/
theorem gaussianKernel2D_swap (σ : ℝ) (p : ℝ × ℝ) :
    gaussianKernel2D σ p.swap = gaussianKernel2D σ p := by simp [gaussianKernel2D_apply, add_comm]

/-- Strict positivity of `gaussianKernel n σ x` for `0 < σ`. -/
theorem gaussianKernel_pos (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianKernel n σ x := by rw [gaussianKernel_apply]; positivity
/-- Strict positivity of `gaussianKernel2D σ p` for `0 < σ`. -/
theorem gaussianKernel2D_pos {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) :
    0 < gaussianKernel2D σ p := by rw [gaussianKernel2D_apply]; positivity

/-- `gaussianKernel n σ` achieves its global maximum at the origin when `0 < σ`. -/
theorem gaussianKernel_le_origin (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel n σ x ≤ gaussianKernel n σ 0 := by
  rw [gaussianKernel_apply, gaussianKernel_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- Exact agreement between `gaussianKernel 2 σ x` on `EuclideanSpace ℝ (Fin 2)` and
`gaussianKernel2D σ (x 0, x 1)` on `ℝ × ℝ`. -/
theorem gaussianKernel_two_eq_gaussianKernel2D (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel 2 σ x = gaussianKernel2D σ (x 0, x 1) := by
  rw [gaussianKernel_apply, gaussianKernel2D_apply]
  have hpre : (Real.sqrt (2 * Real.pi) * σ) ^ 2 = 2 * Real.pi * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hpre, hnorm]

private noncomputable def gaussianFactor1D (σ t : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)

private lemma gaussianKernel2D_eq_mul_factors (σ : ℝ) (p : ℝ × ℝ) :
    gaussianKernel2D σ p = gaussianFactor1D σ p.1 * gaussianFactor1D σ p.2 := by
  simp only [gaussianKernel2D_apply, gaussianFactor1D]
  have hsq : (Real.sqrt (2 * Real.pi) * σ) * (Real.sqrt (2 * Real.pi) * σ) =
      2 * Real.pi * σ ^ 2 := by
    calc (Real.sqrt (2 * Real.pi) * σ) * (Real.sqrt (2 * Real.pi) * σ)
        = Real.sqrt (2 * Real.pi) ^ 2 * σ ^ 2 := by ring
      _ = 2 * Real.pi * σ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hexp : -(1 / (2 * σ ^ 2)) * p.1 ^ 2 + -(1 / (2 * σ ^ 2)) * p.2 ^ 2 =
      -(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2) := by ring
  calc (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2))
      = (1 / (Real.sqrt (2 * Real.pi) * σ)) * (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          (Real.exp (-(1 / (2 * σ ^ 2)) * p.1 ^ 2) *
            Real.exp (-(1 / (2 * σ ^ 2)) * p.2 ^ 2)) := by
        rw [← Real.exp_add, hexp, one_div_mul_one_div, hsq]
    _ = ((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(1 / (2 * σ ^ 2)) * p.1 ^ 2)) *
          ((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(1 / (2 * σ ^ 2)) * p.2 ^ 2)) := by
        ring

private lemma integrable_gaussianFactor1D {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (gaussianFactor1D σ) :=
  (integrable_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity)).const_mul _

private lemma integral_gaussianFactor1D {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, gaussianFactor1D σ t) = 1 := by
  simp only [gaussianFactor1D, MeasureTheory.integral_const_mul, integral_gaussian]
  have hdiv : Real.pi / (1 / (2 * σ ^ 2)) = (Real.sqrt (2 * Real.pi) * σ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [hdiv, Real.sqrt_sq (by positivity), one_div_mul_cancel (by positivity)]

/-- Integrability of `gaussianKernel2D σ` over `ℝ × ℝ` for `0 < σ`. -/
theorem integrable_gaussianKernel2D {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (gaussianKernel2D σ) := by
  have hprod : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ gaussianFactor1D σ p.1 * gaussianFactor1D σ p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (integrable_gaussianFactor1D hσ).mul_prod (integrable_gaussianFactor1D hσ)
  rw [← MeasureTheory.Measure.volume_eq_prod] at hprod
  exact hprod.congr (Filter.Eventually.of_forall fun p ↦ (gaussianKernel2D_eq_mul_factors σ p).symm)

/-- **Exact unit-integral normalization of `gaussianKernel2D`**: for every `0 < σ`,
`∫ p : ℝ × ℝ, gaussianKernel2D σ p = 1`. -/
theorem integral_gaussianKernel2D {σ : ℝ} (hσ : 0 < σ) :
    (∫ p : ℝ × ℝ, gaussianKernel2D σ p) = 1 := by
  simp_rw [gaussianKernel2D_eq_mul_factors]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (gaussianFactor1D σ) (gaussianFactor1D σ),
    integral_gaussianFactor1D hσ, one_mul]

/-- **Exact unit-integral normalization of `gaussianKernel`** on `EuclideanSpace ℝ (Fin n)`:
for every dimension `n : ℕ` and `0 < σ`, `∫ x, gaussianKernel n σ x = 1`. -/
theorem integral_gaussianKernel (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : EuclideanSpace ℝ (Fin n), gaussianKernel n σ x) = 1 := by
  set s : ℝ := Real.sqrt (2 * Real.pi) * σ
  have hs : 0 < s := by positivity
  have hexp : ∀ x : EuclideanSpace ℝ (Fin n),
      -‖x‖ ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 := fun _ ↦ by ring
  simp_rw [gaussianKernel_apply, hexp, MeasureTheory.integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n))
      (b := (2 * σ ^ 2)⁻¹) (by positivity),
    finrank_euclideanSpace_fin]
  have hbase : Real.pi / (2 * σ ^ 2)⁻¹ = s ^ (2 : ℝ) := by
    rw [div_inv_eq_mul, Real.rpow_two]
    simp only [s, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]; ring
  rw [hbase, ← Real.rpow_mul hs.le,
    (by ring : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ)), Real.rpow_natCast,
    one_div_mul_cancel (pow_ne_zero n hs.ne')]

/-- Integrability of `gaussianKernel n σ` on `EuclideanSpace ℝ (Fin n)` for `0 < σ`. -/
theorem integrable_gaussianKernel (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (gaussianKernel n σ) :=
  MeasureTheory.Integrable.of_integral_ne_zero
    (by rw [integral_gaussianKernel n hσ]; exact one_ne_zero)

/-- Literally printed planar Gaussian kernel formula
$(1 / (\sqrt{2\pi}\,\sigma)^{n / 2}) \exp(-(x^2 + y^2) / (2\sigma^2))$ with exponent $n / 2$ on
$\sqrt{2\pi}\,\sigma$. -/
noncomputable def printedGaussianKernel (n : ℕ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ) ^ ((n : ℝ) / 2)) *
    Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2))
/-- Unfolding lemma for `printedGaussianKernel`. -/
theorem printedGaussianKernel_def (n : ℕ) (σ : ℝ) :
    printedGaussianKernel n σ = fun p : ℝ × ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ) ^ ((n : ℝ) / 2)) *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2)) := rfl
@[simp, grind =]
theorem printedGaussianKernel_apply (n : ℕ) (σ : ℝ) (p : ℝ × ℝ) :
    printedGaussianKernel n σ p =
      (1 / (Real.sqrt (2 * Real.pi) * σ) ^ ((n : ℝ) / 2)) *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2)) := rfl

/-- Specialization of `printedGaussianKernel` to planar dimension $n = 2$. -/
noncomputable def printedGaussianKernel2D (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  printedGaussianKernel 2 σ p
/-- Unfolding lemma for `printedGaussianKernel2D`. -/
theorem printedGaussianKernel2D_def (σ : ℝ) :
    printedGaussianKernel2D σ = printedGaussianKernel 2 σ := rfl
@[simp, grind =]
theorem printedGaussianKernel2D_apply (σ : ℝ) (p : ℝ × ℝ) :
    printedGaussianKernel2D σ p =
      (1 / (Real.sqrt (2 * Real.pi) * σ) ^ (((2 : ℕ) : ℝ) / 2)) *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * σ ^ 2)) := rfl

/-- Exact scaling relation `printedGaussianKernel2D σ p = (√(2π) * σ) * gaussianKernel2D σ p`. -/
theorem printedGaussianKernel2D_eq (σ : ℝ) (p : ℝ × ℝ) :
    printedGaussianKernel2D σ p = (Real.sqrt (2 * Real.pi) * σ) * gaussianKernel2D σ p := by
  rw [printedGaussianKernel2D_apply, gaussianKernel2D_apply,
    (by norm_num : ((2 : ℕ) : ℝ) / 2 = (1 : ℝ)), Real.rpow_one]
  by_cases hσ : σ = 0
  · simp [hσ]
  · have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : 2 * Real.pi * σ ^ 2 = (Real.sqrt (2 * Real.pi) * σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq]; field_simp [hpi, hσ]

/-- Setting $n = 4$ in `printedGaussianKernel` recovers `gaussianKernel2D`. -/
theorem printedGaussianKernel_four_eq_gaussianKernel2D (σ : ℝ) (p : ℝ × ℝ) :
    printedGaussianKernel 4 σ p = gaussianKernel2D σ p := by
  rw [printedGaussianKernel_apply, gaussianKernel2D_apply,
    (by norm_num : ((4 : ℕ) : ℝ) / 2 = (2 : ℝ)), Real.rpow_two, mul_pow,
    Real.sq_sqrt (by positivity)]

/-- Integrability of `printedGaussianKernel2D σ` over `ℝ × ℝ` for `0 < σ`. -/
theorem integrable_printedGaussianKernel2D {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (printedGaussianKernel2D σ) := by
  have hfun : printedGaussianKernel2D σ =
      fun p ↦ (Real.sqrt (2 * Real.pi) * σ) * gaussianKernel2D σ p :=
    funext (printedGaussianKernel2D_eq σ)
  rw [hfun]
  exact (integrable_gaussianKernel2D hσ).const_mul _

/-- For `0 < σ`, the planar integral of `printedGaussianKernel2D σ` equals `√(2π) * σ`. -/
theorem integral_printedGaussianKernel2D {σ : ℝ} (hσ : 0 < σ) :
    (∫ p : ℝ × ℝ, printedGaussianKernel2D σ p) = Real.sqrt (2 * Real.pi) * σ := by
  simp_rw [printedGaussianKernel2D_eq]
  rw [MeasureTheory.integral_const_mul, integral_gaussianKernel2D hσ, mul_one]

/-- For `0 < σ`, `printedGaussianKernel2D σ` has unit integral iff `σ = 1 / √(2π)`. -/
theorem integral_printedGaussianKernel2D_eq_one_iff {σ : ℝ} (hσ : 0 < σ) :
    (∫ p : ℝ × ℝ, printedGaussianKernel2D σ p) = 1 ↔ σ = 1 / Real.sqrt (2 * Real.pi) := by
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_printedGaussianKernel2D hσ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_one_div_cancel hpi]⟩
  field_simp [hpi]; linarith

/-- At `σ = 1`, the integral of `printedGaussianKernel2D 1` over `ℝ × ℝ` strictly exceeds `2`. -/
theorem two_lt_integral_printedGaussianKernel2D_one :
    2 < ∫ p : ℝ × ℝ, printedGaussianKernel2D 1 p := by
  rw [integral_printedGaussianKernel2D zero_lt_one, mul_one]
  calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ < Real.sqrt (2 * Real.pi) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_gt_three])

/-- **Counterexample at `σ = 1`**: `printedGaussianKernel2D 1` fails unit normalization. -/
theorem integral_printedGaussianKernel2D_one_ne_one :
    (∫ p : ℝ × ℝ, printedGaussianKernel2D 1 p) ≠ 1 := by
  linarith [two_lt_integral_printedGaussianKernel2D_one]

/-- Convolving any nonzero constant image `fun _ ↦ c` (`c ≠ 0`) with `printedGaussianKernel2D 1`
strictly amplifies its intensity to `√(2π) * c ≠ c`. -/
theorem printedGaussianKernel2D_one_conv_const_ne {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    (∫ q : ℝ × ℝ, printedGaussianKernel2D 1 q * (fun _ : ℝ × ℝ ↦ c) (p - q)) ≠ c := by
  rw [MeasureTheory.integral_mul_const, integral_printedGaussianKernel2D zero_lt_one, mul_one]
  intro heq
  have h1 : Real.sqrt (2 * Real.pi) = 1 := mul_right_cancel₀ hc (by linarith)
  have hgt := two_lt_integral_printedGaussianKernel2D_one
  rw [integral_printedGaussianKernel2D zero_lt_one, mul_one] at hgt
  linarith

/-- Continuous two-dimensional Gaussian smoothing operator convolving `gaussianKernel2D σ` with
`u : (ℝ × ℝ) → ℝ`. -/
noncomputable def gaussianSmooth2D (σ : ℝ) (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ q : ℝ × ℝ, gaussianKernel2D σ q * u (p - q)
/-- Unfolding lemma for `gaussianSmooth2D`. -/
theorem gaussianSmooth2D_def (σ : ℝ) (u : (ℝ × ℝ) → ℝ) :
    gaussianSmooth2D σ u = fun p ↦ ∫ q : ℝ × ℝ, gaussianKernel2D σ q * u (p - q) := rfl
@[simp, grind =]
theorem gaussianSmooth2D_apply (σ : ℝ) (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) :
    gaussianSmooth2D σ u p = ∫ q : ℝ × ℝ, gaussianKernel2D σ q * u (p - q) := rfl

/-- Constant-image preservation of continuous 2D Gaussian smoothing for `0 < σ`. -/
theorem gaussianSmooth2D_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (p : ℝ × ℝ) :
    gaussianSmooth2D σ (fun _ ↦ c) p = c := by
  rw [gaussianSmooth2D_apply, MeasureTheory.integral_mul_const, integral_gaussianKernel2D hσ,
    one_mul]

private lemma measurePreserving_sub_left_prod (p : ℝ × ℝ) :
    MeasureTheory.MeasurePreserving (fun q : ℝ × ℝ ↦ p - q)
      MeasureTheory.volume MeasureTheory.volume := by
  have h1 := MeasureTheory.Measure.measurePreserving_sub_left
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) p.1
  have h2 := MeasureTheory.Measure.measurePreserving_sub_left
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) p.2
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact h1.prod h2

/-- Commutativity of 2D Gaussian convolution by translation-reflection `q ↦ p - q`. -/
theorem gaussianSmooth2D_eq_integral_sub (σ : ℝ) (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) :
    gaussianSmooth2D σ u p = ∫ q : ℝ × ℝ, gaussianKernel2D σ (p - q) * u q := by
  rw [gaussianSmooth2D_apply]
  have hmp := measurePreserving_sub_left_prod p
  have hemb : MeasurableEmbedding (fun q : ℝ × ℝ ↦ p - q) :=
    (Homeomorph.subLeft p).measurableEmbedding
  simpa only [sub_sub_cancel] using
    hmp.integral_comp hemb fun q : ℝ × ℝ ↦ gaussianKernel2D σ (p - q) * u q

/-- Integrability of the 2D Gaussian convolution integrand for measurable bounded images when
`0 < σ`. -/
theorem integrable_gaussianKernel2D_mul_sub {σ : ℝ} (hσ : 0 < σ) {u : (ℝ × ℝ) → ℝ}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u MeasureTheory.volume) {a b : ℝ}
    (hu_bdd : ∀ q, u q ∈ Set.Icc a b) (p : ℝ × ℝ) :
    MeasureTheory.Integrable (fun q : ℝ × ℝ ↦ gaussianKernel2D σ q * u (p - q)) := by
  let M : ℝ := max |a| |b|
  have hsub_meas : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ ↦ u (p - q))
      MeasureTheory.volume :=
    hu_meas.comp_measurePreserving (measurePreserving_sub_left_prod p)
  refine ((integrable_gaussianKernel2D hσ).mul_const M).mono'
    ((integrable_gaussianKernel2D hσ).aestronglyMeasurable.mul hsub_meas)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hq := hu_bdd (p - q)
  have habs : |u (p - q)| ≤ M := abs_le.mpr
    ⟨by linarith [le_abs_self (-a), abs_neg a, le_max_left |a| |b|, hq.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hq.2]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel2D_pos hσ q)]
  exact mul_le_mul_of_nonneg_left habs (gaussianKernel2D_pos hσ q).le

/-- **Continuous maximum/minimum principle for `gaussianSmooth2D`**: for `0 < σ` and measurable `u`
taking values in `Set.Icc a b`, `gaussianSmooth2D σ u p ∈ Set.Icc a b`. -/
theorem gaussianSmooth2D_mem_Icc {σ : ℝ} (hσ : 0 < σ) {u : (ℝ × ℝ) → ℝ}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u MeasureTheory.volume) {a b : ℝ}
    (hu_bdd : ∀ q, u q ∈ Set.Icc a b) (p : ℝ × ℝ) :
    gaussianSmooth2D σ u p ∈ Set.Icc a b := by
  have hint := integrable_gaussianKernel2D_mul_sub hσ hu_meas hu_bdd p
  have hg := integrable_gaussianKernel2D hσ
  refine ⟨?_, ?_⟩
  · rw [← gaussianSmooth2D_const hσ a p, gaussianSmooth2D_apply, gaussianSmooth2D_apply]
    exact MeasureTheory.integral_mono (hg.mul_const a) hint fun q ↦
      mul_le_mul_of_nonneg_left (hu_bdd (p - q)).1 (gaussianKernel2D_pos hσ q).le
  · rw [← gaussianSmooth2D_const hσ b p, gaussianSmooth2D_apply, gaussianSmooth2D_apply]
    exact MeasureTheory.integral_mono hint (hg.mul_const b) fun q ↦
      mul_le_mul_of_nonneg_left (hu_bdd (p - q)).2 (gaussianKernel2D_pos hσ q).le

/-- Unit-interval `[0, 1]` intensity preservation of `gaussianSmooth2D` for `0 < σ`. -/
theorem gaussianSmooth2D_mem_unitInterval {σ : ℝ} (hσ : 0 < σ) {u : (ℝ × ℝ) → ℝ}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u MeasureTheory.volume)
    (hu_bdd : ∀ q, u q ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    gaussianSmooth2D σ u p ∈ Set.Icc (0 : ℝ) 1 :=
  gaussianSmooth2D_mem_Icc hσ hu_meas hu_bdd p

/-- Unnormalized discrete 2D Gaussian weight
$\exp(-((p_1 - q_1)^2 + (p_2 - q_2)^2) / (2\sigma^2))$ on `PixelGrid2D H W`. -/
noncomputable def discreteGaussianWeight {H W : ℕ} (σ : ℝ) (p q : PixelGrid2D H W) : ℝ :=
  Real.exp (-(((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) / (2 * σ ^ 2))
/-- Unfolding lemma for `discreteGaussianWeight`. -/
theorem discreteGaussianWeight_def {H W : ℕ} (σ : ℝ) :
    (@discreteGaussianWeight H W σ) = fun p q ↦
      Real.exp (-(((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) / (2 * σ ^ 2)) := rfl
@[simp, grind =]
theorem discreteGaussianWeight_apply {H W : ℕ} (σ : ℝ) (p q : PixelGrid2D H W) :
    discreteGaussianWeight σ p q =
      Real.exp (-(((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) / (2 * σ ^ 2)) := rfl

/-- Strict positivity of `discreteGaussianWeight`. -/
theorem discreteGaussianWeight_pos {H W : ℕ} (σ : ℝ) (p q : PixelGrid2D H W) :
    0 < discreteGaussianWeight σ p q := Real.exp_pos _
/-- Self-weight identity `discreteGaussianWeight σ p p = 1`. -/
theorem discreteGaussianWeight_self {H W : ℕ} (σ : ℝ) (p : PixelGrid2D H W) :
    discreteGaussianWeight σ p p = 1 := by simp [discreteGaussianWeight_apply]
/-- Symmetry of `discreteGaussianWeight`. -/
theorem discreteGaussianWeight_comm {H W : ℕ} (σ : ℝ) (p q : PixelGrid2D H W) :
    discreteGaussianWeight σ p q = discreteGaussianWeight σ q p := by
  rw [discreteGaussianWeight_apply, discreteGaussianWeight_apply]; congr 1; ring
/-- Every discrete Gaussian weight is bounded above by `1`. -/
theorem discreteGaussianWeight_le_one {H W : ℕ} (σ : ℝ) (p q : PixelGrid2D H W) :
    discreteGaussianWeight σ p q ≤ 1 := by
  rw [discreteGaussianWeight_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

/-- The row sum of `discreteGaussianWeight σ p` over `PixelGrid2D H W` is at least `1`. -/
theorem one_le_sum_discreteGaussianWeight {H W : ℕ} (σ : ℝ) (p : PixelGrid2D H W) :
    1 ≤ ∑ q : PixelGrid2D H W, discreteGaussianWeight σ p q := by
  calc (1 : ℝ) = discreteGaussianWeight σ p p := (discreteGaussianWeight_self σ p).symm
    _ ≤ ∑ q : PixelGrid2D H W, discreteGaussianWeight σ p q :=
        Finset.single_le_sum (fun q _ ↦ (discreteGaussianWeight_pos σ p q).le) (Finset.mem_univ p)
/-- Strict positivity of the normalizing denominator `∑ q, discreteGaussianWeight σ p q`. -/
theorem sum_discreteGaussianWeight_pos {H W : ℕ} (σ : ℝ) (p : PixelGrid2D H W) :
    0 < ∑ q : PixelGrid2D H W, discreteGaussianWeight σ p q :=
  lt_of_lt_of_le zero_lt_one (one_le_sum_discreteGaussianWeight σ p)

/-- Normalized discrete 2D Gaussian smoothing operator on `PixelGrid2D H W`. -/
noncomputable def discreteGaussianSmooth {H W : ℕ} (σ : ℝ) (u : PixelGrid2D H W → ℝ)
    (p : PixelGrid2D H W) : ℝ :=
  (∑ q, discreteGaussianWeight σ p q * u q) / (∑ q, discreteGaussianWeight σ p q)
/-- Unfolding lemma for `discreteGaussianSmooth`. -/
theorem discreteGaussianSmooth_def {H W : ℕ} (σ : ℝ) (u : PixelGrid2D H W → ℝ) :
    discreteGaussianSmooth σ u = fun p ↦
      (∑ q, discreteGaussianWeight σ p q * u q) / (∑ q, discreteGaussianWeight σ p q) := rfl
@[simp, grind =]
theorem discreteGaussianSmooth_apply {H W : ℕ} (σ : ℝ) (u : PixelGrid2D H W → ℝ)
    (p : PixelGrid2D H W) :
    discreteGaussianSmooth σ u p =
      (∑ q, discreteGaussianWeight σ p q * u q) / (∑ q, discreteGaussianWeight σ p q) := rfl

/-- Constant-image preservation `discreteGaussianSmooth σ (fun _ ↦ c) p = c`. -/
theorem discreteGaussianSmooth_const {H W : ℕ} (σ : ℝ) (c : ℝ) (p : PixelGrid2D H W) :
    discreteGaussianSmooth σ (fun _ ↦ c) p = c := by
  rw [discreteGaussianSmooth_apply, ← Finset.sum_mul,
    mul_div_cancel_left₀ c (sum_discreteGaussianWeight_pos σ p).ne']

/-- Pointwise monotonicity of `discreteGaussianSmooth`: `u ≤ v → discreteGaussianSmooth σ u ≤
discreteGaussianSmooth σ v`. -/
theorem discreteGaussianSmooth_mono {H W : ℕ} (σ : ℝ) {u v : PixelGrid2D H W → ℝ}
    (huv : u ≤ v) : discreteGaussianSmooth σ u ≤ discreteGaussianSmooth σ v := fun p ↦ by
  rw [discreteGaussianSmooth_apply, discreteGaussianSmooth_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ ↦ ?_)
    (sum_discreteGaussianWeight_pos σ p).le
  exact mul_le_mul_of_nonneg_left (huv q) (discreteGaussianWeight_pos σ p q).le

/-- **Discrete maximum/minimum principle for `discreteGaussianSmooth`**: `[a, b]` bounds on `u`
are preserved at every pixel `p`. -/
theorem discreteGaussianSmooth_mem_Icc {H W : ℕ} (σ : ℝ) {u : PixelGrid2D H W → ℝ} {a b : ℝ}
    (hu : ∀ q, u q ∈ Set.Icc a b) (p : PixelGrid2D H W) :
    discreteGaussianSmooth σ u p ∈ Set.Icc a b := by
  have h1 := discreteGaussianSmooth_mono σ (u := fun _ ↦ a) (v := u) (fun q ↦ (hu q).1) p
  have h2 := discreteGaussianSmooth_mono σ (u := u) (v := fun _ ↦ b) (fun q ↦ (hu q).2) p
  rw [discreteGaussianSmooth_const] at h1 h2
  exact ⟨h1, h2⟩

/-- Unit-interval `[0, 1]` preservation of `discreteGaussianSmooth`. -/
theorem discreteGaussianSmooth_mem_unitInterval {H W : ℕ} (σ : ℝ) {u : PixelGrid2D H W → ℝ}
    (hu : ∀ q, u q ∈ Set.Icc (0 : ℝ) 1) (p : PixelGrid2D H W) :
    discreteGaussianSmooth σ u p ∈ Set.Icc (0 : ℝ) 1 :=
  discreteGaussianSmooth_mem_Icc σ hu p

/-- Modified multi-stage finite-difference conductance matrix computed from the Gaussian-smoothed
presegmented image `discreteGaussianSmooth σ (clusterSegmentedImage C K u)`. -/
noncomputable def presegmentedConductanceMatrix {H W : ℕ} {α : Type*} (c : ℝ → ℝ) (h σ : ℝ)
    (C : Finset α) (K : α → Finset (PixelGrid2D H W)) (u : PixelGrid2D H W → ℝ) :
    Matrix (PixelGrid2D H W) (PixelGrid2D H W) ℝ :=
  gridConductanceMatrix c h (discreteGaussianSmooth σ (clusterSegmentedImage C K u))
/-- Unfolding lemma for `presegmentedConductanceMatrix`. -/
theorem presegmentedConductanceMatrix_def {H W : ℕ} {α : Type*} (c : ℝ → ℝ) (h σ : ℝ)
    (C : Finset α) (K : α → Finset (PixelGrid2D H W)) (u : PixelGrid2D H W → ℝ) :
    presegmentedConductanceMatrix c h σ C K u =
      gridConductanceMatrix c h (discreteGaussianSmooth σ (clusterSegmentedImage C K u)) := rfl
@[simp, grind =]
theorem presegmentedConductanceMatrix_apply {H W : ℕ} {α : Type*} (c : ℝ → ℝ) (h σ : ℝ)
    (C : Finset α) (K : α → Finset (PixelGrid2D H W)) (u : PixelGrid2D H W → ℝ)
    (p q : PixelGrid2D H W) :
    presegmentedConductanceMatrix c h σ C K u p q =
      gridConductanceMatrix c h (discreteGaussianSmooth σ (clusterSegmentedImage C K u)) p q := rfl

/-- The modified presegmented conductance matrix satisfies `IsConductanceMatrix` whenever `0 < h`
and `c` is nonnegative on `[0, ∞)`. -/
theorem isConductanceMatrix_presegmentedConductanceMatrix {H W : ℕ} {α : Type*} {c : ℝ → ℝ}
    {h : ℝ} (hh : 0 < h) (hc : ∀ g ≥ 0, 0 ≤ c g) (σ : ℝ) (C : Finset α)
    (K : α → Finset (PixelGrid2D H W)) (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (presegmentedConductanceMatrix c h σ C K u) := by
  rw [presegmentedConductanceMatrix_def]
  exact isConductanceMatrix_gridConductanceMatrix hh hc _

/-- Presegmenting a `[a, b]`-valued image over pairwise disjoint clusters and applying discrete
Gaussian smoothing preserves `Set.Icc a b` at every pixel. -/
theorem discreteGaussianSmooth_clusterSegmentedImage_mem_Icc {H W : ℕ} {α : Type*} (σ : ℝ)
    {C : Finset α} {K : α → Finset (PixelGrid2D H W)} (hdisj : (C : Set α).PairwiseDisjoint K)
    {u : PixelGrid2D H W → ℝ} {a b : ℝ} (hu : ∀ q, u q ∈ Set.Icc a b) (p : PixelGrid2D H W) :
    discreteGaussianSmooth σ (clusterSegmentedImage C K u) p ∈ Set.Icc a b :=
  discreteGaussianSmooth_mem_Icc σ (clusterSegmentedImage_mem_Icc hdisj hu) p

end GaussianSmoothing

/-! ### Binary mathematical morphology: dilation, erosion, closing, and Chebyshev patches -/

section Morphology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Binary morphological dilation of `X : Finset ι` with respect to neighborhood family
`B : ι → Finset ι`. -/
def morphDilation (B : ι → Finset ι) (X : Finset ι) : Finset ι :=
  Finset.univ.filter fun i ↦ (B i ∩ X).Nonempty
/-- Unfolding lemma for `morphDilation`. -/
theorem morphDilation_def (B : ι → Finset ι) (X : Finset ι) :
    morphDilation B X = Finset.univ.filter fun i ↦ (B i ∩ X).Nonempty := rfl
@[simp, grind =]
theorem mem_morphDilation_iff (B : ι → Finset ι) (X : Finset ι) (i : ι) :
    i ∈ morphDilation B X ↔ (B i ∩ X).Nonempty := by simp [morphDilation_def]

/-- Existential witness characterization of membership in `morphDilation B X`. -/
theorem mem_morphDilation_iff_exists (B : ι → Finset ι) (X : Finset ι) (i : ι) :
    i ∈ morphDilation B X ↔ ∃ x ∈ X, x ∈ B i := by
  rw [mem_morphDilation_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩,
    fun ⟨x, hxX, hxB⟩ ↦ ⟨x, Finset.mem_inter.mpr ⟨hxB, hxX⟩⟩⟩

/-- Binary morphological erosion of `X : Finset ι` with respect to neighborhood family
`B : ι → Finset ι`. -/
def morphErosion (B : ι → Finset ι) (X : Finset ι) : Finset ι :=
  Finset.univ.filter fun i ↦ B i ⊆ X
/-- Unfolding lemma for `morphErosion`. -/
theorem morphErosion_def (B : ι → Finset ι) (X : Finset ι) :
    morphErosion B X = Finset.univ.filter fun i ↦ B i ⊆ X := rfl
@[simp, grind =]
theorem mem_morphErosion_iff (B : ι → Finset ι) (X : Finset ι) (i : ι) :
    i ∈ morphErosion B X ↔ B i ⊆ X := by simp [morphErosion_def]

/-- Binary morphological closing `morphErosion B (morphDilation B X)` (dilation followed by
erosion). -/
def morphClosing (B : ι → Finset ι) (X : Finset ι) : Finset ι :=
  morphErosion B (morphDilation B X)
/-- Unfolding lemma for `morphClosing`. -/
theorem morphClosing_def (B : ι → Finset ι) (X : Finset ι) :
    morphClosing B X = morphErosion B (morphDilation B X) := rfl
@[simp, grind =]
theorem mem_morphClosing_iff (B : ι → Finset ι) (X : Finset ι) (i : ι) :
    i ∈ morphClosing B X ↔ B i ⊆ morphDilation B X := by
  rw [morphClosing_def, mem_morphErosion_iff]

/-- Inclusion monotonicity of `morphDilation`. -/
theorem morphDilation_mono (B : ι → Finset ι) {X Y : Finset ι} (hXY : X ⊆ Y) :
    morphDilation B X ⊆ morphDilation B Y := fun i hi ↦ by
  rw [mem_morphDilation_iff] at hi ⊢; exact hi.mono (Finset.inter_subset_inter_left hXY)
/-- Inclusion monotonicity of `morphErosion`. -/
theorem morphErosion_mono (B : ι → Finset ι) {X Y : Finset ι} (hXY : X ⊆ Y) :
    morphErosion B X ⊆ morphErosion B Y := fun i hi ↦ by
  rw [mem_morphErosion_iff] at hi ⊢; exact hi.trans hXY
/-- Inclusion monotonicity of `morphClosing`. -/
theorem morphClosing_mono (B : ι → Finset ι) {X Y : Finset ι} (hXY : X ⊆ Y) :
    morphClosing B X ⊆ morphClosing B Y :=
  morphErosion_mono B (morphDilation_mono B hXY)

/-- Complement duality between morphological erosion and dilation:
`morphErosion B Xᶜ = (morphDilation B X)ᶜ`. -/
theorem morphErosion_compl (B : ι → Finset ι) (X : Finset ι) :
    morphErosion B Xᶜ = (morphDilation B X)ᶜ := by
  ext i
  rw [mem_morphErosion_iff, Finset.mem_compl, mem_morphDilation_iff,
    Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
    Finset.subset_compl_iff_disjoint_right]
/-- Complement duality `morphDilation B Xᶜ = (morphErosion B X)ᶜ`. -/
theorem morphDilation_compl (B : ι → Finset ι) (X : Finset ι) :
    morphDilation B Xᶜ = (morphErosion B X)ᶜ := by
  rw [← compl_inj_iff, ← morphErosion_compl, compl_compl, compl_compl]

/-- Reflexive and symmetric structuring neighborhood family `B : ι → Finset ι`. -/
def IsStructuringNeighborhood {ι : Type*} (B : ι → Finset ι) : Prop :=
  (∀ i, i ∈ B i) ∧ (∀ i j, j ∈ B i ↔ i ∈ B j)
/-- Unfolding lemma for `IsStructuringNeighborhood`. -/
theorem isStructuringNeighborhood_def {ι : Type*} :
    (@IsStructuringNeighborhood ι) = fun B ↦ (∀ i, i ∈ B i) ∧ (∀ i j, j ∈ B i ↔ i ∈ B j) := rfl
@[simp, grind =]
theorem isStructuringNeighborhood_iff {ι : Type*} {B : ι → Finset ι} :
    IsStructuringNeighborhood B ↔ (∀ i, i ∈ B i) ∧ (∀ i j, j ∈ B i ↔ i ∈ B j) := Iff.rfl
/-- Reflexivity projection `i ∈ B i` of `IsStructuringNeighborhood`. -/
theorem IsStructuringNeighborhood.refl {ι : Type*} {B : ι → Finset ι}
    (hB : IsStructuringNeighborhood B) (i : ι) : i ∈ B i := hB.1 i
/-- Symmetry equivalence `j ∈ B i ↔ i ∈ B j` of `IsStructuringNeighborhood`. -/
theorem IsStructuringNeighborhood.symm_iff {ι : Type*} {B : ι → Finset ι}
    (hB : IsStructuringNeighborhood B) (i j : ι) : j ∈ B i ↔ i ∈ B j := hB.2 i j

/-- Under `IsStructuringNeighborhood B`, dilation is extensive (`X ⊆ morphDilation B X`). -/
theorem subset_morphDilation {B : ι → Finset ι} (hB : IsStructuringNeighborhood B)
    (X : Finset ι) : X ⊆ morphDilation B X := fun i hi ↦
  (mem_morphDilation_iff B X i).mpr ⟨i, Finset.mem_inter.mpr ⟨hB.refl i, hi⟩⟩
/-- Under `IsStructuringNeighborhood B`, erosion is anti-extensive (`morphErosion B X ⊆ X`). -/
theorem morphErosion_subset {B : ι → Finset ι} (hB : IsStructuringNeighborhood B)
    (X : Finset ι) : morphErosion B X ⊆ X := fun i hi ↦
  (mem_morphErosion_iff B X i).mp hi (hB.refl i)

/-- **Morphological Galois adjunction**: for any symmetric neighborhood family `B`,
`morphDilation B X ⊆ Y ↔ X ⊆ morphErosion B Y`. -/
theorem morphDilation_subset_iff_subset_morphErosion {B : ι → Finset ι}
    (hsym : ∀ i j, j ∈ B i ↔ i ∈ B j) (X Y : Finset ι) :
    morphDilation B X ⊆ Y ↔ X ⊆ morphErosion B Y := by
  refine ⟨fun h x hx ↦ (mem_morphErosion_iff B Y x).mpr fun j hj ↦ h ?_,
    fun h j hj ↦ ?_⟩
  · exact (mem_morphDilation_iff_exists B X j).mpr ⟨x, hx, (hsym x j).mp hj⟩
  · obtain ⟨x, hxX, hxB⟩ := (mem_morphDilation_iff_exists B X j).mp hj
    exact (mem_morphErosion_iff B Y x).mp (h hxX) ((hsym j x).mp hxB)

/-- **Extensivity of morphological closing**: under `IsStructuringNeighborhood B`,
`X ⊆ morphClosing B X`. -/
theorem subset_morphClosing {B : ι → Finset ι} (hB : IsStructuringNeighborhood B)
    (X : Finset ι) : X ⊆ morphClosing B X :=
  (morphDilation_subset_iff_subset_morphErosion hB.symm_iff X (morphDilation B X)).mp
    Finset.Subset.rfl

/-- Counit inclusion `morphDilation B (morphErosion B Y) ⊆ Y` for `IsStructuringNeighborhood B`. -/
theorem morphDilation_morphErosion_subset {B : ι → Finset ι} (hB : IsStructuringNeighborhood B)
    (Y : Finset ι) : morphDilation B (morphErosion B Y) ⊆ Y :=
  (morphDilation_subset_iff_subset_morphErosion hB.symm_iff (morphErosion B Y) Y).mpr
    Finset.Subset.rfl

/-- Dilating `morphClosing B X` under `IsStructuringNeighborhood B` recovers `morphDilation B X`. -/
theorem morphDilation_morphClosing {B : ι → Finset ι} (hB : IsStructuringNeighborhood B)
    (X : Finset ι) : morphDilation B (morphClosing B X) = morphDilation B X :=
  Finset.Subset.antisymm (morphDilation_morphErosion_subset hB (morphDilation B X))
    (morphDilation_mono B (subset_morphClosing hB X))

/-- **Idempotence of morphological closing**: under `IsStructuringNeighborhood B`,
`morphClosing B (morphClosing B X) = morphClosing B X`. -/
theorem morphClosing_idem {B : ι → Finset ι} (hB : IsStructuringNeighborhood B)
    (X : Finset ι) : morphClosing B (morphClosing B X) = morphClosing B X := by
  rw [morphClosing_def, morphDilation_morphClosing hB X, ← morphClosing_def]

/-- Closing the empty set under `IsStructuringNeighborhood B` yields the empty set. -/
theorem morphClosing_empty {B : ι → Finset ι} (hB : IsStructuringNeighborhood B) :
    morphClosing B (∅ : Finset ι) = ∅ := by
  have hdil : morphDilation B (∅ : Finset ι) = ∅ := by ext i; simp [mem_morphDilation_iff]
  rw [morphClosing_def, hdil, ← Finset.subset_empty]
  exact morphErosion_subset hB ∅

/-- Closing the full domain `Finset.univ` yields `Finset.univ`. -/
theorem morphClosing_univ {B : ι → Finset ι} (hB : IsStructuringNeighborhood B) :
    morphClosing B (Finset.univ : Finset ι) = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _) (subset_morphClosing hB Finset.univ)

end Morphology

section ChebyshevPatch

/-- Concrete square (`ℓ∞` Chebyshev) structuring patch of pixel radius `nb : ℕ` on
`PixelGrid2D H W`. -/
def chebyshevPatch {H W : ℕ} (nb : ℕ) (p : PixelGrid2D H W) : Finset (PixelGrid2D H W) :=
  Finset.univ.filter fun q ↦
    max (|(p.1 : ℤ) - (q.1 : ℤ)|) (|(p.2 : ℤ) - (q.2 : ℤ)|) ≤ (nb : ℤ)
/-- Unfolding lemma for `chebyshevPatch`. -/
theorem chebyshevPatch_def {H W : ℕ} (nb : ℕ) :
    (@chebyshevPatch H W nb) = fun p ↦ Finset.univ.filter fun q ↦
      max (|(p.1 : ℤ) - (q.1 : ℤ)|) (|(p.2 : ℤ) - (q.2 : ℤ)|) ≤ (nb : ℤ) := rfl
@[simp, grind =]
theorem mem_chebyshevPatch_iff {H W : ℕ} (nb : ℕ) (p q : PixelGrid2D H W) :
    q ∈ chebyshevPatch nb p ↔
      max (|(p.1 : ℤ) - (q.1 : ℤ)|) (|(p.2 : ℤ) - (q.2 : ℤ)|) ≤ (nb : ℤ) := by
  simp [chebyshevPatch_def]

/-- Every `chebyshevPatch nb` on `PixelGrid2D H W` satisfies `IsStructuringNeighborhood`. -/
theorem isStructuringNeighborhood_chebyshevPatch {H W : ℕ} (nb : ℕ) :
    IsStructuringNeighborhood (@chebyshevPatch H W nb) := by
  rw [isStructuringNeighborhood_iff]
  refine ⟨fun p ↦ by simp [mem_chebyshevPatch_iff], fun p q ↦ ?_⟩
  simp only [mem_chebyshevPatch_iff, abs_sub_comm (p.1 : ℤ) (q.1 : ℤ),
    abs_sub_comm (p.2 : ℤ) (q.2 : ℤ)]

/-- At radius `nb = 0`, `chebyshevPatch 0 p` is the singleton `{p}`. -/
@[simp]
theorem chebyshevPatch_zero {H W : ℕ} (p : PixelGrid2D H W) :
    chebyshevPatch 0 p = {p} := by
  ext q
  rw [mem_chebyshevPatch_iff, Finset.mem_singleton]
  simp only [Nat.cast_zero, max_le_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1' : q.1 = p.1 := Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp (abs_nonpos_iff.mp h1)).symm)
  have h2' : q.2 = p.2 := Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp (abs_nonpos_iff.mp h2)).symm)
  exact Prod.ext h1' h2'

/-- At patch size `nb = 0`, morphological dilation is the identity operator. -/
@[simp]
theorem morphDilation_chebyshevPatch_zero {H W : ℕ} (X : Finset (PixelGrid2D H W)) :
    morphDilation (chebyshevPatch 0) X = X := by
  ext p; rw [mem_morphDilation_iff_exists]; simp [chebyshevPatch_zero]
/-- At patch size `nb = 0`, morphological erosion is the identity operator. -/
@[simp]
theorem morphErosion_chebyshevPatch_zero {H W : ℕ} (X : Finset (PixelGrid2D H W)) :
    morphErosion (chebyshevPatch 0) X = X := by
  ext p; simp [mem_morphErosion_iff, chebyshevPatch_zero]
/-- At patch size `nb = 0`, morphological closing acts as the identity `morphClosing = id`. -/
@[simp]
theorem morphClosing_chebyshevPatch_zero {H W : ℕ} (X : Finset (PixelGrid2D H W)) :
    morphClosing (chebyshevPatch 0) X = X := by
  rw [morphClosing_def, morphDilation_chebyshevPatch_zero, morphErosion_chebyshevPatch_zero]

/-- **Hole-filling benchmark on `PixelGrid2D 3 3` with `nb = 1`**: closing the 8-pixel boundary
frame `Finset.univ.erase (1, 1)` fills the isolated center hole `(1, 1)` to produce `Finset.univ`.
-/
theorem morphClosing_chebyshevPatch_one_erase_center :
    morphClosing (chebyshevPatch 1)
      ((Finset.univ : Finset (PixelGrid2D 3 3)).erase (1, 1)) = Finset.univ ∧
    ((Finset.univ : Finset (PixelGrid2D 3 3)).erase (1, 1)) ⊂
      morphClosing (chebyshevPatch 1)
        ((Finset.univ : Finset (PixelGrid2D 3 3)).erase (1, 1)) := by
  let X : Finset (PixelGrid2D 3 3) := Finset.univ.erase (1, 1)
  have hdil : morphDilation (chebyshevPatch 1) X = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun p ↦ ?_
    by_cases hp : p = (1, 1)
    · subst hp
      refine (mem_morphDilation_iff_exists (chebyshevPatch 1) X (1, 1)).mpr ⟨(0, 0), ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
      · rw [mem_chebyshevPatch_iff]; decide
    · exact subset_morphDilation (isStructuringNeighborhood_chebyshevPatch 1) X
        (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)
  have hclose : morphClosing (chebyshevPatch 1) X = Finset.univ := by
    rw [morphClosing_def, hdil]; ext p; simp [mem_morphErosion_iff]
  refine ⟨hclose, ?_⟩
  rw [hclose, Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.erase_subset _ _, fun h ↦ ?_⟩
  have hmem : ((1 : Fin 3), (1 : Fin 3)) ∈ (Finset.univ : Finset (PixelGrid2D 3 3)) :=
    Finset.mem_univ _
  rw [← h] at hmem
  exact Finset.notMem_erase _ _ hmem

end ChebyshevPatch

/-! ### Seeded region growing and background removal -/

section SeededRegionGrowing

/-- Finite set of pixels in `PixelGrid2D H W` whose intensity `u p` lies within tolerance `δ` of
the reference background intensity `bgVal`. -/
noncomputable def intensityAdmissible {H W : ℕ} (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    Finset (PixelGrid2D H W) := by
  classical
  exact Finset.univ.filter fun p ↦ |u p - bgVal| ≤ δ
/-- Unfolding lemma for `intensityAdmissible`. -/
theorem intensityAdmissible_def {H W : ℕ} (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    intensityAdmissible u bgVal δ = by
      classical
      exact Finset.univ.filter fun p ↦ |u p - bgVal| ≤ δ := rfl
@[simp, grind =]
theorem mem_intensityAdmissible_iff {H W : ℕ} (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ)
    (p : PixelGrid2D H W) :
    p ∈ intensityAdmissible u bgVal δ ↔ |u p - bgVal| ≤ δ := by
  classical
  simp [intensityAdmissible]

/-- Tolerance monotonicity of `intensityAdmissible`. -/
theorem intensityAdmissible_mono_delta {H W : ℕ} (u : PixelGrid2D H W → ℝ) (bgVal : ℝ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    intensityAdmissible u bgVal δ₁ ⊆ intensityAdmissible u bgVal δ₂ := fun p hp ↦
  (mem_intensityAdmissible_iff u bgVal δ₂ p).mpr
    (((mem_intensityAdmissible_iff u bgVal δ₁ p).mp hp).trans hδ)

/-- Seeded region growing on `PixelGrid2D H W`: all pixels reachable from an intensity-admissible
seed in `seeds` via a four-neighbor path entirely contained in `intensityAdmissible u bgVal δ`. -/
noncomputable def seededRegionGrow {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) : Finset (PixelGrid2D H W) := by
  classical
  exact Finset.univ.filter fun q ↦
    ∃ s ∈ seeds ∩ intensityAdmissible u bgVal δ,
      Relation.ReflTransGen (fun a b ↦ AreGridNeighbors a b ∧
        a ∈ intensityAdmissible u bgVal δ ∧ b ∈ intensityAdmissible u bgVal δ) s q
/-- Unfolding lemma for `seededRegionGrow`. -/
theorem seededRegionGrow_def {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    seededRegionGrow seeds u bgVal δ = by
      classical
      exact Finset.univ.filter fun q ↦
        ∃ s ∈ seeds ∩ intensityAdmissible u bgVal δ,
          Relation.ReflTransGen (fun a b ↦ AreGridNeighbors a b ∧
            a ∈ intensityAdmissible u bgVal δ ∧ b ∈ intensityAdmissible u bgVal δ) s q := rfl
@[simp, grind =]
theorem mem_seededRegionGrow_iff {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) (q : PixelGrid2D H W) :
    q ∈ seededRegionGrow seeds u bgVal δ ↔
      ∃ s ∈ seeds ∩ intensityAdmissible u bgVal δ,
        Relation.ReflTransGen (fun a b ↦ AreGridNeighbors a b ∧
          a ∈ intensityAdmissible u bgVal δ ∧ b ∈ intensityAdmissible u bgVal δ) s q := by
  classical
  simp only [seededRegionGrow, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every grown pixel belongs to `intensityAdmissible u bgVal δ`. -/
theorem seededRegionGrow_subset_intensityAdmissible {H W : ℕ}
    (seeds : Finset (PixelGrid2D H W)) (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    seededRegionGrow seeds u bgVal δ ⊆ intensityAdmissible u bgVal δ := by
  intro q hq
  obtain ⟨s, hs, hpath⟩ := (mem_seededRegionGrow_iff seeds u bgVal δ q).mp hq
  cases hpath with
  | refl => exact (Finset.mem_inter.mp hs).2
  | tail _ hab => exact hab.2.2

/-- Every intensity-admissible seed belongs to `seededRegionGrow seeds u bgVal δ`. -/
theorem seeds_inter_subset_seededRegionGrow {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    seeds ∩ intensityAdmissible u bgVal δ ⊆ seededRegionGrow seeds u bgVal δ := fun s hs ↦
  (mem_seededRegionGrow_iff seeds u bgVal δ s).mpr ⟨s, hs, Relation.ReflTransGen.refl⟩

/-- Seed-set monotonicity of `seededRegionGrow`. -/
theorem seededRegionGrow_mono_seeds {H W : ℕ} {seeds₁ seeds₂ : Finset (PixelGrid2D H W)}
    (hseeds : seeds₁ ⊆ seeds₂) (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    seededRegionGrow seeds₁ u bgVal δ ⊆ seededRegionGrow seeds₂ u bgVal δ := fun q hq ↦ by
  obtain ⟨s, hs, hpath⟩ := (mem_seededRegionGrow_iff seeds₁ u bgVal δ q).mp hq
  exact (mem_seededRegionGrow_iff seeds₂ u bgVal δ q).mpr
    ⟨s, Finset.inter_subset_inter_right hseeds hs, hpath⟩

/-- **Neighbor closure inside `intensityAdmissible`**: any cardinal neighbor `q ∈
intensityAdmissible u bgVal δ` of a grown pixel `p` also belongs to `seededRegionGrow`. -/
theorem mem_seededRegionGrow_of_neighbor {H W : ℕ} {seeds : Finset (PixelGrid2D H W)}
    {u : PixelGrid2D H W → ℝ} {bgVal δ : ℝ} {p q : PixelGrid2D H W}
    (hp : p ∈ seededRegionGrow seeds u bgVal δ) (hpq : AreGridNeighbors p q)
    (hq : q ∈ intensityAdmissible u bgVal δ) :
    q ∈ seededRegionGrow seeds u bgVal δ := by
  have hp_adm := seededRegionGrow_subset_intensityAdmissible seeds u bgVal δ hp
  obtain ⟨s, hs, hpath⟩ := (mem_seededRegionGrow_iff seeds u bgVal δ p).mp hp
  exact (mem_seededRegionGrow_iff seeds u bgVal δ q).mpr
    ⟨s, hs, hpath.tail ⟨hpq, hp_adm, hq⟩⟩

/-- **Idempotence of `seededRegionGrow`**: re-running region growing with the grown region as seeds
leaves the region unchanged. -/
@[simp]
theorem seededRegionGrow_idem {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ : ℝ) :
    seededRegionGrow (seededRegionGrow seeds u bgVal δ) u bgVal δ =
      seededRegionGrow seeds u bgVal δ := by
  refine Finset.Subset.antisymm (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨p, hp, hpath_pq⟩ :=
      (mem_seededRegionGrow_iff (seededRegionGrow seeds u bgVal δ) u bgVal δ q).mp hq
    obtain ⟨s, hs, hpath_sp⟩ :=
      (mem_seededRegionGrow_iff seeds u bgVal δ p).mp (Finset.mem_inter.mp hp).1
    exact (mem_seededRegionGrow_iff seeds u bgVal δ q).mpr ⟨s, hs, hpath_sp.trans hpath_pq⟩
  · exact seeds_inter_subset_seededRegionGrow (seededRegionGrow seeds u bgVal δ) u bgVal δ
      (Finset.mem_inter.mpr ⟨hq, seededRegionGrow_subset_intensityAdmissible seeds u bgVal δ hq⟩)

/-- Background-removal enhancement operator replacing intensities on `seededRegionGrow` by
`bgFill` while preserving `u` on the complement. -/
noncomputable def removeBackground {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ bgFill : ℝ) (p : PixelGrid2D H W) : ℝ :=
  if p ∈ seededRegionGrow seeds u bgVal δ then bgFill else u p
/-- Unfolding lemma for `removeBackground`. -/
theorem removeBackground_def {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ bgFill : ℝ) :
    removeBackground seeds u bgVal δ bgFill = fun p ↦
      if p ∈ seededRegionGrow seeds u bgVal δ then bgFill else u p := rfl
@[simp, grind =]
theorem removeBackground_apply {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    (u : PixelGrid2D H W → ℝ) (bgVal δ bgFill : ℝ) (p : PixelGrid2D H W) :
    removeBackground seeds u bgVal δ bgFill p =
      if p ∈ seededRegionGrow seeds u bgVal δ then bgFill else u p := rfl

/-- Evaluation of `removeBackground` on a grown background pixel. -/
theorem removeBackground_of_mem {H W : ℕ} {seeds : Finset (PixelGrid2D H W)}
    (u : PixelGrid2D H W → ℝ) {bgVal δ : ℝ} (bgFill : ℝ) {p : PixelGrid2D H W}
    (hp : p ∈ seededRegionGrow seeds u bgVal δ) :
    removeBackground seeds u bgVal δ bgFill p = bgFill := by simp [removeBackground_apply, hp]
/-- Evaluation of `removeBackground` outside the grown background region. -/
theorem removeBackground_of_notMem {H W : ℕ} {seeds : Finset (PixelGrid2D H W)}
    (u : PixelGrid2D H W → ℝ) {bgVal δ : ℝ} (bgFill : ℝ) {p : PixelGrid2D H W}
    (hp : p ∉ seededRegionGrow seeds u bgVal δ) :
    removeBackground seeds u bgVal δ bgFill p = u p := by simp [removeBackground_apply, hp]

/-- Range preservation of `removeBackground` on `Set.Icc a b`. -/
theorem removeBackground_mem_Icc {H W : ℕ} (seeds : Finset (PixelGrid2D H W))
    {u : PixelGrid2D H W → ℝ} (bgVal δ : ℝ) {bgFill a b : ℝ} (hbg : bgFill ∈ Set.Icc a b)
    (hu : ∀ p, u p ∈ Set.Icc a b) (p : PixelGrid2D H W) :
    removeBackground seeds u bgVal δ bgFill p ∈ Set.Icc a b := by
  rw [removeBackground_apply]; split_ifs <;> [exact hbg; exact hu p]

/-- **Barrier-separation benchmark on `PixelGrid2D 3 3`**: when row `1` has foreground intensity `1`
and rows `0` and `2` have intensity `0`, growing from seed `(0, 0)` with `bgVal = 0` and
`δ = 1 / 4` captures all 3 connected background pixels in row `0` while preserving disconnected
zero-intensity pixels in row `2`. -/
theorem exists_grid3x3_seededRegionGrow_barrier :
    let u : PixelGrid2D 3 3 → ℝ := fun p ↦ if p.1 = 1 then 1 else 0
    let row0 : Finset (PixelGrid2D 3 3) := Finset.univ.filter fun p ↦ p.1 = 0
    seededRegionGrow {(0, 0)} u 0 (1 / 4) = row0 ∧
      ({(0, 0)} : Finset (PixelGrid2D 3 3)) ⊂ seededRegionGrow {(0, 0)} u 0 (1 / 4) ∧
      seededRegionGrow {(0, 0)} u 0 (1 / 4) ⊂ intensityAdmissible u 0 (1 / 4) := by
  intro u row0
  have hadm0 : ∀ j : Fin 3, ((0 : Fin 3), j) ∈ intensityAdmissible u 0 (1 / 4) := fun j ↦ by
    rw [mem_intensityAdmissible_iff]; dsimp [u]; norm_num
  have h00 : ((0 : Fin 3), (0 : Fin 3)) ∈ seededRegionGrow {(0, 0)} u 0 (1 / 4) :=
    seeds_inter_subset_seededRegionGrow {(0, 0)} u 0 (1 / 4)
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hadm0 0⟩)
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ seededRegionGrow {(0, 0)} u 0 (1 / 4) :=
    mem_seededRegionGrow_of_neighbor h00 (by rw [areGridNeighbors_iff]; decide) (hadm0 1)
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ seededRegionGrow {(0, 0)} u 0 (1 / 4) :=
    mem_seededRegionGrow_of_neighbor h01 (by rw [areGridNeighbors_iff]; decide) (hadm0 2)
  have hrow_sub : row0 ⊆ seededRegionGrow {(0, 0)} u 0 (1 / 4) := by
    intro ⟨i, j⟩ hp
    have hi : i = 0 := (Finset.mem_filter.mp hp).2
    subst hi; fin_cases j <;> [exact h00; exact h01; exact h02]
  have hsub_row : seededRegionGrow {(0, 0)} u 0 (1 / 4) ⊆ row0 := by
    intro q hq
    obtain ⟨s, hs, hpath⟩ := (mem_seededRegionGrow_iff {(0, 0)} u 0 (1 / 4) q).mp hq
    clear hq
    have hs0 : s = (0, 0) := Finset.mem_singleton.mp (Finset.mem_inter.mp hs).1
    subst hs0
    have hstep : ∀ {a b : PixelGrid2D 3 3}, a.1 = 0 → AreGridNeighbors a b →
        b ∈ intensityAdmissible u 0 (1 / 4) → b.1 = 0 := by
      intro a b ha hab hb
      rw [areGridNeighbors_iff] at hab
      have hle : b.1.val ≤ 1 := by
        have : |(a.1 : ℤ) - (b.1 : ℤ)| ≤ 1 := by linarith [abs_nonneg ((a.2 : ℤ) - (b.2 : ℤ))]
        have ha0 : (a.1 : ℤ) = 0 := by simp [ha]
        rw [ha0, zero_sub, abs_neg, Int.abs_natCast] at this; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hb0 | hb1
      · exact Fin.ext hb0
      · exfalso
        have hb_eq : b.1 = 1 := Fin.ext hb1
        have hbad := (mem_intensityAdmissible_iff u 0 (1 / 4) b).mp hb
        dsimp [u] at hbad
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hb_eq h] at hbad; norm_num at hbad
    have hq0 : q.1 = 0 := by
      induction hpath with
      | refl => rfl
      | tail _ hab ih => exact hstep ih hab.1 hab.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq0⟩
  have heq : seededRegionGrow {(0, 0)} u 0 (1 / 4) = row0 :=
    Finset.Subset.antisymm hsub_row hrow_sub
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩),
      fun h ↦ ?_⟩
    have hmem : ((0 : Fin 3), (2 : Fin 3)) ∈ row0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← h] at hmem
    exact (by decide : ((0 : Fin 3), (2 : Fin 3)) ≠ (0, 0)) (Finset.mem_singleton.mp hmem)
  · rw [heq, Finset.ssubset_iff_subset_ne]
    refine ⟨heq ▸ seededRegionGrow_subset_intensityAdmissible {(0, 0)} u 0 (1 / 4), fun h ↦ ?_⟩
    have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈ intensityAdmissible u 0 (1 / 4) := by
      rw [mem_intensityAdmissible_iff]; dsimp [u]; norm_num
    rw [← h] at h20
    exact (by decide : (2 : Fin 3) ≠ 0) (Finset.mem_filter.mp h20).2

end SeededRegionGrowing

/-! ### Global empirical-CDF histogram equalization and threshold invariance -/

section HistogramEqualization

variable {ι : Type*}

/-- Empirical intensity sublevel set `{j ∈ S | u j ≤ x}` of `u : ι → ℝ` on `S : Finset ι`. -/
noncomputable def intensitySublevel (S : Finset ι) (u : ι → ℝ) (x : ℝ) : Finset ι := by
  classical
  exact S.filter fun j ↦ u j ≤ x
/-- Unfolding lemma for `intensitySublevel`. -/
theorem intensitySublevel_def (S : Finset ι) (u : ι → ℝ) (x : ℝ) :
    intensitySublevel S u x = by
      classical
      exact S.filter fun j ↦ u j ≤ x := rfl
@[simp, grind =]
theorem mem_intensitySublevel_iff (S : Finset ι) (u : ι → ℝ) (x : ℝ) (j : ι) :
    j ∈ intensitySublevel S u x ↔ j ∈ S ∧ u j ≤ x := by
  classical
  simp [intensitySublevel]

/-- Containment `intensitySublevel S u x ⊆ S`. -/
theorem intensitySublevel_subset (S : Finset ι) (u : ι → ℝ) (x : ℝ) :
    intensitySublevel S u x ⊆ S := fun j hj ↦ (mem_intensitySublevel_iff S u x j).mp hj |>.1
/-- Monotonicity of `intensitySublevel` in the threshold `x`. -/
theorem intensitySublevel_mono (S : Finset ι) (u : ι → ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    intensitySublevel S u x₁ ⊆ intensitySublevel S u x₂ := fun j hj ↦ by
  rw [mem_intensitySublevel_iff] at hj ⊢; exact ⟨hj.1, hj.2.trans hx⟩

/-- Global empirical-CDF histogram equalization mapping pixel `i` to the empirical cumulative
distribution fraction `|{j ∈ S | u j ≤ u i}| / |S|`. -/
noncomputable def histEqualize (S : Finset ι) (u : ι → ℝ) (i : ι) : ℝ :=
  ((intensitySublevel S u (u i)).card : ℝ) / (S.card : ℝ)
/-- Unfolding lemma for `histEqualize`. -/
theorem histEqualize_def (S : Finset ι) (u : ι → ℝ) (i : ι) :
    histEqualize S u i = ((intensitySublevel S u (u i)).card : ℝ) / (S.card : ℝ) := rfl
@[simp, grind =]
theorem histEqualize_apply (S : Finset ι) (u : ι → ℝ) (i : ι) :
    histEqualize S u i = ((intensitySublevel S u (u i)).card : ℝ) / (S.card : ℝ) := rfl

/-- Explicit `Finset.filter` formula for `histEqualize` under any `[DecidablePred]` instance. -/
theorem histEqualize_eq_filter_card_div (S : Finset ι) (u : ι → ℝ) (i : ι)
    [DecidablePred fun j ↦ u j ≤ u i] :
    histEqualize S u i = ((S.filter fun j ↦ u j ≤ u i).card : ℝ) / (S.card : ℝ) := by
  rw [histEqualize_def]
  congr 3; ext j; simp [mem_intensitySublevel_iff]

/-- Nonnegativity `0 ≤ histEqualize S u i`. -/
theorem histEqualize_nonneg (S : Finset ι) (u : ι → ℝ) (i : ι) :
    0 ≤ histEqualize S u i := by rw [histEqualize_def]; positivity

/-- Upper bound `histEqualize S u i ≤ 1`. -/
theorem histEqualize_le_one (S : Finset ι) (u : ι → ℝ) (i : ι) :
    histEqualize S u i ≤ 1 := by
  rw [histEqualize_def]
  by_cases h0 : S.card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_le_card (intensitySublevel_subset S u (u i)))

/-- `histEqualize S u i` always lies in `Set.Icc 0 1`. -/
theorem histEqualize_mem_unitInterval (S : Finset ι) (u : ι → ℝ) (i : ι) :
    histEqualize S u i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨histEqualize_nonneg S u i, histEqualize_le_one S u i⟩

/-- For any `i ∈ S`, `1 / |S| ≤ histEqualize S u i` (in particular `0 < histEqualize S u i`). -/
theorem one_div_card_le_histEqualize {S : Finset ι} (u : ι → ℝ) {i : ι} (hi : i ∈ S) :
    1 / (S.card : ℝ) ≤ histEqualize S u i := by
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i, hi⟩)
  rw [histEqualize_def, div_le_div_iff_of_pos_right hpos]
  have himem : i ∈ intensitySublevel S u (u i) :=
    (mem_intensitySublevel_iff S u (u i) i).mpr ⟨hi, le_rfl⟩
  exact_mod_cast Finset.Nonempty.card_pos ⟨i, himem⟩

/-- On a nonempty domain `S`, `histEqualize S u i = 1` iff `u i` is a global maximum of `u` on
`S`. -/
theorem histEqualize_eq_one_iff {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) (i : ι) :
    histEqualize S u i = 1 ↔ ∀ j ∈ S, u j ≤ u i := by
  have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [histEqualize_def, div_eq_one_iff_eq hpos, Nat.cast_inj]
  refine ⟨fun hcard j hj ↦ ?_, fun hall ↦ congrArg Finset.card (Finset.ext fun j ↦ ?_)⟩
  · have heq : intensitySublevel S u (u i) = S :=
      Finset.eq_of_subset_of_card_le (intensitySublevel_subset S u (u i)) hcard.ge
    rw [← heq] at hj
    exact ((mem_intensitySublevel_iff S u (u i) j).mp hj).2
  · rw [mem_intensitySublevel_iff]
    exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, hall j hj⟩⟩

/-- Order preservation: `u i₁ ≤ u i₂ → histEqualize S u i₁ ≤ histEqualize S u i₂`. -/
theorem histEqualize_mono (S : Finset ι) (u : ι → ℝ) {i₁ i₂ : ι} (hle : u i₁ ≤ u i₂) :
    histEqualize S u i₁ ≤ histEqualize S u i₂ := by
  rw [histEqualize_def, histEqualize_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (intensitySublevel_mono S u hle))) (Nat.cast_nonneg _)

/-- **Strict order equivalence of `histEqualize` on `S`**: for `i₁, i₂ ∈ S`,
`u i₁ < u i₂ ↔ histEqualize S u i₁ < histEqualize S u i₂`. -/
theorem lt_iff_histEqualize_lt {S : Finset ι} (u : ι → ℝ) {i₁ i₂ : ι}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) :
    u i₁ < u i₂ ↔ histEqualize S u i₁ < histEqualize S u i₂ := by
  refine ⟨fun hlt ↦ ?_, fun hh ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hh
    (histEqualize_mono S u hge)⟩
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₁, hi₁⟩)
  rw [histEqualize_def, histEqualize_def, div_lt_div_iff_of_pos_right hpos, Nat.cast_lt]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨intensitySublevel_mono S u hlt.le, fun heq ↦ ?_⟩)
  have hi₂_mem : i₂ ∈ intensitySublevel S u (u i₂) :=
    (mem_intensitySublevel_iff S u (u i₂) i₂).mpr ⟨hi₂, le_rfl⟩
  rw [← heq] at hi₂_mem
  exact not_le_of_gt hlt ((mem_intensitySublevel_iff S u (u i₁) i₂).mp hi₂_mem).2

/-- Weak order equivalence `u i₁ ≤ u i₂ ↔ histEqualize S u i₁ ≤ histEqualize S u i₂` on `S`. -/
theorem le_iff_histEqualize_le {S : Finset ι} (u : ι → ℝ) {i₁ i₂ : ι}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) :
    u i₁ ≤ u i₂ ↔ histEqualize S u i₁ ≤ histEqualize S u i₂ := by
  rw [← not_lt, lt_iff_histEqualize_lt u hi₂ hi₁, not_lt]

/-- Level-set equivalence `u i₁ = u i₂ ↔ histEqualize S u i₁ = histEqualize S u i₂` on `S`. -/
theorem eq_iff_histEqualize_eq_on {S : Finset ι} (u : ι → ℝ) {i₁ i₂ : ι}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) :
    u i₁ = u i₂ ↔ histEqualize S u i₁ = histEqualize S u i₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, le_iff_histEqualize_le u hi₁ hi₂,
    le_iff_histEqualize_le u hi₂ hi₁]

/-- Exact invariance of `histEqualize` under any strictly increasing intensity transformation
`T : ℝ → ℝ`. -/
theorem histEqualize_comp_strictMono (S : Finset ι) (u : ι → ℝ) {T : ℝ → ℝ} (hT : StrictMono T)
    (i : ι) : histEqualize S (T ∘ u) i = histEqualize S u i := by
  rw [histEqualize_def, histEqualize_def]
  congr 3; ext j; simp [mem_intensitySublevel_iff, hT.le_iff_le]

/-- **Exact invariance of `thresholdCluster` under any `StrictMono` intensity transformation**:
applying `T : ℝ → ℝ` simultaneously to the image intensities `u` and breakpoints `b` leaves all
segmented clusters identical. -/
theorem thresholdCluster_comp_strictMono {k : ℕ} (S : Finset ι) (b : Fin k → ℝ) (u : ι → ℝ)
    {T : ℝ → ℝ} (hT : StrictMono T) (j : Fin (k + 1)) :
    thresholdCluster S (T ∘ b) (T ∘ u) j = thresholdCluster S b u j := by
  ext i
  rw [mem_thresholdCluster_iff, mem_thresholdCluster_iff]
  simp only [Function.comp_apply, hT.lt_iff_lt, hT.le_iff_le]

/-- **Invariance of `thresholdCluster` under `histEqualize`** at breakpoints sampled from pixels in
`S`: for any `idx : Fin k → ι` with `∀ m, idx m ∈ S`, thresholding `histEqualize S u` at
`histEqualize S u ∘ idx` produces the exact same clusters as thresholding `u` at `u ∘ idx`. -/
theorem thresholdCluster_histEqualize {k : ℕ} (S : Finset ι) (u : ι → ℝ)
    {idx : Fin k → ι} (hidx : ∀ m, idx m ∈ S) (j : Fin (k + 1)) :
    thresholdCluster S (histEqualize S u ∘ idx) (histEqualize S u) j =
      thresholdCluster S (u ∘ idx) u j := by
  ext i
  rw [mem_thresholdCluster_iff, mem_thresholdCluster_iff]
  refine and_congr_right fun hi ↦ and_congr (forall_congr' fun h ↦ ?_) (forall_congr' fun h ↦ ?_)
  · exact (lt_iff_histEqualize_lt u (hidx _) hi).symm
  · exact (le_iff_histEqualize_le u hi (hidx _)).symm

end HistogramEqualization

end Papers.arxiv_2509_02342
