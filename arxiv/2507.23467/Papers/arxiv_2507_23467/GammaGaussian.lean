module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Erraoui and José Luís da Silva,
"Identification of the residual term in multiplicative self-decomposition using Fox H-functions",
arXiv:2507.23467 (v2), https://arxiv.org/abs/2507.23467. Original paper copyright (c) 2025-2026
Mohamed Erraoui and José Luís da Silva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FoxWright.FoxH
public import PaperLib.Analysis.FoxWright.Residue
public import PaperLib.Analysis.FoxWright.Subordination
public import PaperLib.Analysis.FoxWright.Wright
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_23467.Defs
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Multiplicative Self-Decomposition of the Gamma and Standard Normal Distributions

Formalizes Sections 3 and 4 of Erraoui and da Silva (`arXiv:2507.23467v2`) in Lean with standard
axioms:

1. **Gamma residual Fox $H_{1,1}^{1,0}$ density (`\label{sec:decomp-gamma}`)**:
   `gammaResidualPDFReal` and `gammaResidualMeasure`, reduction to the Wright function
   $t^{r-1} W_{-\alpha, r(1-\alpha)}(-t)$, unilateral Laplace transform
   $E_{\alpha, r(1-\alpha)+\alpha}(-s)$ and complete monotonicity on $(0, \infty)$, positivity via
   the stable-Beta subordination kernel `Real.wrightSubordKernel`, complex Mellin transform
   $\Gamma(r - 1 + z) / \Gamma(r - \alpha + \alpha z)$ on $\mathrm{Re}(z) > 1 - r$, unit
   normalization, multiplicative self-decomposition (`gammaMeasure_selfDecomp_step`,
   `isMulSelfDecomposableLaw_gammaMeasure`), and characterization
   `hasLaw_gammaMeasure_of_selfDecomp` with unconditional non-vacuity witness
   `nonvacuity_hasLaw_gammaMeasure_of_selfDecomp`.
2. **Standard normal multiplicative self-decomposition (`\label{sec:decomp-gaussian}`)**:
   canonical folded standard normal measure `TauCeti.Probability.foldedNormalMeasure 0 1` and
   density `TauCeti.Probability.foldedNormalPDFReal 0 1`, pushforward identity
   $(U^2 / 2)_{\#}\mathcal{N}(0, 1) = \mathrm{Gamma}(1/2, 1)$, residual Wright / Fox $H_{1,1}^{1,0}$
   density `gaussianResidualPDFReal` and measure `gaussianResidualMeasure` realized via
   `map_gammaResidualMeasure_eq_gaussianResidualMeasure`
   ($X_\alpha = 2^{(1-\alpha)/2} Y_{\alpha,1/2}^{1/2}$),
   Mellin transforms of $|U|$, $|U|^\alpha$, and $X_\alpha$, multiplicative self-decomposition
   `absGaussian_selfDecomp_step` / `foldedNormalMeasure_zero_one_selfDecomp_step` /
   `identDistrib_abs_gaussian_rpow_mul`, symmetric characterization
   `hasLaw_gaussianReal_of_symmetric_selfDecomp` and
   `hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp` (taking `IdentDistrib U (-U) P P`), and
   unconditional non-vacuity witness `nonvacuity_hasLaw_gaussianReal_of_symmetric_selfDecomp`.

## Main declarations

* `Papers.«arxiv-2507.23467».gammaResidualPDFReal`,
  `Papers.«arxiv-2507.23467».gammaResidualMeasure`,
  `Papers.«arxiv-2507.23467».gammaResidualPDFReal_eq_wright`,
  `Papers.«arxiv-2507.23467».integral_exp_neg_mul_wright_gamma`,
  `Papers.«arxiv-2507.23467».completelyMonotoneOn_mittagLeffler_gamma`,
  `Papers.«arxiv-2507.23467».gammaResidualPDFReal_pos`,
  `Papers.«arxiv-2507.23467».gammaResidualPDFReal_nonneg`,
  `Papers.«arxiv-2507.23467».hasMellin_gammaResidualPDFReal`,
  `Papers.«arxiv-2507.23467».mellin_gammaResidualPDFReal`,
  `Papers.«arxiv-2507.23467».integral_gammaResidualPDFReal`,
  `Papers.«arxiv-2507.23467».isProbabilityMeasure_gammaResidualMeasure`,
  `Papers.«arxiv-2507.23467».isMellinStripIntegrable_gammaResidualPDFReal`
* `Papers.«arxiv-2507.23467».mellin_gammaPDFReal`,
  `Papers.«arxiv-2507.23467».gammaMeasure_selfDecomp_step`,
  `Papers.«arxiv-2507.23467».identDistrib_gamma_rpow_mul_residual`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_gammaMeasure`,
  `Papers.«arxiv-2507.23467».hasLaw_gammaMeasure_of_selfDecomp`,
  `Papers.«arxiv-2507.23467».identDistrib_gammaMeasure_of_selfDecomp`,
  `Papers.«arxiv-2507.23467».nonvacuity_hasLaw_gammaMeasure_of_selfDecomp`
* `Papers.«arxiv-2507.23467».map_abs_gaussianReal_eq_foldedNormalMeasure`,
  `Papers.«arxiv-2507.23467».foldedNormalPDFReal_zero_one_eq_two_mul_gaussianPDFReal`,
  `Papers.«arxiv-2507.23467».map_sq_div_two_gaussianReal_eq_gammaMeasure`,
  `Papers.«arxiv-2507.23467».gaussianResidualPDFReal`,
  `Papers.«arxiv-2507.23467».gaussianResidualMeasure`,
  `Papers.«arxiv-2507.23467».gaussianResidualPDFReal_eq_foxH`,
  `Papers.«arxiv-2507.23467».gaussianResidualPDFReal_pos`,
  `Papers.«arxiv-2507.23467».map_gammaResidualMeasure_eq_gaussianResidualMeasure`,
  `Papers.«arxiv-2507.23467».isProbabilityMeasure_gaussianResidualMeasure`,
  `Papers.«arxiv-2507.23467».hasMellin_foldedNormalPDFReal_zero_one`,
  `Papers.«arxiv-2507.23467».mellin_foldedNormalPDFReal_zero_one`,
  `Papers.«arxiv-2507.23467».mellin_rpowPDFReal_foldedNormalPDFReal_zero_one`,
  `Papers.«arxiv-2507.23467».mellin_gaussianResidualPDFReal`,
  `Papers.«arxiv-2507.23467».absGaussian_selfDecomp_step`,
  `Papers.«arxiv-2507.23467».foldedNormalMeasure_zero_one_selfDecomp_step`,
  `Papers.«arxiv-2507.23467».identDistrib_abs_gaussian_rpow_mul`,
  `Papers.«arxiv-2507.23467».hasLaw_gaussianReal_of_symmetric_selfDecomp`,
  `Papers.«arxiv-2507.23467».identDistrib_gaussianReal_of_symmetric_selfDecomp`,
  `Papers.«arxiv-2507.23467».hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp`,
  `Papers.«arxiv-2507.23467».nonvacuity_hasLaw_gaussianReal_of_symmetric_selfDecomp`

## Source correspondence

* Section 3 (`\label{sec:decomp-gamma}`):
  - `\eqref{Barnes-resp}`, `\eqref{eq:Relation-H-W}`, `\eqref{eq:LT-Wright-function}`,
    `\eqref{eq:Mellin-density}`, `\label{eq: pdf-Fox}`: `gammaResidualPDFReal`,
    `gammaResidualMeasure`, `gammaResidualPDFReal_eq_wright`, `integral_exp_neg_mul_wright_gamma`,
    `completelyMonotoneOn_mittagLeffler_gamma`, `gammaResidualPDFReal_pos`,
    `gammaResidualPDFReal_nonneg`, `hasMellin_gammaResidualPDFReal`, `mellin_gammaResidualPDFReal`,
    `integral_gammaResidualPDFReal`, `isProbabilityMeasure_gammaResidualMeasure`,
    `isMellinStripIntegrable_gammaResidualPDFReal`.
  - `\label{thm:self-decomp-gamma}` (`\eqref{eq:decomposition-gamma}`): `mellin_gammaPDFReal`,
    `gammaMeasure_selfDecomp_step`, `identDistrib_gamma_rpow_mul_residual`,
    `isMulSelfDecomposableLaw_gammaMeasure`.
  - `\label{prop:characterization-gamma}` (Assumption `(H')`): `hasLaw_gammaMeasure_of_selfDecomp`,
    `identDistrib_gammaMeasure_of_selfDecomp`, `nonvacuity_hasLaw_gammaMeasure_of_selfDecomp`.
* Section 4 (`\label{sec:decomp-gaussian}`):
  - `\eqref{eq:density-Xalpha}`, `\eqref{eq:MT-Gaussian-distribution}`, Mellin transform of
    $|U|^\alpha$: `map_abs_gaussianReal_eq_foldedNormalMeasure`,
    `foldedNormalPDFReal_zero_one_eq_two_mul_gaussianPDFReal`,
    `map_sq_div_two_gaussianReal_eq_gammaMeasure`, `gaussianResidualPDFReal`,
    `gaussianResidualMeasure`, `gaussianResidualPDFReal_eq_foxH`, `gaussianResidualPDFReal_pos`,
    `map_gammaResidualMeasure_eq_gaussianResidualMeasure`,
    `isProbabilityMeasure_gaussianResidualMeasure`, `hasMellin_foldedNormalPDFReal_zero_one`,
    `mellin_foldedNormalPDFReal_zero_one`, `mellin_rpowPDFReal_foldedNormalPDFReal_zero_one`,
    `mellin_gaussianResidualPDFReal`.
  - `\label{thm:decomposition-Gaussian}` (`\eqref{eq:Guassian-decomposition1}`):
    `absGaussian_selfDecomp_step`, `foldedNormalMeasure_zero_one_selfDecomp_step`,
    `identDistrib_abs_gaussian_rpow_mul`.
  - `\label{prop:characterization-Gaussian}`: `hasLaw_gaussianReal_of_symmetric_selfDecomp`,
    `identDistrib_gaussianReal_of_symmetric_selfDecomp`,
    `hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp`,
    `nonvacuity_hasLaw_gaussianReal_of_symmetric_selfDecomp`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2507_23467

/-! ### Part A: Multiplicative Self-Decomposition of the Gamma Distribution -/

/-! #### 1. Gamma residual Fox $H_{1,1}^{1,0}$ density and measure -/

/-- Gamma multiplicative self-decomposition residual density
$H_{1,1}^{1,0}(t \mid (r - \alpha, \alpha); (r - 1, 1))$ on $(0, \infty)$ (and $0$ on
$(-\infty, 0]$). -/
def gammaResidualPDFReal (α r t : ℝ) : ℝ :=
  if 0 < t then Real.foxH1110 (r - α) α (r - 1) 1 t else 0
theorem gammaResidualPDFReal_def (α r t : ℝ) :
    gammaResidualPDFReal α r t = if 0 < t then Real.foxH1110 (r - α) α (r - 1) 1 t else 0 := rfl
@[simp, grind =] theorem gammaResidualPDFReal_of_pos {t : ℝ} (ht : 0 < t) (α r : ℝ) :
    gammaResidualPDFReal α r t = Real.foxH1110 (r - α) α (r - 1) 1 t := by
  simp [gammaResidualPDFReal, ht]
@[simp, grind =] theorem gammaResidualPDFReal_of_nonpos {t : ℝ} (ht : t ≤ 0) (α r : ℝ) :
    gammaResidualPDFReal α r t = 0 := by
  simp [gammaResidualPDFReal, not_lt.mpr ht]

/-- Borel measurability of `gammaResidualPDFReal α r`. -/
@[fun_prop] theorem measurable_gammaResidualPDFReal (α r : ℝ) :
    Measurable (gammaResidualPDFReal α r) := by
  have heq : gammaResidualPDFReal α r =
      (Ioi (0 : ℝ)).indicator (Real.foxH1110 (r - α) α (r - 1) 1) := by
    ext t; by_cases ht : 0 < t <;> simp [gammaResidualPDFReal, ht]
  rw [heq]; exact (Real.measurable_foxH1110 _ _ _ _).indicator measurableSet_Ioi

/-- Probability measure on `ℝ` with Lebesgue density `gammaResidualPDFReal α r`. -/
def gammaResidualMeasure (α r : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (gammaResidualPDFReal α r t))
theorem gammaResidualMeasure_def (α r : ℝ) : gammaResidualMeasure α r =
    volume.withDensity (fun t ↦ ENNReal.ofReal (gammaResidualPDFReal α r t)) := rfl

/-- Wright-function representation of `gammaResidualPDFReal` on `(0, ∞)` for `0 < α < 1`:
`gammaResidualPDFReal α r t = t ^ (r - 1) * Real.wright (-α) (r * (1 - α)) (-t)`. -/
theorem gammaResidualPDFReal_eq_wright {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    gammaResidualPDFReal α r t = t ^ (r - 1) * Real.wright (-α) (r * (1 - α)) (-t) := by
  rw [gammaResidualPDFReal_of_pos ht, Real.foxH1110_unit_lower hα0 hα1 r t ht]

/-- Complex Mellin transform of `gammaResidualPDFReal α r` on the right half-plane
$\mathrm{Re}(z) > 1 - r$ for `0 < α < 1`:
$\mathcal{M}[\rho_{Y_{\alpha, r}}](z) = \Gamma(r - 1 + z) / \Gamma(r - \alpha + \alpha z)$. -/
theorem hasMellin_gammaResidualPDFReal {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 1 - r < z.re) : HasMellin (fun t : ℝ ↦ (gammaResidualPDFReal α r t : ℂ)) z
      (Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma ((r - α : ℝ) + (α : ℂ) * z)) := by
  have hfox := Real.hasMellin_foxH1110 (a₁ := r - α) (b₁ := r - 1) hα0 hα1
    (by linarith : -(r - 1) / 1 < z.re)
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (Real.foxH1110 (r - α) α (r - 1) 1 t : ℂ))
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (gammaResidualPDFReal α r t : ℂ)) (Ioi (0 : ℝ)) :=
    fun t ht ↦ by simp [gammaResidualPDFReal_of_pos ht]
  have hval : Complex.foxHKernel (r - α) α (r - 1) 1 z =
      Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma ((r - α : ℝ) + (α : ℂ) * z) := by
    rw [Complex.foxHKernel_apply]; simp
  refine ⟨hfox.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hcongr, ← mellin, hfox.2, hval]

/-- Evaluation of `mellin (fun t ↦ (gammaResidualPDFReal α r t : ℂ)) z` for `0 < α < 1` and
`1 - r < z.re`. -/
theorem mellin_gammaResidualPDFReal {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 1 - r < z.re) : mellin (fun t : ℝ ↦ (gammaResidualPDFReal α r t : ℂ)) z =
      Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma ((r - α : ℝ) + (α : ℂ) * z) :=
  (hasMellin_gammaResidualPDFReal hα0 hα1 hz).2

private lemma gammaResidualPDFReal_eq_rpow_mul_wrightSubordKernel {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    gammaResidualPDFReal α r t =
      t ^ (r - 1) * Real.wrightSubordKernel α (r * (1 - α)) t := by
  let μ : ℝ := r * (1 - α)
  have hμ : 0 < μ := mul_pos hr (sub_pos.mpr hα1)
  let K : ℝ → ℝ := fun x ↦ x ^ (r - 1) * Real.wrightSubordKernel α μ x
  have hK_mellin : ∀ z : ℂ, 1 - r < z.re → HasMellin (fun x : ℝ ↦ (K x : ℂ)) z
        (Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma ((r - α : ℝ) + (α : ℂ) * z)) := by
    intro z hz; let w : ℂ := ((r - 1 : ℝ) : ℂ) + z
    have hw : 0 < w.re := by simp [w]; linarith
    have hws := Real.hasMellin_wrightSubordKernel hα0 hα1 hμ hw
    have hshift : z + ((r - 1 : ℝ) : ℂ) = w := by dsimp [w]; ring
    have harg : (α : ℂ) * w + (μ : ℂ) = ((r - α : ℝ) : ℂ) + (α : ℂ) * z := by
      dsimp [w, μ]; push_cast; ring
    have hws1 : MellinConvergent (fun x : ℝ ↦ (Real.wrightSubordKernel α μ x : ℂ))
        (z + ((r - 1 : ℝ) : ℂ)) := by rw [hshift]; exact hws.1
    have hm : HasMellin
        (fun x : ℝ ↦ (x : ℂ) ^ ((r - 1 : ℝ) : ℂ) • (Real.wrightSubordKernel α μ x : ℂ)) z
        (Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma ((r - α : ℝ) + (α : ℂ) * z)) := by
      refine ⟨MellinConvergent.cpow_smul.mpr hws1, ?_⟩
      rw [mellin_cpow_smul, hshift, hws.2, harg]
    have hcongr : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) •
          ((x : ℂ) ^ ((r - 1 : ℝ) : ℂ) • (Real.wrightSubordKernel α μ x : ℂ)))
        (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • (K x : ℂ)) (Ioi (0 : ℝ)) := by
      intro x hx; have hx0 : 0 < x := hx; dsimp only [K]
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_cpow hx0.le, ← mul_assoc]
    refine ⟨hm.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
    exact (setIntegral_congr_fun measurableSet_Ioi hcongr).symm.trans hm.2
  let σ : ℝ := 1 - r / 2
  have hσ : 1 - r < (σ : ℂ).re := by simp [σ]; linarith
  have hf_cont : ContinuousOn (fun x : ℝ ↦ (gammaResidualPDFReal α r x : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuousOn_foxH1110 hα0 hα1).congr fun x hx ↦ gammaResidualPDFReal_of_pos hx α r)
  have hK_cont : ContinuousOn (fun x : ℝ ↦ (K x : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
        (Real.continuousOn_wrightSubordKernel α μ))
  have heq := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq
    (hasMellin_gammaResidualPDFReal hα0 hα1 hσ).1 (hK_mellin (σ : ℂ) hσ).1
    hf_cont hK_cont fun y ↦ by
      have hy : 1 - r < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simpa using hσ
      rw [(hasMellin_gammaResidualPDFReal hα0 hα1 hy).2, (hK_mellin _ hy).2]
  exact Complex.ofReal_injective (heq ht)

private lemma wright_gamma_eq_wrightSubordKernel {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Real.wright (-α) (r * (1 - α)) (-t) = Real.wrightSubordKernel α (r * (1 - α)) t :=
  mul_left_cancel₀ (Real.rpow_pos_of_pos ht (r - 1)).ne'
    ((gammaResidualPDFReal_eq_wright hα0 hα1 r ht).symm.trans
      (gammaResidualPDFReal_eq_rpow_mul_wrightSubordKernel hα0 hα1 hr ht))

/-- Unilateral Laplace transform of the gamma residual Wright function for `0 < α < 1`, `0 < r`,
and `0 ≤ s`:
$\int_0^\infty \mathrm{e}^{-s t} W_{-\alpha, r(1-\alpha)}(-t)\,\mathrm{d}t =
E_{\alpha, r(1-\alpha)+\alpha}(-s)$. -/
theorem integral_exp_neg_mul_wright_gamma {α r s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wright (-α) (r * (1 - α)) (-t)) =
      Real.mittagLeffler α (r * (1 - α) + α) (-s) := by
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wright (-α) (r * (1 - α)) (-t)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wrightSubordKernel α (r * (1 - α)) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [wright_gamma_eq_wrightSubordKernel hα0 hα1 hr ht]
  rw [hcongr, Real.integral_exp_neg_mul_wrightSubordKernel hα0 hα1
    (mul_pos hr (sub_pos.mpr hα1)) hs, add_comm]

/-- Complete monotonicity of $s \mapsto E_{\alpha, r(1-\alpha)+\alpha}(-s)$ on $(0, \infty)$ for
`0 < α < 1` and `0 < r`. -/
theorem completelyMonotoneOn_mittagLeffler_gamma {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) : TauCeti.CompletelyMonotoneOn
      (fun s : ℝ ↦ Real.mittagLeffler α (r * (1 - α) + α) (-s)) (Ioi 0) :=
  Real.completelyMonotoneOn_mittagLeffler_neg hα0 hα1.le
    (le_add_of_nonneg_left (mul_nonneg hr.le (sub_nonneg.mpr hα1.le)))

/-- Strict positivity of `gammaResidualPDFReal α r t` on `(0, ∞)` for `0 < α < 1` and `0 < r`. -/
theorem gammaResidualPDFReal_pos {α r t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (ht : 0 < t) : 0 < gammaResidualPDFReal α r t := by
  rw [gammaResidualPDFReal_eq_rpow_mul_wrightSubordKernel hα0 hα1 hr ht]
  exact mul_pos (Real.rpow_pos_of_pos ht _)
    (Real.wrightSubordKernel_pos hα0 hα1 (mul_pos hr (sub_pos.mpr hα1)) ht)

/-- Nonnegativity of `gammaResidualPDFReal α r t` on `ℝ` for `0 < α < 1` and `0 < r`. -/
theorem gammaResidualPDFReal_nonneg {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (t : ℝ) : 0 ≤ gammaResidualPDFReal α r t := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (gammaResidualPDFReal_pos hα0 hα1 hr ht).le
  · rw [gammaResidualPDFReal_of_nonpos ht]

/-- Unit probability normalization $\int_0^\infty \rho_{Y_{\alpha, r}}(t)\,\mathrm{d}t = 1$ for
`0 < α < 1` and `0 < r`. -/
theorem integral_gammaResidualPDFReal {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), gammaResidualPDFReal α r t) = 1 := by
  have hm := mellin_gammaResidualPDFReal hα0 hα1 (z := 1) (by simp; linarith)
  have h1 : mellin (fun t : ℝ ↦ (gammaResidualPDFReal α r t : ℂ)) 1 =
      ∫ t in Ioi (0 : ℝ), RCLike.ofReal (gammaResidualPDFReal α r t) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  have hcongr : mellin (fun t : ℝ ↦ (gammaResidualPDFReal α r t : ℂ)) 1 =
      ((∫ t in Ioi (0 : ℝ), gammaResidualPDFReal α r t : ℝ) : ℂ) := by
    rw [h1, integral_ofReal]; rfl
  have hΓ : Complex.Gamma (r : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hr])
  have harg1 : ((r - 1 : ℝ) : ℂ) + 1 = (r : ℂ) := by push_cast; ring
  have harg2 : ((r - α : ℝ) : ℂ) + (α : ℂ) * 1 = (r : ℂ) := by push_cast; ring
  rw [hcongr, harg1, harg2, div_self hΓ] at hm; exact Complex.ofReal_injective hm

/-- Global Lebesgue integrability of `gammaResidualPDFReal α r` for `0 < α < 1` and `0 < r`. -/
theorem integrable_gammaResidualPDFReal {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    Integrable (gammaResidualPDFReal α r) volume := by
  have hconv := (hasMellin_gammaResidualPDFReal hα0 hα1 (z := 1) (by simp; linarith)).1
  have hon_c : IntegrableOn (fun t : ℝ ↦ (gammaResidualPDFReal α r t : ℂ)) (Ioi (0 : ℝ)) volume :=
    hconv.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hon_r : IntegrableOn (gammaResidualPDFReal α r) (Ioi (0 : ℝ)) volume := by
    simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hon_c)
  have hind : (Ioi (0 : ℝ)).indicator (gammaResidualPDFReal α r) = gammaResidualPDFReal α r := by
    ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, gammaResidualPDFReal_of_nonpos (le_of_not_gt ht)]
  rwa [← hind, integrable_indicator_iff measurableSet_Ioi]

/-- `gammaResidualMeasure α r` is a probability measure on `ℝ` for `0 < α < 1` and `0 < r`. -/
theorem isProbabilityMeasure_gammaResidualMeasure {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) : IsProbabilityMeasure (gammaResidualMeasure α r) := by
  refine ⟨?_⟩
  rw [gammaResidualMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gammaResidualPDFReal hα0 hα1 hr)
      (ae_of_all _ (gammaResidualPDFReal_nonneg hα0 hα1 hr))]
  have hint : (∫ t : ℝ, gammaResidualPDFReal α r t) =
      ∫ t in Ioi (0 : ℝ), gammaResidualPDFReal α r t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, gammaResidualPDFReal_of_nonpos (le_of_not_gt ht)]
  rw [hint, integral_gammaResidualPDFReal hα0 hα1 hr, ENNReal.ofReal_one]

/-- `gammaResidualMeasure α r` assigns zero mass to `(-∞, 0]`. -/
theorem gammaResidualMeasure_Iic_zero (α r : ℝ) : gammaResidualMeasure α r (Iic 0) = 0 := by
  rw [gammaResidualMeasure_def, withDensity_apply _ measurableSet_Iic]
  have h0 : EqOn (fun t : ℝ ↦ ENNReal.ofReal (gammaResidualPDFReal α r t)) 0 (Iic (0 : ℝ)) :=
    fun t (ht : t ≤ 0) ↦ by simp [gammaResidualPDFReal_of_nonpos ht]
  rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp

/-- Strip Mellin integrability of `gammaResidualPDFReal α r` on `(1 - r, c)` for `0 < α < 1`. -/
theorem isMellinStripIntegrable_gammaResidualPDFReal {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (c : ℝ) : IsMellinStripIntegrable (1 - r) c (gammaResidualPDFReal α r) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  exact fun z haz _ ↦ (hasMellin_gammaResidualPDFReal hα0 hα1 haz).1

/-! #### 2. Multiplicative self-decomposition of the gamma distribution -/

private def gammaPosPDFReal (r t : ℝ) : ℝ := if 0 < t then gammaPDFReal r 1 t else 0
private lemma gammaPosPDFReal_of_pos {r t : ℝ} (ht : 0 < t) :
    gammaPosPDFReal r t = gammaPDFReal r 1 t := by simp [gammaPosPDFReal, ht]
private lemma gammaPosPDFReal_of_nonpos (r : ℝ) {t : ℝ} (ht : t ≤ 0) :
    gammaPosPDFReal r t = 0 := by simp [gammaPosPDFReal, not_lt.mpr ht]
private lemma gammaPosPDFReal_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ gammaPosPDFReal r t := by
  rw [gammaPosPDFReal]; split_ifs
  · exact gammaPDFReal_nonneg hr zero_lt_one t
  · exact le_rfl
private lemma measurable_gammaPosPDFReal (r : ℝ) : Measurable (gammaPosPDFReal r) :=
  Measurable.ite measurableSet_Ioi (measurable_gammaPDFReal r 1) measurable_const

/-- `gammaMeasure r 1` equals `volume.withDensity` of the `(0, ∞)`-supported gamma density. -/
theorem gammaMeasure_one_eq_withDensity (r : ℝ) : gammaMeasure r 1 =
    volume.withDensity (fun t ↦ ENNReal.ofReal (if 0 < t then gammaPDFReal r 1 t else 0)) := by
  rw [gammaMeasure]; refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · simp [gammaPDF_of_neg hlt, not_lt.mpr hlt.le]
  · exact (ht (mem_singleton 0)).elim
  · rw [gammaPDF_of_nonneg hgt.le]; dsimp only [gammaPDFReal]; simp [hgt, hgt.le]

/-- Complex Mellin transform of `gammaPDFReal r 1` on $\mathrm{Re}(z) > 1 - r$:
$\mathcal{M}[\rho_{Z_r}](z) = \Gamma(r - 1 + z) / \Gamma(r)$. -/
theorem hasMellin_gammaPDFReal {r : ℝ} {z : ℂ} (hz : 1 - r < z.re) :
    HasMellin (fun t : ℝ ↦ (gammaPDFReal r 1 t : ℂ)) z
      (Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma (r : ℂ)) := by
  let w : ℂ := ((r - 1 : ℝ) : ℂ) + z
  have hw : 0 < w.re := by simp [w]; linarith
  have hG_int := Complex.GammaIntegral_convergent hw
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (gammaPDFReal r 1 t : ℂ))
      (fun t : ℝ ↦ (Complex.Gamma (r : ℂ))⁻¹ *
        (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1))) (Ioi (0 : ℝ)) := by
    intro t ht; have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    dsimp only [gammaPDFReal]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht0.le).elim, Real.one_rpow, one_mul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.Gamma_ofReal, one_div, Complex.ofReal_cpow ht0.le]
    calc (t : ℂ) ^ (z - 1) * ((↑(Real.Gamma r))⁻¹ * (t : ℂ) ^ ((r - 1 : ℝ) : ℂ) *
          ((Real.exp (-t) : ℝ) : ℂ))
        = (↑(Real.Gamma r))⁻¹ * (((Real.exp (-t) : ℝ) : ℂ) *
            ((t : ℂ) ^ (z - 1) * (t : ℂ) ^ ((r - 1 : ℝ) : ℂ))) := by ring
      _ = (↑(Real.Gamma r))⁻¹ * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)) := by
          rw [← Complex.cpow_add _ _ ht_ne]; congr 3; dsimp [w]; push_cast; ring
  refine ⟨IntegrableOn.congr_fun (hG_int.const_mul (Complex.Gamma (r : ℂ))⁻¹)
    hcongr.symm measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ← Complex.GammaIntegral, ← Complex.Gamma_eq_integral hw, div_eq_inv_mul]

/-- Evaluation of `mellin (fun t ↦ (gammaPDFReal r 1 t : ℂ)) z` for `1 - r < z.re`. -/
theorem mellin_gammaPDFReal {r : ℝ} {z : ℂ} (hz : 1 - r < z.re) :
    mellin (fun t : ℝ ↦ (gammaPDFReal r 1 t : ℂ)) z =
      Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma (r : ℂ) :=
  (hasMellin_gammaPDFReal hz).2

/-- Unit normalization $\int_0^\infty \rho_{Z_r}(t)\,\mathrm{d}t = 1$ for `0 < r`. -/
theorem integral_gammaPDFReal {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), gammaPDFReal r 1 t) = 1 := by
  have hm := mellin_gammaPDFReal (r := r) (z := 1) (by simp; linarith)
  have h1 : mellin (fun t : ℝ ↦ (gammaPDFReal r 1 t : ℂ)) 1 =
      ∫ t in Ioi (0 : ℝ), RCLike.ofReal (gammaPDFReal r 1 t) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  have hcongr : mellin (fun t : ℝ ↦ (gammaPDFReal r 1 t : ℂ)) 1 =
      ((∫ t in Ioi (0 : ℝ), gammaPDFReal r 1 t : ℝ) : ℂ) := by
    rw [h1, integral_ofReal]; rfl
  have hΓ : Complex.Gamma (r : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hr])
  have harg : ((r - 1 : ℝ) : ℂ) + 1 = (r : ℂ) := by push_cast; ring
  rw [hcongr, harg, div_self hΓ] at hm; exact Complex.ofReal_injective hm

/-- Strip Mellin integrability of `gammaPDFReal r 1` on `(1 - r, c)`. -/
theorem isMellinStripIntegrable_gammaPDFReal (r c : ℝ) :
    IsMellinStripIntegrable (1 - r) c (gammaPDFReal r 1) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  exact fun _ haz _ ↦ (hasMellin_gammaPDFReal haz).1

private lemma mellin_gammaPosPDFReal {r : ℝ} {z : ℂ} (hz : 1 - r < z.re) :
    mellin (fun t : ℝ ↦ (gammaPosPDFReal r t : ℂ)) z =
      Complex.Gamma ((r - 1 : ℝ) + z) / Complex.Gamma (r : ℂ) := by
  have hcongr : mellin (fun t : ℝ ↦ (gammaPosPDFReal r t : ℂ)) z =
      mellin (fun t : ℝ ↦ (gammaPDFReal r 1 t : ℂ)) z :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [gammaPosPDFReal_of_pos ht]
  rw [hcongr, mellin_gammaPDFReal hz]
private lemma isMellinStripIntegrable_gammaPosPDFReal (r c : ℝ) :
    IsMellinStripIntegrable (1 - r) c (gammaPosPDFReal r) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]; intro _ haz _
  exact (hasMellin_gammaPDFReal haz).1.congr_fun
    (fun t ht ↦ by simp [gammaPosPDFReal_of_pos ht]) measurableSet_Ioi
private lemma integral_gammaPosPDFReal {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), gammaPosPDFReal r t) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ gammaPosPDFReal_of_pos ht,
    integral_gammaPDFReal hr]
private lemma mellin_gammaPosPDFReal_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 1 - r < z.re) :
    mellin (fun t : ℝ ↦ (gammaPosPDFReal r t : ℂ)) z ≠ 0 := by
  rw [mellin_gammaPosPDFReal hz]
  exact div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp [hr]))
private lemma gamma_mellin_ratio_eq_residual {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 1 - r < z.re) :
    mellin (fun t : ℝ ↦ (gammaResidualPDFReal α r t : ℂ)) z =
      mellin (fun t : ℝ ↦ (gammaPosPDFReal r t : ℂ)) z /
        mellin (fun t : ℝ ↦ (gammaPosPDFReal r t : ℂ)) ((α : ℂ) * (z - 1) + 1) := by
  have hw_re : 1 - r < ((α : ℂ) * (z - 1) + 1).re := by simp; nlinarith [sub_pos.mpr hα1]
  rw [mellin_gammaResidualPDFReal hα0 hα1 hz, mellin_gammaPosPDFReal hz,
    mellin_gammaPosPDFReal hw_re]
  have hshift : ((r - 1 : ℝ) : ℂ) + ((α : ℂ) * (z - 1) + 1) =
      ((r - α : ℝ) : ℂ) + (α : ℂ) * z := by push_cast; ring
  rw [hshift, div_div_div_cancel_right₀ (Complex.Gamma_ne_zero_of_re_pos (by simp [hr]))]

/-- **Measure-level multiplicative self-decomposition of the gamma distribution**: for `0 < r` and
`0 < α < 1`, $\mathrm{Gamma}(r, 1) = (\mathrm{Gamma}(r, 1)_{\#}(x \mapsto x^\alpha)) \star_m
\nu_{\alpha, r}$. -/
theorem gammaMeasure_selfDecomp_step {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α < 1) :
    gammaMeasure r 1 =
      ((gammaMeasure r 1).map (fun x : ℝ ↦ x ^ α)) ∗ₘ gammaResidualMeasure α r := by
  rw [gammaMeasure_one_eq_withDensity r, gammaResidualMeasure_def]
  exact (withDensity_eq_map_rpow_mconv_iff_mellin_eq_div (by linarith : 1 - r < 1)
    (by norm_num : (1 : ℝ) < 2) ⟨hα0, hα1⟩ (measurable_gammaPosPDFReal r)
    (gammaPosPDFReal_nonneg hr) (fun x hx ↦ gammaPosPDFReal_of_nonpos r hx)
    (isMellinStripIntegrable_gammaPosPDFReal r 2)
    (fun z haz _ ↦ mellin_gammaPosPDFReal_ne_zero hr (by
      simp at haz ⊢; nlinarith [sub_pos.mpr hα1]))
    (measurable_gammaResidualPDFReal α r) (gammaResidualPDFReal_nonneg hα0 hα1 hr)
    (fun x hx ↦ gammaResidualPDFReal_of_nonpos hx α r)
    (isMellinStripIntegrable_gammaResidualPDFReal hα0 hα1 2)).mpr
    (fun _ haz _ ↦ gamma_mellin_ratio_eq_residual hr hα0 hα1 haz)

/-- **Random-variable multiplicative self-decomposition of the gamma distribution**: if `Z` and `Y`
are independent with `HasLaw Z (gammaMeasure r 1) P` and `HasLaw Y (gammaResidualMeasure α r) P`,
then $Z \overset{\mathcal{L}}{=} Z^\alpha Y$. -/
theorem identDistrib_gamma_rpow_mul_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α < 1)
    {Z Y : Ω → ℝ} (hZ : HasLaw Z (gammaMeasure r 1) P)
    (hY : HasLaw Y (gammaResidualMeasure α r) P) (hind : Z ⟂ᵢ[P] Y) :
    IdentDistrib Z (fun ω ↦ Z ω ^ α * Y ω) P P :=
  (identDistrib_rpow_mul_iff_map_eq_mconv hZ.aemeasurable hY.aemeasurable hind α).mpr
    (by rw [hZ.map_eq, hY.map_eq]; exact gammaMeasure_selfDecomp_step hr hα0 hα1)

/-- The gamma law `gammaMeasure r 1` (`0 < r`) is multiplicatively self-decomposable. -/
theorem isMulSelfDecomposableLaw_gammaMeasure {r : ℝ} (hr : 0 < r) :
    IsMulSelfDecomposableLaw (gammaMeasure r 1) := by
  refine ⟨isProbabilityMeasure_gammaMeasure hr zero_lt_one, ?_, fun α hα ↦ ?_⟩
  · rw [gammaMeasure, withDensity_apply _ measurableSet_Iic, ← setLIntegral_congr Iio_ae_eq_Iic]
    rw [setLIntegral_congr_fun measurableSet_Iio fun _ (hx : _ < 0) ↦ gammaPDF_of_neg hx]; simp
  · exact ⟨gammaResidualMeasure α r, isProbabilityMeasure_gammaResidualMeasure hα.1 hα.2 hr,
      gammaResidualMeasure_Iic_zero α r, gammaMeasure_selfDecomp_step hr hα.1 hα.2⟩

/-! #### 3. Characterization of the gamma distribution under Assumption `(H')` -/

/-- **Characterization of the gamma distribution**: under strip Mellin integrability on
`(1 - r, c)` (`1 < c`), if `Z` and `Y` are independent with `HasLaw Y (gammaResidualMeasure α r) P`
and $Z \overset{\mathcal{L}}{=} Z^\alpha Y$, then `HasLaw Z (gammaMeasure r 1) P`. -/
theorem hasLaw_gammaMeasure_of_selfDecomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r c α : ℝ} (hr : 0 < r) (hc : 1 < c) (hα : α ∈ Ioo (0 : ℝ) 1)
    {ρ_Z : ℝ → ℝ} (hρ_meas : Measurable ρ_Z) (hρ_nn : ∀ x, 0 ≤ ρ_Z x)
    (hρ_zero : ∀ x ≤ 0, ρ_Z x = 0) (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_Z x = 1)
    (hρ_strip : IsMellinStripIntegrable (1 - r) c ρ_Z)
    {Z Y : Ω → ℝ} (hZ : HasLaw Z (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Z x))) P)
    (hY : HasLaw Y (gammaResidualMeasure α r) P) (hind : Z ⟂ᵢ[P] Y)
    (hident : IdentDistrib Z (fun ω ↦ Z ω ^ α * Y ω) P P) :
    HasLaw Z (gammaMeasure r 1) P := by
  have hdecomp : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Z x)) =
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Z x))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
        volume.withDensity (fun x ↦ ENNReal.ofReal (gammaResidualPDFReal α r x)) := by
    have h1 := (identDistrib_rpow_mul_iff_map_eq_mconv hZ.aemeasurable hY.aemeasurable hind α).mp
      hident
    rwa [hZ.map_eq, hY.map_eq, gammaResidualMeasure_def] at h1
  have hwd := withDensity_eq_of_selfDecomp_strip (by linarith : 1 - r < 1) hc hα
    hρ_meas hρ_nn hρ_zero hρ_one hρ_strip
    (integral_gammaPosPDFReal hr) (isMellinStripIntegrable_gammaPosPDFReal r c)
    (fun _ haz _ ↦ mellin_gammaPosPDFReal_ne_zero hr haz)
    (measurable_gammaResidualPDFReal α r) (gammaResidualPDFReal_nonneg hα.1 hα.2 hr)
    (fun x hx ↦ gammaResidualPDFReal_of_nonpos hx α r)
    (fun _ haz _ ↦ (hasMellin_gammaResidualPDFReal hα.1 hα.2 haz).1)
    (fun _ haz _ ↦ gamma_mellin_ratio_eq_residual hr hα.1 hα.2 haz)
    hdecomp (fun x hx ↦ gammaPosPDFReal_of_nonpos r hx)
  exact ⟨hZ.aemeasurable, hZ.map_eq.trans (hwd.trans (gammaMeasure_one_eq_withDensity r).symm)⟩

/-- Identical distribution corollary of `hasLaw_gammaMeasure_of_selfDecomp`. -/
theorem identDistrib_gammaMeasure_of_selfDecomp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {r c α : ℝ} (hr : 0 < r) (hc : 1 < c) (hα : α ∈ Ioo (0 : ℝ) 1)
    {ρ_Z : ℝ → ℝ} (hρ_meas : Measurable ρ_Z) (hρ_nn : ∀ x, 0 ≤ ρ_Z x)
    (hρ_zero : ∀ x ≤ 0, ρ_Z x = 0) (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_Z x = 1)
    (hρ_strip : IsMellinStripIntegrable (1 - r) c ρ_Z)
    {Z Y : Ω → ℝ} {Zr : Ω' → ℝ}
    (hZ : HasLaw Z (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Z x))) P)
    (hY : HasLaw Y (gammaResidualMeasure α r) P) (hind : Z ⟂ᵢ[P] Y)
    (hident : IdentDistrib Z (fun ω ↦ Z ω ^ α * Y ω) P P)
    (hZr : HasLaw Zr (gammaMeasure r 1) Q) :
    IdentDistrib Z Zr P Q :=
  (hasLaw_gammaMeasure_of_selfDecomp hr hc hα hρ_meas hρ_nn hρ_zero hρ_one hρ_strip hZ hY hind
    hident).identDistrib hZr

/-! ### Part B: Multiplicative Self-Decomposition of the Standard Normal Distribution -/

/-! #### 4. Folded standard normal and Gaussian residual densities -/

/-- Pushing `gaussianReal 0 1` forward along `abs` yields the canonical folded standard normal
measure `TauCeti.Probability.foldedNormalMeasure 0 1`. -/
theorem map_abs_gaussianReal_eq_foldedNormalMeasure :
    (gaussianReal 0 1).map abs = TauCeti.Probability.foldedNormalMeasure 0 1 := by
  simpa using TauCeti.Probability.gaussianReal_map_abs_eq_foldedNormalMeasure
    0 (v := 1) one_ne_zero

/-- On `(0, ∞)`, `TauCeti.Probability.foldedNormalPDFReal 0 1 t` equals
`2 * gaussianPDFReal 0 1 t`. -/
theorem foldedNormalPDFReal_zero_one_eq_two_mul_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    TauCeti.Probability.foldedNormalPDFReal 0 1 t = 2 * gaussianPDFReal 0 1 t := by
  rw [TauCeti.Probability.foldedNormalPDFReal_of_pos zero_lt_one ht, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, add_zero, one_pow]; ring

private lemma foldedNormalPDFReal_zero_one_eq_mul_gammaPDFReal {t : ℝ} (ht : 0 < t) :
    TauCeti.Probability.foldedNormalPDFReal 0 1 t = t * gammaPDFReal (1 / 2) 1 (t ^ 2 / 2) := by
  rw [foldedNormalPDFReal_zero_one_eq_two_mul_gaussianPDFReal ht, gaussianPDFReal, gammaPDFReal,
    ite_eq_left_iff.mpr fun h ↦ (h (by positivity)).elim]
  simp only [NNReal.coe_one, mul_one, sub_zero, Real.one_rpow, one_mul, Real.Gamma_one_half_eq]
  have h1 : (t ^ 2 / 2) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt 2 * t⁻¹ := by
    have hpow : (t ^ 2 / 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (t ^ 2 / 2))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.sqrt_eq_rpow]
    rw [hpow, Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, inv_div, div_eq_mul_inv]
  have h2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  rw [h1, h2, one_div, neg_div]
  calc 2 * ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(t ^ 2 / 2)))
      = ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹) * (Real.sqrt Real.pi)⁻¹ *
          Real.exp (-(t ^ 2 / 2)) := by rw [Real.mul_self_sqrt zero_le_two, mul_inv]; ring
    _ = t * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * t⁻¹) * Real.exp (-(t ^ 2 / 2))) := by
        rw [mul_inv_cancel_right₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]; field_simp [ht.ne']

/-- Pushing `gaussianReal 0 1` forward along `u ↦ u ^ 2 / 2` yields `gammaMeasure (1 / 2) 1`. -/
theorem map_sq_div_two_gaussianReal_eq_gammaMeasure :
    (gaussianReal 0 1).map (fun u : ℝ ↦ u ^ 2 / 2) = gammaMeasure (1 / 2) 1 := by
  have hcomp : (fun u : ℝ ↦ u ^ 2 / 2) = (fun y : ℝ ↦ y / 2) ∘ (fun t : ℝ ↦ t ^ 2) ∘ abs := by
    ext u; dsimp only [Function.comp_def]; rw [sq_abs]
  rw [hcomp, ← Measure.map_map (by fun_prop) ((by fun_prop : Measurable fun t : ℝ ↦ t ^ 2).comp
      (by fun_prop)), ← Measure.map_map (by fun_prop) (by fun_prop),
    map_abs_gaussianReal_eq_foldedNormalMeasure,
    TauCeti.Probability.foldedNormalMeasure_eq_withDensity]
  have hwd : volume.withDensity (TauCeti.Probability.foldedNormalPDF 0 1) =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal (TauCeti.Probability.foldedNormalPDFReal 0 1 t)) := by
    congr 1; ext t; exact TauCeti.Probability.foldedNormalPDF_eq_ofReal 0 1 t
  have hrest :
      volume.withDensity (fun t ↦ ENNReal.ofReal (TauCeti.Probability.foldedNormalPDFReal 0 1 t)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (TauCeti.Probability.foldedNormalPDFReal 0 1 t)) := by
    rw [← withDensity_indicator measurableSet_Ioi]; congr 1; ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht,
        TauCeti.Probability.foldedNormalPDFReal_of_nonpos (le_of_not_gt ht),
        ENNReal.ofReal_zero]
  have hfac : (fun t : ℝ ↦ ENNReal.ofReal (TauCeti.Probability.foldedNormalPDFReal 0 1 t)) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ ENNReal.ofReal (2 * t) *
        ENNReal.ofReal ((1 / 2 : ℝ) * gammaPDFReal (1 / 2) 1 (t ^ 2 / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [foldedNormalPDFReal_zero_one_eq_mul_gammaPDFReal ht0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsq : ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun t ↦ ENNReal.ofReal (TauCeti.Probability.foldedNormalPDFReal 0 1 t))).map
        (fun t : ℝ ↦ t ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal ((1 / 2 : ℝ) * gammaPDFReal (1 / 2) 1 (y / 2))) := by
    rw [withDensity_congr_ae hfac,
      TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi
        (fun y ↦ ENNReal.ofReal ((1 / 2 : ℝ) * gammaPDFReal (1 / 2) 1 (y / 2)))]
  have himage : (fun y : ℝ ↦ y / 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ half_pos hy,
      fun hx ↦ ⟨2 * x, mul_pos two_pos (mem_Ioi.mp hx), by ring⟩⟩
  have hinj : InjOn (fun y : ℝ ↦ y / 2) (Ioi (0 : ℝ)) := fun y₁ _ y₂ _ h ↦ by linarith
  have hdiv := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun x : ℝ ↦ ENNReal.ofReal (gammaPDFReal (1 / 2) 1 x)) measurableSet_Ioi
    (fun y _ ↦ ((hasDerivAt_id y).div_const (2 : ℝ)).hasDerivWithinAt) hinj
  simp only [id_eq] at hdiv
  have hdiv_w : (fun y : ℝ ↦ ENNReal.ofReal |(1 : ℝ) / 2| *
      ENNReal.ofReal (gammaPDFReal (1 / 2) 1 (y / 2))) =
      fun y : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * gammaPDFReal (1 / 2) 1 (y / 2)) := by
    ext y; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hwd, hrest, hsq, ← hdiv_w, hdiv, himage, ← withDensity_indicator measurableSet_Ioi,
    gammaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp [gammaPDF_of_neg hlt, not_lt.mpr hlt.le]
  · exact (hx (mem_singleton 0)).elim
  · rw [indicator_of_mem hgt, gammaPDF_of_nonneg hgt.le]; dsimp only [gammaPDFReal]; simp [hgt.le]

/-- Gaussian multiplicative self-decomposition residual density
$2^{(1 + \alpha)/2} W_{-\alpha, (1 - \alpha)/2}(-2^{\alpha - 1} t^2)$ on $(0, \infty)$ (and $0$ on
$(-\infty, 0]$). -/
def gaussianResidualPDFReal (α t : ℝ) : ℝ :=
  if 0 < t then
    2 ^ ((1 + α) / 2) * Real.wright (-α) ((1 - α) / 2) (-2 ^ (α - 1) * t ^ 2)
  else 0
theorem gaussianResidualPDFReal_def (α t : ℝ) :
    gaussianResidualPDFReal α t = if 0 < t then
      2 ^ ((1 + α) / 2) * Real.wright (-α) ((1 - α) / 2) (-2 ^ (α - 1) * t ^ 2) else 0 := rfl
@[simp, grind =] theorem gaussianResidualPDFReal_of_pos {t : ℝ} (ht : 0 < t) (α : ℝ) :
    gaussianResidualPDFReal α t =
      2 ^ ((1 + α) / 2) * Real.wright (-α) ((1 - α) / 2) (-2 ^ (α - 1) * t ^ 2) := by
  simp [gaussianResidualPDFReal, ht]
@[simp, grind =] theorem gaussianResidualPDFReal_of_nonpos {t : ℝ} (ht : t ≤ 0) (α : ℝ) :
    gaussianResidualPDFReal α t = 0 := by
  simp [gaussianResidualPDFReal, not_lt.mpr ht]

/-- Probability measure on `ℝ` with Lebesgue density `gaussianResidualPDFReal α`. -/
def gaussianResidualMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianResidualPDFReal α t))
theorem gaussianResidualMeasure_def (α : ℝ) : gaussianResidualMeasure α =
    volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianResidualPDFReal α t)) := rfl

/-- Fox $H_{1,1}^{1,0}$ representation of `gaussianResidualPDFReal` on `(0, ∞)` for `0 < α < 1`:
`gaussianResidualPDFReal α t =
  2 ^ α * t * Real.foxH1110 (1 / 2 - α) α (-1 / 2) 1 (2 ^ (α - 1) * t ^ 2)`. -/
theorem gaussianResidualPDFReal_eq_foxH {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : 0 < t) : gaussianResidualPDFReal α t =
      2 ^ α * t * Real.foxH1110 (1 / 2 - α) α (-1 / 2) 1 (2 ^ (α - 1) * t ^ 2) := by
  have hy : 0 < (2 : ℝ) ^ (α - 1) * t ^ 2 := by positivity
  rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, gaussianResidualPDFReal_of_pos ht,
    Real.foxH1110_unit_lower hα0 hα1 (1 / 2) _ hy]
  have h1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  have h2 : (1 / 2 : ℝ) * (1 - α) = (1 - α) / 2 := by ring
  have h3 : -(2 ^ (α - 1) * t ^ 2) = -2 ^ (α - 1) * t ^ 2 := by ring
  have hpow : (2 ^ (α - 1) * t ^ 2) ^ (-(1 / 2 : ℝ)) = 2 ^ ((1 - α) / 2) * t⁻¹ := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg t), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
      show (α - 1) * -(1 / 2 : ℝ) = (1 - α) / 2 by ring,
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [h1, h2, h3, hpow, ← mul_assoc]; congr 1
  calc 2 ^ ((1 + α) / 2)
      = (2 ^ α * 2 ^ ((1 - α) / 2)) * (t * t⁻¹) := by
        rw [← Real.rpow_add zero_lt_two, mul_inv_cancel₀ ht.ne', mul_one]; congr 1; ring
    _ = 2 ^ α * t * (2 ^ ((1 - α) / 2) * t⁻¹) := by ring

private lemma gaussianResidualPDFReal_eq_mul_gammaResidualPDFReal {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 < t) :
    gaussianResidualPDFReal α t =
      2 ^ α * t * gammaResidualPDFReal α (1 / 2) (2 ^ (α - 1) * t ^ 2) := by
  rw [gaussianResidualPDFReal_eq_foxH hα0 hα1 ht, gammaResidualPDFReal_of_pos (by positivity)]
  norm_num

/-- Strict positivity of `gaussianResidualPDFReal α t` on `(0, ∞)` for `0 < α < 1`. -/
theorem gaussianResidualPDFReal_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < gaussianResidualPDFReal α t := by
  rw [gaussianResidualPDFReal_eq_mul_gammaResidualPDFReal hα0 hα1 ht]
  exact mul_pos (by positivity) (gammaResidualPDFReal_pos hα0 hα1 (by norm_num) (by positivity))

/-- Nonnegativity of `gaussianResidualPDFReal α t` on `ℝ` for `0 < α < 1`. -/
theorem gaussianResidualPDFReal_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    0 ≤ gaussianResidualPDFReal α t := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (gaussianResidualPDFReal_pos hα0 hα1 ht).le
  · rw [gaussianResidualPDFReal_of_nonpos ht]

/-- Borel measurability of `gaussianResidualPDFReal α`. -/
@[fun_prop] theorem measurable_gaussianResidualPDFReal (α : ℝ) :
    Measurable (gaussianResidualPDFReal α) := by
  have hm_wright : Measurable (fun x : ℝ ↦ Real.wright (-α) ((1 - α) / 2) x) := by
    simp_rw [Real.wright_def]; exact Measurable.tsum fun n ↦ by fun_prop
  exact Measurable.ite measurableSet_Ioi
    (measurable_const.mul (hm_wright.comp (by fun_prop))) measurable_const

private lemma map_gaussianResidualMeasure_eq_gammaResidualMeasure {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianResidualMeasure α).map (fun t : ℝ ↦ 2 ^ (α - 1) * t ^ 2) =
      gammaResidualMeasure α (1 / 2) := by
  have hrest : gaussianResidualMeasure α =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (gaussianResidualPDFReal α t)) := by
    rw [gaussianResidualMeasure_def, ← withDensity_indicator measurableSet_Ioi]
    congr 1; ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, gaussianResidualPDFReal_of_nonpos (le_of_not_gt ht) α,
        ENNReal.ofReal_zero]
  have himage : (fun t : ℝ ↦ 2 ^ (α - 1) * t ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; refine ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (pow_pos ht 2), fun hy ↦ ?_⟩
    have hy0 : 0 < y := hy
    refine ⟨Real.sqrt ((2 : ℝ) ^ (1 - α) * y), Real.sqrt_pos.mpr (by positivity), ?_⟩
    dsimp only; rw [Real.sq_sqrt (by positivity), ← mul_assoc, ← Real.rpow_add zero_lt_two]
    rw [show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, one_mul]
  have hinj : InjOn (fun t : ℝ ↦ 2 ^ (α - 1) * t ^ 2) (Ioi (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ h ↦
    (sq_eq_sq₀ ht₁.le ht₂.le).mp (mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (α - 1) ≠ 0) h)
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ 2 ^ (α - 1) * u ^ 2) (2 ^ α * t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((2 : ℝ) ^ (α - 1)) using 1; symm
    calc 2 ^ (α - 1) * ((2 : ℕ) * t ^ (2 - 1)) = (2 ^ (α - 1) * 2 ^ (1 : ℝ)) * t := by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Real.rpow_one]; rw [mul_assoc]
      _ = 2 ^ α * t := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring_nf
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun y : ℝ ↦ ENNReal.ofReal (gammaResidualPDFReal α (1 / 2) y)) measurableSet_Ioi
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hinj
  have hweight :
      (fun t : ℝ ↦ ENNReal.ofReal (gaussianResidualPDFReal α t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ENNReal.ofReal |2 ^ α * t| *
        ENNReal.ofReal (gammaResidualPDFReal α (1 / 2) (2 ^ (α - 1) * t ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [gaussianResidualPDFReal_eq_mul_gammaResidualPDFReal hα0 hα1 ht0,
      abs_of_pos (by positivity : 0 < (2 : ℝ) ^ α * t), ENNReal.ofReal_mul (by positivity)]
  rw [hrest, withDensity_congr_ae hweight, hmap, himage, ← withDensity_indicator measurableSet_Ioi,
    gammaResidualMeasure_def]
  congr 1; ext y; by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, gammaResidualPDFReal_of_nonpos (le_of_not_gt hy) α (1 / 2),
      ENNReal.ofReal_zero]

/-- Pushing `gammaResidualMeasure α (1 / 2)` forward along `y ↦ 2 ^ ((1 - α) / 2) * √y`
yields `gaussianResidualMeasure α` for `0 < α < 1`, realizing the residual random variable
$X_\alpha = 2^{(1 - \alpha)/2} Y_{\alpha, 1/2}^{1/2}$. -/
theorem map_gammaResidualMeasure_eq_gaussianResidualMeasure {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (gammaResidualMeasure α (1 / 2)).map (fun y : ℝ ↦ 2 ^ ((1 - α) / 2) * Real.sqrt y) =
      gaussianResidualMeasure α := by
  rw [← map_gaussianResidualMeasure_eq_gammaResidualMeasure hα0 hα1,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hae : ((fun y : ℝ ↦ 2 ^ ((1 - α) / 2) * Real.sqrt y) ∘
      (fun t : ℝ ↦ 2 ^ (α - 1) * t ^ 2)) =ᵐ[gaussianResidualMeasure α] id := by
    rw [Filter.EventuallyEq, gaussianResidualMeasure_def,
      ae_withDensity_iff (measurable_gaussianResidualPDFReal α).ennreal_ofReal]
    refine ae_of_all _ fun t ht ↦ ?_
    have ht0 : 0 < t := by
      by_contra hle; simp [gaussianResidualPDFReal_of_nonpos (not_lt.mp hle)] at ht
    dsimp only [Function.comp_def, id_eq]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le, ← mul_assoc, Real.sqrt_eq_rpow,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
      show (1 - α) / 2 + (α - 1) * (1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
  rw [Measure.map_congr hae, Measure.map_id]

/-- `gaussianResidualMeasure α` is a probability measure on `ℝ` for `0 < α < 1`. -/
theorem isProbabilityMeasure_gaussianResidualMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (gaussianResidualMeasure α) := by
  have hprob := isProbabilityMeasure_gammaResidualMeasure hα0 hα1 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← map_gammaResidualMeasure_eq_gaussianResidualMeasure hα0 hα1]
  exact (isProbabilityMeasure_map_iff (by fun_prop)).mpr ‹_›

/-- Unit normalization $\int_0^\infty \rho_{X_\alpha}(t)\,\mathrm{d}t = 1$ for `0 < α < 1`. -/
theorem integral_gaussianResidualPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ t in Ioi (0 : ℝ), gaussianResidualPDFReal α t) = 1 := by
  have hprob := isProbabilityMeasure_gaussianResidualMeasure hα0 hα1
  have huniv : gaussianResidualMeasure α univ = 1 := measure_univ
  rw [gaussianResidualMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    at huniv
  have hint : Integrable (gaussianResidualPDFReal α) volume := by
    refine ⟨(measurable_gaussianResidualPDFReal α).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun t ↦ Real.eNorm_eq_ofReal
      (gaussianResidualPDFReal_nonneg hα0 hα1 t), huniv]
    exact ENNReal.one_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (gaussianResidualPDFReal_nonneg hα0 hα1)), ← ENNReal.ofReal_one] at huniv
  have hfull : (∫ t : ℝ, gaussianResidualPDFReal α t) = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gaussianResidualPDFReal_nonneg hα0 hα1))
      zero_le_one).mp huniv
  have hcongr : (∫ t : ℝ, gaussianResidualPDFReal α t) =
      ∫ t in Ioi (0 : ℝ), gaussianResidualPDFReal α t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, gaussianResidualPDFReal_of_nonpos (le_of_not_gt ht) α]
  rwa [← hcongr]

/-- `gaussianResidualMeasure α` assigns zero mass to `(-∞, 0]`. -/
theorem gaussianResidualMeasure_Iic_zero (α : ℝ) : gaussianResidualMeasure α (Iic 0) = 0 := by
  rw [gaussianResidualMeasure_def, withDensity_apply _ measurableSet_Iic]
  have h0 : EqOn (fun t : ℝ ↦ ENNReal.ofReal (gaussianResidualPDFReal α t)) 0 (Iic (0 : ℝ)) :=
    fun t (ht : t ≤ 0) ↦ by simp [gaussianResidualPDFReal_of_nonpos ht]
  rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp

/-- Complex Mellin transform of `TauCeti.Probability.foldedNormalPDFReal 0 1` on
$\mathrm{Re}(z) > 0$:
$\mathcal{M}[\rho_{|\mathcal{N}(0, 1)|}](z) = \frac{2^{z/2}}{\sqrt{2\pi}} \Gamma(z / 2)$. -/
theorem hasMellin_foldedNormalPDFReal_zero_one {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℂ)) z
      ((2 : ℂ) ^ (z / 2) / Real.sqrt (2 * Real.pi) * Complex.Gamma (z / 2)) := by
  let w : ℂ := (z + 1) / 2
  have hw : 1 - (1 / 2 : ℝ) < w.re := by dsimp [w]; simp; linarith
  have hgam := hasMellin_gammaPDFReal (r := 1 / 2) hw
  have harg_w : (z + 1) / ((2 : ℝ) : ℂ) = w := rfl
  have hscale : HasMellin
      (fun t : ℝ ↦ (gammaPDFReal (1 / 2) 1 ((1 / 2) * (t ^ (2 : ℝ))) : ℂ)) (z + 1)
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) ^ (-w) *
        (Complex.Gamma (((1 / 2 - 1 : ℝ) : ℂ) + w) / Complex.Gamma ((1 / 2 : ℝ) : ℂ)))) := by
    refine ⟨(MellinConvergent.comp_rpow
      (f := fun x : ℝ ↦ (gammaPDFReal (1 / 2) 1 ((1 / 2) * x) : ℂ))
      (a := (2 : ℝ)) (by norm_num)).mpr ?_, ?_⟩
    · rw [harg_w]; exact (MellinConvergent.comp_mul_left (a :=
      (1 / 2 : ℝ)) (by norm_num)).mpr hgam.1
    · rw [mellin_comp_rpow (fun x : ℝ ↦ (gammaPDFReal (1 / 2) 1 ((1 / 2) * x) : ℂ))
        (z + 1) (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2), harg_w,
        mellin_comp_mul_left (fun x : ℝ ↦ (gammaPDFReal (1 / 2) 1 x : ℂ))
          w (by norm_num : (0 : ℝ) < 1 / 2), hgam.2, Complex.real_smul, smul_eq_mul]
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((z + 1) - 1) •
        (gammaPDFReal (1 / 2) 1 ((1 / 2) * (t ^ (2 : ℝ))) : ℂ))
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℂ))
      (Ioi (0 : ℝ)) := by
    intro t ht; dsimp only; have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have harg : (1 / 2 : ℝ) * (t ^ (2 : ℝ)) = t ^ 2 / 2 := by rw [Real.rpow_two]; ring
    have htz : (t : ℂ) ^ ((z + 1) - 1) = (t : ℂ) ^ (z - 1) * (t : ℂ) := by
      rw [add_sub_cancel_right]; conv_lhs => rw [show z = (z - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
    rw [harg, foldedNormalPDFReal_zero_one_eq_mul_gammaPDFReal ht0, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_mul, htz]; ring
  have hfinal_val : (((2 : ℝ)⁻¹ : ℝ) : ℂ) *
      (((1 / 2 : ℝ) : ℂ) ^ (-w) * (Complex.Gamma (((1 / 2 - 1 : ℝ) : ℂ) + w) /
        Complex.Gamma ((1 / 2 : ℝ) : ℂ))) =
      (2 : ℂ) ^ (z / 2) / Real.sqrt (2 * Real.pi) * Complex.Gamma (z / 2) := by
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have h12 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by push_cast; rfl
    have h12' : ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by push_cast; norm_num
    have hcpow_inv : ((2 : ℂ)⁻¹) ^ (-w) = (2 : ℂ) ^ w := by
      rw [Complex.cpow_neg, Complex.inv_cpow_eq_ite]; split_ifs with harg
      · rw [Complex.arg_eq_pi_iff] at harg; norm_num at harg
      · rw [inv_inv]
    have hhalf_pow : (2 : ℂ)⁻¹ * (2 : ℂ) ^ w = (2 : ℂ) ^ (z / 2) / (Real.sqrt 2 : ℂ) := by
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
      have hinv2 : (2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by rw [← mul_inv, hsq]
      have h2w : (2 : ℂ) ^ w = (2 : ℂ) ^ (z / 2) * (2 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ h2_ne]; congr 1; dsimp [w]; push_cast; ring
      have h2half : (2 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow zero_le_two, ← Real.sqrt_eq_rpow]
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
      rw [h2w, h2half, hinv2, div_eq_mul_inv]
      calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * ((2 : ℂ) ^ (z / 2) * (Real.sqrt 2 : ℂ))
          = (2 : ℂ) ^ (z / 2) *
              ((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ))) := by ring
        _ = (2 : ℂ) ^ (z / 2) * (Real.sqrt 2 : ℂ)⁻¹ := by rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
    have hG_num : ((1 / 2 - 1 : ℝ) : ℂ) + w = z / 2 := by dsimp [w]; push_cast; ring
    have hG_den : Complex.Gamma ((1 / 2 : ℝ) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    have hsqrt2pi :
        (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      rw [Real.sqrt_mul zero_le_two Real.pi, Complex.ofReal_mul]
    rw [hG_num, hG_den, h12, h12', hcpow_inv, ← mul_assoc, hhalf_pow, hsqrt2pi]; ring
  refine ⟨hscale.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hcongr, ← mellin, hscale.2, hfinal_val]

/-- Evaluation of `mellin (fun t ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℂ)) z` for
`0 < z.re`. -/
theorem mellin_foldedNormalPDFReal_zero_one {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t : ℝ ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℂ)) z =
      (2 : ℂ) ^ (z / 2) / Real.sqrt (2 * Real.pi) * Complex.Gamma (z / 2) :=
  (hasMellin_foldedNormalPDFReal_zero_one hz).2

/-- Complex Mellin transform of the power-pushforward density
`rpowPDFReal α (TauCeti.Probability.foldedNormalPDFReal 0 1)` for `0 < α` and `1 - α⁻¹ < z.re`:
$\mathcal{M}[\rho_{|U|^\alpha}](z) =
\frac{2^{(\alpha(z-1)+1)/2}}{\sqrt{2\pi}}\,\Gamma\!\left(\frac{\alpha(z-1)+1}{2}\right)$. -/
theorem mellin_rpowPDFReal_foldedNormalPDFReal_zero_one {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 1 - α⁻¹ < z.re) :
    mellin (fun t : ℝ ↦ (rpowPDFReal α (TauCeti.Probability.foldedNormalPDFReal 0 1) t : ℂ)) z =
      (2 : ℂ) ^ (((α : ℂ) * (z - 1) + 1) / 2) / Real.sqrt (2 * Real.pi) *
        Complex.Gamma (((α : ℂ) * (z - 1) + 1) / 2) := by
  have hw : 0 < ((α : ℂ) * (z - 1) + 1).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hmul : -1 < α * (z.re - 1) := by
      calc -1 = α * (-α⁻¹) := by field_simp [hα.ne']
        _ < α * (z.re - 1) := mul_lt_mul_of_pos_left (by linarith) hα
    linarith
  rw [mellin_ofReal_rpowPDFReal hα, mellin_foldedNormalPDFReal_zero_one hw]

/-- Complex Mellin transform of `gaussianResidualPDFReal α` on $\mathrm{Re}(z) > 0$ for
`0 < α < 1`:
$\mathcal{M}[\rho_{X_\alpha}](z) = 2^{\frac{z - 1}{2}(1 - \alpha)} \Gamma(z / 2) /
\Gamma(1 / 2 + \alpha (z - 1) / 2)$. -/
theorem hasMellin_gaussianResidualPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 0 < z.re) : HasMellin (fun t : ℝ ↦ (gaussianResidualPDFReal α t : ℂ)) z
      ((2 : ℂ) ^ ((z - 1) / 2 * (1 - (α : ℂ))) * Complex.Gamma (z / 2) /
        Complex.Gamma (1 / 2 + (α : ℂ) * ((z - 1) / 2))) := by
  let w : ℂ := (z + 1) / 2
  have hw : 1 - (1 / 2 : ℝ) < w.re := by dsimp [w]; simp; linarith
  have hgam := hasMellin_gammaResidualPDFReal (r := 1 / 2) hα0 hα1 hw
  have harg_w : (z + 1) / ((2 : ℝ) : ℂ) = w := rfl
  have hscale : HasMellin
      (fun t : ℝ ↦ (gammaResidualPDFReal α (1 / 2) (2 ^ (α - 1) * (t ^ (2 : ℝ))) : ℂ)) (z + 1)
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ (α - 1) : ℝ) : ℂ) ^ (-w) *
        (Complex.Gamma (((1 / 2 - 1 : ℝ) : ℂ) + w) /
          Complex.Gamma (((1 / 2 - α : ℝ) : ℂ) + (α : ℂ) * w)))) := by
    refine ⟨(MellinConvergent.comp_rpow
      (f := fun x : ℝ ↦ (gammaResidualPDFReal α (1 / 2) (2 ^ (α - 1) * x) : ℂ))
      (a := (2 : ℝ)) (by norm_num)).mpr ?_, ?_⟩
    · rw [harg_w]
      exact (MellinConvergent.comp_mul_left (a := (2 : ℝ) ^ (α - 1)) (by positivity)).mpr hgam.1
    · rw [mellin_comp_rpow
        (fun x : ℝ ↦ (gammaResidualPDFReal α (1 / 2) (2 ^ (α - 1) * x) : ℂ))
        (z + 1) (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2), harg_w,
        mellin_comp_mul_left (fun x : ℝ ↦ (gammaResidualPDFReal α (1 / 2) x : ℂ))
          w (by positivity : (0 : ℝ) < (2 : ℝ) ^ (α - 1)), hgam.2, Complex.real_smul, smul_eq_mul]
  have hcongr : EqOn
      (fun t : ℝ ↦ (2 : ℂ) ^ (α : ℂ) * ((t : ℂ) ^ ((z + 1) - 1) •
        (gammaResidualPDFReal α (1 / 2) (2 ^ (α - 1) * (t ^ (2 : ℝ))) : ℂ)))
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (gaussianResidualPDFReal α t : ℂ)) (Ioi (0 : ℝ)) := by
    intro t ht; dsimp only; have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have harg : (2 : ℝ) ^ (α - 1) * (t ^ (2 : ℝ)) = 2 ^ (α - 1) * t ^ 2 := by rw [Real.rpow_two]
    have htz : (t : ℂ) ^ ((z + 1) - 1) = (t : ℂ) ^ (z - 1) * (t : ℂ) := by
      rw [add_sub_cancel_right]; conv_lhs => rw [show z = (z - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
    have h2a : (((2 : ℝ) ^ α : ℝ) : ℂ) = (2 : ℂ) ^ (α : ℂ) := by
      rw [Complex.ofReal_cpow zero_le_two]; norm_num
    rw [harg, gaussianResidualPDFReal_eq_mul_gammaResidualPDFReal hα0 hα1 ht0,
      smul_eq_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul, h2a, htz]; ring
  have hfinal_val : (2 : ℂ) ^ (α : ℂ) * ((((2 : ℝ)⁻¹ : ℝ) : ℂ) *
      ((((2 : ℝ) ^ (α - 1) : ℝ) : ℂ) ^ (-w) *
        (Complex.Gamma (((1 / 2 - 1 : ℝ) : ℂ) + w) /
          Complex.Gamma (((1 / 2 - α : ℝ) : ℂ) + (α : ℂ) * w)))) =
      (2 : ℂ) ^ ((z - 1) / 2 * (1 - (α : ℂ))) * Complex.Gamma (z / 2) /
        Complex.Gamma (1 / 2 + (α : ℂ) * ((z - 1) / 2)) := by
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have h12 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by push_cast; rfl
    have hpow2 : (((2 : ℝ) ^ (α - 1) : ℝ) : ℂ) ^ (-w) =
        (2 : ℂ) ^ (((α - 1 : ℝ) : ℂ) * (-w)) :=
      (Complex.cpow_mul_ofReal_nonneg zero_le_two (α - 1) (-w)).symm
    have h2_comb : (2 : ℂ) ^ (α : ℂ) * ((2 : ℂ)⁻¹ * (2 : ℂ) ^ (((α - 1 : ℝ) : ℂ) * (-w))) =
        (2 : ℂ) ^ ((z - 1) / 2 * (1 - (α : ℂ))) := by
      rw [← Complex.cpow_neg_one (2 : ℂ), ← mul_assoc, ← Complex.cpow_add _ _ h2_ne,
        ← Complex.cpow_add _ _ h2_ne]
      congr 1; dsimp [w]; push_cast; ring
    have hG_num : ((1 / 2 - 1 : ℝ) : ℂ) + w = z / 2 := by dsimp [w]; push_cast; ring
    have hG_den : ((1 / 2 - α : ℝ) : ℂ) + (α : ℂ) * w =
        1 / 2 + (α : ℂ) * ((z - 1) / 2) := by dsimp [w]; push_cast; ring
    rw [h12, hpow2, hG_num, hG_den, ← mul_assoc (2 : ℂ)⁻¹, ← mul_assoc ((2 : ℂ) ^ (α : ℂ)),
      h2_comb]; ring
  refine ⟨IntegrableOn.congr_fun (hscale.1.const_mul ((2 : ℂ) ^ (α : ℂ)))
    hcongr measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ← mellin, hscale.2, hfinal_val]

/-- Evaluation of `mellin (fun t ↦ (gaussianResidualPDFReal α t : ℂ)) z` for `0 < α < 1` and
`0 < z.re`. -/
theorem mellin_gaussianResidualPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 0 < z.re) : mellin (fun t : ℝ ↦ (gaussianResidualPDFReal α t : ℂ)) z =
      (2 : ℂ) ^ ((z - 1) / 2 * (1 - (α : ℂ))) * Complex.Gamma (z / 2) /
        Complex.Gamma (1 / 2 + (α : ℂ) * ((z - 1) / 2)) :=
  (hasMellin_gaussianResidualPDFReal hα0 hα1 hz).2

/-- Strip Mellin integrability of `gaussianResidualPDFReal α` on `(0, b)` for `0 < α < 1`. -/
theorem isMellinStripIntegrable_gaussianResidualPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (b : ℝ) : IsMellinStripIntegrable 0 b (gaussianResidualPDFReal α) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  exact fun z haz _ ↦ (hasMellin_gaussianResidualPDFReal hα0 hα1 haz).1

/-! #### 5. Multiplicative self-decomposition of the absolute standard normal -/

/-- **Measure-level multiplicative self-decomposition of $|U|$ for $U \sim \mathcal{N}(0, 1)$**:
for `0 < α < 1`,
$(|U|)_{\#}\mathcal{N}(0, 1) = (((|U|)_{\#}\mathcal{N}(0, 1))_{\#}(x \mapsto x^\alpha)) \star_m
\nu_{\alpha}$. -/
theorem absGaussian_selfDecomp_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal 0 1).map abs =
      (((gaussianReal 0 1).map abs).map (fun x : ℝ ↦ x ^ α)) ∗ₘ gaussianResidualMeasure α := by
  let ψ : ℝ → ℝ := fun y ↦ Real.sqrt (2 * y)
  have hψ_meas : Measurable ψ := by fun_prop
  have hγ_abs : (gammaMeasure (1 / 2) 1).map ψ = (gaussianReal 0 1).map abs := by
    rw [← map_sq_div_two_gaussianReal_eq_gammaMeasure, Measure.map_map hψ_meas (by fun_prop)]
    congr 1; ext u; dsimp only [Function.comp_def, ψ]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq_eq_abs]
  have hprod_map :
      (((gammaMeasure (1 / 2) 1).map (fun x : ℝ ↦ x ^ α)) ∗ₘ gammaResidualMeasure α (1 / 2)).map ψ =
        (((gaussianReal 0 1).map abs).map (fun x : ℝ ↦ x ^ α)) ∗ₘ gaussianResidualMeasure α := by
    have hprob_res : IsProbabilityMeasure (gammaResidualMeasure α (1 / 2)) :=
      isProbabilityMeasure_gammaResidualMeasure hα0 hα1 (r := 1 / 2) (by norm_num)
    have hprob_gres : IsProbabilityMeasure (gaussianResidualMeasure α) :=
      isProbabilityMeasure_gaussianResidualMeasure hα0 hα1
    rw [Measure.mconv, Measure.mconv, ← map_gammaResidualMeasure_eq_gaussianResidualMeasure hα0 hα1,
      ← hγ_abs, Measure.map_map (by fun_prop) hψ_meas, Measure.map_map hψ_meas measurable_mul,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map measurable_mul (Measurable.prodMap (by fun_prop) (by fun_prop))]
    conv_lhs =>
      rw [← Measure.map_id (μ := gammaResidualMeasure α (1 / 2)),
        Measure.map_prod_map _ _ (by fun_prop : Measurable fun x : ℝ ↦ x ^ α) measurable_id,
        Measure.map_map (hψ_meas.comp measurable_mul)
          (Measurable.prodMap (by fun_prop : Measurable fun x : ℝ ↦ x ^ α) measurable_id)]
    refine Measure.map_congr ?_
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(gammaMeasure (1 / 2) 1).prod (gammaResidualMeasure α (1 / 2)),
        0 < p.1 ∧ 0 < p.2 := by
      have hae1 : ∀ᵐ x ∂gammaMeasure (1 / 2) 1, 0 < x :=
        (isMulSelfDecomposableLaw_gammaMeasure (by norm_num : (0 : ℝ) < 1 / 2)).ae_pos
      have hae2 : ∀ᵐ y ∂gammaResidualMeasure α (1 / 2), 0 < y := by
        rw [ae_iff]; simp only [not_lt]; exact gammaResidualMeasure_Iic_zero α (1 / 2)
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
        (hae1.mono fun x hx ↦ hae2.mono fun y hy ↦ ⟨hx, hy⟩)
    filter_upwards [hprod_ae] with ⟨a, b⟩ ⟨ha, hb⟩
    dsimp only [Function.comp_def, Prod.map, id_eq, ψ]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow (by positivity) hb.le,
      Real.mul_rpow zero_le_two ha.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, ← Real.rpow_mul zero_le_two,
      mul_comm α (1 / 2 : ℝ), ← mul_assoc, ← mul_assoc]
    congr 1
    have h2id : (2 : ℝ) ^ (-(1 - α) / 2) * (2 : ℝ) ^ ((1 - α) / 2) = 1 := by
      rw [← Real.rpow_add zero_lt_two, show -(1 - α) / 2 + (1 - α) / 2 = 0 by ring, Real.rpow_zero]
    have h2pow : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 - α) / 2) =
      (2 : ℝ) ^ ((1 / 2 : ℝ) * α) := by
      rw [← Real.rpow_add zero_lt_two, show (1 / 2 : ℝ) + -(1 - α) / 2 = (1 / 2 : ℝ) * α by ring]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * a ^ ((1 / 2 : ℝ) * α)
        = (2 : ℝ) ^ (1 / 2 : ℝ) * a ^ ((1 / 2 : ℝ) * α) *
            ((2 : ℝ) ^ (-(1 - α) / 2) * (2 : ℝ) ^ ((1 - α) / 2)) := by rw [h2id, mul_one]
      _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 - α) / 2)) *
            a ^ ((1 / 2 : ℝ) * α) * 2 ^ ((1 - α) / 2) := by ring
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * α) * a ^ ((1 / 2 : ℝ) * α) * 2 ^ ((1 - α) / 2) := by rw [h2pow]
  conv_lhs => rw [← hγ_abs]
  rw [gammaMeasure_selfDecomp_step (by norm_num : (0 : ℝ) < 1 / 2) hα0 hα1, hprod_map]

/-- **Measure-level multiplicative self-decomposition of `foldedNormalMeasure 0 1`**: for
`0 < α < 1`,
`foldedNormalMeasure 0 1 =
  ((foldedNormalMeasure 0 1).map (fun x : ℝ ↦ x ^ α)) ∗ₘ gaussianResidualMeasure α`. -/
theorem foldedNormalMeasure_zero_one_selfDecomp_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.Probability.foldedNormalMeasure 0 1 =
      ((TauCeti.Probability.foldedNormalMeasure 0 1).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
        gaussianResidualMeasure α := by
  rw [← map_abs_gaussianReal_eq_foldedNormalMeasure]; exact absGaussian_selfDecomp_step hα0 hα1

/-- **Random-variable multiplicative self-decomposition of $|U|$ for $U \sim \mathcal{N}(0, 1)$**:
if `U` and `Xα` are independent with `HasLaw U (gaussianReal 0 1) P` and
`HasLaw Xα (gaussianResidualMeasure α) P`, then $|U| \overset{\mathcal{L}}{=} |U|^\alpha X_\alpha$.
-/
theorem identDistrib_abs_gaussian_rpow_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {U Xα : Ω → ℝ} (hU : HasLaw U (gaussianReal 0 1) P)
    (hXα : HasLaw Xα (gaussianResidualMeasure α) P) (hind : U ⟂ᵢ[P] Xα) :
    IdentDistrib (fun ω ↦ |U ω|) (fun ω ↦ |U ω| ^ α * Xα ω) P P := by
  have habs_law : HasLaw (fun ω ↦ |U ω|) ((gaussianReal 0 1).map abs) P :=
    (hasLaw_map (by fun_prop)).fun_comp hU
  have hind_abs : (fun ω ↦ |U ω|) ⟂ᵢ[P] Xα := hind.comp continuous_abs.measurable measurable_id
  exact (identDistrib_rpow_mul_iff_map_eq_mconv habs_law.aemeasurable hXα.aemeasurable
    hind_abs α).mpr (by rw [habs_law.map_eq, hXα.map_eq]; exact absGaussian_selfDecomp_step hα0 hα1)

/-- For $U \sim \mathcal{N}(0, 1)$, $|U|$ is multiplicatively self-decomposable. -/
theorem isMulSelfDecomposable_abs_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (gaussianReal 0 1) P) :
    IsMulSelfDecomposable (fun ω ↦ |U ω|) P := by
  have habs_law : HasLaw (fun ω ↦ |U ω|) ((gaussianReal 0 1).map abs) P :=
    (hasLaw_map (by fun_prop)).fun_comp hU
  refine ⟨habs_law.aemeasurable, ?_⟩
  rw [habs_law.map_eq, map_abs_gaussianReal_eq_foldedNormalMeasure]
  refine ⟨TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 one_pos, ?_,
    fun α hα ↦ ⟨gaussianResidualMeasure α,
      isProbabilityMeasure_gaussianResidualMeasure hα.1 hα.2,
      gaussianResidualMeasure_Iic_zero α,
      foldedNormalMeasure_zero_one_selfDecomp_step hα.1 hα.2⟩⟩
  have hae : ∀ᵐ x ∂TauCeti.Probability.foldedNormalMeasure 0 1, 0 < x :=
    TauCeti.Probability.ae_pos_foldedNormalMeasure 0 1
  rw [ae_iff] at hae; simpa only [not_lt, ← Iic_def] using hae

/-! #### 6. Characterization of the standard normal distribution -/

/-- **Characterization of the standard normal distribution**: if $U$ has a symmetric continuous
density $\rho_U$ satisfying strip Mellin integrability on `(a, b)` (`0 < a < 1 < b`), $X_\alpha$
has law `gaussianResidualMeasure α` independent of $U$, and
$|U| \overset{\mathcal{L}}{=} |U|^\alpha X_\alpha$, then $U \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_gaussianReal_of_symmetric_selfDecomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b α : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hα : α ∈ Ioo (0 : ℝ) 1) {ρ_U : ℝ → ℝ} (hρ_cont : Continuous ρ_U)
    (hρ_symm : ∀ u, ρ_U (-u) = ρ_U u) (hρ_nn : ∀ u, 0 ≤ ρ_U u)
    (hρ_one : ∫ u : ℝ, ρ_U u = 1) (hρ_strip : IsMellinStripIntegrable a b ρ_U)
    {U Xα : Ω → ℝ}
    (hU : HasLaw U (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))) P)
    (hXα : HasLaw Xα (gaussianResidualMeasure α) P) (hind : U ⟂ᵢ[P] Xα)
    (hident : IdentDistrib (fun ω ↦ |U ω|) (fun ω ↦ |U ω| ^ α * Xα ω) P P) :
    HasLaw U (gaussianReal 0 1) P := by
  let ρ_abs : ℝ → ℝ := fun t ↦ if 0 < t then 2 * ρ_U t else 0
  have hρ_abs_meas : Measurable ρ_abs :=
    Measurable.ite measurableSet_Ioi (hρ_cont.measurable.const_mul 2) measurable_const
  have hρ_abs_nn : ∀ t, 0 ≤ ρ_abs t := fun t ↦ by
    dsimp only [ρ_abs]; split_ifs
    · exact mul_nonneg zero_le_two (hρ_nn t)
    · exact le_rfl
  have hρ_abs_zero : ∀ t ≤ 0, ρ_abs t = 0 := fun t ht ↦ by
    dsimp only [ρ_abs]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim
  have hmap_abs : (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))).map abs =
      volume.withDensity (fun t ↦ ENNReal.ofReal (ρ_abs t)) := by
    rw [show (abs : ℝ → ℝ) = fun x ↦ |x| from rfl,
      TauCeti.Probability.map_abs_withDensity hρ_cont.measurable.ennreal_ofReal]
    congr 1; ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht0 : 0 < t := ht
      rw [indicator_of_mem ht, show ρ_abs t = 2 * ρ_U t by simp [ρ_abs, ht0], hρ_symm t,
        two_mul, ENNReal.ofReal_add (hρ_nn t) (hρ_nn t)]
    · rw [indicator_of_notMem ht, hρ_abs_zero t (le_of_not_gt ht), ENNReal.ofReal_zero]
  have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre_ioi : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
  have hρ_int : Integrable ρ_U volume := by
    have hconv1 := hρ_strip.mellinConvergent (z := 1) (by simpa using ha1) (by simpa using hb)
    have hpos_int : IntegrableOn ρ_U (Ioi (0 : ℝ)) volume := by
      have hc : IntegrableOn (fun x : ℝ ↦ (ρ_U x : ℂ)) (Ioi (0 : ℝ)) volume :=
        hconv1.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
      simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hc)
    have hneg_int : IntegrableOn ρ_U (Iio (0 : ℝ)) volume := by
      have hcomp := (hmp_neg.integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mpr hpos_int
      rw [hpre_ioi] at hcomp; exact hcomp.congr_fun (fun u _ ↦ hρ_symm u) measurableSet_Iio
    have hici_int : IntegrableOn ρ_U (Ici (0 : ℝ)) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact hpos_int
    rw [← integrableOn_univ, ← Iio_union_Ici]; exact hneg_int.union hici_int
  have hρ_abs_one : ∫ t in Ioi (0 : ℝ), ρ_abs t = 1 := by
    have hsplit : (∫ u : ℝ, ρ_U u) = (∫ u in Iio (0 : ℝ), ρ_U u) + ∫ u in Ioi (0 : ℝ), ρ_U u := by
      rw [← integral_Iic_eq_integral_Iio, ← MeasureTheory.setIntegral_union
        (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hρ_int.integrableOn hρ_int.integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    have hneg_eq : (∫ u in Iio (0 : ℝ), ρ_U u) = ∫ u in Ioi (0 : ℝ), ρ_U u := by
      have hset := hmp_neg.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding ρ_U
        (Ioi (0 : ℝ))
      rw [hpre_ioi] at hset; rw [← hset]
      exact setIntegral_congr_fun measurableSet_Iio fun u _ ↦ (hρ_symm u).symm
    have hcongr : (∫ t in Ioi (0 : ℝ), ρ_abs t) = 2 * ∫ t in Ioi (0 : ℝ), ρ_U t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [ρ_abs, (mem_Ioi.mp ht)]
    linarith [hρ_one]
  have hρ_abs_strip : IsMellinStripIntegrable a b ρ_abs := by
    rw [isMellinStripIntegrable_iff_mellinConvergent]; intro z haz hzb
    refine ((hρ_strip.mellinConvergent haz hzb).const_smul (2 : ℂ)).congr_fun
      (fun t ht ↦ by have ht0 : 0 < t := ht; simp [ρ_abs, ht0, smul_eq_mul]) measurableSet_Ioi
  have habs_law : HasLaw (fun ω ↦ |U ω|)
      (volume.withDensity (fun t ↦ ENNReal.ofReal (ρ_abs t))) P := by
    rw [← hmap_abs]; exact (hasLaw_map (by fun_prop)).fun_comp hU
  have hind_abs : (fun ω ↦ |U ω|) ⟂ᵢ[P] Xα := hind.comp continuous_abs.measurable measurable_id
  have hdecomp : volume.withDensity (fun t ↦ ENNReal.ofReal (ρ_abs t)) =
      ((volume.withDensity (fun t ↦ ENNReal.ofReal (ρ_abs t))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
        volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianResidualPDFReal α t)) := by
    have h1 := (identDistrib_rpow_mul_iff_map_eq_mconv habs_law.aemeasurable hXα.aemeasurable
      hind_abs α).mp hident
    rwa [habs_law.map_eq, hXα.map_eq, gaussianResidualMeasure_def] at h1
  have h_abs_one : ∫ t in Ioi (0 : ℝ), TauCeti.Probability.foldedNormalPDFReal 0 1 t = 1 := by
    have hm := mellin_foldedNormalPDFReal_zero_one (z := 1) (by simp)
    have h1 : mellin (fun t : ℝ ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℂ)) 1 =
        ∫ t in Ioi (0 : ℝ), RCLike.ofReal (TauCeti.Probability.foldedNormalPDFReal 0 1 t) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    have hcongr : mellin (fun t : ℝ ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℂ)) 1 =
        ((∫ t in Ioi (0 : ℝ), TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℝ) : ℂ) := by
      rw [h1, integral_ofReal]; rfl
    have hG12 : Complex.Gamma ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
      rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
        Real.Gamma_one_half_eq]
    have h212 : (2 : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
      simpa using (show ((2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) = (Real.sqrt 2 : ℂ) by
        rw [← Complex.ofReal_cpow zero_le_two, ← Real.sqrt_eq_rpow])
    have hsqrt2pi :
        (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      rw [Real.sqrt_mul zero_le_two Real.pi, Complex.ofReal_mul]
    rw [hcongr, h212, hG12, hsqrt2pi] at hm
    have hne : (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
    have hval : ((∫ t in Ioi (0 : ℝ), TauCeti.Probability.foldedNormalPDFReal 0 1 t : ℝ) : ℂ) =
        1 := by rw [hm]; field_simp [hne]
    exact Complex.ofReal_injective hval
  have h_abs_strip : IsMellinStripIntegrable a b (TauCeti.Probability.foldedNormalPDFReal 0 1) := by
    rw [isMellinStripIntegrable_iff_mellinConvergent]
    exact fun z haz _ ↦ (hasMellin_foldedNormalPDFReal_zero_one (ha0.trans haz)).1
  have h_abs_ne : ∀ z : ℂ, a < z.re → z.re < b →
      mellin (fun x ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 x : ℂ)) z ≠ 0 := by
    intro z haz _; rw [mellin_foldedNormalPDFReal_zero_one (ha0.trans haz)]
    exact mul_ne_zero (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity [Real.pi_pos]))))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have h_abs_ratio : ∀ z : ℂ, a < z.re → z.re < b →
      mellin (fun x ↦ (gaussianResidualPDFReal α x : ℂ)) z =
        mellin (fun x ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 x : ℂ)) z /
          mellin (fun x ↦ (TauCeti.Probability.foldedNormalPDFReal 0 1 x : ℂ))
            ((α : ℂ) * (z - 1) + 1) := by
    intro z haz _
    have hz : 0 < z.re := ha0.trans haz
    have hw : 0 < ((α : ℂ) * (z - 1) + 1).re := by simp; nlinarith [hα.1, sub_pos.mpr hα.2]
    rw [mellin_gaussianResidualPDFReal hα.1 hα.2 hz, mellin_foldedNormalPDFReal_zero_one hz,
      mellin_foldedNormalPDFReal_zero_one hw]
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have hpi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity [Real.pi_pos]))
    have hpow_div : (2 : ℂ) ^ (z / 2) / (2 : ℂ) ^ (((α : ℂ) * (z - 1) + 1) / 2) =
        (2 : ℂ) ^ ((z - 1) / 2 * (1 - (α : ℂ))) := by
      rw [← Complex.cpow_sub _ _ h2_ne]; congr 1; ring
    have hG_arg : ((α : ℂ) * (z - 1) + 1) / 2 = 1 / 2 + (α : ℂ) * ((z - 1) / 2) := by ring
    rw [hG_arg, ← hpow_div]; field_simp [hpi_ne]; ring_nf
  have hae_abs := ae_eq_of_mellin_selfDecomp_strip ha1 hb hα
    hρ_abs_meas hρ_abs_nn hρ_abs_zero hρ_abs_one hρ_abs_strip h_abs_one h_abs_strip h_abs_ne
    (measurable_gaussianResidualPDFReal α) (gaussianResidualPDFReal_nonneg hα.1 hα.2)
    (fun x hx ↦ gaussianResidualPDFReal_of_nonpos hx α)
    (fun _ haz _ ↦ (hasMellin_gaussianResidualPDFReal hα.1 hα.2 (ha0.trans haz)).1)
    h_abs_ratio hdecomp (fun _ hx ↦ TauCeti.Probability.foldedNormalPDFReal_of_nonpos hx)
  have hae_pos : ∀ᵐ t ∂volume, 0 < t → ρ_U t = gaussianPDFReal 0 1 t := by
    filter_upwards [hae_abs] with t ht ht0
    simp only [ρ_abs, foldedNormalPDFReal_zero_one_eq_two_mul_gaussianPDFReal ht0, ht0,
      ite_true] at ht
    linarith
  have hae_neg : ∀ᵐ t ∂volume, t < 0 → ρ_U t = gaussianPDFReal 0 1 t := by
    filter_upwards [hmp_neg.quasiMeasurePreserving.ae hae_pos] with t ht ht0
    have h := ht (neg_pos.mpr ht0)
    rwa [hρ_symm t, show gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t by
      simp [gaussianPDFReal]] at h
  have hae_full : ρ_U =ᵐ[volume] gaussianPDFReal 0 1 := by
    filter_upwards [hae_pos, hae_neg, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))]
      with t hpos hneg hne
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact hneg hlt
    · exact (hne (mem_singleton 0)).elim
    · exact hpos hgt
  have hgauss_cont : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hfun_eq : ρ_U = gaussianPDFReal 0 1 :=
    (hρ_cont.ae_eq_iff_eq volume hgauss_cont).mp hae_full
  have hwd_eq : volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u)) = gaussianReal 0 1 := by
    rw [hfun_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  exact ⟨hU.aemeasurable, hU.map_eq.trans hwd_eq⟩

/-- Identical distribution corollary of `hasLaw_gaussianReal_of_symmetric_selfDecomp`. -/
theorem identDistrib_gaussianReal_of_symmetric_selfDecomp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {a b α : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hα : α ∈ Ioo (0 : ℝ) 1)
    {ρ_U : ℝ → ℝ} (hρ_cont : Continuous ρ_U) (hρ_symm : ∀ u, ρ_U (-u) = ρ_U u)
    (hρ_nn : ∀ u, 0 ≤ ρ_U u) (hρ_one : ∫ u : ℝ, ρ_U u = 1)
    (hρ_strip : IsMellinStripIntegrable a b ρ_U)
    {U Xα : Ω → ℝ} {N : Ω' → ℝ}
    (hU : HasLaw U (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))) P)
    (hXα : HasLaw Xα (gaussianResidualMeasure α) P) (hind : U ⟂ᵢ[P] Xα)
    (hident : IdentDistrib (fun ω ↦ |U ω|) (fun ω ↦ |U ω| ^ α * Xα ω) P P)
    (hN : HasLaw N (gaussianReal 0 1) Q) :
    IdentDistrib U N P Q :=
  (hasLaw_gaussianReal_of_symmetric_selfDecomp ha0 ha1 hb hα hρ_cont hρ_symm hρ_nn hρ_one
    hρ_strip hU hXα hind hident).identDistrib hN

/-- **Characterization of the standard normal distribution via `IdentDistrib U (-U)`**: if
`U` is symmetric (`IdentDistrib U (fun ω ↦ -U ω) P P`) with a continuous density `ρ_U`
satisfying strip Mellin integrability on `(a, b)` (`0 < a < 1 < b`), `Xα` has law
`gaussianResidualMeasure α` independent of `U`, and
$|U| \overset{\mathcal{L}}{=} |U|^\alpha X_\alpha$, then $U \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b α : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hα : α ∈ Ioo (0 : ℝ) 1) {ρ_U : ℝ → ℝ} (hρ_cont : Continuous ρ_U)
    (hρ_nn : ∀ u, 0 ≤ ρ_U u) (hρ_one : ∫ u : ℝ, ρ_U u = 1)
    (hρ_strip : IsMellinStripIntegrable a b ρ_U) {U Xα : Ω → ℝ}
    (hU : HasLaw U (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))) P)
    (hU_symm : IdentDistrib U (fun ω ↦ -U ω) P P)
    (hXα : HasLaw Xα (gaussianResidualMeasure α) P) (hind : U ⟂ᵢ[P] Xα)
    (hident : IdentDistrib (fun ω ↦ |U ω|) (fun ω ↦ |U ω| ^ α * Xα ω) P P) :
    HasLaw U (gaussianReal 0 1) P := by
  have hneg_map : P.map (fun ω ↦ -U ω) = (P.map U).map Neg.neg := by
    rw [Measure.map_congr (hU.aemeasurable.ae_eq_mk.mono fun ω hω ↦ congrArg Neg.neg hω),
      Measure.map_congr hU.aemeasurable.ae_eq_mk,
      show (fun ω ↦ -hU.aemeasurable.mk U ω) = Neg.neg ∘ hU.aemeasurable.mk U from rfl,
      ← Measure.map_map measurable_neg hU.aemeasurable.measurable_mk]
  have hwd_neg : (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))).map Neg.neg =
      volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U (-u))) := by
    have hmap := (MeasurableEquiv.neg ℝ).map_withDensity volume
      (fun u ↦ ENNReal.ofReal (ρ_U u))
    have hmp : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
      (Measure.measurePreserving_neg volume).map_eq
    simpa [MeasurableEquiv.neg, hmp] using hmap
  have hwd_eq : volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U (-u))) := by
    rw [← hwd_neg, ← hU.map_eq, ← hneg_map, hU_symm.map_eq]
  have hae_real : ρ_U =ᵐ[volume] fun u ↦ ρ_U (-u) :=
    ((withDensity_eq_iff_of_sigmaFinite hρ_cont.measurable.ennreal_ofReal.aemeasurable
      (hρ_cont.comp continuous_neg).measurable.ennreal_ofReal.aemeasurable).mp hwd_eq).mono
      fun u hu ↦ (ENNReal.ofReal_eq_ofReal_iff (hρ_nn u) (hρ_nn (-u))).mp hu
  have hρ_symm : ∀ u : ℝ, ρ_U (-u) = ρ_U u := fun u ↦
    congrFun (((hρ_cont.comp continuous_neg).ae_eq_iff_eq volume hρ_cont).mp hae_real.symm) u
  exact hasLaw_gaussianReal_of_symmetric_selfDecomp ha0 ha1 hb hα hρ_cont hρ_symm hρ_nn hρ_one
    hρ_strip hU hXα hind hident

/-! #### 7. Unconditional joint non-vacuity witnesses -/

private lemma indepFun_fst_snd_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μ.prod ν] (Prod.snd : ℝ × ℝ → ℝ) := by
  have hfst : (μ.prod ν).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  have hsnd : (μ.prod ν).map Prod.snd = ν := by simp [Measure.map_snd_prod]
  have hσ₁ : SigmaFinite ((μ.prod ν).map Prod.fst) := hfst ▸ inferInstance
  have hσ₂ : SigmaFinite ((μ.prod ν).map Prod.snd) := hsnd ▸ inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map' measurable_fst.aemeasurable
    measurable_snd.aemeasurable hσ₁ hσ₂, hfst, hsnd]; exact Measure.map_id
private lemma hasLaw_fst_prod (μ ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod ν) :=
  ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
private lemma hasLaw_snd_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [SFinite ν] :
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν (μ.prod ν) :=
  ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- Unconditional joint non-vacuity witness for `hasLaw_gammaMeasure_of_selfDecomp` at `r = 1 / 2`,
`α = 1 / 2`, `c = 2` on `(gammaMeasure (1 / 2) 1).prod (gammaResidualMeasure (1 / 2) (1 / 2))`. -/
theorem nonvacuity_hasLaw_gammaMeasure_of_selfDecomp :
    let P : Measure (ℝ × ℝ) :=
      (gammaMeasure (1 / 2) 1).prod (gammaResidualMeasure (1 / 2) (1 / 2))
    let ρ_Z : ℝ → ℝ := fun x ↦ if 0 < x then gammaPDFReal (1 / 2) 1 x else 0
    IsProbabilityMeasure P ∧ Measurable ρ_Z ∧ (∀ x, 0 ≤ ρ_Z x) ∧ (∀ x ≤ 0, ρ_Z x = 0) ∧
      (∫ x in Ioi (0 : ℝ), ρ_Z x) = 1 ∧ IsMellinStripIntegrable (1 - (1 / 2 : ℝ)) 2 ρ_Z ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Z x))) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gammaResidualMeasure (1 / 2) (1 / 2)) P ∧
      (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) ∧
      IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ p.1 ^ (1 / 2 : ℝ) * p.2) P P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure (1 / 2) 1) P := by
  intro P ρ_Z
  have : IsProbabilityMeasure (gammaMeasure (1 / 2) 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have : IsProbabilityMeasure (gammaResidualMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaResidualMeasure (by norm_num) (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure P := inferInstance
  have hρ_meas : Measurable ρ_Z := measurable_gammaPosPDFReal (1 / 2)
  have hρ_nn : ∀ x, 0 ≤ ρ_Z x := gammaPosPDFReal_nonneg (by norm_num)
  have hρ_zero : ∀ x ≤ 0, ρ_Z x = 0 := fun _ hx ↦ gammaPosPDFReal_of_nonpos (1 / 2) hx
  have hρ_one : (∫ x in Ioi (0 : ℝ), ρ_Z x) = 1 := integral_gammaPosPDFReal (by norm_num)
  have hρ_strip : IsMellinStripIntegrable (1 - (1 / 2 : ℝ)) 2 ρ_Z :=
    isMellinStripIntegrable_gammaPosPDFReal (1 / 2) 2
  have hfst_gamma : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure (1 / 2) 1) P :=
    hasLaw_fst_prod _ _
  have hZ : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Z x))) P :=
    ⟨measurable_fst.aemeasurable, hfst_gamma.map_eq.trans (gammaMeasure_one_eq_withDensity (1 / 2))⟩
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gammaResidualMeasure (1 / 2) (1 / 2)) P :=
    hasLaw_snd_prod _ _
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) := indepFun_fst_snd_prod _ _
  have hident : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ)
      (fun p : ℝ × ℝ ↦ p.1 ^ (1 / 2 : ℝ) * p.2) P P :=
    (identDistrib_fst_rpow_mul_snd_iff (1 / 2)).mpr
      (gammaMeasure_selfDecomp_step (by norm_num) (by norm_num) (by norm_num))
  exact ⟨hP, hρ_meas, hρ_nn, hρ_zero, hρ_one, hρ_strip, hZ, hY, hind, hident,
    hasLaw_gammaMeasure_of_selfDecomp (by norm_num) (by norm_num) (by norm_num)
      hρ_meas hρ_nn hρ_zero hρ_one hρ_strip hZ hY hind hident⟩

/-- Unconditional joint non-vacuity witness for `hasLaw_gaussianReal_of_symmetric_selfDecomp` and
`hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp` at `α = 1 / 2`, `a = 1 / 2`, `b = 2` on
`(gaussianReal 0 1).prod (gaussianResidualMeasure (1 / 2))`. -/
theorem nonvacuity_hasLaw_gaussianReal_of_symmetric_selfDecomp :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianResidualMeasure (1 / 2))
    let ρ_U : ℝ → ℝ := gaussianPDFReal 0 1
    IsProbabilityMeasure P ∧ Continuous ρ_U ∧ (∀ u, ρ_U (-u) = ρ_U u) ∧ (∀ u, 0 ≤ ρ_U u) ∧
      (∫ u : ℝ, ρ_U u) = 1 ∧ IsMellinStripIntegrable (1 / 2 : ℝ) 2 ρ_U ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))) P ∧
      IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ -p.1) P P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianResidualMeasure (1 / 2)) P ∧
      (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) ∧
      IdentDistrib (fun p : ℝ × ℝ ↦ |p.1|) (fun p : ℝ × ℝ ↦ |p.1| ^ (1 / 2 : ℝ) * p.2) P P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P := by
  intro P ρ_U
  have : IsProbabilityMeasure (gaussianResidualMeasure (1 / 2)) :=
    isProbabilityMeasure_gaussianResidualMeasure (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure P := inferInstance
  have hρ_cont : Continuous ρ_U := by dsimp only [ρ_U]; rw [gaussianPDFReal_def]; fun_prop
  have hρ_symm : ∀ u, ρ_U (-u) = ρ_U u := fun u ↦ by simp [ρ_U, gaussianPDFReal]
  have hρ_nn : ∀ u, 0 ≤ ρ_U u := gaussianPDFReal_nonneg 0 1
  have hρ_one : (∫ u : ℝ, ρ_U u) = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hρ_strip : IsMellinStripIntegrable (1 / 2 : ℝ) 2 ρ_U := by
    rw [isMellinStripIntegrable_iff_mellinConvergent]; intro z haz _
    have hm := (hasMellin_foldedNormalPDFReal_zero_one (by linarith : 0 < z.re)).1
    refine (hm.const_smul ((1 / 2 : ℝ) : ℂ)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht; dsimp only [ρ_U]
    rw [foldedNormalPDFReal_zero_one_eq_two_mul_gaussianPDFReal ht0, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_mul]; push_cast; ring
  have hU_gauss : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P := hasLaw_fst_prod _ _
  have hU : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (volume.withDensity (fun u ↦ ENNReal.ofReal (ρ_U u))) P :=
    ⟨measurable_fst.aemeasurable, hU_gauss.map_eq.trans (by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def])⟩
  have hU_symm : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ -p.1) P P := by
    refine ⟨measurable_fst.aemeasurable, (measurable_neg.comp measurable_fst).aemeasurable, ?_⟩
    rw [show (fun p : ℝ × ℝ ↦ -p.1) = Neg.neg ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_neg measurable_fst, hU_gauss.map_eq,
      gaussianReal_map_neg, neg_zero]
  have hXα : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianResidualMeasure (1 / 2)) P :=
    hasLaw_snd_prod _ _
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) := indepFun_fst_snd_prod _ _
  have hident : IdentDistrib (fun p : ℝ × ℝ ↦ |p.1|)
      (fun p : ℝ × ℝ ↦ |p.1| ^ (1 / 2 : ℝ) * p.2) P P :=
    identDistrib_abs_gaussian_rpow_mul (by norm_num) (by norm_num) hU_gauss hXα hind
  exact ⟨hP, hρ_cont, hρ_symm, hρ_nn, hρ_one, hρ_strip, hU, hU_symm, hXα, hind, hident,
    hasLaw_gaussianReal_of_identDistrib_neg_selfDecomp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hρ_cont hρ_nn hρ_one hρ_strip hU hU_symm hXα hind hident⟩

end Papers.arxiv_2507_23467
