module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_15618.InfiniteLineDiffusion

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Free-Particle Crossing Kernel and Quenched Cumulants on the Infinite Line (`arXiv:2505.15618v1`)

Formalization of Section 18 (`\section{Non-steady state situations: the case of the infinite line}`,
lines 1922–1950) of Bernard Derrida, *Lecture notes on large deviations in non-equilibrium diffusive
systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0), proved under standard Lean axioms.

## Main declarations

- **Free-particle diffusive crossing kernel**:
  - `crossingKernel`, `crossingKernel_def`, `crossingKernel_apply`, `crossingKernel_eq_erfcScaled`,
    `continuous_crossingKernel`.
  - `crossingKernel_eq_gaussianReal_Iic`, `crossingKernel_eq_gaussianReal_Ioi`,
    `crossingKernel_div_sqrt_eq_integral`.
  - `crossingKernel_pos`, `crossingKernel_lt_one`, `crossingKernel_zero`,
    `strictMono_crossingKernel`, `monotone_crossingKernel`, `crossingKernel_le_half`,
    `crossingKernel_le_half_mul_exp`, `integrableOn_Iic_crossingKernel`,
    `integral_Iic_crossingKernel`, `integral_Iic_crossingKernel_div`.
- **Quenched generating function, scaled CGF, and fixed-profile conditional log-MGF**:
  - `one_add_exp_sub_one_mul_pos`, `one_add_exp_sub_one_mul_crossingKernel_pos`,
    `abs_log_one_add_mul_le`.
  - `quenchedLogFactor`, `quenchedLogFactor_def`, `quenchedLogFactor_apply`,
    `summable_quenchedLogFactor`.
  - `quenchedScaledCGF`, `quenchedScaledCGF_def`, `quenchedScaledCGF_apply`,
    `integrableOn_Iic_quenchedIntegrand`, `tendsto_quenchedLogFactor_tsum`.
  - `quenchedProfileLogMGF`, `quenchedProfileLogMGF_def`, `quenchedProfileLogMGF_apply`,
    `quenchedProfileLogMGF_const`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`), Section 18 (lines 1922–1950):
  - Free-particle crossing probability $p(x, t) = g(x / \sqrt{t})$ (`\label{pg}`, lines 1922–1930):
    `crossingKernel`, `crossingKernel_eq_gaussianReal_Ioi`, `crossingKernel_eq_gaussianReal_Iic`,
    `crossingKernel_div_sqrt_eq_integral`, `integral_Iic_crossingKernel`.
  - Quenched initial positions $-k / \rho_a$ ($k \ge 1$) and large-time scaled cumulant generating
    function $\mu_{\mathrm{quenched}}(\lambda)$ (`\label{quenched}`, lines 1933–1937):
    `quenchedLogFactor`, `summable_quenchedLogFactor`, `quenchedScaledCGF`,
    `tendsto_quenchedLogFactor_tsum`.
  - Conditional log-moment generating function $\log \langle e^{\lambda Q_t} \mid \rho_0 \rangle$
    given a fixed initial density profile $\rho_0(y)$ on $(-\infty, 0]$ (lines 1948–1950):
    `quenchedProfileLogMGF`, `quenchedProfileLogMGF_const`.

## Formalization Notes

- Note on `main.tex` (`arXiv:2505.15618v1`), line 1934: the left-hand side writes $\langle
  e^{Q_t} \rangle_{\mathrm{quenched}}$
  while the right-hand side product and line 1936 carry the parameter $\lambda$; `quenchedLogFactor`
  and `tendsto_quenchedLogFactor_tsum` formalize the $\lambda$-parametrized cumulant sum matching
  the right-hand side and $\mu_{\mathrm{quenched}}(\lambda)$.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal

/-! ### 1. Free-particle crossing kernel -/

/-- Free-particle diffusive crossing kernel
$g(u) = (2\sqrt{\pi})^{-1} \int_{-\infty}^u e^{-v^2 / 4}\,\mathrm{d}v$, giving the probability
$g(x / \sqrt{t})$ that a particle starting at $x$ with diffusivity $1$ (variance $2t$) lies on the
positive half-line at time $t$. -/
def crossingKernel (u : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi)⁻¹ * ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 4)

/-- Definitional function equality for `crossingKernel`. -/
theorem crossingKernel_def :
    crossingKernel = fun u : ℝ ↦
      (2 * Real.sqrt Real.pi)⁻¹ * ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 4) := rfl

@[grind =]
theorem crossingKernel_apply (u : ℝ) :
    crossingKernel u = (2 * Real.sqrt Real.pi)⁻¹ * ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 4) := rfl

/-- Relation between `crossingKernel` and `erfcScaled`:
$g(u) = \mathrm{erfcScaled}(-u / 2)$. -/
theorem crossingKernel_eq_erfcScaled (u : ℝ) :
    crossingKernel u = erfcScaled (-u / 2) := by
  have hcomp : ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 4) =
      2 * ∫ y in Set.Ioi (-u / 2), Real.exp (-y ^ 2) := by
    have hneg : ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 4) =
        ∫ w in Set.Ioi (-u), Real.exp (-w ^ 2 / 4) := by
      have h1 := integral_comp_neg_Iic u (fun w : ℝ ↦ Real.exp (-w ^ 2 / 4))
      simp only [neg_sq] at h1; exact h1
    rw [hneg]
    have hfun : (fun w : ℝ ↦ Real.exp (-w ^ 2 / 4)) =
        fun w : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * w) ^ 2) := funext fun w ↦ by congr 1; ring
    rw [hfun, integral_comp_mul_left_Ioi (fun y : ℝ ↦ Real.exp (-y ^ 2)) (-u)
      (by positivity : (0 : ℝ) < 2⁻¹)]
    simp only [smul_eq_mul, inv_inv]
    rw [show (2⁻¹ : ℝ) * (-u) = -u / 2 by ring]
  rw [crossingKernel_apply, hcomp, erfcScaled_apply]
  ring

/-- `crossingKernel` is continuous on `ℝ`. -/
theorem continuous_crossingKernel : Continuous crossingKernel := by
  rw [show crossingKernel = fun u ↦ erfcScaled (-u / 2) from funext crossingKernel_eq_erfcScaled]
  exact (continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_erfcScaled z).continuousAt).comp (continuous_neg.div_const 2)

/-- For $0 < t$, the centered Gaussian measure `gaussianReal 0 (2 * t)` assigns mass
`crossingKernel (x / √t)` to $(-\infty, x]$. -/
theorem crossingKernel_eq_gaussianReal_Iic {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gaussianReal 0 ⟨2 * t, mul_nonneg zero_le_two ht.le⟩).real (Set.Iic x) =
      crossingKernel (x / Real.sqrt t) := by
  let v : ℝ≥0 := ⟨2 * t, mul_nonneg zero_le_two ht.le⟩
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_zero]
    exact (by positivity : 2 * t ≠ 0)
  change (gaussianReal 0 v).real (Set.Iic x) = crossingKernel (x / Real.sqrt t)
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq 0 hv x]
  have harg : (x - 0) / Real.sqrt (2 * (v : ℝ)) = x / (2 * Real.sqrt t) := by
    have h2 : (2 : ℝ) * (v : ℝ) = 2 ^ 2 * t := by change 2 * (2 * t) = 2 ^ 2 * t; ring
    rw [sub_zero, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [harg, crossingKernel_eq_erfcScaled, erfcScaled_eq_erfc_div_two,
    TauCeti.Real.erfc_def, neg_div, TauCeti.Real.erf_neg, div_div, mul_comm 2 (Real.sqrt t)]
  ring

/-- For $0 < t$, a diffusive particle starting at $x$ with displacement law `gaussianReal x (2 * t)`
lies in $(0, \infty)$ at time $t$ with probability `crossingKernel (x / √t)`. -/
theorem crossingKernel_eq_gaussianReal_Ioi {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gaussianReal x ⟨2 * t, mul_nonneg zero_le_two ht.le⟩).real (Set.Ioi 0) =
      crossingKernel (x / Real.sqrt t) := by
  let v : ℝ≥0 := ⟨2 * t, mul_nonneg zero_le_two ht.le⟩
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_zero]
    exact (by positivity : 2 * t ≠ 0)
  change (gaussianReal x v).real (Set.Ioi 0) = crossingKernel (x / Real.sqrt t)
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf x hv 0,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have harg : (x - 0) / Real.sqrt (v : ℝ) / Real.sqrt 2 = x / (2 * Real.sqrt t) := by
    change (x - 0) / Real.sqrt (2 * t) / Real.sqrt 2 = x / (2 * Real.sqrt t)
    rw [sub_zero, div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * t),
      show 2 * t * 2 = 2 ^ 2 * t by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [harg, crossingKernel_eq_erfcScaled, erfcScaled_eq_erfc_div_two,
    TauCeti.Real.erfc_def, neg_div, TauCeti.Real.erf_neg, div_div, mul_comm 2 (Real.sqrt t)]
  ring

/-- Unrescaled Gaussian heat-kernel integral representation for $0 < t$:
$g(x / \sqrt{t}) = (2\sqrt{\pi t})^{-1} \int_{-\infty}^x e^{-u^2 / (4t)}\,\mathrm{d}u$. -/
theorem crossingKernel_div_sqrt_eq_integral {t : ℝ} (ht : 0 < t) (x : ℝ) :
    crossingKernel (x / Real.sqrt t) =
      (2 * Real.sqrt (Real.pi * t))⁻¹ * ∫ u in Set.Iic x, Real.exp (-u ^ 2 / (4 * t)) := by
  let v : ℝ≥0 := ⟨2 * t, by positivity⟩
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_zero]
    exact (by positivity : 2 * t ≠ 0)
  rw [← crossingKernel_eq_gaussianReal_Iic ht x, measureReal_def,
    gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun u _ ↦ gaussianPDFReal_nonneg 0 v u)]
  have hpdf : (fun u : ℝ ↦ gaussianPDFReal 0 v u) =
      fun u : ℝ ↦ (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (4 * t)) := by
    ext u
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = 2 * Real.sqrt (Real.pi * t) := by
      change Real.sqrt (2 * Real.pi * (2 * t)) = 2 * Real.sqrt (Real.pi * t)
      rw [show 2 * Real.pi * (2 * t) = 2 ^ 2 * (Real.pi * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have hden : 2 * (v : ℝ) = 4 * t := by change 2 * (2 * t) = 4 * t; ring
    rw [hsqrt, hden]
  rw [hpdf, integral_const_mul]

/-- `crossingKernel` is strictly positive everywhere. -/
theorem crossingKernel_pos (u : ℝ) : 0 < crossingKernel u := by
  rw [crossingKernel_eq_erfcScaled]; exact erfcScaled_pos _

/-- `crossingKernel` is strictly less than `1` everywhere. -/
theorem crossingKernel_lt_one (u : ℝ) : crossingKernel u < 1 := by
  rw [crossingKernel_eq_erfcScaled]; exact erfcScaled_lt_one _

/-- At the origin, `crossingKernel 0 = 1 / 2`. -/
@[simp, grind =]
theorem crossingKernel_zero : crossingKernel 0 = 1 / 2 := by simp [crossingKernel_eq_erfcScaled]

/-- `crossingKernel` is strictly increasing on `ℝ`. -/
theorem strictMono_crossingKernel : StrictMono crossingKernel := fun _ _ huv ↦ by
  rw [crossingKernel_eq_erfcScaled, crossingKernel_eq_erfcScaled]
  exact strictAnti_erfcScaled (by linarith)

/-- `crossingKernel` is monotone on `ℝ`. -/
theorem monotone_crossingKernel : Monotone crossingKernel := strictMono_crossingKernel.monotone

/-- For $u \le 0$, `crossingKernel u ≤ 1 / 2`. -/
theorem crossingKernel_le_half {u : ℝ} (hu : u ≤ 0) : crossingKernel u ≤ 1 / 2 := by
  simpa [crossingKernel_zero] using monotone_crossingKernel hu

/-- Gaussian tail bound on $(-\infty, 0]$: for $u \le 0$, $g(u) \le \frac{1}{2} e^{-u^2 / 4}$. -/
theorem crossingKernel_le_half_mul_exp {u : ℝ} (hu : u ≤ 0) :
    crossingKernel u ≤ (1 / 2) * Real.exp (-u ^ 2 / 4) := by
  rw [crossingKernel_eq_erfcScaled]
  simpa [show -(-u / 2) ^ 2 = -u ^ 2 / 4 by ring] using
    erfcScaled_le_half_mul_exp (u := -u / 2) (by linarith)

/-- `crossingKernel` is integrable on $(-\infty, 0]$. -/
theorem integrableOn_Iic_crossingKernel : IntegrableOn crossingKernel (Set.Iic 0) := by
  have hbound : IntegrableOn (fun u : ℝ ↦ (1 / 2) * Real.exp (-u ^ 2 / 4)) (Set.Iic 0) := by
    have h0 : Integrable fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
      integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
      (h0.const_mul (1 / 2 : ℝ)).integrableOn
  refine hbound.mono' continuous_crossingKernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  rw [Real.norm_of_nonneg (crossingKernel_pos u).le]; exact crossingKernel_le_half_mul_exp hu

/-- Half-line integral of `crossingKernel`: $\int_{-\infty}^0 g(u)\,\mathrm{d}u = \pi^{-1/2}$. -/
theorem integral_Iic_crossingKernel :
    ∫ u in Set.Iic (0 : ℝ), crossingKernel u = (Real.sqrt Real.pi)⁻¹ := by
  have hfun : (fun u : ℝ ↦ crossingKernel u) = fun u : ℝ ↦ erfcScaled ((-u) / 2) := by
    ext u; rw [crossingKernel_eq_erfcScaled, neg_div]
  rw [hfun, integral_comp_neg_Iic 0 (fun w : ℝ ↦ erfcScaled (w / 2)), neg_zero]
  have h2 : (fun w : ℝ ↦ erfcScaled (w / 2)) = fun w ↦ erfcScaled ((2 : ℝ)⁻¹ * w) := by
    ext w; rw [div_eq_inv_mul]
  rw [h2, integral_comp_mul_left_Ioi erfcScaled 0 (by positivity : (0 : ℝ) < 2⁻¹),
    mul_zero, integral_Ioi_erfcScaled]
  simp only [smul_eq_mul, inv_inv]
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp

/-- Diffusive spatial rescaling of `crossingKernel` on $(-\infty, 0]$ for $0 < t$:
$\int_{-\infty}^0 g(t^{-1/2} y)\,\mathrm{d}y = \sqrt{t} \int_{-\infty}^0 g(u)\,\mathrm{d}u$. -/
theorem integral_Iic_crossingKernel_div {t : ℝ} (ht : 0 < t) :
    ∫ y in Set.Iic (0 : ℝ), crossingKernel ((Real.sqrt t)⁻¹ * y) =
      Real.sqrt t * ∫ u in Set.Iic (0 : ℝ), crossingKernel u := by
  have hs : 0 < (Real.sqrt t)⁻¹ := by positivity
  have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun w : ℝ ↦ crossingKernel ((Real.sqrt t)⁻¹ * w))
  rw [neg_zero] at h1
  have h2 : ∫ y in Set.Iic (0 : ℝ), crossingKernel ((Real.sqrt t)⁻¹ * y) =
      ∫ w in Set.Ioi (0 : ℝ), crossingKernel (-((Real.sqrt t)⁻¹ * w)) := by
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by rw [mul_neg]
  rw [h2, integral_comp_mul_left_Ioi (fun z : ℝ ↦ crossingKernel (-z)) 0 hs, mul_zero,
    inv_inv, smul_eq_mul]
  congr 1
  simp

/-! ### 2. Quenched generating function, scaled CGF, and fixed-profile conditional log-MGF -/

/-- Positivity of $1 + (e^\lambda - 1) p$ whenever $0 < p < 1$. -/
theorem one_add_exp_sub_one_mul_pos {lam p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 1 + (Real.exp lam - 1) * p := by
  have hexp : 0 < Real.exp lam := Real.exp_pos lam; nlinarith

/-- Positivity of $1 + (e^\lambda - 1) g(u)$ for every $\lambda, u \in \mathbb{R}$. -/
theorem one_add_exp_sub_one_mul_crossingKernel_pos (lam u : ℝ) :
    0 < 1 + (Real.exp lam - 1) * crossingKernel u :=
  one_add_exp_sub_one_mul_pos (crossingKernel_pos u) (crossingKernel_lt_one u)

/-- Uniform linear bound on $|\log(1 + (e^\lambda - 1) p)|$ for $0 \le p \le 1$. -/
theorem abs_log_one_add_mul_le {lam p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |Real.log (1 + (Real.exp lam - 1) * p)| ≤
      (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1) * p := by
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have hm_pos : 0 < min 1 (Real.exp lam) := lt_min zero_lt_one hexp_pos
  have hm_le : min 1 (Real.exp lam) ≤ 1 + (Real.exp lam - 1) * p := by
    rcases le_or_gt 1 (Real.exp lam) with h | h
    · exact (min_le_left _ _).trans (by linarith [mul_nonneg (sub_nonneg.mpr h) hp0])
    · exact (min_le_right _ _).trans
        (by linarith [mul_le_mul_of_nonpos_left hp1 (sub_nonpos.mpr h.le)])
  have hpos : 0 < 1 + (Real.exp lam - 1) * p := lt_of_lt_of_le hm_pos hm_le
  have hexp_le : |Real.exp lam - 1| ≤ Real.exp |lam| + 1 :=
    (abs_add_le _ _).trans
      (by rw [abs_of_pos hexp_pos, abs_neg, abs_one]; gcongr; exact le_abs_self lam)
  have hsub_le : |(Real.exp lam - 1) * p| ≤ (Real.exp |lam| + 1) * p := by
    rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_mul_of_nonneg_right hexp_le hp0
  have hle : Real.log (1 + (Real.exp lam - 1) * p) ≤ (Real.exp lam - 1) * p := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hid : 1 - (1 + (Real.exp lam - 1) * p)⁻¹ =
      (Real.exp lam - 1) * p / (1 + (Real.exp lam - 1) * p) := by
    field_simp [hpos.ne']; ring
  have hge := Real.one_sub_inv_le_log_of_pos hpos
  rw [hid] at hge
  have hm_inv : 1 ≤ (min 1 (Real.exp lam))⁻¹ := (one_le_inv₀ hm_pos).mpr (min_le_left _ _)
  rw [abs_le]
  constructor
  · have hq : -((Real.exp lam - 1) * p) / (1 + (Real.exp lam - 1) * p) ≤
        (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1) * p := by
      calc -((Real.exp lam - 1) * p) / (1 + (Real.exp lam - 1) * p)
          ≤ |(Real.exp lam - 1) * p| / (1 + (Real.exp lam - 1) * p) := by
            gcongr; exact neg_le_abs _
        _ ≤ ((Real.exp |lam| + 1) * p) / min 1 (Real.exp lam) := by gcongr
        _ = (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1) * p := by rw [div_eq_inv_mul]; ring
    linarith [show -((Real.exp lam - 1) * p / (1 + (Real.exp lam - 1) * p)) ≤
        (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1) * p by simpa only [neg_div] using hq]
  · calc Real.log (1 + (Real.exp lam - 1) * p) ≤ (Real.exp lam - 1) * p := hle
      _ ≤ |(Real.exp lam - 1) * p| := le_abs_self _
      _ ≤ 1 * ((Real.exp |lam| + 1) * p) := by simpa using hsub_le
      _ ≤ (min 1 (Real.exp lam))⁻¹ * ((Real.exp |lam| + 1) * p) := by gcongr
      _ = (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1) * p := by ring

/-- Single-particle logarithmic factor
$\log\bigl(1 + (e^\lambda - 1) g(-(k + 1) / (\rho_a \sqrt{t}))\bigr)$ for the $(k + 1)$-th particle
at initial position $-(k + 1) / \rho_a$ in the deterministic quenched configuration. -/
def quenchedLogFactor (ρa lam t : ℝ) (k : ℕ) : ℝ :=
  Real.log (1 + (Real.exp lam - 1) * crossingKernel (-((k : ℝ) + 1) / (ρa * Real.sqrt t)))

/-- Definitional function equality for `quenchedLogFactor`. -/
theorem quenchedLogFactor_def :
    quenchedLogFactor = fun (ρa lam t : ℝ) (k : ℕ) ↦
      Real.log (1 + (Real.exp lam - 1) *
        crossingKernel (-((k : ℝ) + 1) / (ρa * Real.sqrt t))) := rfl

@[simp, grind =]
theorem quenchedLogFactor_apply (ρa lam t : ℝ) (k : ℕ) :
    quenchedLogFactor ρa lam t k =
      Real.log (1 + (Real.exp lam - 1) *
        crossingKernel (-((k : ℝ) + 1) / (ρa * Real.sqrt t))) := rfl

/-- Summability of `quenchedLogFactor ρa lam t` over `k : ℕ` for $0 < \rho_a$,
$\lambda \in \mathbb{R}$, and $0 < t$. -/
theorem summable_quenchedLogFactor {ρa t : ℝ} (hρa : 0 < ρa) (lam : ℝ) (ht : 0 < t) :
    Summable (quenchedLogFactor ρa lam t) := by
  let h : ℝ := (ρa * Real.sqrt t)⁻¹
  have hh : 0 < h := by positivity
  let f : ℝ → ℝ := fun x : ℝ ↦ (1 / 2) * Real.exp (-(h * x) ^ 2 / 4)
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have h0 : Integrable fun x : ℝ ↦ Real.exp (-(h ^ 2 / 4) * x ^ 2) :=
      integrable_exp_neg_mul_sq (b := h ^ 2 / 4) (by positivity)
    refine ((h0.const_mul (1 / 2 : ℝ)).integrableOn).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp [f]; rw [show -(h ^ 2 / 4) * x ^ 2 = -(h * x) ^ 2 / 4 by ring]
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦ by
    dsimp [f]; gcongr
    have hx' : 0 ≤ h * x := mul_nonneg hh.le hx
    have hy' : h * x ≤ h * y := mul_le_mul_of_nonneg_left hxy hh.le
    nlinarith
  have hf_sum : Summable fun k : ℕ ↦ f (k : ℝ) :=
    AntitoneOn.summable_of_integrableOn_Ioi_zero hf_anti hf_int fun x _ ↦ by dsimp [f]; positivity
  have hsum_succ : Summable fun k : ℕ ↦ f ((k : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hf_sum
  let C : ℝ := (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine Summable.of_norm_bounded (hsum_succ.mul_left C) fun k ↦ ?_
  have harg_nonpos : -((k : ℝ) + 1) / (ρa * Real.sqrt t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h1 := abs_log_one_add_mul_le (lam := lam)
    (crossingKernel_pos (-((k : ℝ) + 1) / (ρa * Real.sqrt t))).le
    (crossingKernel_lt_one (-((k : ℝ) + 1) / (ρa * Real.sqrt t))).le
  have h2' : crossingKernel (-((k : ℝ) + 1) / (ρa * Real.sqrt t)) ≤ f ((k : ℝ) + 1) := by
    refine (crossingKernel_le_half_mul_exp harg_nonpos).trans_eq ?_
    dsimp [f, h]
    rw [show -(-((k : ℝ) + 1) / (ρa * Real.sqrt t)) ^ 2 / 4 =
      -((ρa * Real.sqrt t)⁻¹ * ((k : ℝ) + 1)) ^ 2 / 4 by ring]
  rw [quenchedLogFactor_apply, Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_left h2' hC)

/-- Quenched scaled cumulant generating function
$\mu_{\mathrm{quenched}}(\lambda) =
\rho_a \int_{-\infty}^0 \log\bigl(1 + (e^\lambda - 1) g(u)\bigr)\,\mathrm{d}u$. -/
def quenchedScaledCGF (ρa lam : ℝ) : ℝ :=
  ρa * ∫ u in Set.Iic (0 : ℝ), Real.log (1 + (Real.exp lam - 1) * crossingKernel u)

/-- Definitional function equality for `quenchedScaledCGF`. -/
theorem quenchedScaledCGF_def :
    quenchedScaledCGF = fun ρa lam : ℝ ↦
      ρa * ∫ u in Set.Iic (0 : ℝ), Real.log (1 + (Real.exp lam - 1) * crossingKernel u) := rfl

@[simp, grind =]
theorem quenchedScaledCGF_apply (ρa lam : ℝ) :
    quenchedScaledCGF ρa lam =
      ρa * ∫ u in Set.Iic (0 : ℝ), Real.log (1 + (Real.exp lam - 1) * crossingKernel u) := rfl

/-- Integrability of $\log(1 + (e^\lambda - 1) g(u))$ on $(-\infty, 0]$. -/
theorem integrableOn_Iic_quenchedIntegrand (lam : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.log (1 + (Real.exp lam - 1) * crossingKernel u))
      (Set.Iic 0) := by
  have hcont : Continuous fun u : ℝ ↦ Real.log (1 + (Real.exp lam - 1) * crossingKernel u) :=
    (continuous_const.add (continuous_const.mul continuous_crossingKernel)).log fun u ↦
      (one_add_exp_sub_one_mul_crossingKernel_pos lam u).ne'
  let C : ℝ := (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1)
  refine (integrableOn_Iic_crossingKernel.const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u _
  rw [Real.norm_eq_abs]
  exact abs_log_one_add_mul_le (crossingKernel_pos u).le (crossingKernel_lt_one u).le

/-- Large-time Riemann-sum convergence of the quenched cumulant generating function: for
$0 < \rho_a$ and $\lambda \in \mathbb{R}$,
$t^{-1/2} \sum_{k=0}^\infty \log\bigl(1 + (e^\lambda - 1) g(-(k + 1) / (\rho_a \sqrt{t}))\bigr)
\to \mu_{\mathrm{quenched}}(\lambda)$ as $t \to +\infty$. -/
theorem tendsto_quenchedLogFactor_tsum {ρa : ℝ} (hρa : 0 < ρa) (lam : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * ∑' k : ℕ, quenchedLogFactor ρa lam t k)
      atTop (𝓝 (quenchedScaledCGF ρa lam)) := by
  let ψ : ℝ → ℝ := fun y ↦ Real.log (1 + (Real.exp lam - 1) * crossingKernel (-y))
  have hψ_integral : ∫ y in Set.Ioi (0 : ℝ), ψ y =
      ∫ u in Set.Iic (0 : ℝ), Real.log (1 + (Real.exp lam - 1) * crossingKernel u) := by
    simpa [ψ] using integral_comp_neg_Ioi 0
      (fun u : ℝ ↦ Real.log (1 + (Real.exp lam - 1) * crossingKernel u))
  have hpart : (⋃ k : ℕ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.Ici (0 : ℝ) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
    refine ⟨fun ⟨k, hk1, _⟩ ↦ le_trans (Nat.cast_nonneg k) hk1, fun hy ↦ ⟨Nat.floor y,
      Nat.floor_le hy, by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt <;> rw [Function.onFun, Set.disjoint_left] <;>
      intro y hyi hyj
    · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hyi.2, hyj.1]
    · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hlt
      linarith [hyi.1, hyj.2]
  have h_eq : ∀ᶠ t : ℝ in atTop,
      (Real.sqrt t)⁻¹ * ∑' k : ℕ, quenchedLogFactor ρa lam t k =
        ρa * ∫ x in Set.Ioi (0 : ℝ),
          ψ (((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let R : ℝ := ρa * Real.sqrt t
    have hR : 0 < R := by positivity
    have hsum : Summable (quenchedLogFactor ρa lam t) := summable_quenchedLogFactor hρa lam ht
    have hcongr_piece : ∀ k : ℕ, Set.EqOn (fun y : ℝ ↦ ψ (((Int.floor y : ℝ) + 1) / R))
        (fun _ ↦ quenchedLogFactor ρa lam t k) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := fun k y hy ↦ by
      have hfl : Int.floor y = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hy.1, by simpa using hy.2⟩
      simp only [ψ, hfl, Int.cast_natCast, quenchedLogFactor_apply, R]
      rw [show -(((k : ℝ) + 1) / (ρa * Real.sqrt t)) = -((k : ℝ) + 1) / (ρa * Real.sqrt t) by ring]
    have hint_Ici : IntegrableOn (fun y : ℝ ↦ ψ (((Int.floor y : ℝ) + 1) / R)) (Set.Ici 0) := by
      have hmeas_piece : ∀ k : ℕ,
          IntegrableOn (fun y : ℝ ↦ ψ (((Int.floor y : ℝ) + 1) / R))
            (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := fun k ↦
        (integrableOn_const (by rw [Real.volume_Ico]; simp)).congr_fun
          (fun y hy ↦ (hcongr_piece k hy).symm) measurableSet_Ico
      have hsum_norm : Summable fun k : ℕ ↦
          ∫ y in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖ψ (((Int.floor y : ℝ) + 1) / R)‖ := by
        have heval : ∀ k : ℕ,
            ∫ y in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖ψ (((Int.floor y : ℝ) + 1) / R)‖ =
              |quenchedLogFactor ρa lam t k| := fun k ↦ by
          have hcn : Set.EqOn (fun y : ℝ ↦ ‖ψ (((Int.floor y : ℝ) + 1) / R)‖)
              (fun _ ↦ |quenchedLogFactor ρa lam t k|) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
            fun y hy ↦ by simp [hcongr_piece k hy]
          rw [setIntegral_congr_fun measurableSet_Ico hcn, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left, one_mul]
        simp_rw [heval]; exact hsum.abs
      rw [← hpart]; exact integrableOn_iUnion_of_summable_integral_norm hmeas_piece hsum_norm
    have hscale : ∫ x in Set.Ioi (0 : ℝ), ψ (((Int.floor (R * x) : ℝ) + 1) / R) =
        R⁻¹ * ∫ y in Set.Ioi (0 : ℝ), ψ (((Int.floor y : ℝ) + 1) / R) := by
      simpa [mul_zero] using integral_comp_mul_left_Ioi
        (fun y : ℝ ↦ ψ (((Int.floor y : ℝ) + 1) / R)) 0 hR
    have h_int_sum : ∫ y in Set.Ioi (0 : ℝ), ψ (((Int.floor y : ℝ) + 1) / R) =
        ∑' k : ℕ, quenchedLogFactor ρa lam t k := by
      rw [← integral_Ici_eq_integral_Ioi]
      have hint_union : IntegrableOn (fun y : ℝ ↦ ψ (((Int.floor y : ℝ) + 1) / R))
          (⋃ k : ℕ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by rwa [hpart]
      rw [← hpart, integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj hint_union]
      refine tsum_congr fun k ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ico (hcongr_piece k), setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left, one_mul]
    rw [hscale, h_int_sum]; dsimp [R]; field_simp [hρa.ne', (Real.sqrt_pos.mpr ht).ne']
  have hlim : Tendsto (fun t : ℝ ↦
      ρa * ∫ x in Set.Ioi (0 : ℝ),
        ψ (((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t)))
      atTop (𝓝 (ρa * ∫ y in Set.Ioi (0 : ℝ), ψ y)) := by
    refine Tendsto.const_mul ρa ?_
    let C : ℝ := (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1)
    let bound : ℝ → ℝ := fun x : ℝ ↦ C * ((1 / 2) * Real.exp (-x ^ 2 / 4))
    have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
      have h0 : Integrable fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
        integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
      refine ((h0.const_mul (C * (1 / 2))).integrableOn (s := Set.Ioi 0)).congr_fun
        (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp [bound]; rw [show -(1 / 4 : ℝ) * x ^ 2 = -x ^ 2 / 4 by ring]; ring
    have hψ_cont : Continuous ψ :=
      (continuous_const.add (continuous_const.mul
        (continuous_crossingKernel.comp continuous_neg))).log fun u ↦
          (one_add_exp_sub_one_mul_crossingKernel_pos lam (-u)).ne'
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      have hm_fl : Measurable fun x : ℝ ↦ Int.floor (ρa * Real.sqrt t * x) :=
        Int.measurable_floor.comp (measurable_const.mul measurable_id)
      have hm1 : Measurable fun x : ℝ ↦
          ((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t) :=
        (((measurable_from_top.comp hm_fl).add measurable_const).div_const _)
      exact (hψ_cont.measurable.comp hm1).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hR : 0 < ρa * Real.sqrt t := by positivity
      have hfl_ge : x ≤ ((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t) := by
        rw [le_div_iff₀ hR]; linarith [Int.lt_floor_add_one (ρa * Real.sqrt t * x)]
      have hp_mon : crossingKernel
          (-(((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t))) ≤
          crossingKernel (-x) := monotone_crossingKernel (by linarith)
      have h1 := abs_log_one_add_mul_le (lam := lam)
        (crossingKernel_pos
          (-(((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t)))).le
        (crossingKernel_lt_one
          (-(((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t)))).le
      have h2' : crossingKernel (-x) ≤ (1 / 2) * Real.exp (-x ^ 2 / 4) := by
        simpa [neg_sq] using crossingKernel_le_half_mul_exp (u := -x) (by linarith [hx.le])
      rw [Real.norm_eq_abs]; dsimp [ψ, bound, C]
      exact h1.trans (mul_le_mul_of_nonneg_left (hp_mon.trans h2') (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have harg_lim : Tendsto (fun t : ℝ ↦
          ((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t)) atTop (𝓝 x) := by
        have hR_top : Tendsto (fun t : ℝ ↦ ρa * Real.sqrt t) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (fun t ↦ (Real.sqrt_eq_rpow t).symm) |>.const_mul_atTop hρa
        have h_lo : ∀ᶠ t : ℝ in atTop,
            x ≤ ((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t) := by
          filter_upwards [hR_top.eventually_gt_atTop 0] with t ht
          rw [le_div_iff₀ ht]; linarith [Int.lt_floor_add_one (ρa * Real.sqrt t * x)]
        have h_hi : ∀ᶠ t : ℝ in atTop,
            ((Int.floor (ρa * Real.sqrt t * x) : ℝ) + 1) / (ρa * Real.sqrt t) ≤
              x + (ρa * Real.sqrt t)⁻¹ := by
          filter_upwards [hR_top.eventually_gt_atTop 0] with t ht
          rw [div_le_iff₀ ht, add_mul, inv_mul_cancel₀ ht.ne']
          linarith [Int.floor_le (ρa * Real.sqrt t * x)]
        have h_upper : Tendsto (fun t : ℝ ↦ x + (ρa * Real.sqrt t)⁻¹) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hR_top)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper h_lo h_hi
      exact hψ_cont.continuousAt.tendsto.comp harg_lim
  rw [quenchedScaledCGF_apply, ← hψ_integral]
  exact hlim.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Conditional log-moment generating function
$\log \langle e^{\lambda Q_t} \mid \rho_0 \rangle =
\int_{-\infty}^0 \rho_0(y) \log\bigl(1 + (e^\lambda - 1) g(y / \sqrt{t})\bigr)\,\mathrm{d}y$
associated with an arbitrary fixed initial density profile $\rho_0$ on $(-\infty, 0]$. -/
def quenchedProfileLogMGF (ρ₀ : ℝ → ℝ) (lam t : ℝ) : ℝ :=
  ∫ y in Set.Iic (0 : ℝ),
    ρ₀ y * Real.log (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t))

/-- Definitional function equality for `quenchedProfileLogMGF`. -/
theorem quenchedProfileLogMGF_def :
    quenchedProfileLogMGF = fun (ρ₀ : ℝ → ℝ) (lam t : ℝ) ↦
      ∫ y in Set.Iic (0 : ℝ),
        ρ₀ y * Real.log (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t)) := rfl

@[simp, grind =]
theorem quenchedProfileLogMGF_apply (ρ₀ : ℝ → ℝ) (lam t : ℝ) :
    quenchedProfileLogMGF ρ₀ lam t =
      ∫ y in Set.Iic (0 : ℝ),
        ρ₀ y * Real.log (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t)) := rfl

/-- For a constant initial profile $\rho_0 \equiv \rho_a$ on $(-\infty, 0]$ and $0 < t$,
`quenchedProfileLogMGF (fun _ ↦ ρa) lam t = √t * quenchedScaledCGF ρa lam`. -/
theorem quenchedProfileLogMGF_const (ρa lam : ℝ) {t : ℝ} (ht : 0 < t) :
    quenchedProfileLogMGF (fun _ ↦ ρa) lam t = Real.sqrt t * quenchedScaledCGF ρa lam := by
  let F : ℝ → ℝ := fun u ↦ Real.log (1 + (Real.exp lam - 1) * crossingKernel u)
  have hs : 0 < (Real.sqrt t)⁻¹ := by positivity
  have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun w : ℝ ↦ F ((Real.sqrt t)⁻¹ * w))
  rw [neg_zero] at h1
  have h2 : ∫ y in Set.Iic (0 : ℝ), F ((Real.sqrt t)⁻¹ * y) =
      ∫ w in Set.Ioi (0 : ℝ), F (-((Real.sqrt t)⁻¹ * w)) := by
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by rw [mul_neg]
  have hscale : ∫ y in Set.Iic (0 : ℝ), F ((Real.sqrt t)⁻¹ * y) =
      Real.sqrt t * ∫ u in Set.Iic (0 : ℝ), F u := by
    rw [h2, integral_comp_mul_left_Ioi (fun z : ℝ ↦ F (-z)) 0 hs, mul_zero, inv_inv, smul_eq_mul]
    congr 1
    simp
  rw [quenchedProfileLogMGF_apply, quenchedScaledCGF_apply]
  simp_rw [div_eq_inv_mul]
  rw [integral_const_mul]
  change ρa * ∫ y in Set.Iic (0 : ℝ), F ((Real.sqrt t)⁻¹ * y) =
    Real.sqrt t * (ρa * ∫ u in Set.Iic 0, F u)
  rw [hscale]
  ring

end

end Papers.arxiv_2505_15618
