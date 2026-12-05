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
public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2507_23467.Defs
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.GeneralizedGamma.Relations

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Generalized Gamma Multiplicative Self-Decomposition, Mellin Inversion Criterion, and Erratum

Formalizes Sections 5 and 6 of Erraoui and da Silva (`arXiv:2507.23467v2`) on the canonical Stacy
generalized gamma carriers `TauCeti.Probability.generalizedGammaPDFReal` and
`TauCeti.Probability.generalizedGammaMeasure`, together with a compiling counterexample to the
uninverted exponent in the Section 2 subordination formula under standard Lean axioms:

1. **Generalized gamma distribution and Mellin transform** (`\eqref{GG}`): `genGammaPDFReal`
   (unified as an `abbrev` on `TauCeti.Probability.generalizedGammaPDFReal`), `genGammaMeasure`
   (defined directly on `TauCeti.Probability.generalizedGammaMeasure`),
   `genGammaPDFReal_eq_tauCeti`, `genGammaMeasure_eq_withDensity`, special-case bridges
   `genGammaMeasure_one_sub_one` and `genGammaMeasure_one_zero_one` to
   `ProbabilityTheory.gammaMeasure`, `genGammaMeasure_weibull` to
   `TauCeti.Probability.weibullMeasure`, `genGammaMeasure_chi` to
   `TauCeti.Probability.chiMeasure`, `genGammaMeasure_chiSquared` to
   `TauCeti.Probability.chiSquaredMeasure`, and `genGammaMeasure_rayleigh` to
   `ProbabilityTheory.rayleighMeasure`, Mellin transform `hasMellin_genGammaPDFReal` and
   `mellin_genGammaPDFReal` on $\mathrm{Re}(z) > -a$, probability normalization
   `integral_genGammaPDFReal` and `isProbabilityMeasure_genGammaMeasure`, and strip Mellin
   integrability `isMellinStripIntegrable_genGammaPDFReal`.
2. **Fox $H_{1,1}^{1,0}$ residual density and Wright/Mittag-Leffler identities**
   (`\eqref{eq:self-decom-GG}`): `ggResidualPDFReal`, `ggResidualMeasure`, Wright reduction
   `ggResidualPDFReal_eq_wright`, unilateral Laplace transform `integral_exp_neg_mul_wright_gg`,
   Schneider complete monotonicity `completelyMonotoneOn_mittagLeffler_gg`, strict positivity
   `ggResidualPDFReal_pos`, Mellin transform `hasMellin_ggResidualPDFReal` and
   `mellin_ggResidualPDFReal`, and probability normalization
   `isProbabilityMeasure_ggResidualMeasure`.
3. **Multiplicative self-decomposition and characterization of generalized gamma laws**
   (Theorem `thm:decomposition-GG` and Proposition `prop:characterization-GG`):
   `genGammaMeasure_selfDecomp_step`, `identDistrib_genGamma_rpow_mul`,
   `isMulSelfDecomposableLaw_genGammaMeasure`, `hasLaw_genGammaMeasure_of_selfDecomp`,
   `identDistrib_genGammaMeasure_of_selfDecomp`, their explicit
   `TauCeti.Probability.generalizedGammaMeasure` forms
   `generalizedGammaMeasure_selfDecomp_step`, `identDistrib_generalizedGammaMeasure_rpow_mul`,
   `isMulSelfDecomposableLaw_generalizedGammaMeasure`, and
   `hasLaw_generalizedGammaMeasure_of_selfDecomp`, and the joint non-vacuity witness
   `nonvacuity_hasLaw_genGammaMeasure_of_selfDecomp`.
4. **General Mellin inversion characterization criterion** (Section 6, Zamanian Theorem 4.3.6):
   continuity, Mellin inversion, and contour-abscissa independence in
   `mellinInv_of_analyticOn_strip_quadratic_decay`.
5. **Section 2 subordination erratum counterexample**: `integral_subordination_erratum_double`
   and `mainardi_subordination_erratum_counterexample`.

## Main declarations

* `Papers.«arxiv-2507.23467».genGammaPDFReal`, `Papers.«arxiv-2507.23467».genGammaMeasure`,
  `Papers.«arxiv-2507.23467».genGammaPDFReal_eq_tauCeti`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_eq_withDensity`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_one_sub_one`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_one_zero_one`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_weibull`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_chi`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_chiSquared`,
  `Papers.«arxiv-2507.23467».genGammaMeasure_rayleigh`,
  `Papers.«arxiv-2507.23467».hasMellin_genGammaPDFReal`,
  `Papers.«arxiv-2507.23467».mellin_genGammaPDFReal`,
  `Papers.«arxiv-2507.23467».isProbabilityMeasure_genGammaMeasure`,
  `Papers.«arxiv-2507.23467».isMellinStripIntegrable_genGammaPDFReal`
* `Papers.«arxiv-2507.23467».ggResidualPDFReal`, `Papers.«arxiv-2507.23467».ggResidualMeasure`,
  `Papers.«arxiv-2507.23467».ggResidualPDFReal_eq_wright`,
  `Papers.«arxiv-2507.23467».integral_exp_neg_mul_wright_gg`,
  `Papers.«arxiv-2507.23467».completelyMonotoneOn_mittagLeffler_gg`,
  `Papers.«arxiv-2507.23467».ggResidualPDFReal_pos`,
  `Papers.«arxiv-2507.23467».hasMellin_ggResidualPDFReal`,
  `Papers.«arxiv-2507.23467».mellin_ggResidualPDFReal`,
  `Papers.«arxiv-2507.23467».isProbabilityMeasure_ggResidualMeasure`
* `Papers.«arxiv-2507.23467».genGammaMeasure_selfDecomp_step`,
  `Papers.«arxiv-2507.23467».identDistrib_genGamma_rpow_mul`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_genGammaMeasure`,
  `Papers.«arxiv-2507.23467».hasLaw_genGammaMeasure_of_selfDecomp`,
  `Papers.«arxiv-2507.23467».identDistrib_genGammaMeasure_of_selfDecomp`,
  `Papers.«arxiv-2507.23467».generalizedGammaMeasure_selfDecomp_step`,
  `Papers.«arxiv-2507.23467».identDistrib_generalizedGammaMeasure_rpow_mul`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_generalizedGammaMeasure`,
  `Papers.«arxiv-2507.23467».hasLaw_generalizedGammaMeasure_of_selfDecomp`,
  `Papers.«arxiv-2507.23467».nonvacuity_hasLaw_genGammaMeasure_of_selfDecomp`
* `Papers.«arxiv-2507.23467».mellinInv_of_analyticOn_strip_quadratic_decay`
* `Papers.«arxiv-2507.23467».integral_subordination_erratum_double`,
  `Papers.«arxiv-2507.23467».mainardi_subordination_erratum_counterexample`

## Source correspondence

* Section 5 (`\eqref{GG}`, special cases at lines 497–498): `genGammaPDFReal`,
  `genGammaMeasure`, `genGammaPDFReal_eq_tauCeti`, `genGammaMeasure_eq_withDensity`,
  `genGammaMeasure_one_sub_one`, `genGammaMeasure_one_zero_one`, `genGammaMeasure_weibull`,
  `genGammaMeasure_chi`, `genGammaMeasure_chiSquared`, `genGammaMeasure_rayleigh`,
  `hasMellin_genGammaPDFReal`, `mellin_genGammaPDFReal`,
  `integral_genGammaPDFReal`, `isProbabilityMeasure_genGammaMeasure`,
  `isMellinStripIntegrable_genGammaPDFReal`.
* Section 5 (`\eqref{eq:self-decom-GG}`): `ggResidualPDFReal`, `ggResidualMeasure`,
  `ggResidualPDFReal_eq_wright`, `integral_exp_neg_mul_wright_gg`,
  `completelyMonotoneOn_mittagLeffler_gg`, `ggResidualPDFReal_pos`, `hasMellin_ggResidualPDFReal`,
  `mellin_ggResidualPDFReal`, `integral_ggResidualPDFReal`,
  `isProbabilityMeasure_ggResidualMeasure`, `isMellinStripIntegrable_ggResidualPDFReal`.
* Section 5 (Theorem `thm:decomposition-GG`, `\eqref{eq:GG-decomposition}`):
  `genGammaMeasure_selfDecomp_step`, `identDistrib_genGamma_rpow_mul`,
  `isMulSelfDecomposableLaw_genGammaMeasure`, `generalizedGammaMeasure_selfDecomp_step`,
  `identDistrib_generalizedGammaMeasure_rpow_mul`,
  `isMulSelfDecomposableLaw_generalizedGammaMeasure`.
* Section 5 (Proposition `prop:characterization-GG`): `hasLaw_genGammaMeasure_of_selfDecomp`,
  `identDistrib_genGammaMeasure_of_selfDecomp`, `hasLaw_generalizedGammaMeasure_of_selfDecomp`,
  `nonvacuity_hasLaw_genGammaMeasure_of_selfDecomp`.
* Section 6 (Zamanian Theorem 4.3.6, lines 572–583):
  `mellinInv_of_analyticOn_strip_quadratic_decay`.
* Section 2 (subordination formula): `integral_subordination_erratum_double`,
  `mainardi_subordination_erratum_counterexample`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2507_23467

/-! ### 1. Generalized Gamma Distribution and Mellin Transform -/

/-- Probability density function of the generalized gamma distribution $\mathrm{GG}(k, a, b)$ on
$(0, \infty)$ (`\eqref{GG}`), realized directly on
`TauCeti.Probability.generalizedGammaPDFReal ((a + 1) / b) b (k ^ (-b⁻¹))`. -/
public abbrev genGammaPDFReal (k a b t : ℝ) : ℝ :=
  TauCeti.Probability.generalizedGammaPDFReal ((a + 1) / b) b (k ^ (-b⁻¹)) t

/-- Definitional identification of `genGammaPDFReal k a b` with
`TauCeti.Probability.generalizedGammaPDFReal ((a + 1) / b) b (k ^ (-b⁻¹))`. -/
theorem genGammaPDFReal_eq_tauCeti (k a b t : ℝ) :
    genGammaPDFReal k a b t =
      TauCeti.Probability.generalizedGammaPDFReal ((a + 1) / b) b (k ^ (-b⁻¹)) t := rfl

/-- Positive-support formula for `genGammaPDFReal k a b t` (`\eqref{GG}`) for `0 < k`, `0 < b`,
`-1 < a`, and `0 < t`. -/
theorem genGammaPDFReal_of_pos {k a b t : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (ht : 0 < t) :
    genGammaPDFReal k a b t =
      (b * k ^ ((a + 1) / b) / Real.Gamma ((a + 1) / b)) * t ^ a * Real.exp (-k * t ^ b) := by
  have hp : 0 < (a + 1) / b := div_pos (by linarith) hb
  have hs : 0 < k ^ (-b⁻¹) := Real.rpow_pos_of_pos hk _
  have hsinv : (k ^ (-b⁻¹))⁻¹ = k ^ b⁻¹ := by
    rw [Real.rpow_neg hk.le, inv_inv]
  have hsb : (k ^ b⁻¹) ^ b = k := by
    rw [← Real.rpow_mul hk.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have hexp_eq : -((t / k ^ (-b⁻¹)) ^ b) = -k * t ^ b := by
    rw [div_eq_mul_inv, hsinv, Real.mul_rpow ht.le (Real.rpow_nonneg hk.le _), hsb]
    ring
  have hpow_a : (t / k ^ (-b⁻¹)) ^ (((a + 1) / b) * b - 1) = t ^ a * k ^ (b⁻¹ * a) := by
    have ha_eq : ((a + 1) / b) * b - 1 = a := by field_simp [hb.ne']; ring
    rw [ha_eq, div_eq_mul_inv, hsinv, Real.mul_rpow ht.le (Real.rpow_nonneg hk.le _),
      ← Real.rpow_mul hk.le]
  have hk_pow : k ^ b⁻¹ * k ^ (b⁻¹ * a) = k ^ ((a + 1) / b) := by
    rw [← Real.rpow_add hk]
    congr 1; field_simp [hb.ne']; ring
  rw [genGammaPDFReal, TauCeti.Probability.generalizedGammaPDFReal_of_pos hp hb.ne' hs ht,
    abs_of_pos hb, hpow_a, hexp_eq, div_eq_mul_inv b, mul_inv, hsinv]
  calc b * (k ^ b⁻¹ * (Real.Gamma ((a + 1) / b))⁻¹) * (t ^ a * k ^ (b⁻¹ * a)) *
        Real.exp (-k * t ^ b)
      = b * (k ^ b⁻¹ * k ^ (b⁻¹ * a)) / Real.Gamma ((a + 1) / b) * t ^ a *
          Real.exp (-k * t ^ b) := by rw [div_eq_mul_inv]; ring
    _ = (b * k ^ ((a + 1) / b) / Real.Gamma ((a + 1) / b)) * t ^ a * Real.exp (-k * t ^ b) := by
        rw [hk_pow]

/-- `genGammaPDFReal k a b t` vanishes for `t ≤ 0`. -/
theorem genGammaPDFReal_of_nonpos (k a b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    genGammaPDFReal k a b t = 0 :=
  TauCeti.Probability.generalizedGammaPDFReal_of_nonpos ht

/-- Strict positivity of `genGammaPDFReal k a b t` for `0 < k`, `0 < b`, `-1 < a`, and `0 < t`. -/
theorem genGammaPDFReal_pos {k a b t : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a) (ht : 0 < t) :
    0 < genGammaPDFReal k a b t := by
  rw [genGammaPDFReal_of_pos hk hb ha ht]
  have hΓ : 0 < Real.Gamma ((a + 1) / b) := Real.Gamma_pos_of_pos (div_pos (by linarith) hb)
  positivity

/-- Nonnegativity of `genGammaPDFReal k a b t` for all `k, a, b, t : ℝ`. -/
theorem genGammaPDFReal_nonneg (k a b t : ℝ) : 0 ≤ genGammaPDFReal k a b t :=
  TauCeti.Probability.generalizedGammaPDFReal_nonneg _ _ _ _

/-- Borel measurability of `genGammaPDFReal k a b`. -/
@[fun_prop] theorem measurable_genGammaPDFReal (k a b : ℝ) :
    Measurable (genGammaPDFReal k a b) :=
  TauCeti.Probability.measurable_generalizedGammaPDFReal _ _ _

/-- Generalized gamma probability measure on `ℝ` (`\eqref{GG}`), realized directly on the
canonical Stacy generalized gamma distribution
`TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))`. -/
abbrev genGammaMeasure (k a b : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))

/-- Density representation of `genGammaMeasure k a b` in terms of `genGammaPDFReal k a b`. -/
theorem genGammaMeasure_eq_withDensity (k a b : ℝ) :
    genGammaMeasure k a b =
      volume.withDensity (fun t ↦ ENNReal.ofReal (genGammaPDFReal k a b t)) := by
  rw [genGammaMeasure, TauCeti.Probability.generalizedGammaMeasure_eq_withDensity]
  exact congrArg volume.withDensity
    (funext fun t ↦ TauCeti.Probability.generalizedGammaPDF_eq_ofReal _ _ _ t)

/-- `genGammaMeasure k a b` assigns zero mass to `(-∞, 0]`. -/
theorem genGammaMeasure_Iic_zero (k a b : ℝ) : genGammaMeasure k a b (Iic 0) = 0 := by
  have hae := TauCeti.Probability.ae_pos_generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))
  rw [ae_iff] at hae
  exact measure_mono_null (fun x (hx : x ≤ 0) ↦ not_lt.mpr hx) hae

/-- Special case `(k, a, b) = (1, r - 1, 1)` (`r > 0`) recovers the standard gamma distribution
`ProbabilityTheory.gammaMeasure r 1`. -/
theorem genGammaMeasure_one_sub_one {r : ℝ} (hr : 0 < r) :
    genGammaMeasure 1 (r - 1) 1 = gammaMeasure r 1 := by
  have h1 : (r - 1 + 1) / (1 : ℝ) = r := by ring
  have h2 : (1 : ℝ) ^ (-(1 : ℝ)⁻¹) = 1 := Real.one_rpow _
  rw [genGammaMeasure, h1, h2, TauCeti.Probability.generalizedGammaMeasure_one hr zero_lt_one,
    inv_one]

/-- Special case `(k, a, b) = (1, 0, 1)` recovers the unit exponential distribution
`ProbabilityTheory.gammaMeasure 1 1`. -/
theorem genGammaMeasure_one_zero_one : genGammaMeasure 1 0 1 = gammaMeasure 1 1 := by
  simp

/-- Special case `(k, a, b) = (k, b - 1, b)` (`b > 0`) recovers the Weibull distribution
`TauCeti.Probability.weibullMeasure b (k ^ (-b⁻¹))`. -/
theorem genGammaMeasure_weibull {k b : ℝ} (hb : 0 < b) :
    genGammaMeasure k (b - 1) b = TauCeti.Probability.weibullMeasure b (k ^ (-b⁻¹)) := by
  have h1 : (b - 1 + 1) / b = 1 := by field_simp [hb.ne']; ring
  rw [genGammaMeasure, h1,
    TauCeti.Probability.generalizedGammaMeasure_one_shape_eq_weibullMeasure hb]

/-- Special case `(k, a, b) = (2⁻¹ * s ^ (-2 : ℝ), k - 1, 2)` (`k > 0`, `s > 0`) recovers the
chi distribution `TauCeti.Probability.chiMeasure k s`. -/
theorem genGammaMeasure_chi {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    TauCeti.Probability.chiMeasure k s = genGammaMeasure (2⁻¹ * s ^ (-2 : ℝ)) (k - 1) 2 := by
  have h1 : (k - 1 + 1) / (2 : ℝ) = k / 2 := by ring
  have h2 : (2⁻¹ * s ^ (-2 : ℝ)) ^ (-(2 : ℝ)⁻¹) = √2 * s := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le _),
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_mul hs.le, show (-2 : ℝ) * -(2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one,
      Real.sqrt_eq_rpow, one_div]
  rw [TauCeti.Probability.chiMeasure_eq_generalizedGammaMeasure hk, genGammaMeasure, h1, h2]

/-- Special case `(k, a, b) = (1 / 2, k / 2 - 1, 1)` (`k > 0`) recovers the chi-squared
distribution `TauCeti.Probability.chiSquaredMeasure k`. -/
theorem genGammaMeasure_chiSquared {k : ℝ} (hk : 0 < k) :
    TauCeti.Probability.chiSquaredMeasure k = genGammaMeasure (1 / 2) (k / 2 - 1) 1 := by
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk, genGammaMeasure]
  have h1 : (k / 2 - 1 + 1) / (1 : ℝ) = k / 2 := by ring
  have h2 : (1 / 2 : ℝ) ^ (-(1 : ℝ)⁻¹) = 2 := by norm_num
  rw [h1, h2, TauCeti.Probability.generalizedGammaMeasure_one (half_pos hk) two_pos]
  norm_num

/-- Special case `(k, a, b) = ((2 * σ ^ 2)⁻¹, 1, 2)` (`σ > 0`) recovers the Rayleigh
distribution `ProbabilityTheory.rayleighMeasure σ`. -/
theorem genGammaMeasure_rayleigh {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.rayleighMeasure σ = genGammaMeasure ((2 * σ ^ 2)⁻¹) 1 2 := by
  rw [ProbabilityTheory.rayleighMeasure_eq_chiMeasure hσ, genGammaMeasure_chi two_pos hσ]
  congr 1
  · rw [mul_inv, Real.rpow_neg hσ.le, Real.rpow_two]
  · norm_num

private lemma hasMellin_exp_neg {w : ℂ} (hw : 0 < w.re) :
    HasMellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) w (Complex.Gamma w) := by
  refine ⟨?_, ?_⟩
  · refine (Complex.GammaIntegral_convergent hw).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, Complex.ofReal_exp, mul_comm]
  · rw [Complex.Gamma_eq_integral hw, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [smul_eq_mul, Complex.ofReal_exp, mul_comm]

/-- **Complex Mellin transform of `genGammaPDFReal`**: for `0 < k`, `0 < b`, `-1 < a`, and
`-a < z.re`, `genGammaPDFReal k a b` is Mellin convergent at `z` with Mellin transform
`(k : ℂ) ^ (-(z - 1) / (b : ℂ)) * Complex.Gamma ((z + a) / b) / Complex.Gamma ((a + 1) / b)`. -/
theorem hasMellin_genGammaPDFReal {k a b : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a) {z : ℂ}
    (hz : -a < z.re) :
    HasMellin (fun t : ℝ ↦ (genGammaPDFReal k a b t : ℂ)) z
      ((k : ℂ) ^ (-(z - 1) / (b : ℂ)) * Complex.Gamma (((z + (a : ℂ)) / (b : ℂ))) /
        Complex.Gamma (((((a + 1) / b : ℝ) : ℂ)))) := by
  let C : ℝ := b * k ^ ((a + 1) / b) / Real.Gamma ((a + 1) / b)
  let w : ℂ := (z + (a : ℂ)) / (b : ℂ)
  have hw_re : 0 < w.re := by
    have hre : w.re = (z.re + a) / b := by simp [w, Complex.div_ofReal_re]
    rw [hre]; exact div_pos (by linarith) hb
  have hm_exp := hasMellin_exp_neg hw_re
  have hm_mul : HasMellin (fun y : ℝ ↦ (Real.exp (-(k * y)) : ℂ)) w
      ((k : ℂ) ^ (-w) * Complex.Gamma w) := by
    have hconv : MellinConvergent (fun y : ℝ ↦ (Real.exp (-(k * y)) : ℂ)) w :=
      (MellinConvergent.comp_mul_left (f := fun u : ℝ ↦ (Real.exp (-u) : ℂ)) hk).mpr hm_exp.1
    refine ⟨hconv, ?_⟩
    rw [mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) w hk, hm_exp.2, smul_eq_mul]
  have hw_div : (z + (a : ℂ)) / ((b : ℝ) : ℂ) = w := rfl
  have hm_rpow : HasMellin (fun t : ℝ ↦ (Real.exp (-k * t ^ b) : ℂ)) (z + (a : ℂ))
      (((b : ℝ) : ℂ)⁻¹ * ((k : ℂ) ^ (-w) * Complex.Gamma w)) := by
    have h1 : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(k * t ^ b)) : ℂ)) (z + (a : ℂ)) := by
      rw [MellinConvergent.comp_rpow (f := fun y : ℝ ↦ (Real.exp (-(k * y)) : ℂ)) hb.ne', hw_div]
      exact hm_mul.1
    refine ⟨h1.congr_fun (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi, ?_⟩
    have h2 : mellin (fun t : ℝ ↦ (Real.exp (-k * t ^ b) : ℂ)) (z + (a : ℂ)) =
        mellin (fun t : ℝ ↦ (Real.exp (-(k * t ^ b)) : ℂ)) (z + (a : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only; rw [neg_mul]
    rw [h2, mellin_comp_rpow (fun y : ℝ ↦ (Real.exp (-(k * y)) : ℂ)) (z + (a : ℂ)) b, hw_div,
      hm_mul.2, abs_of_pos hb, Complex.real_smul, Complex.ofReal_inv]
  have hm_cpow : HasMellin (fun t : ℝ ↦ (t : ℂ) ^ (a : ℂ) • (Real.exp (-k * t ^ b) : ℂ)) z
      (((b : ℝ) : ℂ)⁻¹ * ((k : ℂ) ^ (-w) * Complex.Gamma w)) :=
    ⟨MellinConvergent.cpow_smul.mpr hm_rpow.1,
      by rw [mellin_cpow_smul, hm_rpow.2]⟩
  have hm_const := hasMellin_const_smul hm_cpow.1 (C : ℂ)
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ((C : ℂ) •
      ((t : ℂ) ^ (a : ℂ) • (Real.exp (-k * t ^ b) : ℂ))))
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (genGammaPDFReal k a b t : ℂ)) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    dsimp only
    rw [genGammaPDFReal_of_pos hk hb ha ht0, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht0.le]
    ring
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpow_eq : (k : ℂ) ^ (((a + 1) / b : ℝ) : ℂ) * (k : ℂ) ^ (-w) =
      (k : ℂ) ^ (-(z - 1) / (b : ℂ)) := by
    rw [← Complex.cpow_add _ _ hkc]
    congr 1; dsimp [w]; push_cast; field_simp [hbc]; ring
  refine ⟨hm_const.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr.symm, ← mellin, hm_const.2,
    hm_cpow.2, smul_eq_mul]
  dsimp only [C]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hk.le, ← Complex.Gamma_ofReal]
  calc (((b : ℝ) : ℂ) * (k : ℂ) ^ (((a + 1) / b : ℝ) : ℂ) /
          Complex.Gamma ((((a + 1) / b : ℝ) : ℂ))) *
        (((b : ℝ) : ℂ)⁻¹ * ((k : ℂ) ^ (-w) * Complex.Gamma w))
      = (((b : ℝ) : ℂ) * ((b : ℝ) : ℂ)⁻¹) *
          ((k : ℂ) ^ (((a + 1) / b : ℝ) : ℂ) * (k : ℂ) ^ (-w)) *
          Complex.Gamma w / Complex.Gamma ((((a + 1) / b : ℝ) : ℂ)) := by ring
    _ = (k : ℂ) ^ (-(z - 1) / (b : ℂ)) * Complex.Gamma (((z + (a : ℂ)) / (b : ℂ))) /
          Complex.Gamma ((((a + 1) / b : ℝ) : ℂ)) := by
        rw [mul_inv_cancel₀ hbc, one_mul]; rw [hpow_eq]

/-- Mellin transform formula for `genGammaPDFReal` on `-a < z.re`. -/
theorem mellin_genGammaPDFReal {k a b : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a) {z : ℂ}
    (hz : -a < z.re) :
    mellin (fun t : ℝ ↦ (genGammaPDFReal k a b t : ℂ)) z =
      (k : ℂ) ^ (-(z - 1) / (b : ℂ)) * Complex.Gamma (((z + (a : ℂ)) / (b : ℂ))) /
        Complex.Gamma (((((a + 1) / b : ℝ) : ℂ))) :=
  (hasMellin_genGammaPDFReal hk hb ha hz).2

/-- Probability normalization `∫ t in Ioi 0, genGammaPDFReal k a b t = 1` for `0 < k`, `0 < b`,
`-1 < a`. -/
theorem integral_genGammaPDFReal {k a b : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a) :
    (∫ t in Ioi (0 : ℝ), genGammaPDFReal k a b t) = 1 := by
  have hm := mellin_genGammaPDFReal hk hb ha (z := 1) (by simp; linarith)
  have h1 : (k : ℂ) ^ (-((1 : ℂ) - 1) / (b : ℂ)) *
      Complex.Gamma ((((1 : ℂ) + (a : ℂ)) / (b : ℂ))) /
      Complex.Gamma ((((a + 1) / b : ℝ) : ℂ)) = 1 := by
    have hΓ_ne : Complex.Gamma ((((a + 1) / b : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
      exact (Real.Gamma_pos_of_pos (div_pos (by linarith) hb)).ne'
    have harg : ((1 : ℂ) + (a : ℂ)) / (b : ℂ) = (((a + 1) / b : ℝ) : ℂ) := by
      push_cast; ring
    rw [sub_self, neg_zero, zero_div, Complex.cpow_zero, one_mul, harg, div_self hΓ_ne]
  rw [h1, mellin] at hm
  have hint : ((∫ t in Ioi (0 : ℝ), genGammaPDFReal k a b t : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), (genGammaPDFReal k a b t : ℂ) := integral_ofReal.symm
  have hcongr : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • (genGammaPDFReal k a b t : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), genGammaPDFReal k a b t : ℝ) : ℂ) := by
    rw [hint]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, ← Complex.ofReal_one] at hm
  exact Complex.ofReal_injective hm

/-- `genGammaMeasure k a b` is a probability measure on `ℝ` for `0 < k`, `0 < b`, `-1 < a`. -/
theorem isProbabilityMeasure_genGammaMeasure {k a b : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a) :
    IsProbabilityMeasure (genGammaMeasure k a b) :=
  TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure
    (div_pos (by linarith) hb) hb.ne' (Real.rpow_pos_of_pos hk _)

/-- Strip Mellin integrability of `genGammaPDFReal k a b` on `(-a, c)` for any `c : ℝ`. -/
theorem isMellinStripIntegrable_genGammaPDFReal {k a b c : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) : IsMellinStripIntegrable (-a) c (genGammaPDFReal k a b) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  exact fun _ haz _ ↦ (hasMellin_genGammaPDFReal hk hb ha haz).1

/-! ### 2. Generalized Gamma Fox $H_{1,1}^{1,0}$ Residual Density and Laplace/Mellin Identities -/

/-- Residual Fox $H_{1,1}^{1,0}$ probability density function for the multiplicative
self-decomposition of $\mathrm{GG}(k, a, b)$ (`\eqref{eq:self-decom-GG}`):
$\rho_{X_\alpha}(t) = k^{(1-\alpha)/b} H_{1,1}^{1,0}(k^{(1-\alpha)/b} t \mid
((a+1-\alpha)/b, \alpha/b); (a/b, 1/b))$ for $t > 0$, and $0$ otherwise. -/
def ggResidualPDFReal (k a b α t : ℝ) : ℝ :=
  if 0 < t then
    k ^ ((1 - α) / b) *
      Real.foxH1110 ((a + 1 - α) / b) (α / b) (a / b) (1 / b) (k ^ ((1 - α) / b) * t)
  else 0
theorem ggResidualPDFReal_def (k a b α t : ℝ) :
    ggResidualPDFReal k a b α t = if 0 < t then
      k ^ ((1 - α) / b) *
        Real.foxH1110 ((a + 1 - α) / b) (α / b) (a / b) (1 / b) (k ^ ((1 - α) / b) * t)
    else 0 := rfl
@[simp, grind =] theorem ggResidualPDFReal_of_pos {k a b α t : ℝ} (ht : 0 < t) :
    ggResidualPDFReal k a b α t =
      k ^ ((1 - α) / b) *
        Real.foxH1110 ((a + 1 - α) / b) (α / b) (a / b) (1 / b) (k ^ ((1 - α) / b) * t) := by
  simp [ggResidualPDFReal, ht]
@[simp, grind =] theorem ggResidualPDFReal_of_nonpos (k a b α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    ggResidualPDFReal k a b α t = 0 := by simp [ggResidualPDFReal, not_lt.mpr ht]

/-- Borel measurability of `ggResidualPDFReal k a b α`. -/
@[fun_prop] theorem measurable_ggResidualPDFReal (k a b α : ℝ) :
    Measurable (ggResidualPDFReal k a b α) := by
  have heq : ggResidualPDFReal k a b α = (Ioi (0 : ℝ)).indicator (fun t ↦
      k ^ ((1 - α) / b) *
        Real.foxH1110 ((a + 1 - α) / b) (α / b) (a / b) (1 / b) (k ^ ((1 - α) / b) * t)) := by
    ext t; by_cases ht : 0 < t
    · simp [ht]
    · simp [ggResidualPDFReal_of_nonpos k a b α (not_lt.mp ht), ht]
  rw [heq]
  exact (measurable_const.mul ((Real.measurable_foxH1110 _ _ _ _).comp
    (measurable_const.mul measurable_id))).indicator measurableSet_Ioi

/-- Residual probability measure on `ℝ` with density `ggResidualPDFReal k a b α`. -/
def ggResidualMeasure (k a b α : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (ggResidualPDFReal k a b α t))
theorem ggResidualMeasure_def (k a b α : ℝ) :
    ggResidualMeasure k a b α =
      volume.withDensity (fun t ↦ ENNReal.ofReal (ggResidualPDFReal k a b α t)) := rfl

/-- `ggResidualMeasure k a b α` assigns zero mass to `(-∞, 0]`. -/
theorem ggResidualMeasure_Iic_zero (k a b α : ℝ) : ggResidualMeasure k a b α (Iic 0) = 0 := by
  rw [ggResidualMeasure_def, withDensity_apply _ measurableSet_Iic]
  have h0 : EqOn (fun t : ℝ ↦ ENNReal.ofReal (ggResidualPDFReal k a b α t)) 0 (Iic (0 : ℝ)) :=
    fun t (ht : t ≤ 0) ↦ by simp [ggResidualPDFReal_of_nonpos k a b α ht]
  rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp

/-- Wright-function representation of `ggResidualPDFReal` (`lines 527–530`): for `0 < k`, `0 < b`,
`0 < α < 1`, and `0 < t`,
$\rho_{X_\alpha}(t) = b k^{(1-\alpha)(a+1)/b} t^a
W_{-\alpha, (a+1)(1-\alpha)/b}(-k^{1-\alpha} t^b)$. -/
theorem ggResidualPDFReal_eq_wright {k a b α t : ℝ} (hk : 0 < k) (hb : 0 < b) (hα0 : 0 < α)
    (hα1 : α < 1) (ht : 0 < t) :
    ggResidualPDFReal k a b α t =
      b * k ^ ((1 - α) * (a + 1) / b) * t ^ a *
        Real.wright (-α) ((a + 1) * (1 - α) / b) (-k ^ (1 - α) * t ^ b) := by
  let c : ℝ := k ^ ((1 - α) / b)
  have hc : 0 < c := Real.rpow_pos_of_pos hk _
  rw [ggResidualPDFReal_of_pos ht,
    Real.foxH1110_inv_lower hα0 hα1 hb a (c * t) (mul_pos hc ht)]
  have hct_a : (c * t) ^ a = k ^ (((1 - α) / b) * a) * t ^ a := by
    rw [Real.mul_rpow hc.le ht.le, ← Real.rpow_mul hk.le]
  have hct_b : -(c * t) ^ b = -k ^ (1 - α) * t ^ b := by
    rw [Real.mul_rpow hc.le ht.le, ← Real.rpow_mul hk.le, div_mul_cancel₀ _ hb.ne', neg_mul]
  have hk_pow : c * k ^ (((1 - α) / b) * a) = k ^ ((1 - α) * (a + 1) / b) := by
    dsimp only [c]; rw [← Real.rpow_add hk]; congr 1; ring
  rw [hct_a, hct_b]
  calc c * (b * (k ^ (((1 - α) / b) * a) * t ^ a) *
          Real.wright (-α) ((a + 1) * (1 - α) / b) (-k ^ (1 - α) * t ^ b))
      = b * (c * k ^ (((1 - α) / b) * a)) * t ^ a *
          Real.wright (-α) ((a + 1) * (1 - α) / b) (-k ^ (1 - α) * t ^ b) := by ring
    _ = b * k ^ ((1 - α) * (a + 1) / b) * t ^ a *
          Real.wright (-α) ((a + 1) * (1 - α) / b) (-k ^ (1 - α) * t ^ b) := by rw [hk_pow]

private lemma wright_neg_eq_wrightSubordKernel {α μ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hx : 0 < x) :
    Real.wright (-α) μ (-x) = Real.wrightSubordKernel α μ x := by
  have hm_h := Real.hasMellin_foxH1110 (a₁ := μ) (A₁ := α) (b₁ := 0) (B₁ := 1) hα0 hα1 (z := 1)
    (by simp)
  have hm_w := Real.hasMellin_wrightSubordKernel hα0 hα1 hμ (z := 1) (by simp)
  have heq_Ioi := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hm_h.1 hm_w.1
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_foxH1110 hα0 hα1))
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_wrightSubordKernel α μ))
    fun y ↦ by
      have hz : 0 < ((1 : ℝ) + (y : ℂ) * Complex.I).re := by simp
      have hz_fox : -(0 : ℝ) / 1 < ((1 : ℝ) + (y : ℂ) * Complex.I).re := by simp
      rw [(Real.hasMellin_foxH1110 (a₁ := μ) (A₁ := α) (b₁ := 0) (B₁ := 1) hα0 hα1 hz_fox).2,
        (Real.hasMellin_wrightSubordKernel hα0 hα1 hμ hz).2]
      simp only [Complex.ofReal_one, Complex.foxHKernel_apply, Complex.ofReal_zero, one_mul,
        zero_add]
      rw [add_comm (μ : ℂ)]
  have hfox := Real.foxH1110_eq_wright (a₁ := μ) (A₁ := α) (b₁ := 0) (B₁ := 1) hα0 hα1 hx
  simp only [inv_one, one_mul, Real.rpow_zero, Real.rpow_one, div_one] at hfox
  rw [show μ - α * 0 = μ by ring] at hfox
  exact hfox.symm.trans (Complex.ofReal_injective (heq_Ioi hx))

private lemma wright_neg_zero_eq_stableInvKernel {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    Real.wright (-α) 0 (-t) = Real.stableInvKernel α t := by
  let g : ℝ → ℝ := fun x ↦ α * x * Real.wrightSubordKernel α (1 - α) x
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_const.mul continuousOn_id).mul (Real.continuousOn_wrightSubordKernel α (1 - α))
  have hgm (z : ℂ) (hz : 0 < z.re) :
      HasMellin (fun x : ℝ ↦ (g x : ℂ)) z (Complex.Gamma z / Complex.Gamma ((α : ℂ) * z)) := by
    have hw := Real.hasMellin_wrightSubordKernel hα0 hα1 h1α (z := z + 1) (by simp; linarith)
    have hconst := (MellinConvergent.cpow_smul.mpr hw.1).const_smul (α : ℂ)
    have hcongr_m : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • ((α : ℂ) •
        ((x : ℂ) ^ (1 : ℂ) • (Real.wrightSubordKernel α (1 - α) x : ℂ))))
        (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • (g x : ℂ)) (Ioi 0) := fun x _ ↦ by
      dsimp only [g]
      rw [Complex.cpow_one, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    refine ⟨hconst.congr_fun hcongr_m measurableSet_Ioi, ?_⟩
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr_m.symm, ← mellin,
      mellin_const_smul, mellin_cpow_smul, hw.2, smul_eq_mul]
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hΓz1 : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
    have harg : (α : ℂ) * (z + 1) + ((1 - α : ℝ) : ℂ) = (α : ℂ) * z + 1 := by push_cast; ring
    have hαz_pos : 0 < ((α : ℂ) * z).re := by simp [mul_pos hα0 hz]
    have hΓαz0 : Complex.Gamma ((α : ℂ) * z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hαz_pos
    have hΓαz1 : Complex.Gamma ((α : ℂ) * z + 1) = (α : ℂ) * z * Complex.Gamma ((α : ℂ) * z) :=
      Complex.Gamma_add_one _ (fun h ↦ hΓαz0 (by rw [h, Complex.Gamma_zero]))
    rw [hΓz1, harg, hΓαz1]; field_simp [hz0, Complex.ofReal_ne_zero.mpr hα0.ne', hΓαz0]
  have heq_Ioi := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq
    (hgm 1 (by simp)).1 (Real.hasMellin_stableInvKernel hα0 hα1 (z := 1) (by simp)).1
    (Complex.continuous_ofReal.comp_continuousOn hg_cont)
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_stableInvKernel α))
    fun y ↦ by
      have hz : 0 < ((1 : ℝ) + (y : ℂ) * Complex.I).re := by simp
      rw [(hgm _ hz).2, (Real.hasMellin_stableInvKernel hα0 hα1 hz).2]
  rw [Real.wright_neg_zero_eq_mul_mainardi hα1, Real.mainardi_def,
    wright_neg_eq_wrightSubordKernel hα0 hα1 h1α ht]
  exact Complex.ofReal_injective (heq_Ioi ht)

/-- Unilateral Laplace transform of $t \mapsto W_{-\alpha, (a+1)(1-\alpha)/b}(-t)$ (`line 533`):
for $0 < \alpha < 1$, $0 < b$, $-1 \le a$, and $0 \le s$,
$\int_0^\infty \mathrm{e}^{-st} W_{-\alpha, (a+1)(1-\alpha)/b}(-t)\,\mathrm{d}t =
E_{\alpha, \alpha + (a+1)(1-\alpha)/b}(-s)$. -/
theorem integral_exp_neg_mul_wright_gg {α a b s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (ha : -1 ≤ a) (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wright (-α) ((a + 1) * (1 - α) / b) (-t)) =
      Real.mittagLeffler α (α + (a + 1) * (1 - α) / b) (-s) := by
  rcases ha.lt_or_eq with ha_gt | rfl
  · let μ : ℝ := (a + 1) * (1 - α) / b
    have hμ : 0 < μ := div_pos (mul_pos (by linarith) (sub_pos.mpr hα1)) hb
    have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wright (-α) μ (-t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wrightSubordKernel α μ t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [wright_neg_eq_wrightSubordKernel hα0 hα1 hμ ht]
    rw [hcongr, Real.integral_exp_neg_mul_wrightSubordKernel hα0 hα1 hμ hs]
  · simp only [neg_add_cancel, zero_mul, zero_div, add_zero]
    have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.wright (-α) 0 (-t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.stableInvKernel α t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [wright_neg_zero_eq_stableInvKernel hα0 hα1 ht]
    rw [hcongr, Real.integral_exp_neg_mul_stableInvKernel hα0 hα1 hs]

/-- Complete monotonicity of $s \mapsto E_{\alpha, \alpha + (a+1)(1-\alpha)/b}(-s)$ on $(0, \infty)$
for $0 < \alpha < 1$, $0 < b$, and $-1 \le a$ (`line 535`). -/
theorem completelyMonotoneOn_mittagLeffler_gg {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (ha : -1 ≤ a) :
    TauCeti.CompletelyMonotoneOn
      (fun s : ℝ ↦ Real.mittagLeffler α (α + (a + 1) * (1 - α) / b) (-s)) (Ioi 0) :=
  Real.completelyMonotoneOn_mittagLeffler_neg hα0 hα1.le
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hα1.le)) hb.le))

/-- Strict positivity of `ggResidualPDFReal k a b α t` for `0 < k`, `0 < b`, `-1 < a`,
`0 < α < 1`, and `0 < t`. -/
theorem ggResidualPDFReal_pos {k a b α t : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < ggResidualPDFReal k a b α t := by
  let μ : ℝ := (a + 1) * (1 - α) / b
  have hμ : 0 < μ := div_pos (mul_pos (by linarith) (sub_pos.mpr hα1)) hb
  have harg : 0 < k ^ (1 - α) * t ^ b := by positivity
  have harg_eq : -k ^ (1 - α) * t ^ b = -(k ^ (1 - α) * t ^ b) := by ring
  rw [ggResidualPDFReal_eq_wright hk hb hα0 hα1 ht, harg_eq,
    wright_neg_eq_wrightSubordKernel hα0 hα1 hμ harg]
  have hw := Real.wrightSubordKernel_pos hα0 hα1 hμ harg
  positivity

/-- Nonnegativity of `ggResidualPDFReal k a b α t` for `0 < k`, `0 < b`, `-1 < a`, `0 < α < 1`,
and all `t : ℝ`. -/
theorem ggResidualPDFReal_nonneg {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    0 ≤ ggResidualPDFReal k a b α t := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (ggResidualPDFReal_pos hk hb ha hα0 hα1 ht).le
  · rw [ggResidualPDFReal_of_nonpos k a b α ht]

/-- **Complex Mellin transform of `ggResidualPDFReal`** (`lines 515–523`): for `0 < k`, `0 < b`,
`-1 < a`, `0 < α < 1`, and `-a < z.re`, `ggResidualPDFReal k a b α` is Mellin convergent at `z`
with Mellin transform
`(k : ℂ) ^ (-(z - 1) * (1 - α) / (b : ℂ)) * Complex.Gamma ((z + a) / b) /
  Complex.Gamma (((α : ℂ) * z + a + 1 - α) / b)`. -/
theorem hasMellin_ggResidualPDFReal {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : -a < z.re) :
    HasMellin (fun t : ℝ ↦ (ggResidualPDFReal k a b α t : ℂ)) z
      ((k : ℂ) ^ (-(z - 1) * ((1 - α : ℝ) : ℂ) / (b : ℂ)) *
        Complex.Gamma (((z + (a : ℂ)) / (b : ℂ))) /
        Complex.Gamma (((((α : ℂ) * z + (a : ℂ) + 1 - (α : ℂ)) / (b : ℂ))))) := by
  let c : ℝ := k ^ ((1 - α) / b)
  have hc : 0 < c := Real.rpow_pos_of_pos hk _
  have hA₁ : 0 < α / b := div_pos hα0 hb
  have hAB : α / b < 1 / b := div_lt_div_of_pos_right hα1 hb
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hz_fox : -(a / b) / (1 / b) < z.re := by
    have heq : -(a / b) / (1 / b) = -a := by field_simp [hb.ne']
    linarith
  have hm_fox := Real.hasMellin_foxH1110 (a₁ := (a + 1 - α) / b) (A₁ := α / b)
    (b₁ := a / b) (B₁ := 1 / b) hA₁ hAB hz_fox
  let F_fox : ℝ → ℂ := fun u ↦
    (Real.foxH1110 ((a + 1 - α) / b) (α / b) (a / b) (1 / b) u : ℂ)
  have hm_mul : HasMellin (fun t : ℝ ↦ F_fox (c * t)) z
      ((c : ℂ) ^ (-z) * Complex.foxHKernel ((a + 1 - α) / b) (α / b) (a / b) (1 / b) z) :=
    ⟨(MellinConvergent.comp_mul_left (f := F_fox) hc).mpr hm_fox.1, by
      rw [mellin_comp_mul_left F_fox z hc, hm_fox.2, smul_eq_mul]⟩
  have hm_const := hasMellin_const_smul hm_mul.1 (c : ℂ)
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ((c : ℂ) • F_fox (c * t)))
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • (ggResidualPDFReal k a b α t : ℂ)) (Ioi 0) :=
    fun t ht ↦ by
      have ht0 : 0 < t := ht
      dsimp only
      rw [ggResidualPDFReal_of_pos ht0, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
  have hpow : (c : ℂ) * (c : ℂ) ^ (-z) =
      (k : ℂ) ^ (-(z - 1) * ((1 - α : ℝ) : ℂ) / (b : ℂ)) := by
    dsimp only [c]
    have hexp0 : Complex.exp (Complex.log (k : ℂ) * (((1 - α) / b : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have him : (Complex.log (k : ℂ) * (((1 - α) / b : ℝ) : ℂ)).im = 0 := by
      simp [← Complex.ofReal_log hk.le]
    rw [Complex.ofReal_cpow hk.le, Complex.cpow_def_of_ne_zero hkc,
      Complex.cpow_def_of_ne_zero hexp0, ← Complex.exp_add]
    rw [Complex.log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos.le)]
    have hexp_eq : (((1 - α) / b : ℝ) : ℂ) + (((1 - α) / b : ℝ) : ℂ) * (-z) =
        -(z - 1) * ((1 - α : ℝ) : ℂ) / (b : ℂ) := by
      push_cast; ring
    rw [mul_assoc (Complex.log (k : ℂ)), ← mul_add, hexp_eq, ← Complex.cpow_def_of_ne_zero hkc]
  have hnum_arg : ((a / b : ℝ) : ℂ) + ((1 / b : ℝ) : ℂ) * z = (z + (a : ℂ)) / (b : ℂ) := by
    push_cast; field_simp [hbc]; ring
  have hden_arg : (((a + 1 - α) / b : ℝ) : ℂ) + ((α / b : ℝ) : ℂ) * z =
      ((α : ℂ) * z + (a : ℂ) + 1 - (α : ℂ)) / (b : ℂ) := by
    push_cast; field_simp [hbc]; ring
  refine ⟨hm_const.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr.symm, ← mellin, hm_const.2,
    hm_mul.2, smul_eq_mul, Complex.foxHKernel_apply, ← mul_assoc, hpow, hnum_arg, hden_arg,
    ← mul_div_assoc]

/-- Mellin transform formula for `ggResidualPDFReal` on `-a < z.re`. -/
theorem mellin_ggResidualPDFReal {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : -a < z.re) :
    mellin (fun t : ℝ ↦ (ggResidualPDFReal k a b α t : ℂ)) z =
      (k : ℂ) ^ (-(z - 1) * ((1 - α : ℝ) : ℂ) / (b : ℂ)) *
        Complex.Gamma (((z + (a : ℂ)) / (b : ℂ))) /
        Complex.Gamma ((((α : ℂ) * z + (a : ℂ) + 1 - (α : ℂ)) / (b : ℂ))) :=
  (hasMellin_ggResidualPDFReal hk hb hα0 hα1 hz).2

/-- Probability normalization `∫ t in Ioi 0, ggResidualPDFReal k a b α t = 1` for `0 < k`, `0 < b`,
`-1 < a`, and `0 < α < 1`. -/
theorem integral_ggResidualPDFReal {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ t in Ioi (0 : ℝ), ggResidualPDFReal k a b α t) = 1 := by
  have hm := mellin_ggResidualPDFReal hk hb hα0 hα1 (a := a) (z := 1) (by simp; linarith)
  have h1 : (k : ℂ) ^ (-((1 : ℂ) - 1) * ((1 - α : ℝ) : ℂ) / (b : ℂ)) *
      Complex.Gamma ((((1 : ℂ) + (a : ℂ)) / (b : ℂ))) /
      Complex.Gamma ((((α : ℂ) * (1 : ℂ) + (a : ℂ) + 1 - (α : ℂ)) / (b : ℂ))) = 1 := by
    have hΓ_ne : Complex.Gamma ((((1 : ℂ) + (a : ℂ)) / (b : ℂ))) ≠ 0 := by
      have hre : 0 < (((1 : ℂ) + (a : ℂ)) / (b : ℂ)).re := by
        simp only [Complex.div_ofReal_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
        exact div_pos (by linarith) hb
      exact Complex.Gamma_ne_zero_of_re_pos hre
    have harg : ((α : ℂ) * (1 : ℂ) + (a : ℂ) + 1 - (α : ℂ)) / (b : ℂ) =
        ((1 : ℂ) + (a : ℂ)) / (b : ℂ) := by ring
    rw [sub_self, neg_zero, zero_mul, zero_div, Complex.cpow_zero, one_mul, harg, div_self hΓ_ne]
  rw [h1, mellin] at hm
  have hint : ((∫ t in Ioi (0 : ℝ), ggResidualPDFReal k a b α t : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), (ggResidualPDFReal k a b α t : ℂ) := integral_ofReal.symm
  have hcongr :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • (ggResidualPDFReal k a b α t : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), ggResidualPDFReal k a b α t : ℝ) : ℂ) := by
    rw [hint]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, ← Complex.ofReal_one] at hm
  exact Complex.ofReal_injective hm

/-- `ggResidualMeasure k a b α` is a probability measure on `ℝ` for `0 < k`, `0 < b`, `-1 < a`,
and `0 < α < 1`. -/
theorem isProbabilityMeasure_ggResidualMeasure {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (ggResidualMeasure k a b α) := by
  have hconv1 := (hasMellin_ggResidualPDFReal hk hb hα0 hα1 (a := a) (z := 1) (by simp; linarith)).1
  have hon_c : IntegrableOn (fun t : ℝ ↦ (ggResidualPDFReal k a b α t : ℂ)) (Ioi (0 : ℝ)) volume :=
    hconv1.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hon_r : IntegrableOn (ggResidualPDFReal k a b α) (Ioi (0 : ℝ)) volume := by
    simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hon_c)
  have hind : (Ioi (0 : ℝ)).indicator (ggResidualPDFReal k a b α) = ggResidualPDFReal k a b α := by
    ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, ggResidualPDFReal_of_nonpos k a b α (le_of_not_gt ht)]
  have hint : Integrable (ggResidualPDFReal k a b α) volume := by
    rwa [← hind, integrable_indicator_iff measurableSet_Ioi]
  refine ⟨?_⟩
  rw [ggResidualMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (ggResidualPDFReal_nonneg hk hb ha hα0 hα1))]
  have hint_eq : (∫ t : ℝ, ggResidualPDFReal k a b α t) =
      ∫ t in Ioi (0 : ℝ), ggResidualPDFReal k a b α t := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (.of_forall fun t ↦ by rw [hind])
  rw [hint_eq, integral_ggResidualPDFReal hk hb ha hα0 hα1, ENNReal.ofReal_one]

/-- Strip Mellin integrability of `ggResidualPDFReal k a b α` on `(-a, c)` for any `c : ℝ`. -/
theorem isMellinStripIntegrable_ggResidualPDFReal {k a b α c : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsMellinStripIntegrable (-a) c (ggResidualPDFReal k a b α) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  exact fun _ haz _ ↦ (hasMellin_ggResidualPDFReal hk hb hα0 hα1 haz).1

/-! ### 3. Theorem `thm:decomposition-GG` and Proposition `prop:characterization-GG` -/

private lemma mellin_genGammaPDFReal_ne_zero {k a b : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    {z : ℂ} (hz : -a < z.re) :
    mellin (fun t : ℝ ↦ (genGammaPDFReal k a b t : ℂ)) z ≠ 0 := by
  rw [mellin_genGammaPDFReal hk hb ha hz]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpow : (k : ℂ) ^ (-(z - 1) / (b : ℂ)) ≠ 0 :=
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hkc))
  have hre : 0 < ((z + (a : ℂ)) / (b : ℂ)).re := by
    simp only [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
    exact div_pos (by linarith) hb
  have hΓ1 : Complex.Gamma ((z + (a : ℂ)) / (b : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hΓ2 : Complex.Gamma ((((a + 1) / b : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (div_pos (by linarith) hb)).ne'
  exact div_ne_zero (mul_ne_zero hpow hΓ1) hΓ2

private lemma mellin_ggResidualPDFReal_eq_div {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : -a < z.re) :
    mellin (fun t : ℝ ↦ (ggResidualPDFReal k a b α t : ℂ)) z =
      mellin (fun t : ℝ ↦ (genGammaPDFReal k a b t : ℂ)) z /
        mellin (fun t : ℝ ↦ (genGammaPDFReal k a b t : ℂ)) ((α : ℂ) * (z - 1) + 1) := by
  have hw_re : -a < ((α : ℂ) * (z - 1) + 1).re := by
    have hre : ((α : ℂ) * (z - 1) + 1).re = α * (z.re - 1) + 1 := by simp
    rw [hre]; nlinarith [sub_pos.mpr hα1]
  rw [mellin_ggResidualPDFReal hk hb hα0 hα1 hz,
    mellin_genGammaPDFReal hk hb ha hz, mellin_genGammaPDFReal hk hb ha hw_re]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hΓ_base : Complex.Gamma ((((a + 1) / b : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (div_pos (by linarith) hb)).ne'
  have hΓ_den : Complex.Gamma (((((α : ℂ) * (z - 1) + 1 + (a : ℂ)) / (b : ℂ)))) ≠ 0 := by
    have hre : (((α : ℂ) * (z - 1) + 1 + (a : ℂ)) / (b : ℂ)).re =
        (α * (z.re - 1) + 1 + a) / b := by simp [Complex.div_ofReal_re]
    refine Complex.Gamma_ne_zero_of_re_pos (hre ▸ div_pos ?_ hb)
    nlinarith [sub_pos.mpr hα1]
  have hpow_div : (k : ℂ) ^ (-(z - 1) / (b : ℂ)) /
      (k : ℂ) ^ (-(((α : ℂ) * (z - 1) + 1) - 1) / (b : ℂ)) =
      (k : ℂ) ^ (-(z - 1) * ((1 - α : ℝ) : ℂ) / (b : ℂ)) := by
    rw [← Complex.cpow_sub _ _ hkc]
    congr 1; push_cast; field_simp [hbc]; ring
  have harg_eq : ((α : ℂ) * z + (a : ℂ) + 1 - (α : ℂ)) / (b : ℂ) =
      ((α : ℂ) * (z - 1) + 1 + (a : ℂ)) / (b : ℂ) := by ring
  rw [harg_eq, ← hpow_div]
  field_simp [hΓ_base, hΓ_den]

/-- **Theorem `thm:decomposition-GG` (`\eqref{eq:GG-decomposition}`, measure form)**: for `0 < k`,
`0 < b`, `-1 < a`, and `0 < α < 1`,
`genGammaMeasure k a b = ((genGammaMeasure k a b).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
  ggResidualMeasure k a b α`. -/
theorem genGammaMeasure_selfDecomp_step {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (hα0 : 0 < α) (hα1 : α < 1) :
    genGammaMeasure k a b =
      ((genGammaMeasure k a b).map (fun x : ℝ ↦ x ^ α)) ∗ₘ ggResidualMeasure k a b α := by
  have ha1 : -a < 1 := by linarith
  have hb1 : (1 : ℝ) < 2 := by norm_num
  rw [genGammaMeasure_eq_withDensity k a b, ggResidualMeasure_def]
  exact (withDensity_eq_map_rpow_mconv_iff_mellin_eq_div ha1 hb1 ⟨hα0, hα1⟩
    (measurable_genGammaPDFReal k a b) (genGammaPDFReal_nonneg k a b)
    (fun t ht ↦ genGammaPDFReal_of_nonpos k a b ht)
    (isMellinStripIntegrable_genGammaPDFReal hk hb ha)
    (fun z haz _ ↦ mellin_genGammaPDFReal_ne_zero hk hb ha
      (by
        have h : ((α : ℂ) * (z - 1) + 1).re = α * (z.re - 1) + 1 := by simp
        rw [h]; nlinarith [sub_pos.mpr hα1]))
    (measurable_ggResidualPDFReal k a b α) (ggResidualPDFReal_nonneg hk hb ha hα0 hα1)
    (fun t ht ↦ ggResidualPDFReal_of_nonpos k a b α ht)
    (isMellinStripIntegrable_ggResidualPDFReal hk hb hα0 hα1)).mpr
    fun z haz _ ↦ mellin_ggResidualPDFReal_eq_div hk hb ha hα0 hα1 haz

/-- **Theorem `thm:decomposition-GG` (`\eqref{eq:GG-decomposition}`, random-variable form)**: if
`X` and `Xα` are independent under `P` with laws `genGammaMeasure k a b` and
`ggResidualMeasure k a b α` (`0 < k`, `0 < b`, `-1 < a`, `0 < α < 1`), then
`X ≍[P] X ^ α * Xα`. -/
theorem identDistrib_genGamma_rpow_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a) (hα0 : 0 < α)
    (hα1 : α < 1) {X Xα : Ω → ℝ} (hX : HasLaw X (genGammaMeasure k a b) P)
    (hXα : HasLaw Xα (ggResidualMeasure k a b α) P) (hind : X ⟂ᵢ[P] Xα) :
    IdentDistrib X (fun ω ↦ X ω ^ α * Xα ω) P P := by
  rw [identDistrib_rpow_mul_iff_map_eq_mconv hX.aemeasurable hXα.aemeasurable hind α,
    hX.map_eq, hXα.map_eq]
  exact genGammaMeasure_selfDecomp_step hk hb ha hα0 hα1

/-- Every generalized gamma law `genGammaMeasure k a b` (`0 < k`, `0 < b`, `-1 < a`) is
multiplicatively self-decomposable (`IsMulSelfDecomposableLaw`). -/
theorem isMulSelfDecomposableLaw_genGammaMeasure {k a b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) : IsMulSelfDecomposableLaw (genGammaMeasure k a b) :=
  ⟨isProbabilityMeasure_genGammaMeasure hk hb ha, genGammaMeasure_Iic_zero k a b,
    fun α hα ↦ ⟨ggResidualMeasure k a b α,
      isProbabilityMeasure_ggResidualMeasure hk hb ha hα.1 hα.2,
      ggResidualMeasure_Iic_zero k a b α,
      genGammaMeasure_selfDecomp_step hk hb ha hα.1 hα.2⟩⟩

/-- **Proposition `prop:characterization-GG`**: let `X : Ω → ℝ` be a nonnegative random variable
with density `ρ_X` on `(0, ∞)` satisfying strip Mellin integrability on `(a_strip, b_strip)` with
`a_strip < 1 < b_strip` (in particular, Assumption `(H)` with `0 < a_strip < 1 < b_strip`). If
`X ≍[P] X ^ α * Xα` for some `α ∈ (0, 1)` where `Xα` is independent of `X` with law
`ggResidualMeasure k a b α` (`0 < k`, `0 < b`, `-1 < a`), then
`HasLaw X (genGammaMeasure k a b) P`. -/
theorem hasLaw_genGammaMeasure_of_selfDecomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k a b a_strip b_strip α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (ha1 : a_strip < 1) (hb_strip : 1 < b_strip)
    (hα : α ∈ Ioo (0 : ℝ) 1) {ρ_X : ℝ → ℝ} (hρ_meas : Measurable ρ_X)
    (hρ_nn : ∀ x, 0 ≤ ρ_X x) (hρ_zero : ∀ x ≤ 0, ρ_X x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_X x = 1)
    (hρ_strip : IsMellinStripIntegrable a_strip b_strip ρ_X)
    {X Xα : Ω → ℝ} (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_X x))) P)
    (hXα : HasLaw Xα (ggResidualMeasure k a b α) P) (hind : X ⟂ᵢ[P] Xα)
    (hident : IdentDistrib X (fun ω ↦ X ω ^ α * Xα ω) P P) :
    HasLaw X (genGammaMeasure k a b) P := by
  let a' : ℝ := max a_strip (-a)
  have ha' : a' < 1 := max_lt ha1 (by linarith)
  have hdecomp : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_X x)) =
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_X x))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
        volume.withDensity (fun x ↦ ENNReal.ofReal (ggResidualPDFReal k a b α x)) := by
    rw [← hX.map_eq, ← ggResidualMeasure_def, ← hXα.map_eq]
    exact (identDistrib_rpow_mul_iff_map_eq_mconv hX.aemeasurable hXα.aemeasurable hind α).mp
      hident
  have hlaw_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_X x)) = genGammaMeasure k a b := by
    rw [genGammaMeasure_eq_withDensity k a b]
    exact withDensity_eq_of_selfDecomp_strip ha' hb_strip hα hρ_meas hρ_nn hρ_zero hρ_one
      (hρ_strip.mono (le_max_left a_strip (-a)) le_rfl)
      (integral_genGammaPDFReal hk hb ha)
      ((isMellinStripIntegrable_genGammaPDFReal hk hb ha).mono (le_max_right a_strip (-a)) le_rfl)
      (fun z haz _ ↦ mellin_genGammaPDFReal_ne_zero hk hb ha
        ((le_max_right a_strip (-a)).trans_lt haz))
      (measurable_ggResidualPDFReal k a b α) (ggResidualPDFReal_nonneg hk hb ha hα.1 hα.2)
      (fun x hx ↦ ggResidualPDFReal_of_nonpos k a b α hx)
      (fun z haz hzb ↦ ((isMellinStripIntegrable_ggResidualPDFReal hk hb hα.1 hα.2).mono
        (le_max_right a_strip (-a)) le_rfl).mellinConvergent haz hzb)
      (fun z haz _ ↦ mellin_ggResidualPDFReal_eq_div hk hb ha hα.1 hα.2
        ((le_max_right a_strip (-a)).trans_lt haz))
      hdecomp (fun x hx ↦ genGammaPDFReal_of_nonpos k a b hx)
  exact hlaw_eq ▸ hX

/-- **Proposition `prop:characterization-GG` (`IdentDistrib` form)**: if `X` satisfies the
hypotheses of `hasLaw_genGammaMeasure_of_selfDecomp` and `X₀` has law `genGammaMeasure k a b`
under `Q`, then `X` and `X₀` have the same distribution. -/
theorem identDistrib_genGammaMeasure_of_selfDecomp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P]
    {k a b a_strip b_strip α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (ha1 : a_strip < 1) (hb_strip : 1 < b_strip)
    (hα : α ∈ Ioo (0 : ℝ) 1) {ρ_X : ℝ → ℝ} (hρ_meas : Measurable ρ_X)
    (hρ_nn : ∀ x, 0 ≤ ρ_X x) (hρ_zero : ∀ x ≤ 0, ρ_X x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_X x = 1)
    (hρ_strip : IsMellinStripIntegrable a_strip b_strip ρ_X)
    {X Xα : Ω → ℝ} {X₀ : Ω' → ℝ}
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_X x))) P)
    (hXα : HasLaw Xα (ggResidualMeasure k a b α) P) (hind : X ⟂ᵢ[P] Xα)
    (hident : IdentDistrib X (fun ω ↦ X ω ^ α * Xα ω) P P)
    (hX₀ : HasLaw X₀ (genGammaMeasure k a b) Q) :
    IdentDistrib X X₀ P Q :=
  (hasLaw_genGammaMeasure_of_selfDecomp hk hb ha ha1 hb_strip hα hρ_meas hρ_nn hρ_zero
    hρ_one hρ_strip hX hXα hind hident).identDistrib hX₀

/-- **Theorem `thm:decomposition-GG` (`\eqref{eq:GG-decomposition}`, explicit canonical carrier
form)**: measure multiplicative decomposition stated directly on
`TauCeti.Probability.generalizedGammaMeasure`. -/
theorem generalizedGammaMeasure_selfDecomp_step {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹)) =
      ((TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))).map
        (fun x : ℝ ↦ x ^ α)) ∗ₘ ggResidualMeasure k a b α :=
  genGammaMeasure_selfDecomp_step hk hb ha hα0 hα1

/-- **Theorem `thm:decomposition-GG` (`\eqref{eq:GG-decomposition}`, explicit canonical carrier
random-variable form)** stated directly on `TauCeti.Probability.generalizedGammaMeasure`. -/
theorem identDistrib_generalizedGammaMeasure_rpow_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {k a b α : ℝ} (hk : 0 < k) (hb : 0 < b) (ha : -1 < a)
    (hα0 : 0 < α) (hα1 : α < 1) {X Xα : Ω → ℝ}
    (hX : HasLaw X
      (TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))) P)
    (hXα : HasLaw Xα (ggResidualMeasure k a b α) P) (hind : X ⟂ᵢ[P] Xα) :
    IdentDistrib X (fun ω ↦ X ω ^ α * Xα ω) P P :=
  identDistrib_genGamma_rpow_mul hk hb ha hα0 hα1 hX hXα hind

/-- Multiplicative self-decomposability stated directly on
`TauCeti.Probability.generalizedGammaMeasure`. -/
theorem isMulSelfDecomposableLaw_generalizedGammaMeasure {k a b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) :
    IsMulSelfDecomposableLaw
      (TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))) :=
  isMulSelfDecomposableLaw_genGammaMeasure hk hb ha

/-- **Proposition `prop:characterization-GG`** stated directly on
`TauCeti.Probability.generalizedGammaMeasure`. -/
theorem hasLaw_generalizedGammaMeasure_of_selfDecomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {k a b a_strip b_strip α : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : -1 < a) (ha1 : a_strip < 1) (hb_strip : 1 < b_strip)
    (hα : α ∈ Ioo (0 : ℝ) 1) {ρ_X : ℝ → ℝ} (hρ_meas : Measurable ρ_X)
    (hρ_nn : ∀ x, 0 ≤ ρ_X x) (hρ_zero : ∀ x ≤ 0, ρ_X x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_X x = 1)
    (hρ_strip : IsMellinStripIntegrable a_strip b_strip ρ_X)
    {X Xα : Ω → ℝ} (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_X x))) P)
    (hXα : HasLaw Xα (ggResidualMeasure k a b α) P) (hind : X ⟂ᵢ[P] Xα)
    (hident : IdentDistrib X (fun ω ↦ X ω ^ α * Xα ω) P P) :
    HasLaw X (TauCeti.Probability.generalizedGammaMeasure ((a + 1) / b) b (k ^ (-b⁻¹))) P :=
  hasLaw_genGammaMeasure_of_selfDecomp hk hb ha ha1 hb_strip hα hρ_meas hρ_nn hρ_zero
    hρ_one hρ_strip hX hXα hind hident

/-- Joint non-vacuity witness for `hasLaw_genGammaMeasure_of_selfDecomp`
(`prop:characterization-GG`) at the non-gamma, non-exponential parameter point
`(k, a, b, α, a_strip, b_strip) = (1, 1, 2, 1 / 2, 1 / 2, 2)` on
`((genGammaMeasure 1 1 2).prod (ggResidualMeasure 1 1 2 (1 / 2)))`. -/
theorem nonvacuity_hasLaw_genGammaMeasure_of_selfDecomp :
    let P : Measure (ℝ × ℝ) := (genGammaMeasure 1 1 2).prod (ggResidualMeasure 1 1 2 (1 / 2))
    IsFiniteMeasure P ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (-1 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      Measurable (genGammaPDFReal 1 1 2) ∧
      (∀ x, 0 ≤ genGammaPDFReal 1 1 2 x) ∧
      (∀ x ≤ 0, genGammaPDFReal 1 1 2 x = 0) ∧
      (∫ x in Ioi (0 : ℝ), genGammaPDFReal 1 1 2 x) = 1 ∧
      IsMellinStripIntegrable (1 / 2) 2 (genGammaPDFReal 1 1 2) ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (genGammaPDFReal 1 1 2 x))) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (ggResidualMeasure 1 1 2 (1 / 2)) P ∧
      ((Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ)) ∧
      IdentDistrib (Prod.fst : ℝ × ℝ → ℝ)
        (fun p : ℝ × ℝ ↦ p.1 ^ (1 / 2 : ℝ) * p.2) P P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (genGammaMeasure 1 1 2) P := by
  intro P
  have hk : (0 : ℝ) < 1 := by norm_num
  have hb : (0 : ℝ) < 2 := by norm_num
  have ha : (-1 : ℝ) < 1 := by norm_num
  have ha_strip : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hb_strip : (1 : ℝ) < 2 := by norm_num
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hprob_μ : IsProbabilityMeasure (genGammaMeasure 1 1 2) :=
    isProbabilityMeasure_genGammaMeasure hk hb ha
  have hprob_ν : IsProbabilityMeasure (ggResidualMeasure 1 1 2 (1 / 2)) :=
    isProbabilityMeasure_ggResidualMeasure hk hb ha hα.1 hα.2
  have hfin_P : IsFiniteMeasure P := by dsimp only [P]; infer_instance
  have hρ_meas : Measurable (genGammaPDFReal 1 1 2) := measurable_genGammaPDFReal 1 1 2
  have hρ_nn : ∀ x, 0 ≤ genGammaPDFReal 1 1 2 x := genGammaPDFReal_nonneg 1 1 2
  have hρ_zero : ∀ x ≤ 0, genGammaPDFReal 1 1 2 x = 0 :=
    fun _ hx ↦ genGammaPDFReal_of_nonpos 1 1 2 hx
  have hρ_one : (∫ x in Ioi (0 : ℝ), genGammaPDFReal 1 1 2 x) = 1 :=
    integral_genGammaPDFReal hk hb ha
  have hρ_strip : IsMellinStripIntegrable (1 / 2) 2 (genGammaPDFReal 1 1 2) :=
    (isMellinStripIntegrable_genGammaPDFReal hk hb ha).mono (by norm_num) le_rfl
  have hfst : P.map Prod.fst = genGammaMeasure 1 1 2 := by
    dsimp only [P]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : P.map Prod.snd = ggResidualMeasure 1 1 2 (1 / 2) := by
    dsimp only [P]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (genGammaPDFReal 1 1 2 x))) P :=
    ⟨measurable_fst.aemeasurable, by rw [hfst, genGammaMeasure_eq_withDensity]⟩
  have hXα : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (ggResidualMeasure 1 1 2 (1 / 2)) P :=
    ⟨measurable_snd.aemeasurable, hsnd⟩
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) := by
    have hσ₁ : SigmaFinite (P.map Prod.fst) := hfst ▸ inferInstance
    have hσ₂ : SigmaFinite (P.map Prod.snd) := hsnd ▸ inferInstance
    rw [indepFun_iff_map_prod_eq_prod_map_map' measurable_fst.aemeasurable
      measurable_snd.aemeasurable hσ₁ hσ₂, hfst, hsnd]
    exact Measure.map_id
  have hident : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ)
      (fun p : ℝ × ℝ ↦ p.1 ^ (1 / 2 : ℝ) * p.2) P P :=
    (identDistrib_fst_rpow_mul_snd_iff (μ := genGammaMeasure 1 1 2)
      (να := ggResidualMeasure 1 1 2 (1 / 2)) (1 / 2)).mpr
      (genGammaMeasure_selfDecomp_step hk hb ha hα.1 hα.2)
  have hconcl : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (genGammaMeasure 1 1 2) P :=
    hasLaw_genGammaMeasure_of_selfDecomp hk hb ha ha1 hb_strip hα hρ_meas hρ_nn hρ_zero
      hρ_one hρ_strip hX hXα hind hident
  exact ⟨hfin_P, hk, hb, ha, ha_strip, ha1, hb_strip, hα, hρ_meas, hρ_nn, hρ_zero, hρ_one,
    hρ_strip, hX, hXα, hind, hident, hconcl⟩

/-! ### 4. Section 6: General Mellin Inversion Characterization Criterion -/

private lemma norm_sq_add_mul_I (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- **Section 6 Mellin inversion characterization criterion** (Zamanian, Theorem 4.3.6): if `F` is
analytic on `{z : ℂ | a' < z.re ∧ z.re < b'}` and satisfies `‖F z‖ ≤ K * ‖z‖ ^ (-2 : ℝ)` for some
`K > 0`, then for every `γ ∈ (a', b')`, the inverse Mellin integral
`f(x) = MeasureTheory.holomorphicMellinInv γ F x` is continuous on `(0, ∞)`, satisfies
`HasMellin f z (F z)` throughout `{z : ℂ | a' < z.re ∧ z.re < b'}`, and is independent of the
contour abscissa `γ ∈ (a', b')`. -/
theorem mellinInv_of_analyticOn_strip_quadratic_decay {a' b' K γ : ℝ} (hγ : γ ∈ Ioo a' b')
    (hK : 0 < K) {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F {z : ℂ | a' < z.re ∧ z.re < b'})
    (hdecay : ∀ z : ℂ, a' < z.re → z.re < b' → ‖F z‖ ≤ K * ‖z‖ ^ (-2 : ℝ)) :
    ContinuousOn (fun x : ℝ ↦ MeasureTheory.holomorphicMellinInv γ F x) (Ioi (0 : ℝ)) ∧
      (∀ z : ℂ, a' < z.re → z.re < b' →
        HasMellin (fun x : ℝ ↦ MeasureTheory.holomorphicMellinInv γ F x) z (F z)) ∧
      (∀ γ₁ ∈ Ioo a' b', ∀ γ₂ ∈ Ioo a' b', ∀ x ∈ Ioi (0 : ℝ),
        MeasureTheory.holomorphicMellinInv γ₁ F x = MeasureTheory.holomorphicMellinInv γ₂ F x) := by
  have hbd_t_ne {σ t : ℝ} (hσa : a' < σ) (hσb : σ < b') (ht : t ≠ 0) :
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K / t ^ 2 := by
    have hz_re : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have h1 := hdecay ((σ : ℂ) + (t : ℂ) * Complex.I)
      (by rw [hz_re]; exact hσa) (by rw [hz_re]; exact hσb)
    have hnorm_pos : 0 < ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hsq_pos : 0 < ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [norm_sq_add_mul_I]; exact add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_ne_zero ht)
      nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * Complex.I)]
    have hpow : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (-2 : ℝ) = (σ ^ 2 + t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnorm_pos.le,
        Real.rpow_natCast, norm_sq_add_mul_I]
    rw [hpow, ← div_eq_mul_inv] at h1
    exact h1.trans (div_le_div_of_nonneg_left hK.le (sq_pos_of_ne_zero ht)
      (by linarith [sq_nonneg σ]))
  have hvert : ∀ σ ∈ Ioo a' b', Complex.VerticalIntegrable F σ := fun σ hσ ↦ by
    have hcont : Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      hdiff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simpa using hσ
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Icc (-1 : ℝ) 1))
    let C : ℝ := max (2 * K) (2 * max M₀ 0)
    refine ((integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (.of_forall fun t ↦ ?_))
    rcases le_or_gt 1 |t| with ht1 | ht1
    · have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht1; linarith
      have htsq : 1 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      calc ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ K / t ^ 2 := hbd_t_ne hσ.1 hσ.2 ht0
        _ ≤ (2 * K) * (1 + t ^ 2)⁻¹ := by
            rw [div_le_iff₀ (sq_pos_of_ne_zero ht0), ← div_eq_mul_inv,
              div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            nlinarith
        _ ≤ C * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity))
    · have ht_mem : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht1.le
      have htsq : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      calc ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ max M₀ 0 := (hM₀ t ht_mem).trans (le_max_left _ _)
        _ ≤ (2 * max M₀ 0) * (1 + t ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            nlinarith [le_max_right M₀ 0]
        _ ≤ C * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))
  have hhoriz : ∀ σ₁ σ₂, a' < σ₁ → σ₂ < b' → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂, ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε :=
    fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ by
      let T₀ : ℝ := max 1 (Real.sqrt (K / ε) + 1)
      refine ⟨T₀, fun t ht σ hσ ↦ ?_⟩
      have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
      have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht1; linarith
      have htsq : K / ε ≤ t ^ 2 := by
        have h1 : Real.sqrt (K / ε) ≤ |t| := by
          linarith [(le_max_right (1 : ℝ) (Real.sqrt (K / ε) + 1)).trans ht]
        have h2 := Real.sq_sqrt (div_nonneg hK.le hε.le)
        rw [← sq_abs t]; nlinarith [Real.sqrt_nonneg (K / ε)]
      have hmul : K ≤ ε * t ^ 2 := by
        have h1 := (div_le_iff₀ hε).mp htsq
        linarith
      exact (hbd_t_ne (hσ₁.trans_le hσ.1) (hσ.2.trans_lt hσ₂) ht0).trans
        ((div_le_iff₀ (sq_pos_of_ne_zero ht0)).mpr hmul)
  have hcongr (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      MeasureTheory.holomorphicMellinInv γ F x = mellinInv γ F x :=
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv γ F hx
  refine ⟨(MeasureTheory.continuousOn_mellinInv (hvert γ hγ)).congr hcongr, ?_, ?_⟩
  · intro z haz hzb
    have hm := MeasureTheory.hasMellin_mellinInv_of_strip hγ haz hzb hdiff hvert hhoriz
    refine ⟨hm.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi, ?_⟩
    · dsimp only; rw [hcongr x hx]
    · rw [← hm.2, mellin, mellin]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hcongr x hx]
  · intro γ₁ hγ₁ γ₂ hγ₂ x hx
    rw [MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv γ₁ F hx,
      MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv γ₂ F hx]
    exact MeasureTheory.mellinInv_eq_of_differentiableOn_strip hγ₁ hγ₂ hx hdiff
      (hvert γ₁ hγ₁) (hvert γ₂ hγ₂)
      (hhoriz (min γ₁ γ₂) (max γ₁ γ₂) (lt_min hγ₁.1 hγ₂.1) (max_lt hγ₁.2 hγ₂.2))

/-! ### 5. Section 2 Subordination Erratum Counterexample -/

/-- Exact double integral of the uninverted Section 2 subordination integrand
$s^\alpha M_\alpha(x / s^\alpha) M_\beta(s)$ over $(x, s) \in (0, \infty)^2$: for
$0 < \alpha < 1$ and $0 < \beta < 1$,
$\int_0^\infty \int_0^\infty s^\alpha M_\alpha(x / s^\alpha) M_\beta(s)\,\mathrm{d}s\,\mathrm{d}x
= \frac{\Gamma(2\alpha + 1)}{\Gamma(2\alpha\beta + 1)}$. -/
theorem integral_subordination_erratum_double {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∫ x in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        s ^ α * Real.mainardi α (x / s ^ α) * Real.mainardi β s) =
      Real.Gamma (2 * α + 1) / Real.Gamma (2 * α * β + 1) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hmain_eq (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {u : ℝ} (hu : 0 < u) :
      Real.mainardi γ u = Real.wrightSubordKernel γ (1 - γ) u := by
    rw [Real.mainardi_def, wright_neg_eq_wrightSubordKernel hγ0 hγ1 (sub_pos.mpr hγ1) hu]
  have hmain_nn (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {u : ℝ} (hu : 0 < u) :
      0 ≤ Real.mainardi γ u := by
    rw [hmain_eq γ hγ0 hγ1 hu]; exact Real.wrightSubordKernel_nonneg _ _ _
  have hmain_int_one (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
      (∫ u in Ioi (0 : ℝ), Real.mainardi γ u) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hmain_eq γ hγ0 hγ1 hu,
      Real.integral_wrightSubordKernel_one_sub hγ0 hγ1]
  have hinner (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun x : ℝ ↦ s ^ α * Real.mainardi α (x / s ^ α) * Real.mainardi β s)
        (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), s ^ α * Real.mainardi α (x / s ^ α) * Real.mainardi β s) =
        s ^ (2 * α) * Real.mainardi β s := by
    have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
    have hmain_int : IntegrableOn (Real.mainardi α) (Ioi 0) volume := by
      refine ((Real.integrableOn_rpow_mul_wrightSubordKernel hα0 hα1 h1α (δ := 0)
        (by norm_num)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi)
      have hu0 : 0 < u := hu
      dsimp only; rw [Real.rpow_zero, one_mul, hmain_eq α hα0 hα1 hu0]
    have hcomp_int : IntegrableOn (fun x : ℝ ↦ Real.mainardi α (x * (s ^ α)⁻¹)) (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_right_iff (Real.mainardi α) 0 (inv_pos.mpr hsα)).mpr
        (by simpa only [zero_mul] using hmain_int)
    have hscale_int : IntegrableOn
        (fun x : ℝ ↦ s ^ α * Real.mainardi α (x / s ^ α) * Real.mainardi β s)
        (Ioi 0) volume :=
      IntegrableOn.congr_fun (Integrable.const_mul hcomp_int (s ^ α * Real.mainardi β s))
        (fun x _ ↦ by rw [div_eq_mul_inv]; ring) measurableSet_Ioi
    refine ⟨hscale_int, ?_⟩
    have hchg := MeasureTheory.integral_comp_mul_right_Ioi (Real.mainardi α) 0 (inv_pos.mpr hsα)
    simp only [zero_mul, smul_eq_mul, inv_inv] at hchg
    have hcongr : (∫ x in Ioi (0 : ℝ), s ^ α * Real.mainardi α (x / s ^ α) * Real.mainardi β s) =
        (s ^ α * Real.mainardi β s) * ∫ x in Ioi (0 : ℝ), Real.mainardi α (x * (s ^ α)⁻¹) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [div_eq_mul_inv]; ring
    rw [hcongr, hchg, hmain_int_one α hα0 hα1, mul_one,
      mul_right_comm (s ^ α) (Real.mainardi β s), ← Real.rpow_add hs,
      show α + α = 2 * α by ring]
  have houter : IntegrableOn (fun s : ℝ ↦ s ^ (2 * α) * Real.mainardi β s) (Ioi 0) volume ∧
      (∫ s in Ioi (0 : ℝ), s ^ (2 * α) * Real.mainardi β s) =
        Real.Gamma (2 * α + 1) / Real.Gamma (2 * α * β + 1) := by
    have hmom := Real.integrableOn_rpow_mul_wrightSubordKernel hβ0 hβ1 h1β (δ := 2 * α)
      (by linarith)
    have hval := Real.integral_rpow_mul_wrightSubordKernel hβ0 hβ1 h1β (δ := 2 * α) (by linarith)
    have harg : β * (2 * α + 1) + (1 - β) = 2 * α * β + 1 := by ring
    rw [harg] at hval
    refine ⟨hmom.congr_fun (fun s hs ↦ by dsimp only; rw [hmain_eq β hβ0 hβ1 hs]) measurableSet_Ioi,
      ?_⟩
    have hcongr_out : (∫ s in Ioi (0 : ℝ), s ^ (2 * α) * Real.mainardi β s) =
        ∫ s in Ioi (0 : ℝ), s ^ (2 * α) * Real.wrightSubordKernel β (1 - β) s :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hmain_eq β hβ0 hβ1 hs]
    rw [hcongr_out, hval]
  let G : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ α * Real.mainardi α (p.2 / p.1 ^ α) * Real.mainardi β p.1
  have hG_meas : Measurable G := by
    have hm_m (γ : ℝ) (hγ : γ < 1) : Measurable (Real.mainardi γ) :=
      (Real.continuous_wright (by linarith) _).measurable.comp measurable_neg
    exact ((measurable_fst.pow_const α).mul
      ((hm_m α hα1).comp (measurable_snd.div (measurable_fst.pow_const α)))).mul
      ((hm_m β hβ1).comp measurable_fst)
  have hG_nn : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), 0 ≤ G p := fun p hp ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.1.le _)
      (hmain_nn α hα0 hα1 (div_pos hp.2 (Real.rpow_pos_of_pos hp.1 _))))
      (hmain_nn β hβ0 hβ1 hp.1)
  have hinner_lint (s : ℝ) (hs : 0 < s) :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (G (s, x))) =
        ENNReal.ofReal (s ^ (2 * α) * Real.mainardi β s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hinner s hs).1
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hG_nn (s, x) ⟨hs, hx⟩),
      (hinner s hs).2]
  have houter_lint :
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (G (s, x))) =
        ENNReal.ofReal (Real.Gamma (2 * α + 1) / Real.Gamma (2 * α * β + 1)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_lint,
      ← ofReal_integral_eq_lintegral_ofReal houter.1
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.le _) (hmain_nn β hβ0 hβ1 hs)),
      houter.2]
  have hG_int_prod :
      Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hG_meas.eNorm.aemeasurable]
    have heq : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), ‖G (s, x)‖ₑ) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (G (s, x)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
        setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          Real.eNorm_eq_ofReal (hG_nn (s, x) ⟨hs, hx⟩)
    rw [heq, houter_lint]; exact ENNReal.ofReal_lt_top
  have hG_int_map :
      Integrable G
        (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).map Prod.swap) := by
    rwa [Measure.prod_swap]
  have hG_swap :
      Integrable (Function.uncurry fun x s ↦ G (s, x))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hG_int_map.comp_measurable measurable_swap
  rw [MeasureTheory.integral_integral_swap hG_swap,
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hinner s hs).2, houter.2]

/-- **Section 2 subordination erratum counterexample**: at `α = 1 / 2, β = 1 / 2`, the positive
exponent `s ^ (1 / 2)` in `Decomposition-exp-distribution-v8.tex` line 214 integrates to
`2 / √π ≠ 1 = ∫ x in Ioi 0, Real.mainardi (1 / 4) x`, refuting pointwise equality on `(0, ∞)`. -/
theorem mainardi_subordination_erratum_counterexample :
    ¬ (∀ x ∈ Ioi (0 : ℝ),
      Real.mainardi ((1 / 2 : ℝ) * (1 / 2 : ℝ)) x =
        ∫ s in Ioi (0 : ℝ),
          s ^ (1 / 2 : ℝ) * Real.mainardi (1 / 2 : ℝ) (x / s ^ (1 / 2 : ℝ)) *
            Real.mainardi (1 / 2 : ℝ) s) := by
  intro hall
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h1 : (∫ x in Ioi (0 : ℝ), Real.mainardi ((1 / 2 : ℝ) * (1 / 2 : ℝ)) x) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [Real.mainardi_def, wright_neg_eq_wrightSubordKernel (by norm_num) (by norm_num)
          (by norm_num) hx],
      Real.integral_wrightSubordKernel_one_sub (by norm_num) (by norm_num)]
  have h2 := integral_subordination_erratum_double hα0 hα1 hβ0 hβ1
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hall x hx).symm, h1] at h2
  have hΓ2 : Real.Gamma (2 * (1 / 2 : ℝ) + 1) = 1 := by
    norm_num [show (2 : ℝ) = ((1 + 1 : ℕ) : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
  have hΓ32 : Real.Gamma (2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) + 1) = Real.sqrt Real.pi / 2 := by
    rw [show 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hΓ2, hΓ32] at h2
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_lt : Real.sqrt Real.pi < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
  have hval : 1 / (Real.sqrt Real.pi / 2) = 2 / Real.sqrt Real.pi := by field_simp [hsqrt_pos.ne']
  rw [hval] at h2
  have hne : 2 / Real.sqrt Real.pi ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hsqrt_pos.ne']; linarith
  exact hne h2.symm

/-- **Section 5 Fox $H$-to-Wright erratum counterexample**: in
`Decomposition-exp-distribution-v8.tex` lines 527–529, the expansion
$H_{1,1}^{1,0}(z \mid ((a+1-\alpha)/b, \alpha/b), (a/b, 1/b)) = z^a W_{-\alpha,
(a+1)(1-\alpha)/b}(-z^b)$
omits the residue Jacobian factor `b`. At `a = 0, b = 2, α = 1 / 2, z = 1`, the true value equals
`2 * Real.wright (-(1 / 2)) (1 / 4) (-1) > 0`, refuting the printed equality without `b`. -/
theorem gg_foxH_wright_erratum_counterexample :
    Real.foxH1110 ((0 + 1 - (1 / 2 : ℝ)) / 2) ((1 / 2 : ℝ) / 2) ((0 : ℝ) / 2) (1 / 2 : ℝ) 1 ≠
      (1 : ℝ) ^ (0 : ℝ) *
        Real.wright (-(1 / 2 : ℝ)) ((0 + 1) * (1 - (1 / 2 : ℝ)) / 2) (-(1 : ℝ) ^ (2 : ℝ)) := by
  have hfox := Real.foxH1110_inv_lower (α := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) 0 1 one_pos
  have hpos : 0 < ggResidualPDFReal 1 0 2 (1 / 2) 1 :=
    ggResidualPDFReal_pos one_pos two_pos (by norm_num) (by norm_num) (by norm_num) one_pos
  rw [ggResidualPDFReal_eq_wright one_pos two_pos (by norm_num) (by norm_num) one_pos] at hpos
  simp only [Real.one_rpow, mul_one, one_mul, zero_add] at hfox hpos ⊢
  rw [hfox]
  have hw_pos : 0 < Real.wright (-(1 / 2 : ℝ)) ((1 - (1 / 2 : ℝ)) / 2) (-1) := by
    have : 0 < 2 * Real.wright (-(1 / 2 : ℝ)) ((1 - (1 / 2 : ℝ)) / 2) (-1) := by
      simpa using hpos
    linarith
  linarith

end Papers.arxiv_2507_23467
