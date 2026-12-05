module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Completely Integrable Gradient System on the bivariate beta
   statistical manifold", arXiv:2508.04523, https://arxiv.org/abs/2508.04523v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_04523/README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.DuallyFlat
public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2508_04523.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Exact Riemannian Structure and Canonical Bridges for the Bivariate Beta Manifold

This module formalizes Section 3 (Propositions 1 and 2) of Mama Assandje, Dongho, and Bouetou
Bouetou, *Completely Integrable Gradient System on the bivariate beta statistical manifold*
(`arXiv:2508.04523`), together with canonical bridges to multivariate exponential families and
dually flat Hessian geometry under standard Lean axioms:

1. **Proposition 1 (Exponential family & probability measure)**: positivity of `bivariateBeta`
   and `bivariateBetaDensity`, the exponential-family factorization
   `bivariateBetaDensity_eq_exp_family` and `logLikelihood_eq`, and the probability measure proof
   `isProbabilityMeasure_bivariateBetaMeasure` via Tonelli's theorem and the real Beta integral.
2. **Proposition 2 (Exact Fisher information metric)**: first and second partial derivatives of
   `exactPotential` and `logLikelihood`, the trigamma identity
   `polygamma_one_eq_deriv_deriv_Gamma_div_sub_sq`, the exact Fisher identity
   `exactFisherMatrix_eq_neg_integral_hess_logLikelihood`, strict anti-monotonicity of
   `x ↦ x * ψ'(x)` on `(0, ∞)`, strict positive definiteness `exactFisherMatrix_posDef`,
   explicit Sherman–Morrison inversion, Legendre duality, and negativity of dual coordinates.
3. **Canonical exponential-family and dually flat Hessian bridges**: identification of the
   bivariate Beta family with `ProbabilityTheory.expFamilyMeasure`, `partitionFn`, `logPartition`,
   `expFamilyMeanParam`, `expFamilyCovMatrix`, and `IsMinimalExpFamily`, and identification of
   `exactPotentialEucl` with `TauCeti.Manifold.hessianDualCoord`, `hessianDualPotential`, and
   `hessianMetricForm` on `EuclideanSpace ℝ (Fin 3)`.
-/

public section

namespace Papers.arxiv_2508_04523

open MeasureTheory Real
open scoped Matrix InnerProductSpace

/-! ### Proposition 1: Exponential Family and Probability Density -/

/-- Positivity of the three-parameter Beta normalizing constant on `(0, ∞)³`. -/
theorem bivariateBeta_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < bivariateBeta a b c := by
  rw [bivariateBeta_def]
  exact div_pos (mul_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))
    (Gamma_pos_of_pos hc)) (Gamma_pos_of_pos (by linarith))

/-- Positivity of the bivariate Beta density on the open 2-simplex `simplex2`. -/
theorem bivariateBetaDensity_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    0 < bivariateBetaDensity a b c x := by
  rw [bivariateBetaDensity_of_mem hx]
  rcases mem_simplex2_iff.mp hx with ⟨hx1, hx2, hx12⟩
  exact div_pos (mul_pos (mul_pos (rpow_pos_of_pos hx1 _) (rpow_pos_of_pos hx2 _))
    (rpow_pos_of_pos (by linarith) _)) (bivariateBeta_pos ha hb hc)

/-- Proposition 1: the three-parameter bivariate Beta density takes exponential-family form on
`simplex2`. -/
theorem bivariateBetaDensity_eq_exp_family {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    bivariateBetaDensity a b c x =
      exp (baseMeasureLog x + a * suffStat x 0 + b * suffStat x 1 + c * suffStat x 2 -
        exactPotential a b c) := by
  rcases mem_simplex2_iff.mp hx with ⟨hx1, hx2, hx12⟩
  have h12 : 0 < 1 - x.1 - x.2 := by linarith
  have hGa := Gamma_pos_of_pos ha
  have hGb := Gamma_pos_of_pos hb
  have hGc := Gamma_pos_of_pos hc
  have hGs := Gamma_pos_of_pos (show 0 < a + b + c by linarith)
  rw [bivariateBetaDensity_of_mem hx, bivariateBeta_def, baseMeasureLog_def,
    suffStat_zero, suffStat_one, suffStat_two, exactPotential_def]
  have hexp :
      -log x.1 - log x.2 - log (1 - x.1 - x.2) + a * log x.1 + b * log x.2 +
          c * log (1 - x.1 - x.2) -
          (log (Gamma a) + log (Gamma b) + log (Gamma c) - log (Gamma (a + b + c))) =
        log x.1 * (a - 1) + log x.2 * (b - 1) + log (1 - x.1 - x.2) * (c - 1) -
          log (Gamma a) - log (Gamma b) - log (Gamma c) + log (Gamma (a + b + c)) := by ring
  rw [hexp, rpow_def_of_pos hx1, rpow_def_of_pos hx2, rpow_def_of_pos h12]
  simp only [exp_add, exp_sub, exp_log hGa, exp_log hGb, exp_log hGc, exp_log hGs]
  field_simp [hGa.ne', hGb.ne', hGc.ne', hGs.ne']

/-- Log-likelihood representation `l(x, θ) = C(x) + ∑ θᵢ fᵢ(x) - Φ(θ)` on `simplex2`. -/
theorem logLikelihood_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    logLikelihood a b c x =
      baseMeasureLog x + a * suffStat x 0 + b * suffStat x 1 + c * suffStat x 2 -
        exactPotential a b c := by
  rw [logLikelihood_def, bivariateBetaDensity_eq_exp_family ha hb hc hx, log_exp]

private theorem isOpen_simplex2 : IsOpen simplex2 := by
  have heq : simplex2 =
      {x : ℝ × ℝ | 0 < x.1} ∩ ({x : ℝ × ℝ | 0 < x.2} ∩ {x : ℝ × ℝ | x.1 + x.2 < 1}) := by
    ext x; simp [mem_simplex2_iff]
  rw [heq]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private theorem measurable_bivariateBetaDensity (a b c : ℝ) :
    Measurable (bivariateBetaDensity a b c) := by
  rw [show bivariateBetaDensity a b c = simplex2.indicator
      (fun y : ℝ × ℝ ↦ y.1 ^ (a - 1) * y.2 ^ (b - 1) * (1 - y.1 - y.2) ^ (c - 1) /
        bivariateBeta a b c) from funext (bivariateBetaDensity_def a b c)]
  exact (by fun_prop : Measurable fun y : ℝ × ℝ ↦
    y.1 ^ (a - 1) * y.2 ^ (b - 1) * (1 - y.1 - y.2) ^ (c - 1) /
      bivariateBeta a b c).indicator isOpen_simplex2.measurableSet

/-- The bivariate Beta measure assigns measure zero to the complement of `simplex2`. -/
theorem bivariateBetaMeasure_simplex2_compl (a b c : ℝ) :
    bivariateBetaMeasure a b c simplex2ᶜ = 0 := by
  rw [bivariateBetaMeasure_def, withDensity_apply _ isOpen_simplex2.measurableSet.compl]
  refine setLIntegral_eq_zero isOpen_simplex2.measurableSet.compl fun x hx ↦ ?_
  simp [bivariateBetaDensity_of_not_mem hx]

private theorem lintegral_Ioo_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) =
      ENNReal.ofReal (Gamma α * Gamma β / Gamma (α + β)) := by
  have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / ProbabilityTheory.beta α β * t ^ (α - 1) * (1 - t) ^ (β - 1)) = 1 := by
    rw [← ProbabilityTheory.lintegral_betaPDF, ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ]
  have hβpos := ProbabilityTheory.beta_pos hα hβ
  have hpull :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / ProbabilityTheory.beta α β * t ^ (α - 1) * (1 - t) ^ (β - 1)) =
      ENNReal.ofReal (1 / ProbabilityTheory.beta α β) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [hpull] at h1
  have hcancel : ENNReal.ofReal (ProbabilityTheory.beta α β) *
      ENNReal.ofReal (1 / ProbabilityTheory.beta α β) = 1 := by
    rw [← ENNReal.ofReal_mul hβpos.le, mul_one_div_cancel hβpos.ne', ENNReal.ofReal_one]
  calc
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1))
        = (ENNReal.ofReal (ProbabilityTheory.beta α β) *
            ENNReal.ofReal (1 / ProbabilityTheory.beta α β)) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) := by
          rw [hcancel, one_mul]
    _ = ENNReal.ofReal (Gamma α * Gamma β / Gamma (α + β)) := by
          rw [mul_assoc, h1, mul_one, ProbabilityTheory.beta]

/-- Proposition 1: `bivariateBetaMeasure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_bivariateBetaMeasure {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (bivariateBetaMeasure a b c) := by
  refine ⟨?_⟩
  rw [bivariateBetaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hB := bivariateBeta_pos ha hb hc
  have hmeas : AEMeasurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (bivariateBetaDensity a b c x))
      (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_bivariateBetaDensity a b c)).aemeasurable
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, lintegral_prod _ hmeas]
  have hinner : ∀ x₁ : ℝ,
      ∫⁻ x₂ : ℝ, ENNReal.ofReal (bivariateBetaDensity a b c (x₁, x₂)) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b + c - 1) / bivariateBeta a b c) *
            ENNReal.ofReal (Gamma b * Gamma c / Gamma (b + c))) x₁ := by
    intro x₁
    by_cases hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx₁]
      have h1x : 0 < 1 - x₁ := by linarith [hx₁.2]
      have hx1p : 0 < x₁ ^ (a - 1) := rpow_pos_of_pos hx₁.1 _
      have h1xb : 0 < (1 - x₁) ^ b := rpow_pos_of_pos h1x _
      have h1xc : 0 < (1 - x₁) ^ (c - 1) := rpow_pos_of_pos h1x _
      have hsub : (fun x₂ : ℝ ↦ ENNReal.ofReal (bivariateBetaDensity a b c (x₁, x₂))) =
          (Set.Ioo 0 (1 - x₁)).indicator (fun x₂ ↦
            ENNReal.ofReal (x₁ ^ (a - 1) / bivariateBeta a b c) *
              (ENNReal.ofReal ((1 - x₁ - x₂) ^ (c - 1)) * ENNReal.ofReal (x₂ ^ (b - 1)))) := by
        ext x₂
        by_cases hx₂ : x₂ ∈ Set.Ioo 0 (1 - x₁)
        · have hmem : (x₁, x₂) ∈ simplex2 :=
            mem_simplex2_iff.mpr ⟨hx₁.1, hx₂.1, by linarith [hx₂.2]⟩
          rw [Set.indicator_of_mem hx₂, bivariateBetaDensity_of_mem hmem,
            ← ENNReal.ofReal_mul (rpow_nonneg (by linarith [hx₂.2]) _),
            ← ENNReal.ofReal_mul (div_nonneg hx1p.le hB.le)]
          congr 1; ring
        · have hnot : (x₁, x₂) ∉ simplex2 := fun hmem ↦ by
            rcases mem_simplex2_iff.mp hmem with ⟨_, h2, h12⟩
            exact hx₂ ⟨h2, by linarith⟩
          rw [Set.indicator_of_notMem hx₂, bivariateBetaDensity_of_not_mem hnot,
            ENNReal.ofReal_zero]
      rw [hsub, lintegral_indicator measurableSet_Ioo,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hscale := TauCeti.setLIntegral_comp_mul_left_mul_rpow
        (g := fun t : ℝ ↦ ENNReal.ofReal ((1 - x₁ - t) ^ (c - 1))) h1x
        (S := Set.Ioo 0 (1 - x₁)) (T := Set.Ioo 0 1) measurableSet_Ioo
        (fun s ↦ ⟨fun ⟨hs0, hs1⟩ ↦ ⟨mul_pos h1x hs0, by nlinarith⟩,
          fun ⟨hs0, hs1⟩ ↦ ⟨pos_of_mul_pos_right hs0 h1x.le, by nlinarith⟩⟩)
        (fun _ hs ↦ hs.1.le) (b - 1)
      have hcancel : ENNReal.ofReal ((1 - x₁) ^ b) * ENNReal.ofReal ((1 - x₁) ^ (-b)) = 1 := by
        rw [← ENNReal.ofReal_mul h1xb.le, ← rpow_add h1x]; simp
      have hscale' :
          ∫⁻ t in Set.Ioo 0 (1 - x₁),
              ENNReal.ofReal ((1 - x₁ - t) ^ (c - 1)) * ENNReal.ofReal (t ^ (b - 1)) =
            ENNReal.ofReal ((1 - x₁) ^ b) *
              ∫⁻ u in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((1 - x₁ - (1 - x₁) * u) ^ (c - 1)) *
                  ENNReal.ofReal (u ^ (b - 1)) := by
        rw [show -(b - 1 + 1) = -b by ring] at hscale
        calc
          _ = (ENNReal.ofReal ((1 - x₁) ^ b) * ENNReal.ofReal ((1 - x₁) ^ (-b))) * _ := by
                rw [hcancel, one_mul]
          _ = _ := by rw [mul_assoc, ← hscale]
      have hfact :
          ∫⁻ u in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((1 - x₁ - (1 - x₁) * u) ^ (c - 1)) *
                ENNReal.ofReal (u ^ (b - 1)) =
            ENNReal.ofReal ((1 - x₁) ^ (c - 1)) *
              ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (b - 1) * (1 - u) ^ (c - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have h1u : 0 ≤ 1 - u := by linarith [hu.2]
        rw [show 1 - x₁ - (1 - x₁) * u = (1 - x₁) * (1 - u) by ring, mul_rpow h1x.le h1u,
          ← ENNReal.ofReal_mul (mul_nonneg h1xc.le (rpow_nonneg h1u _)),
          ← ENNReal.ofReal_mul h1xc.le]
        congr 1; ring
      rw [hscale', hfact, lintegral_Ioo_beta hb hc, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hx1p.le hB.le),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hx1p.le hB.le) h1xb.le)]
      congr 2
      have hcomb : (1 - x₁) ^ b * (1 - x₁) ^ (c - 1) = (1 - x₁) ^ (b + c - 1) := by
        rw [← rpow_add h1x]; congr 1; ring
      calc
        x₁ ^ (a - 1) / bivariateBeta a b c * (1 - x₁) ^ b * (1 - x₁) ^ (c - 1)
            = x₁ ^ (a - 1) * ((1 - x₁) ^ b * (1 - x₁) ^ (c - 1)) / bivariateBeta a b c := by ring
        _ = x₁ ^ (a - 1) * (1 - x₁) ^ (b + c - 1) / bivariateBeta a b c := by rw [hcomb]
    · rw [Set.indicator_of_notMem hx₁]
      refine (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp
        ((measurable_bivariateBetaDensity a b c).comp
          (measurable_const.prodMk measurable_id))).aemeasurable).mpr
        (Filter.Eventually.of_forall fun x₂ ↦ ?_)
      have hnot : (x₁, x₂) ∉ simplex2 := fun hmem ↦ by
        rcases mem_simplex2_iff.mp hmem with ⟨h1, h2, h12⟩
        exact hx₁ ⟨h1, by linarith⟩
      simp [bivariateBetaDensity_of_not_mem hnot]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo]
  have hGa := Gamma_pos_of_pos ha; have hGb := Gamma_pos_of_pos hb
  have hGc := Gamma_pos_of_pos hc; have hGbc := Gamma_pos_of_pos (add_pos hb hc)
  have hGs := Gamma_pos_of_pos (show 0 < a + b + c by linarith)
  have hpull2 :
      ∫⁻ x₁ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x₁ ^ (a - 1) * (1 - x₁) ^ (b + c - 1) / bivariateBeta a b c) *
            ENNReal.ofReal (Gamma b * Gamma c / Gamma (b + c)) =
        ENNReal.ofReal ((Gamma b * Gamma c / Gamma (b + c)) / bivariateBeta a b c) *
          ∫⁻ x₁ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x₁ ^ (a - 1) * (1 - x₁) ^ (b + c - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x₁ hx₁ ↦ ?_
    have hp1 : 0 ≤ x₁ ^ (a - 1) * (1 - x₁) ^ (b + c - 1) / bivariateBeta a b c :=
      div_nonneg (mul_nonneg (rpow_nonneg hx₁.1.le _) (rpow_nonneg (by linarith [hx₁.2]) _)) hB.le
    rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hpull2, lintegral_Ioo_beta ha (add_pos hb hc), ← ENNReal.ofReal_mul (by positivity),
    bivariateBeta_def]
  have hprod :
      (Gamma b * Gamma c / Gamma (b + c)) / (Gamma a * Gamma b * Gamma c / Gamma (a + b + c)) *
        (Gamma a * Gamma (b + c) / Gamma (a + (b + c))) = 1 := by
    rw [← add_assoc a b c]
    field_simp [hGa.ne', hGb.ne', hGc.ne', hGbc.ne', hGs.ne']
  rw [hprod, ENNReal.ofReal_one]

/-! ### Proposition 2: Exact Fisher Information Matrix and Positive Definiteness -/

private theorem hasDerivAt_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ log (Gamma t)) (digamma x) x :=
  hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

/-- First partial derivative of `exactPotential` with respect to `a`. -/
theorem hasDerivAt_exactPotential_a {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (fun t ↦ exactPotential t b c) (exactDualCoord a b c 0) a := by
  rw [show (fun t ↦ exactPotential t b c) =
      fun t ↦ log (Gamma t) + log (Gamma b) + log (Gamma c) - log (Gamma (t + b + c)) from
        funext fun t ↦ exactPotential_def t b c, exactDualCoord_zero]
  have hs : HasDerivAt (fun t ↦ t + b + c) 1 a :=
    ((hasDerivAt_id' a).add_const b).add_const c
  have h2 : HasDerivAt (fun t ↦ log (Gamma (t + b + c))) (digamma (a + b + c)) a := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma_of_pos (show 0 < a + b + c by linarith)).comp a hs
  exact (((hasDerivAt_log_Gamma_of_pos ha).add_const _).add_const _).sub h2

/-- First partial derivative of `exactPotential` with respect to `b`. -/
theorem hasDerivAt_exactPotential_b {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (fun t ↦ exactPotential a t c) (exactDualCoord a b c 1) b := by
  rw [show (fun t ↦ exactPotential a t c) =
      fun t ↦ log (Gamma a) + log (Gamma t) + log (Gamma c) - log (Gamma (a + t + c)) from
        funext fun t ↦ exactPotential_def a t c, exactDualCoord_one]
  have hs : HasDerivAt (fun t ↦ a + t + c) 1 b :=
    ((hasDerivAt_id' b).const_add a).add_const c
  have h2 : HasDerivAt (fun t ↦ log (Gamma (a + t + c))) (digamma (a + b + c)) b := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma_of_pos (show 0 < a + b + c by linarith)).comp b hs
  exact (((hasDerivAt_log_Gamma_of_pos hb).const_add _).add_const _).sub h2

/-- First partial derivative of `exactPotential` with respect to `c`. -/
theorem hasDerivAt_exactPotential_c {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (fun t ↦ exactPotential a b t) (exactDualCoord a b c 2) c := by
  rw [show (fun t ↦ exactPotential a b t) =
      fun t ↦ log (Gamma a) + log (Gamma b) + log (Gamma t) - log (Gamma (a + b + t)) from
        funext fun t ↦ exactPotential_def a b t, exactDualCoord_two]
  have hs : HasDerivAt (fun t ↦ a + b + t) 1 c := (hasDerivAt_id' c).const_add (a + b)
  have h2 : HasDerivAt (fun t ↦ log (Gamma (a + b + t))) (digamma (a + b + c)) c := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma_of_pos (show 0 < a + b + c by linarith)).comp c hs
  exact ((hasDerivAt_log_Gamma_of_pos hc).const_add (log (Gamma a) + log (Gamma b))).sub h2

/-- First partial derivative of `logLikelihood` with respect to `a` on `simplex2`. -/
theorem hasDerivAt_logLikelihood_a {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    HasDerivAt (fun t ↦ logLikelihood t b c x) (suffStat x 0 - exactDualCoord a b c 0) a := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [Ioi_mem_nhds ha] with t ht; exact logLikelihood_eq ht hb hc hx)
  have hlin : HasDerivAt (fun t ↦ baseMeasureLog x + t * suffStat x 0 +
      b * suffStat x 1 + c * suffStat x 2) (suffStat x 0) a := by
    have h0 : HasDerivAt (fun t ↦ t * suffStat x 0) (suffStat x 0) a := by
      simpa using (hasDerivAt_id' a).mul_const (suffStat x 0)
    exact ((h0.const_add (baseMeasureLog x)).add_const (b * suffStat x 1)).add_const
      (c * suffStat x 2)
  exact hlin.sub (hasDerivAt_exactPotential_a ha hb hc)

/-- First partial derivative of `logLikelihood` with respect to `b` on `simplex2`. -/
theorem hasDerivAt_logLikelihood_b {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    HasDerivAt (fun t ↦ logLikelihood a t c x) (suffStat x 1 - exactDualCoord a b c 1) b := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [Ioi_mem_nhds hb] with t ht; exact logLikelihood_eq ha ht hc hx)
  have hlin : HasDerivAt (fun t ↦ baseMeasureLog x + a * suffStat x 0 +
      t * suffStat x 1 + c * suffStat x 2) (suffStat x 1) b := by
    have h0 : HasDerivAt (fun t ↦ t * suffStat x 1) (suffStat x 1) b := by
      simpa using (hasDerivAt_id' b).mul_const (suffStat x 1)
    exact (h0.const_add (baseMeasureLog x + a * suffStat x 0)).add_const (c * suffStat x 2)
  exact hlin.sub (hasDerivAt_exactPotential_b ha hb hc)

/-- First partial derivative of `logLikelihood` with respect to `c` on `simplex2`. -/
theorem hasDerivAt_logLikelihood_c {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    HasDerivAt (fun t ↦ logLikelihood a b t x) (suffStat x 2 - exactDualCoord a b c 2) c := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [Ioi_mem_nhds hc] with t ht; exact logLikelihood_eq ha hb ht hx)
  have hlin : HasDerivAt (fun t ↦ baseMeasureLog x + a * suffStat x 0 +
      b * suffStat x 1 + t * suffStat x 2) (suffStat x 2) c := by
    have h0 : HasDerivAt (fun t ↦ t * suffStat x 2) (suffStat x 2) c := by
      simpa using (hasDerivAt_id' c).mul_const (suffStat x 2)
    exact h0.const_add (baseMeasureLog x + a * suffStat x 0 + b * suffStat x 1)
  exact hlin.sub (hasDerivAt_exactPotential_c ha hb hc)

/-- Derivative of the real digamma function on `(0, ∞)` is the trigamma function `polygamma 1`. -/
theorem hasDerivAt_digamma_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt digamma (polygamma 1 t) t := by
  have hd : DifferentiableAt ℝ digamma t := by
    rw [← show polygamma 0 = digamma from funext polygamma_zero]
    exact differentiableAt_polygamma 0 fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [polygamma_one]
  exact hd.hasDerivAt

private theorem hasDerivAt_Gamma_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt Gamma (Gamma t * digamma t) t := by
  have h1 : HasDerivAt (fun s ↦ exp (log (Gamma s))) (Gamma t * digamma t) t := by
    have hcomp := (hasDerivAt_exp (log (Gamma t))).comp t (hasDerivAt_log_Gamma_of_pos ht)
    rwa [exp_log (Gamma_pos_of_pos ht)] at hcomp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (exp_log (Gamma_pos_of_pos hs)).symm

/-- Trigamma identity `ψ'(t) = Γ''(t) / Γ(t) - ψ(t)²` for `t > 0`. -/
theorem polygamma_one_eq_deriv_deriv_Gamma_div_sub_sq {t : ℝ} (ht : 0 < t) :
    polygamma 1 t = deriv (deriv Gamma) t / Gamma t - (digamma t) ^ 2 := by
  have hev : deriv Gamma =ᶠ[nhds t] fun s ↦ Gamma s * digamma s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_Gamma_of_pos hs).deriv
  have hd2 := ((hasDerivAt_Gamma_of_pos ht).mul
    (hasDerivAt_digamma_of_pos ht)).congr_of_eventuallyEq hev
  rw [hd2.deriv]
  field_simp [(Gamma_pos_of_pos ht).ne']
  ring

/-- Partial derivatives of `exactDualCoord` with respect to `a`. -/
theorem hasDerivAt_exactDualCoord_a {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i : Fin 3) :
    HasDerivAt (fun t ↦ exactDualCoord t b c i) (exactFisherMatrix a b c i 0) a := by
  have hds : HasDerivAt (fun t ↦ digamma (t + b + c)) (polygamma 1 (a + b + c)) a := by
    simpa [Function.comp_def] using
      (hasDerivAt_digamma_of_pos (show 0 < a + b + c by linarith)).comp a
        (((hasDerivAt_id' a).add_const b).add_const c)
  match i with
  | 0 =>
    have h0 : HasDerivAt (fun t ↦ digamma t - digamma (t + b + c))
        (polygamma 1 a - polygamma 1 (a + b + c)) a :=
      (hasDerivAt_digamma_of_pos ha).sub hds
    simpa [exactDualCoord_zero, exactFisherMatrix_def] using h0
  | 1 => simpa [exactDualCoord_one, exactFisherMatrix_def] using hds.const_sub (digamma b)
  | 2 => simpa [exactDualCoord_two, exactFisherMatrix_def] using hds.const_sub (digamma c)

/-- Partial derivatives of `exactDualCoord` with respect to `b`. -/
theorem hasDerivAt_exactDualCoord_b {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i : Fin 3) :
    HasDerivAt (fun t ↦ exactDualCoord a t c i) (exactFisherMatrix a b c i 1) b := by
  have hds : HasDerivAt (fun t ↦ digamma (a + t + c)) (polygamma 1 (a + b + c)) b := by
    simpa [Function.comp_def] using
      (hasDerivAt_digamma_of_pos (show 0 < a + b + c by linarith)).comp b
        (((hasDerivAt_id' b).const_add a).add_const c)
  match i with
  | 0 => simpa [exactDualCoord_zero, exactFisherMatrix_def] using hds.const_sub (digamma a)
  | 1 =>
    have h1 : HasDerivAt (fun t ↦ digamma t - digamma (a + t + c))
        (polygamma 1 b - polygamma 1 (a + b + c)) b :=
      (hasDerivAt_digamma_of_pos hb).sub hds
    simpa [exactDualCoord_one, exactFisherMatrix_def] using h1
  | 2 => simpa [exactDualCoord_two, exactFisherMatrix_def] using hds.const_sub (digamma c)

/-- Partial derivatives of `exactDualCoord` with respect to `c`. -/
theorem hasDerivAt_exactDualCoord_c {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i : Fin 3) :
    HasDerivAt (fun t ↦ exactDualCoord a b t i) (exactFisherMatrix a b c i 2) c := by
  have hds : HasDerivAt (fun t ↦ digamma (a + b + t)) (polygamma 1 (a + b + c)) c := by
    simpa [Function.comp_def] using
      (hasDerivAt_digamma_of_pos (show 0 < a + b + c by linarith)).comp c
        ((hasDerivAt_id' c).const_add (a + b))
  match i with
  | 0 => simpa [exactDualCoord_zero, exactFisherMatrix_def] using hds.const_sub (digamma a)
  | 1 => simpa [exactDualCoord_one, exactFisherMatrix_def] using hds.const_sub (digamma b)
  | 2 =>
    have h2 : HasDerivAt (fun t ↦ digamma t - digamma (a + b + t))
        (polygamma 1 c - polygamma 1 (a + b + c)) c :=
      (hasDerivAt_digamma_of_pos hc).sub hds
    simpa [exactDualCoord_two, exactFisherMatrix_def] using h2

/-- Unified partial derivative formula `∂_j η_i = G_{i, j}` for all 9 entries. -/
theorem hasDerivAt_exactDualCoord {θ : Fin 3 → ℝ} (hθ : θ ∈ paramDomain) (i j : Fin 3) :
    HasDerivAt
      (fun t ↦ exactDualCoord (Function.update θ j t 0) (Function.update θ j t 1)
        (Function.update θ j t 2) i)
      (exactFisherMatrix (θ 0) (θ 1) (θ 2) i j) (θ j) := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  fin_cases j
  · simpa [Function.update] using hasDerivAt_exactDualCoord_a h0 h1 h2 i
  · simpa [Function.update] using hasDerivAt_exactDualCoord_b h0 h1 h2 i
  · simpa [Function.update] using hasDerivAt_exactDualCoord_c h0 h1 h2 i

private theorem hasDerivAt_logLikelihood_coord {θ : Fin 3 → ℝ} (hθ : θ ∈ paramDomain)
    (j : Fin 3) {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    HasDerivAt
      (fun t ↦ logLikelihood (Function.update θ j t 0) (Function.update θ j t 1)
        (Function.update θ j t 2) x)
      (suffStat x j - exactDualCoord (θ 0) (θ 1) (θ 2) j) (θ j) := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  fin_cases j
  · simpa [Function.update] using hasDerivAt_logLikelihood_a h0 h1 h2 hx
  · simpa [Function.update] using hasDerivAt_logLikelihood_b h0 h1 h2 hx
  · simpa [Function.update] using hasDerivAt_logLikelihood_c h0 h1 h2 hx

/-- Symmetry of the exact Fisher information matrix. -/
theorem exactFisherMatrix_isHermitian (a b c : ℝ) :
    (exactFisherMatrix a b c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exactFisherMatrix_def]

/-- Exact Fisher identity (eq. `e0`): `G_{i, j} = -E[∂_i ∂_j log p_θ(X)]` on `(0, ∞)³`. -/
theorem exactFisherMatrix_eq_neg_integral_hess_logLikelihood {θ : Fin 3 → ℝ}
    (hθ : θ ∈ paramDomain) (i j : Fin 3) :
    -∫ x, deriv (fun u ↦ deriv (fun v ↦
        logLikelihood
          (Function.update (Function.update θ i u) j v 0)
          (Function.update (Function.update θ i u) j v 1)
          (Function.update (Function.update θ i u) j v 2) x)
        (Function.update θ i u j)) (θ i) ∂(bivariateBetaMeasure (θ 0) (θ 1) (θ 2)) =
      exactFisherMatrix (θ 0) (θ 1) (θ 2) i j := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  have hprob := isProbabilityMeasure_bivariateBetaMeasure h0 h1 h2
  have hmem_nhds : ∀ᶠ u in nhds (θ i), Function.update θ i u ∈ paramDomain := by
    have hpos : 0 < θ i := by fin_cases i <;> assumption
    filter_upwards [Ioi_mem_nhds hpos] with u hu
    rw [mem_paramDomain_iff]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hi : (0 : Fin 3) = i
      · subst hi; simpa using hu
      · simpa [hi] using h0
    · by_cases hi : (1 : Fin 3) = i
      · subst hi; simpa using hu
      · simpa [hi] using h1
    · by_cases hi : (2 : Fin 3) = i
      · subst hi; simpa using hu
      · simpa [hi] using h2
  have hae : ∀ᵐ x ∂(bivariateBetaMeasure (θ 0) (θ 1) (θ 2)),
      deriv (fun u ↦ deriv (fun v ↦
        logLikelihood
          (Function.update (Function.update θ i u) j v 0)
          (Function.update (Function.update θ i u) j v 1)
          (Function.update (Function.update θ i u) j v 2) x)
        (Function.update θ i u j)) (θ i) =
      -(exactFisherMatrix (θ 0) (θ 1) (θ 2) i j) := by
    have hs : ∀ᵐ x ∂(bivariateBetaMeasure (θ 0) (θ 1) (θ 2)), x ∈ simplex2 := by
      rw [ae_iff]; exact bivariateBetaMeasure_simplex2_compl (θ 0) (θ 1) (θ 2)
    filter_upwards [hs] with x hx
    have hev : (fun u ↦ deriv (fun v ↦
        logLikelihood
          (Function.update (Function.update θ i u) j v 0)
          (Function.update (Function.update θ i u) j v 1)
          (Function.update (Function.update θ i u) j v 2) x)
        (Function.update θ i u j)) =ᶠ[nhds (θ i)]
        fun u ↦ suffStat x j - exactDualCoord (Function.update θ i u 0)
          (Function.update θ i u 1) (Function.update θ i u 2) j := by
      filter_upwards [hmem_nhds] with u hu
      exact (hasDerivAt_logLikelihood_coord hu j hx).deriv
    have hd := (hasDerivAt_exactDualCoord hθ j i).const_sub (suffStat x j)
    have hsym : exactFisherMatrix (θ 0) (θ 1) (θ 2) j i =
        exactFisherMatrix (θ 0) (θ 1) (θ 2) i j := by
      simpa using congr_fun (congr_fun (exactFisherMatrix_isHermitian (θ 0) (θ 1) (θ 2)) i) j
    rw [(hd.congr_of_eventuallyEq hev).deriv, hsym]
  rw [integral_congr_ae hae, integral_const]
  simp [Measure.real, measure_univ]

private theorem strictAntiOn_one_sub_exp_div :
    StrictAntiOn (fun s : ℝ ↦ (1 - exp (-s)) / s) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact ((continuous_const.sub (continuous_exp.comp continuous_neg)).continuousOn).div
      continuousOn_id fun _ hs ↦ ne_of_gt hs
  · intro s hs
    have hs' : 0 < s := by simpa [interior_Ioi] using hs
    have hnum : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) (exp (-s)) s := by
      simpa using ((hasDerivAt_id' s).neg.exp).const_sub (1 : ℝ)
    have hd : HasDerivAt (fun u : ℝ ↦ (1 - exp (-u)) / u)
        ((exp (-s) * s - (1 - exp (-s)) * 1) / s ^ 2) s :=
      hnum.div (hasDerivAt_id' s) hs'.ne'
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hs')
    have hmul : (s + 1) * exp (-s) < exp s * exp (-s) :=
      mul_lt_mul_of_pos_right (add_one_lt_exp hs'.ne') (exp_pos (-s))
    rw [← exp_add, add_neg_cancel, exp_zero] at hmul
    linarith

private theorem mul_polygamma_one_eq_integral {x : ℝ} (hx : 0 < x) :
    x * polygamma 1 x = ∫ u in Set.Ioi (0 : ℝ), (u / x) * exp (-u) / (1 - exp (-(u / x))) := by
  have hint := neg_one_pow_mul_polygamma_eq_integral (m := 1) le_rfl hx
  simp only [pow_one, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at hint
  have hcomp := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ t * exp (-x * t) / (1 - exp (-t))) 0 (inv_pos.mpr hx)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
  rw [hint, ← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show -x * (x⁻¹ * u) = -u by field_simp [hx.ne'], inv_mul_eq_div]

/-- Strict anti-monotonicity of `x ↦ x * ψ'(x)` on `(0, ∞)`. -/
theorem strictAntiOn_mul_polygamma_one_Ioi :
    StrictAntiOn (fun x : ℝ ↦ x * polygamma 1 x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [mul_polygamma_one_eq_integral hx, mul_polygamma_one_eq_integral hy]
  have hint_fn : ∀ z : ℝ, 0 < z →
      IntegrableOn (fun u : ℝ ↦ (u / z) * exp (-u) / (1 - exp (-(u / z)))) (Set.Ioi 0) := by
    intro z hz
    have h0 := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl hz
    simp only [pow_one] at h0
    have h1 := ((integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ t * exp (-z * t) / (1 - exp (-t))) 0 (inv_pos.mpr hz)).mpr (by simpa using h0))
    refine h1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show -z * (z⁻¹ * u) = -u by field_simp [hz.ne'], inv_mul_eq_div]
  have hintx := hint_fn x hx; have hinty := hint_fn y hy
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      (u / y) * exp (-u) / (1 - exp (-(u / y))) <
        (u / x) * exp (-u) / (1 - exp (-(u / x))) := by
    intro u hu
    have hux : 0 < u / x := div_pos hu hx
    have huy : 0 < u / y := div_pos hu hy
    have hanti := strictAntiOn_one_sub_exp_div huy hux (div_lt_div_of_pos_left hu hx hxy)
    have hdenx : 0 < 1 - exp (-(u / x)) := by
      have : exp (-(u / x)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hux); linarith
    have hinv := inv_strictAnti₀ (div_pos hdenx hux) hanti
    have heq : ∀ z : ℝ, (u / z) * exp (-u) / (1 - exp (-(u / z))) =
        exp (-u) * ((1 - exp (-(u / z))) / (u / z))⁻¹ := fun z ↦ by rw [inv_div]; ring
    rw [heq y, heq x]
    exact mul_lt_mul_of_pos_left hinv (exp_pos (-u))
  have hdiff_pos : 0 < ∫ u in Set.Ioi (0 : ℝ),
      ((u / x) * exp (-u) / (1 - exp (-(u / x))) -
        (u / y) * exp (-u) / (1 - exp (-(u / y)))) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun u : ℝ ↦
          (u / x) * exp (-u) / (1 - exp (-(u / x))) -
            (u / y) * exp (-u) / (1 - exp (-(u / y)))) ∩ Set.Ioi 0 = Set.Ioi 0 := by
        ext u; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        exact fun hu ↦ sub_ne_zero.mpr (hpt u hu).ne'
      rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ sub_nonneg.mpr (hpt u hu).le
    · exact hintx.sub hinty
  rw [integral_sub hintx hinty] at hdiff_pos
  linarith

private theorem polygamma_one_pos {x : ℝ} (hx : 0 < x) : 0 < polygamma 1 x := by
  simpa using neg_one_pow_mul_polygamma_pos (m := 1) le_rfl hx

/-- Strict superadditivity of `1 / ψ'` on three positive reals. -/
theorem inv_polygamma_one_add_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (polygamma 1 a)⁻¹ + (polygamma 1 b)⁻¹ + (polygamma 1 c)⁻¹ <
      (polygamma 1 (a + b + c))⁻¹ := by
  set s := a + b + c
  have hs : 0 < s := by linarith
  have hps := polygamma_one_pos hs
  have hstep : ∀ x : ℝ, 0 < x → x < s → (polygamma 1 x)⁻¹ < (x / s) * (polygamma 1 s)⁻¹ := by
    intro x hx hxs
    have hpx := polygamma_one_pos hx
    have hlt := strictAntiOn_mul_polygamma_one_Ioi hx hs hxs
    rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, mul_one,
      div_lt_div_iff₀ hpx (mul_pos hs hps)]
    linarith
  have h1 := hstep a ha (by linarith)
  have h2 := hstep b hb (by linarith)
  have h3 := hstep c hc (by linarith)
  have hsum : (a / s + b / s + c / s) * (polygamma 1 s)⁻¹ = (polygamma 1 s)⁻¹ := by
    rw [← add_div, ← add_div, div_self hs.ne', one_mul]
  linarith

/-- Positivity of the exact Fisher determinant on `(0, ∞)³`. -/
theorem exactFisherDet_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < exactFisherDet a b c := by
  rw [exactFisherDet_def]
  have hpa := polygamma_one_pos ha; have hpb := polygamma_one_pos hb
  have hpc := polygamma_one_pos hc; have hps := polygamma_one_pos (show 0 < a + b + c by linarith)
  have hfactor :
      polygamma 1 a * polygamma 1 b * polygamma 1 c -
        polygamma 1 (a + b + c) *
          (polygamma 1 a * polygamma 1 b +
            polygamma 1 a * polygamma 1 c +
            polygamma 1 b * polygamma 1 c) =
      polygamma 1 a * polygamma 1 b * polygamma 1 c * polygamma 1 (a + b + c) *
        ((polygamma 1 (a + b + c))⁻¹ -
          ((polygamma 1 a)⁻¹ + (polygamma 1 b)⁻¹ + (polygamma 1 c)⁻¹)) := by
    field_simp [hpa.ne', hpb.ne', hpc.ne', hps.ne']
    ring
  rw [hfactor]
  have hdiff := sub_pos.mpr (inv_polygamma_one_add_lt ha hb hc)
  positivity

/-- The determinant of `exactFisherMatrix a b c` equals `exactFisherDet a b c`. -/
theorem det_exactFisherMatrix_eq (a b c : ℝ) :
    (exactFisherMatrix a b c).det = exactFisherDet a b c := by
  rw [exactFisherMatrix_def, exactFisherDet_def, Matrix.det_fin_three]; simp; ring

/-- Proposition 2: `exactFisherMatrix a b c` is strictly positive definite on `(0, ∞)³`. -/
theorem exactFisherMatrix_posDef {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (exactFisherMatrix a b c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (exactFisherMatrix_isHermitian a b c) ?_
  intro v hv
  set pa := polygamma 1 a; set pb := polygamma 1 b
  set pc := polygamma 1 c; set ps := polygamma 1 (a + b + c)
  have hpa : 0 < pa := polygamma_one_pos ha
  have hpb : 0 < pb := polygamma_one_pos hb
  have hpc : 0 < pc := polygamma_one_pos hc
  have hps : 0 < ps := polygamma_one_pos (show 0 < a + b + c by linarith)
  have hq : star v ⬝ᵥ (exactFisherMatrix a b c *ᵥ v) =
      pa * v 0 ^ 2 + pb * v 1 ^ 2 + pc * v 2 ^ 2 - ps * (v 0 + v 1 + v 2) ^ 2 := by
    simp [exactFisherMatrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three, pa, pb, pc, ps]
    ring
  rw [hq]
  have hcs : (v 0 + v 1 + v 2) ^ 2 ≤
      (pa * v 0 ^ 2 + pb * v 1 ^ 2 + pc * v 2 ^ 2) * (pa⁻¹ + pb⁻¹ + pc⁻¹) := by
    have hdiff : (pa * v 0 ^ 2 + pb * v 1 ^ 2 + pc * v 2 ^ 2) * (pa⁻¹ + pb⁻¹ + pc⁻¹) -
        (v 0 + v 1 + v 2) ^ 2 = (pa * v 0 - pb * v 1) ^ 2 / (pa * pb) +
          (pa * v 0 - pc * v 2) ^ 2 / (pa * pc) + (pb * v 1 - pc * v 2) ^ 2 / (pb * pc) := by
      field_simp [hpa.ne', hpb.ne', hpc.ne']; ring
    have hnn : 0 ≤ (pa * v 0 - pb * v 1) ^ 2 / (pa * pb) +
        (pa * v 0 - pc * v 2) ^ 2 / (pa * pc) + (pb * v 1 - pc * v 2) ^ 2 / (pb * pc) := by
      positivity
    linarith
  have hsum_pos : 0 < pa * v 0 ^ 2 + pb * v 1 ^ 2 + pc * v 2 ^ 2 := by
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    rcases hne with h0 | h1 | h2
    · have := mul_pos hpa (sq_pos_of_ne_zero h0); nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    · have := mul_pos hpb (sq_pos_of_ne_zero h1); nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    · have := mul_pos hpc (sq_pos_of_ne_zero h2); nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hlt : ps * (pa⁻¹ + pb⁻¹ + pc⁻¹) < 1 := by
    have h := mul_lt_mul_of_pos_left (inv_polygamma_one_add_lt ha hb hc) hps
    rwa [mul_inv_cancel₀ hps.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left hcs hps.le
  have h2 := mul_lt_mul_of_pos_right hlt hsum_pos
  linarith

/-- Right inversion identity `G(a, b, c) * G(a, b, c)⁻¹ = 1` on `(0, ∞)³`. -/
theorem exactFisherMatrix_mul_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    exactFisherMatrix a b c * exactFisherInv a b c = 1 := by
  have hd : exactFisherDet a b c ≠ 0 := (exactFisherDet_pos ha hb hc).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exactFisherMatrix_def, exactFisherInv_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hd] <;>
    simp only [exactFisherDet_def] <;>
    ring

/-- Left inversion identity `G(a, b, c)⁻¹ * G(a, b, c) = 1` on `(0, ∞)³`. -/
theorem exactFisherInv_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    exactFisherInv a b c * exactFisherMatrix a b c = 1 := by
  have hd : exactFisherDet a b c ≠ 0 := (exactFisherDet_pos ha hb hc).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exactFisherMatrix_def, exactFisherInv_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hd] <;>
    simp only [exactFisherDet_def] <;>
    ring

/-- Legendre duality relation `Ψ(η) = a η₁ + b η₂ + c η₃ - Φ(a, b, c)`. -/
theorem exactDualPotential_eq_legendre (a b c : ℝ) :
    exactDualPotential a b c =
      a * exactDualCoord a b c 0 + b * exactDualCoord a b c 1 + c * exactDualCoord a b c 2 -
        exactPotential a b c := by
  rw [exactDualPotential_def, exactDualCoord_zero, exactDualCoord_one, exactDualCoord_two,
    exactPotential_def]
  ring

/-- Every exact dual coordinate `η_i = ψ(θ_i) - ψ(a + b + c)` is strictly negative on `(0, ∞)³`. -/
theorem exactDualCoord_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Fin 3) :
    exactDualCoord a b c i < 0 := by
  have hs : 0 < a + b + c := by linarith
  match i with
  | 0 => rw [exactDualCoord_zero]; exact sub_neg.mpr (strictMonoOn_digamma_Ioi ha hs (by linarith))
  | 1 => rw [exactDualCoord_one]; exact sub_neg.mpr (strictMonoOn_digamma_Ioi hb hs (by linarith))
  | 2 => rw [exactDualCoord_two]; exact sub_neg.mpr (strictMonoOn_digamma_Ioi hc hs (by linarith))

/-! ### Canonical Exponential-Family Bridge (`PaperLib.Statistics.ExponentialFamily`) -/

/-- Base Lebesgue carrier density `a(x) = 1_{Δ₂}(x) exp(C(x))` for the three-parameter bivariate
Beta exponential family. -/
noncomputable def bivariateBetaCarrier (x : ℝ × ℝ) : ℝ :=
  simplex2.indicator (fun y ↦ exp (baseMeasureLog y)) x

theorem bivariateBetaCarrier_def (x : ℝ × ℝ) :
    bivariateBetaCarrier x = simplex2.indicator (fun y ↦ exp (baseMeasureLog y)) x := by
  rfl

private theorem bivariateBetaCarrier_nonneg (x : ℝ × ℝ) :
    0 ≤ bivariateBetaCarrier x := by
  rw [bivariateBetaCarrier_def]
  exact Set.indicator_nonneg (fun y _ ↦ (exp_pos _).le) x

private theorem measurable_bivariateBetaCarrier :
    Measurable bivariateBetaCarrier := by
  rw [show bivariateBetaCarrier = simplex2.indicator (fun y ↦ exp (baseMeasureLog y)) from
    funext bivariateBetaCarrier_def]
  refine (Real.continuous_exp.measurable.comp ?_).indicator isOpen_simplex2.measurableSet
  rw [show baseMeasureLog = fun y : ℝ × ℝ ↦ -log y.1 - log y.2 - log (1 - y.1 - y.2) from
    funext baseMeasureLog_def]
  fun_prop

private theorem measurable_suffStat :
    Measurable suffStat := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · rw [show (fun x ↦ suffStat x ⟨0, by decide⟩) = fun x : ℝ × ℝ ↦ log x.1 from
      funext suffStat_zero]
    fun_prop
  · rw [show (fun x ↦ suffStat x ⟨1, by decide⟩) = fun x : ℝ × ℝ ↦ log x.2 from
      funext suffStat_one]
    fun_prop
  · rw [show (fun x ↦ suffStat x ⟨2, by decide⟩) = fun x : ℝ × ℝ ↦ log (1 - x.1 - x.2) from
      funext suffStat_two]
    fun_prop

private theorem exp_exactPotential_eq_bivariateBeta {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    exp (exactPotential a b c) = bivariateBeta a b c := by
  have hGa := Gamma_pos_of_pos ha
  have hGb := Gamma_pos_of_pos hb
  have hGc := Gamma_pos_of_pos hc
  have hGs := Gamma_pos_of_pos (show 0 < a + b + c by linarith)
  rw [exactPotential_def, bivariateBeta_def]
  simp only [exp_add, exp_sub, exp_log hGa, exp_log hGb, exp_log hGc, exp_log hGs]

private theorem expFamilyIntegrand_bivariateBeta_eq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : ℝ × ℝ) :
    ProbabilityTheory.expFamilyIntegrand bivariateBetaCarrier suffStat ![a, b, c] x =
      bivariateBetaDensity a b c x * bivariateBeta a b c := by
  rw [ProbabilityTheory.expFamilyIntegrand_apply, bivariateBetaCarrier_def]
  by_cases hx : x ∈ simplex2
  · rw [Set.indicator_of_mem hx, bivariateBetaDensity_eq_exp_family ha hb hc hx,
      ← exp_exactPotential_eq_bivariateBeta ha hb hc, ← exp_add, ← exp_add]
    congr 1
    simp [Fin.sum_univ_three]
    ring
  · rw [Set.indicator_of_notMem hx, zero_mul, bivariateBetaDensity_of_not_mem hx, zero_mul]

private theorem bivariateBetaDensity_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x : ℝ × ℝ) : 0 ≤ bivariateBetaDensity a b c x := by
  by_cases hx : x ∈ simplex2
  · exact (bivariateBetaDensity_pos ha hb hc hx).le
  · rw [bivariateBetaDensity_of_not_mem hx]

private theorem integrable_and_integral_bivariateBetaDensity {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Integrable (bivariateBetaDensity a b c) volume ∧
      ∫ x, bivariateBetaDensity a b c x ∂volume = 1 := by
  have hprob := isProbabilityMeasure_bivariateBetaMeasure ha hb hc
  have hmeas : AEMeasurable (bivariateBetaDensity a b c) volume :=
    (measurable_bivariateBetaDensity a b c).aemeasurable
  have hlint : ∫⁻ x, ENNReal.ofReal (bivariateBetaDensity a b c x) ∂volume = 1 := by
    have hu := hprob.measure_univ
    rwa [bivariateBetaMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  have hfin : HasFiniteIntegral (bivariateBetaDensity a b c) volume := by
    rw [HasFiniteIntegral]
    have hnorm : (fun x ↦ ‖bivariateBetaDensity a b c x‖ₑ) =
        fun x ↦ ENNReal.ofReal (bivariateBetaDensity a b c x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (bivariateBetaDensity_nonneg ha hb hc x)]
    rw [hnorm, hlint]
    exact ENNReal.one_lt_top
  refine ⟨⟨hmeas.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (bivariateBetaDensity_nonneg ha hb hc)) hmeas.aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Identification of the bivariate Beta normalizing constant `B(a, b, c)` with the canonical
exponential-family partition function `ProbabilityTheory.partitionFn`. -/
theorem bivariateBeta_eq_partitionFn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    bivariateBeta a b c =
      ProbabilityTheory.partitionFn volume bivariateBetaCarrier suffStat ![a, b, c] := by
  rw [ProbabilityTheory.partitionFn_def,
    integral_congr_ae (Filter.Eventually.of_forall (expFamilyIntegrand_bivariateBeta_eq ha hb hc)),
    integral_mul_const, (integrable_and_integral_bivariateBetaDensity ha hb hc).2, one_mul]

/-- Identification of `exactPotential a b c` with the canonical exponential-family log-partition
function `ProbabilityTheory.logPartition`. -/
theorem exactPotential_eq_logPartition {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    exactPotential a b c =
      ProbabilityTheory.logPartition volume bivariateBetaCarrier suffStat ![a, b, c] := by
  rw [ProbabilityTheory.logPartition_def, ← bivariateBeta_eq_partitionFn ha hb hc,
    ← exp_exactPotential_eq_bivariateBeta ha hb hc, log_exp]

/-- Every positive parameter triple `(a, b, c) ∈ (0, ∞)³` belongs to
`ProbabilityTheory.naturalParamDomain volume bivariateBetaCarrier suffStat`. -/
theorem mem_naturalParamDomain_bivariateBeta {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ![a, b, c] ∈ ProbabilityTheory.naturalParamDomain volume bivariateBetaCarrier suffStat := by
  rw [ProbabilityTheory.mem_naturalParamDomain_iff]
  refine ⟨?_, ?_⟩
  · rw [show ProbabilityTheory.expFamilyIntegrand bivariateBetaCarrier suffStat ![a, b, c] =
        fun x ↦ bivariateBetaDensity a b c x * bivariateBeta a b c from
      funext (expFamilyIntegrand_bivariateBeta_eq ha hb hc)]
    exact (integrable_and_integral_bivariateBetaDensity ha hb hc).1.mul_const _
  · rw [← bivariateBeta_eq_partitionFn ha hb hc]
    exact bivariateBeta_pos ha hb hc

/-- Identification of `bivariateBetaMeasure a b c` with the canonical exponential-family
probability measure `ProbabilityTheory.expFamilyMeasure`. -/
theorem bivariateBetaMeasure_eq_expFamilyMeasure {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    bivariateBetaMeasure a b c =
      ProbabilityTheory.expFamilyMeasure volume bivariateBetaCarrier suffStat ![a, b, c] := by
  rw [bivariateBetaMeasure_def, ProbabilityTheory.expFamilyMeasure_def]
  congr 1
  ext x
  rw [ProbabilityTheory.expFamilyPDFReal_eq_div (mem_naturalParamDomain_bivariateBeta ha hb hc),
    expFamilyIntegrand_bivariateBeta_eq ha hb hc, ← bivariateBeta_eq_partitionFn ha hb hc,
    mul_div_cancel_right₀ _ (bivariateBeta_pos ha hb hc).ne']

private theorem isOpen_paramDomain : IsOpen paramDomain := by
  have heq : paramDomain =
      {θ : Fin 3 → ℝ | 0 < θ 0} ∩ ({θ : Fin 3 → ℝ | 0 < θ 1} ∩ {θ : Fin 3 → ℝ | 0 < θ 2}) := by
    ext θ
    simp [mem_paramDomain_iff]
  rw [heq]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2)))

private theorem paramDomain_subset_naturalParamDomain :
    paramDomain ⊆ ProbabilityTheory.naturalParamDomain volume bivariateBetaCarrier suffStat := by
  intro θ hθ
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  have heq : θ = ![θ 0, θ 1, θ 2] := by
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact mem_naturalParamDomain_bivariateBeta h0 h1 h2

private theorem update_mem_paramDomain_eventually {θ : Fin 3 → ℝ} (hθ : θ ∈ paramDomain)
    (j : Fin 3) :
    ∀ᶠ t in nhds (θ j), Function.update θ j t ∈ paramDomain := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  have hpos : 0 < θ j := by fin_cases j <;> assumption
  filter_upwards [Ioi_mem_nhds hpos] with t ht
  rw [mem_paramDomain_iff]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hj : (0 : Fin 3) = j
    · subst hj; simpa using ht
    · simpa [hj] using h0
  · by_cases hj : (1 : Fin 3) = j
    · subst hj; simpa using ht
    · simpa [hj] using h1
  · by_cases hj : (2 : Fin 3) = j
    · subst hj; simpa using ht
    · simpa [hj] using h2

/-- Identification of the exact dual coordinate `η_j = ψ(θ_j) - ψ(a + b + c)` with the canonical
exponential-family mean parameter `ProbabilityTheory.expFamilyMeanParam`. -/
theorem exactDualCoord_eq_expFamilyMeanParam {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (j : Fin 3) :
    exactDualCoord a b c j =
      ProbabilityTheory.expFamilyMeanParam volume bivariateBetaCarrier suffStat ![a, b, c] j := by
  have hθ : (![a, b, c] : Fin 3 → ℝ) ∈ paramDomain := mem_paramDomain_iff.mpr ⟨ha, hb, hc⟩
  have h1 := ProbabilityTheory.partialDeriv_logPartition_eq_meanParam
    measurable_bivariateBetaCarrier bivariateBetaCarrier_nonneg measurable_suffStat
    isOpen_paramDomain paramDomain_subset_naturalParamDomain hθ j
  have hev :
      (fun t ↦ ProbabilityTheory.logPartition volume bivariateBetaCarrier suffStat
        (Function.update (![a, b, c] : Fin 3 → ℝ) j t)) =ᶠ[nhds ((![a, b, c] : Fin 3 → ℝ) j)]
      fun t ↦ exactPotential
        (Function.update (![a, b, c] : Fin 3 → ℝ) j t 0)
        (Function.update (![a, b, c] : Fin 3 → ℝ) j t 1)
        (Function.update (![a, b, c] : Fin 3 → ℝ) j t 2) := by
    filter_upwards [update_mem_paramDomain_eventually hθ j] with t ht
    rcases mem_paramDomain_iff.mp ht with ⟨ht0, ht1, ht2⟩
    have hupd : Function.update (![a, b, c] : Fin 3 → ℝ) j t =
        ![Function.update (![a, b, c] : Fin 3 → ℝ) j t 0,
          Function.update (![a, b, c] : Fin 3 → ℝ) j t 1,
          Function.update (![a, b, c] : Fin 3 → ℝ) j t 2] := by
      ext i
      fin_cases i <;> rfl
    rw [hupd]
    exact (exactPotential_eq_logPartition ht0 ht1 ht2).symm
  have h2 :
      HasDerivAt
        (fun t ↦ exactPotential
          (Function.update (![a, b, c] : Fin 3 → ℝ) j t 0)
          (Function.update (![a, b, c] : Fin 3 → ℝ) j t 1)
          (Function.update (![a, b, c] : Fin 3 → ℝ) j t 2))
        (exactDualCoord a b c j) ((![a, b, c] : Fin 3 → ℝ) j) := by
    fin_cases j
    · simpa [Function.update] using hasDerivAt_exactPotential_a ha hb hc
    · simpa [Function.update] using hasDerivAt_exactPotential_b ha hb hc
    · simpa [Function.update] using hasDerivAt_exactPotential_c ha hb hc
  exact ((h1.congr_of_eventuallyEq hev.symm).unique h2).symm

/-- Identification of the exact Fisher information matrix `G(a, b, c)` with the canonical
exponential-family sufficient-statistic covariance matrix `ProbabilityTheory.expFamilyCovMatrix`. -/
theorem exactFisherMatrix_eq_expFamilyCovMatrix {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i j : Fin 3) :
    exactFisherMatrix a b c i j =
      ProbabilityTheory.expFamilyCovMatrix volume bivariateBetaCarrier suffStat ![a, b, c] i j := by
  have hθ : (![a, b, c] : Fin 3 → ℝ) ∈ paramDomain := mem_paramDomain_iff.mpr ⟨ha, hb, hc⟩
  have h1 := ProbabilityTheory.partialDeriv_expFamilyMeanParam_eq_cov
    measurable_bivariateBetaCarrier bivariateBetaCarrier_nonneg measurable_suffStat
    isOpen_paramDomain paramDomain_subset_naturalParamDomain hθ i j
  have hev :
      (fun t ↦ ProbabilityTheory.expFamilyMeanParam volume bivariateBetaCarrier suffStat
        (Function.update (![a, b, c] : Fin 3 → ℝ) i t) j) =ᶠ[nhds ((![a, b, c] : Fin 3 → ℝ) i)]
      fun t ↦ exactDualCoord
        (Function.update (![a, b, c] : Fin 3 → ℝ) i t 0)
        (Function.update (![a, b, c] : Fin 3 → ℝ) i t 1)
        (Function.update (![a, b, c] : Fin 3 → ℝ) i t 2) j := by
    filter_upwards [update_mem_paramDomain_eventually hθ i] with t ht
    rcases mem_paramDomain_iff.mp ht with ⟨ht0, ht1, ht2⟩
    have hupd : Function.update (![a, b, c] : Fin 3 → ℝ) i t =
        ![Function.update (![a, b, c] : Fin 3 → ℝ) i t 0,
          Function.update (![a, b, c] : Fin 3 → ℝ) i t 1,
          Function.update (![a, b, c] : Fin 3 → ℝ) i t 2] := by
      ext k
      fin_cases k <;> rfl
    rw [hupd]
    exact (exactDualCoord_eq_expFamilyMeanParam ht0 ht1 ht2 j).symm
  have h2 :
      HasDerivAt
        (fun t ↦ exactDualCoord
          (Function.update (![a, b, c] : Fin 3 → ℝ) i t 0)
          (Function.update (![a, b, c] : Fin 3 → ℝ) i t 1)
          (Function.update (![a, b, c] : Fin 3 → ℝ) i t 2) j)
        (exactFisherMatrix a b c j i) ((![a, b, c] : Fin 3 → ℝ) i) := by
    simpa using hasDerivAt_exactDualCoord hθ j i
  have hsym : exactFisherMatrix a b c j i = exactFisherMatrix a b c i j := by
    simpa using congr_fun (congr_fun (exactFisherMatrix_isHermitian a b c) i) j
  rw [← hsym]
  exact ((h1.congr_of_eventuallyEq hev.symm).unique h2).symm

/-- Minimality of the three-parameter bivariate Beta exponential family on `paramDomain`. -/
theorem isMinimalExpFamily_bivariateBeta :
    ProbabilityTheory.IsMinimalExpFamily volume bivariateBetaCarrier suffStat paramDomain := by
  intro η hη y ⟨c, hae⟩
  by_contra hy
  rcases mem_paramDomain_iff.mp hη with ⟨h0, h1, h2⟩
  have hη_eq : η = ![η 0, η 1, η 2] := by
    ext i
    fin_cases i <;> rfl
  have hpos : 0 < star y ⬝ᵥ (exactFisherMatrix (η 0) (η 1) (η 2) *ᵥ y) :=
    (exactFisherMatrix_posDef h0 h1 h2).dotProduct_mulVec_pos hy
  have hquad :
      star y ⬝ᵥ (exactFisherMatrix (η 0) (η 1) (η 2) *ᵥ y) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          y i * ProbabilityTheory.expFamilyCovMatrix volume bivariateBetaCarrier suffStat η i j *
            y j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [exactFisherMatrix_eq_expFamilyCovMatrix h0 h1 h2 i j, ← hη_eq]
    ring
  rw [hquad, ProbabilityTheory.dotProduct_mulVec_expFamilyCovMatrix
    measurable_bivariateBetaCarrier bivariateBetaCarrier_nonneg measurable_suffStat
    isOpen_paramDomain paramDomain_subset_naturalParamDomain hη y] at hpos
  set P := ProbabilityTheory.expFamilyMeasure volume bivariateBetaCarrier suffStat η
  set μT := ProbabilityTheory.expFamilyMeanParam volume bivariateBetaCarrier suffStat η
  have hprob := ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure
    bivariateBetaCarrier_nonneg (paramDomain_subset_naturalParamDomain hη)
  have hint_coord : ∀ j : Fin 3, Integrable (fun x ↦ suffStat x j) P := fun j ↦
    ProbabilityTheory.integrable_coord_expFamilyMeasure
      measurable_bivariateBetaCarrier bivariateBetaCarrier_nonneg measurable_suffStat
      isOpen_paramDomain paramDomain_subset_naturalParamDomain hη j
  have hc_eq : c = ∑ j : Fin 3, y j * μT j := by
    have h1 : ∫ x, (∑ j : Fin 3, y j * suffStat x j) ∂P = ∫ _ : ℝ × ℝ, c ∂P :=
      integral_congr_ae hae
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_coord j).const_mul _,
      integral_const] at h1
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [μT]
    rw [integral_const_mul, ProbabilityTheory.expFamilyMeanParam_apply]
  have hae_zero :
      ∀ᵐ x ∂P, (∑ j : Fin 3, y j * (suffStat x j - μT j)) ^ 2 = 0 := by
    filter_upwards [hae] with x hx
    have hdiff : ∑ j : Fin 3, y j * (suffStat x j - μT j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hx, hc_eq, sub_self]
    rw [hdiff, sq, mul_zero]
  rw [integral_eq_zero_of_ae hae_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Dually Flat Hessian Geometry Bridge (`PaperLib.Geometry.AffineDifferentialGeometry`) -/

/-- Fréchet derivative of `exactPotentialEucl` on `{θ | θ.ofLp ∈ paramDomain}` in `innerSL` form. -/
theorem hasFDerivAt_exactPotentialEucl {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ.ofLp ∈ paramDomain) :
    HasFDerivAt exactPotentialEucl
      (innerSL ℝ (WithLp.toLp 2 (exactDualCoord (θ 0) (θ 1) (θ 2)))) θ := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hd0 := (hasDerivAt_log_Gamma_of_pos h0).comp_hasFDerivAt θ p0.hasFDerivAt
  have hd1 := (hasDerivAt_log_Gamma_of_pos h1).comp_hasFDerivAt θ p1.hasFDerivAt
  have hd2 := (hasDerivAt_log_Gamma_of_pos h2).comp_hasFDerivAt θ p2.hasFDerivAt
  have hds := (hasDerivAt_log_Gamma_of_pos (show 0 < θ 0 + θ 1 +
    θ 2 by linarith)).comp_hasFDerivAt θ ((p0.hasFDerivAt.add p1.hasFDerivAt).add p2.hasFDerivAt)
  have hsum := ((hd0.add hd1).add hd2).sub hds
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp [p0, p1, p2, exactPotentialEucl_def, exactPotential_def]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [p0, p1, p2, PiLp.inner_apply, Fin.sum_univ_three, exactDualCoord_zero, exactDualCoord_one,
      exactDualCoord_two]
    ring

/-- Identification of the dually-flat Hessian dual coordinate `TauCeti.Manifold.hessianDualCoord`
of `exactPotentialEucl` with `exactDualCoord`. -/
theorem hessianDualCoord_exactPotentialEucl {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ.ofLp ∈ paramDomain) :
    TauCeti.Manifold.hessianDualCoord exactPotentialEucl θ =
      WithLp.toLp 2 (exactDualCoord (θ 0) (θ 1) (θ 2)) := by
  rw [TauCeti.Manifold.hessianDualCoord_def]
  have hgrad := (hasFDerivAt_exactPotentialEucl hθ).hasGradientAt.gradient
  rw [hgrad]
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective ?_
  ext v
  simp

/-- Identification of `TauCeti.Manifold.hessianDualPotential exactPotentialEucl` with
`exactDualPotential`. -/
theorem hessianDualPotential_exactPotentialEucl {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ.ofLp ∈ paramDomain) :
    TauCeti.Manifold.hessianDualPotential exactPotentialEucl θ =
      exactDualPotential (θ 0) (θ 1) (θ 2) := by
  rw [TauCeti.Manifold.hessianDualPotential_def, ← TauCeti.Manifold.hessianDualCoord_def,
    hessianDualCoord_exactPotentialEucl hθ, exactPotentialEucl_def,
    exactDualPotential_eq_legendre]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Identification of the dually-flat Hessian metric form `TauCeti.Manifold.hessianMetricForm`
of `exactPotentialEucl` with the quadratic form of `exactFisherMatrix`. -/
theorem hessianMetricForm_exactPotentialEucl {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ.ofLp ∈ paramDomain) (u v : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.Manifold.hessianMetricForm exactPotentialEucl θ u v =
      dotProduct u.ofLp (exactFisherMatrix (θ 0) (θ 1) (θ 2) *ᵥ v.ofLp) := by
  rcases mem_paramDomain_iff.mp hθ with ⟨h0, h1, h2⟩
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let d0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    polygamma 1 (θ 0) • p0 - polygamma 1 (θ 0 + θ 1 + θ 2) • (p0 + p1 + p2)
  let d1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    polygamma 1 (θ 1) • p1 - polygamma 1 (θ 0 + θ 1 + θ 2) • (p0 + p1 + p2)
  let d2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    polygamma 1 (θ 2) • p2 - polygamma 1 (θ 0 + θ 1 + θ 2) • (p0 + p1 + p2)
  have hs_lin := ((p0.hasFDerivAt (x := θ)).add (p1.hasFDerivAt (x := θ))).add
    (p2.hasFDerivAt (x := θ))
  have hds := (hasDerivAt_digamma_of_pos (show 0 < θ 0 + θ 1 + θ 2 by linarith)).comp_hasFDerivAt θ
    hs_lin
  have hd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2) 0)
      d0 θ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2) 0) =
        fun x ↦ digamma (x 0) - digamma (x 0 + x 1 +
          x 2) from funext fun x ↦ exactDualCoord_zero _ _ _]
    exact ((hasDerivAt_digamma_of_pos h0).comp_hasFDerivAt θ p0.hasFDerivAt).sub hds
  have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2) 1)
      d1 θ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2) 1) =
        fun x ↦ digamma (x 1) - digamma (x 0 + x 1 +
          x 2) from funext fun x ↦ exactDualCoord_one _ _ _]
    exact ((hasDerivAt_digamma_of_pos h1).comp_hasFDerivAt θ p1.hasFDerivAt).sub hds
  have hd2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2) 2)
      d2 θ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2) 2) =
        fun x ↦ digamma (x 2) - digamma (x 0 + x 1 +
          x 2) from funext fun x ↦ exactDualCoord_two _ _ _]
    exact ((hasDerivAt_digamma_of_pos h2).comp_hasFDerivAt θ p2.hasFDerivAt).sub hds
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ exactDualCoord (x 0) (x 1) (x 2))
      (ContinuousLinearMap.pi ![d0, d1, d2]) θ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have he : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (exactDualCoord (x 0) (x 1) (x 2)))
      (e.comp (ContinuousLinearMap.pi ![d0, d1, d2])) θ :=
    e.hasFDerivAt.comp θ hpi
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp ∈ paramDomain} :=
    isOpen_paramDomain.preimage (PiLp.continuous_ofLp 2 _)
  have hev :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 (exactDualCoord (x 0) (x 1) (x 2))) =ᶠ[nhds θ]
      TauCeti.Manifold.hessianDualCoord exactPotentialEucl := by
    filter_upwards [hopen.mem_nhds hθ] with x hx
    exact (hessianDualCoord_exactPotentialEucl hx).symm
  rw [TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt
    (he.congr_of_eventuallyEq hev.symm)]
  simp [e, d0, d1, d2, p0, p1, p2, PiLp.inner_apply, Fin.sum_univ_three, exactFisherMatrix_def,
    Matrix.mulVec, dotProduct]
  ring

end Papers.arxiv_2508_04523
