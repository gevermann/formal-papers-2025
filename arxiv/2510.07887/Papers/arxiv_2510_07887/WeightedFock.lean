module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "On the Commutativity of the Berezin Transform", arXiv:2510.07887,
   https://arxiv.org/abs/2510.07887, DOI: https://doi.org/10.1007/s00013-026-02222-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Convergence
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Weighted Fock Spaces, Stieltjes Moment Series, and Reproducing Kernels

Formalizes the weighted planar probability measure, Stieltjes moment series, and weighted Fock
reproducing kernel Hilbert space from Sections 1–2 of Alexander Borichev, Gérard Fantolini, and
El-Hassan Youssfi, *On the Commutativity of the Berezin Transform* (`arXiv:2510.07887`),
under standard Lean axioms:
1. **Planar radial Gamma integrals (`0 < p`)**: extends Mathlib's planar radial Gamma integral
   `∫ z : ℂ, ‖z‖ ^ q * exp (-b * ‖z‖ ^ p)` from `1 ≤ p` to all `0 < p`, `-2 < q`, `0 < b`.
2. **Normalized weighted planar measure**: constructs `weightedFockMeasure α m` on `ℂ`, proves
   probability normalization, positivity on open sets, mutual absolute continuity with `volume`
   (`eLpNorm_top_weightedFockMeasure`), and `m = 2` reduction to `Complex.gaussianPlanarMeasure`.
3. **Stieltjes moments and entire series**: defines `stieltjesMoment`, `stieltjesSeries`, and
   `stieltjesSeriesReal`, bridges them to `Complex.mittagLeffler` and `Real.mittagLeffler`, and
   proves entireness, `C^∞` smoothness, positivity, monotonicity, joint continuity on `(0, ∞) × ℝ`,
   `m = 2` exponential reduction, and the Cauchy series for `‖S_{α,m}(ζ)‖ ^ 2`.
4. **Weighted Fock Hilbert space and reproducing kernel**: constructs `WeightedFockSpace α m`
   (`CompleteSpace`, `RKHS`), `weightedFockProjection α m`, `weightedFockMonomialBasis α m`, and
   `weightedFockKernel α m z` (`Γ(2 / m) * S_{α,m}(w * conj z)`, reproducing property, diagonal
   norm-squared identity, nonvanishing, and Hilbert-space continuity).

## Main declarations
- `Papers.arxiv_2510_07887.integral_rpow_mul_exp_neg_mul_rpow_of_pos`,
  `Papers.arxiv_2510_07887.integral_exp_neg_mul_rpow_of_pos`,
  `Papers.arxiv_2510_07887.integrable_rpow_mul_exp_neg_mul_rpow_of_pos`,
  `Papers.arxiv_2510_07887.integrable_norm_pow_mul_exp_neg_mul_rpow`
- `Papers.arxiv_2510_07887.weightedFockDensityReal`,
  `Papers.arxiv_2510_07887.weightedFockDensity`,
  `Papers.arxiv_2510_07887.weightedFockMeasure`,
  `Papers.arxiv_2510_07887.weightedFockMeasure_univ`,
  `Papers.arxiv_2510_07887.ae_weightedFockMeasure_iff`,
  `Papers.arxiv_2510_07887.eLpNorm_top_weightedFockMeasure`,
  `Papers.arxiv_2510_07887.weightedFockMeasure_two`
- `Papers.arxiv_2510_07887.stieltjesMoment`, `Papers.arxiv_2510_07887.stieltjesSeries`,
  `Papers.arxiv_2510_07887.stieltjesSeriesReal`,
  `Papers.arxiv_2510_07887.stieltjesSeries_eq_mittagLeffler`,
  `Papers.arxiv_2510_07887.stieltjesSeriesReal_eq_mittagLeffler`,
  `Papers.arxiv_2510_07887.differentiable_stieltjesSeries`,
  `Papers.arxiv_2510_07887.stieltjesSeriesReal_pos`,
  `Papers.arxiv_2510_07887.monotoneOn_stieltjesSeriesReal`,
  `Papers.arxiv_2510_07887.continuousOn_stieltjesSeriesReal_uncurry`,
  `Papers.arxiv_2510_07887.stieltjesSeries_two`,
  `Papers.arxiv_2510_07887.hasSum_norm_stieltjesSeries_sq`
- `Papers.arxiv_2510_07887.weightedFockSubmodule`,
  `Papers.arxiv_2510_07887.WeightedFockSpace`,
  `Papers.arxiv_2510_07887.weightedFockProjection`,
  `Papers.arxiv_2510_07887.integral_conj_pow_mul_pow_weightedFockMeasure`,
  `Papers.arxiv_2510_07887.norm_pow_sq_weightedFockMeasure`,
  `Papers.arxiv_2510_07887.weightedFockMonomial`,
  `Papers.arxiv_2510_07887.weightedFockMonomialBasis`,
  `Papers.arxiv_2510_07887.weightedFockKernel`,
  `Papers.arxiv_2510_07887.weightedFockKernel_apply`,
  `Papers.arxiv_2510_07887.inner_weightedFockKernel_left`,
  `Papers.arxiv_2510_07887.norm_weightedFockKernel_sq`,
  `Papers.arxiv_2510_07887.continuous_weightedFockKernel`

## Source correspondence
From `BFY6.tex`:
- Section 1, lines 156–169, 184: `weightedFockDensityReal`, `weightedFockDensity`,
  `weightedFockMeasure`, `weightedFockMeasure_univ`, `WeightedFockSpace`,
  `weightedFockProjection`, `weightedFockKernel`, `inner_weightedFockKernel_left`,
  `norm_weightedFockKernel_sq`.
- Section 2, lines 209–231, 240–253: `integral_conj_pow_mul_pow_weightedFockMeasure`,
  `norm_pow_sq_weightedFockMeasure`, `weightedFockMonomial`, `weightedFockMonomialBasis`,
  `stieltjesMoment`, `stieltjesSeries`, `stieltjesSeriesReal`, `weightedFockKernel_apply`,
  `hasSum_weightedFockKernel_apply`, `stieltjesSeries_zero`, `stieltjesSeriesReal_zero`,
  `hasSum_norm_stieltjesSeries_sq`.

## Formalization Notes
None.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate
namespace Papers.arxiv_2510_07887
/-! ### 1. Planar Radial Gamma Integrals for All `0 < p` -/
/-- Planar radial Gamma integral for all `0 < p`, `-2 < q`, and `0 < b`. -/
theorem integral_rpow_mul_exp_neg_mul_rpow_of_pos {p q b : ℝ} (hp : 0 < p) (hq : -2 < q)
    (hb : 0 < b) : (∫ z : ℂ, ‖z‖ ^ q * Real.exp (-b * ‖z‖ ^ p)) =
      (2 * π / p) * b ^ (-(q + 2) / p) * Real.Gamma ((q + 2) / p) := by
  calc (∫ z : ℂ, ‖z‖ ^ q * Real.exp (-b * ‖z‖ ^ p))
      = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, x.1 * (|x.1| ^ q * Real.exp (-b * |x.1| ^ p)) := by
        rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
        simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = (∫ x in Ioi (0 : ℝ), x * |x| ^ q * Real.exp (-b * |x| ^ p)) *
          ∫ _ in Ioo (-π) π, (1 : ℝ) := by
        rw [← setIntegral_prod_mul, Measure.volume_eq_prod]; simp_rw [mul_one]; congr! 2; ring
    _ = 2 * π * ∫ x in Ioi (0 : ℝ), x * |x| ^ q * Real.exp (-b * |x| ^ p) := by
        simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [Real.pi_nonneg]),
          sub_neg_eq_add, ← two_mul, smul_eq_mul, mul_one, mul_comm]
    _ = 2 * π * ∫ x in Ioi (0 : ℝ), x ^ (q + 1) * Real.exp (-b * x ^ p) := by
        congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [mem_Ioi] at hx; rw [abs_eq_self.mpr hx.le, Real.rpow_add hx, Real.rpow_one]; ring
    _ = (2 * π / p) * b ^ (-(q + 2) / p) * Real.Gamma ((q + 2) / p) := by
        rw [_root_.integral_rpow_mul_exp_neg_mul_rpow hp (by linarith) hb, add_assoc,
          one_add_one_eq_two]; ring
/-- Planar radial exponential integral for all `0 < p` and `0 < b`. -/
theorem integral_exp_neg_mul_rpow_of_pos {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (∫ z : ℂ, Real.exp (-b * ‖z‖ ^ p)) = (2 * π / p) * b ^ (-2 / p) * Real.Gamma (2 / p) := by
  simpa only [Real.rpow_zero, one_mul, zero_add] using
    integral_rpow_mul_exp_neg_mul_rpow_of_pos hp (q := 0) (by norm_num) hb
/-- Planar Lebesgue integrability of `z ↦ ‖z‖ ^ q * exp (-b * ‖z‖ ^ p)` (`0 < p`, `-2 < q`). -/
theorem integrable_rpow_mul_exp_neg_mul_rpow_of_pos {p q b : ℝ} (hp : 0 < p) (hq : -2 < q)
    (hb : 0 < b) : Integrable (fun z : ℂ ↦ ‖z‖ ^ q * Real.exp (-b * ‖z‖ ^ p)) volume := by
  refine Integrable.of_integral_ne_zero ?_; rw [integral_rpow_mul_exp_neg_mul_rpow_of_pos hp hq hb]
  have hG : 0 < Real.Gamma ((q + 2) / p) := Real.Gamma_pos_of_pos (div_pos (by linarith) hp)
  positivity
/-- Planar Lebesgue integrability of `z ↦ ‖z‖ ^ k * exp (-b * ‖z‖ ^ p)` (`0 < p`, `0 < b`). -/
theorem integrable_norm_pow_mul_exp_neg_mul_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k * Real.exp (-b * ‖z‖ ^ p)) volume := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_rpow_of_pos hp
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-2 : ℝ) < (k : ℝ)) hb
/-! ### 2. Normalized Weighted Planar Measure `weightedFockMeasure` -/
/-- Real Radon–Nikodym density `(m * α ^ (2 / m) / (2 * π * Γ(2 / m))) * exp (-α * ‖z‖ ^ m)`. -/
def weightedFockDensityReal (α m : ℝ) (z : ℂ) : ℝ :=
  (m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * ‖z‖ ^ m)
/-- Definitional equation for `weightedFockDensityReal`. -/
theorem weightedFockDensityReal_def (α m : ℝ) : weightedFockDensityReal α m = fun z : ℂ ↦
    (m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * ‖z‖ ^ m) := rfl
@[simp, grind =] theorem weightedFockDensityReal_apply (α m : ℝ) (z : ℂ) :
    weightedFockDensityReal α m z =
      (m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * ‖z‖ ^ m) := rfl
/-- Strict positivity of `weightedFockDensityReal α m z` when `0 < α` and `0 < m`. -/
theorem weightedFockDensityReal_pos {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (z : ℂ) :
    0 < weightedFockDensityReal α m z := by
  have hG := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  rw [weightedFockDensityReal_apply]; positivity
/-- Extended-nonnegative Radon–Nikodym density of `weightedFockMeasure α m` on `ℂ`. -/
def weightedFockDensity (α m : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (weightedFockDensityReal α m z)
/-- Definitional equation for `weightedFockDensity`. -/
theorem weightedFockDensity_def (α m : ℝ) :
    weightedFockDensity α m = fun z : ℂ ↦ ENNReal.ofReal (weightedFockDensityReal α m z) := rfl
@[simp, grind =] theorem weightedFockDensity_apply (α m : ℝ) (z : ℂ) :
    weightedFockDensity α m z = ENNReal.ofReal (weightedFockDensityReal α m z) := rfl
/-- Measurability of `weightedFockDensity α m` for all `α m : ℝ`. -/
@[fun_prop] theorem measurable_weightedFockDensity (α m : ℝ) :
    Measurable (weightedFockDensity α m) := by
  rw [weightedFockDensity_def, weightedFockDensityReal_def]; fun_prop
private lemma weightedFockDensity_lt_top (α m : ℝ) (z : ℂ) : weightedFockDensity α m z < ∞ :=
  ENNReal.ofReal_lt_top
private lemma weightedFockDensity_pos {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (z : ℂ) :
    0 < weightedFockDensity α m z := ENNReal.ofReal_pos.mpr (weightedFockDensityReal_pos hα hm z)
/-- Real coercion of `weightedFockDensity α m z` when `0 < α` and `0 < m`. -/
theorem toReal_weightedFockDensity {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (z : ℂ) :
    (weightedFockDensity α m z).toReal = weightedFockDensityReal α m z :=
  ENNReal.toReal_ofReal (weightedFockDensityReal_pos hα hm z).le
/-- Normalized weighted planar Borel measure `dμ_{α,m}(z)` on `ℂ`. -/
def weightedFockMeasure (α m : ℝ) : Measure ℂ := volume.withDensity (weightedFockDensity α m)
/-- Definitional equation for `weightedFockMeasure`. -/
theorem weightedFockMeasure_def (α m : ℝ) :
    weightedFockMeasure α m = volume.withDensity (weightedFockDensity α m) := rfl
/-- Set `lintegral` against `weightedFockMeasure α m` with respect to planar `volume`. -/
theorem setLIntegral_weightedFockMeasure (α m : ℝ) (f : ℂ → ℝ≥0∞) {s : Set ℂ}
    (hs : MeasurableSet s) : (∫⁻ z in s, f z ∂weightedFockMeasure α m) =
      ∫⁻ z in s, weightedFockDensity α m z * f z ∂(volume : Measure ℂ) :=
  setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
    (measurable_weightedFockDensity α m) f hs (ae_of_all _ (weightedFockDensity_lt_top α m))
/-- Integrability against `weightedFockMeasure α m` (`0 < α`, `0 < m`) via planar `volume`. -/
theorem integrable_weightedFockMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {f : ℂ → E} : Integrable f (weightedFockMeasure α m) ↔
      Integrable (fun z : ℂ ↦ weightedFockDensityReal α m z • f z) volume := by
  rw [weightedFockMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_weightedFockDensity α m) (ae_of_all _ (weightedFockDensity_lt_top α m))]
  simp_rw [toReal_weightedFockDensity hα hm]
/-- Bochner integral against `weightedFockMeasure α m` (`0 < α`, `0 < m`) via planar `volume`. -/
theorem integral_weightedFockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (f : ℂ → E) :
    (∫ z, f z ∂weightedFockMeasure α m) = ∫ z : ℂ, weightedFockDensityReal α m z • f z := by
  rw [weightedFockMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_weightedFockDensity α m) (ae_of_all _ (weightedFockDensity_lt_top α m))]
  simp_rw [toReal_weightedFockDensity hα hm]
/-- Radial polynomial moments `‖z‖ ^ k` are integrable under `weightedFockMeasure α m`. -/
theorem integrable_norm_pow_weightedFockMeasure {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k) (weightedFockMeasure α m) :=
  (integrable_weightedFockMeasure_iff hα hm).mpr <|
    ((integrable_norm_pow_mul_exp_neg_mul_rpow hm hα k).const_mul
      (m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m)))).congr <| ae_of_all _ fun z ↦ by
      dsimp only; rw [weightedFockDensityReal_apply, smul_eq_mul]; ring
private lemma integrable_weightedFockDensityReal {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    Integrable (weightedFockDensityReal α m) volume := by
  simpa only [pow_zero, smul_eq_mul, mul_one] using
    (integrable_weightedFockMeasure_iff hα hm).mp (integrable_norm_pow_weightedFockMeasure hα hm 0)
private lemma integral_weightedFockDensityReal {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    (∫ z : ℂ, weightedFockDensityReal α m z) = 1 := by
  simp_rw [weightedFockDensityReal_apply]; rw [integral_const_mul,
    integral_exp_neg_mul_rpow_of_pos hm hα]
  have hG : Real.Gamma (2 / m) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)).ne'
  have hrpow : α ^ (2 / m) * α ^ (-2 / m) = 1 := by
    rw [← Real.rpow_add hα, show 2 / m + -2 / m = 0 by ring, Real.rpow_zero]
  field_simp [hm.ne', Real.pi_pos.ne', hG]; rw [← neg_div, hrpow]
/-- Total mass of `weightedFockMeasure α m` is `1` whenever `0 < α` and `0 < m`. -/
theorem weightedFockMeasure_univ {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    weightedFockMeasure α m univ = 1 := by
  rw [weightedFockMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [weightedFockDensity_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weightedFockDensityReal hα hm)
    (ae_of_all _ fun z ↦ (weightedFockDensityReal_pos hα hm z).le),
    integral_weightedFockDensityReal hα hm, ENNReal.ofReal_one]
/-- For `0 < α` and `0 < m`, `weightedFockMeasure α m` is a Borel probability measure on `ℂ`. -/
instance instIsProbabilityMeasureWeightedFockMeasure (α m : ℝ) [hα : Fact (0 < α)]
    [hm : Fact (0 < m)] : IsProbabilityMeasure (weightedFockMeasure α m) :=
  ⟨weightedFockMeasure_univ hα.out hm.out⟩
private lemma volume_ac_weightedFockMeasure {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    (volume : Measure ℂ) ≪ weightedFockMeasure α m :=
  withDensity_absolutelyContinuous' (measurable_weightedFockDensity α m).aemeasurable
    (ae_of_all _ fun z ↦ (weightedFockDensity_pos hα hm z).ne')
/-- `weightedFockMeasure α m` is strictly positive on nonempty open sets (`0 < α`, `0 < m`). -/
theorem isOpenPosMeasure_weightedFockMeasure {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    (weightedFockMeasure α m).IsOpenPosMeasure :=
  (volume_ac_weightedFockMeasure hα hm).isOpenPosMeasure
/-- Instance form of `isOpenPosMeasure_weightedFockMeasure` (`0 < α`, `0 < m`). -/
instance instIsOpenPosMeasureWeightedFockMeasure (α m : ℝ) [hα : Fact (0 < α)]
    [hm : Fact (0 < m)] : (weightedFockMeasure α m).IsOpenPosMeasure :=
  isOpenPosMeasure_weightedFockMeasure hα.out hm.out
/-- Almost-everywhere equivalence between `weightedFockMeasure α m` and planar `volume`. -/
theorem ae_weightedFockMeasure_iff {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {P : ℂ → Prop} :
    (∀ᵐ z ∂weightedFockMeasure α m, P z) ↔ (∀ᵐ z ∂(volume : Measure ℂ), P z) := by
  rw [weightedFockMeasure_def, ae_withDensity_iff (measurable_weightedFockDensity α m)]
  exact eventually_congr (ae_of_all _ fun z ↦
    ⟨fun h ↦ h (weightedFockDensity_pos hα hm z).ne', fun h _ ↦ h⟩)
private lemma aestronglyMeasurable_weightedFockMeasure_iff {E : Type*} [TopologicalSpace E]
    {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {f : ℂ → E} :
    AEStronglyMeasurable f (weightedFockMeasure α m) ↔
      AEStronglyMeasurable f (volume : Measure ℂ) :=
  ⟨fun hf ↦ hf.mono_ac (volume_ac_weightedFockMeasure hα hm),
    fun hf ↦ hf.mono_ac (withDensity_absolutelyContinuous volume (weightedFockDensity α m))⟩
/-- For `0 < α` and `0 < m`, `eLpNorm f ∞` agrees under `weightedFockMeasure α m` and `volume`. -/
theorem eLpNorm_top_weightedFockMeasure {E : Type*} [NormedAddCommGroup E] {α m : ℝ}
    (hα : 0 < α) (hm : 0 < m) (f : ℂ → E) :
    eLpNorm f ∞ (weightedFockMeasure α m) = eLpNorm f ∞ (volume : Measure ℂ) := by
  by_cases hf : AEStronglyMeasurable f (volume : Measure ℂ)
  · rw [eLpNorm_exponent_top ((aestronglyMeasurable_weightedFockMeasure_iff hα hm).mpr hf),
      eLpNorm_exponent_top hf]
    exact le_antisymm (eLpNormEssSup_mono_measure f (withDensity_absolutelyContinuous volume _))
      (eLpNormEssSup_mono_measure f (volume_ac_weightedFockMeasure hα hm))
  · have hf' : ¬ AEStronglyMeasurable f (weightedFockMeasure α m) := fun h ↦
      hf ((aestronglyMeasurable_weightedFockMeasure_iff hα hm).mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hf', eLpNorm_of_not_aestronglyMeasurable hf]
/-- At `m = 2`, `weightedFockMeasure α 2` equals `Complex.gaussianPlanarMeasure α` (`0 < α`). -/
theorem weightedFockMeasure_two {α : ℝ} (hα : 0 < α) :
    weightedFockMeasure α 2 = Complex.gaussianPlanarMeasure α := by
  rw [weightedFockMeasure_def, Complex.gaussianPlanarMeasure_def]; congr 1; ext z
  rw [← ENNReal.toReal_eq_toReal_iff' (weightedFockDensity_lt_top α 2 z).ne
    (Complex.gaussianPlanarDensity_ne_top α z), toReal_weightedFockDensity hα zero_lt_two,
    Complex.toReal_gaussianPlanarDensity hα.le, weightedFockDensityReal_apply, div_self two_ne_zero,
    Real.rpow_one, Real.Gamma_one, mul_one, Real.rpow_two]; field_simp [Real.pi_pos.ne']
/-! ### 3. Stieltjes Moments `stieltjesMoment` and Entire Series `stieltjesSeries` -/
/-- Even Stieltjes moments `s_n(α, m) = α ^ (-2n / m) * Γ(2(n + 1) / m)`. -/
def stieltjesMoment (α m : ℝ) (n : ℕ) : ℝ :=
  α ^ (-2 * (n : ℝ) / m) * Real.Gamma (2 * ((n : ℝ) + 1) / m)
/-- Definitional equation for `stieltjesMoment`. -/
theorem stieltjesMoment_def (α m : ℝ) (n : ℕ) :
    stieltjesMoment α m n = α ^ (-2 * (n : ℝ) / m) * Real.Gamma (2 * ((n : ℝ) + 1) / m) := rfl
/-- Strict positivity of `stieltjesMoment α m n` for `0 < α` and `0 < m`. -/
theorem stieltjesMoment_pos {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (n : ℕ) :
    0 < stieltjesMoment α m n :=
  mul_pos (Real.rpow_pos_of_pos hα _) (Real.Gamma_pos_of_pos (by positivity))
/-- Nonvanishing of `stieltjesMoment α m n` for `0 < α` and `0 < m`. -/
theorem stieltjesMoment_ne_zero {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (n : ℕ) :
    stieltjesMoment α m n ≠ 0 := (stieltjesMoment_pos hα hm n).ne'
/-- Initial Stieltjes moment `s_0(α, m) = Γ(2 / m)`. -/
@[simp, grind =] theorem stieltjesMoment_zero {α m : ℝ} :
    stieltjesMoment α m 0 = Real.Gamma (2 / m) := by
  rw [stieltjesMoment_def, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, one_mul, zero_add,
    mul_one]
/-- Classical specialization `s_n(α, 2) = n! / α ^ n` for `0 < α`. -/
theorem stieltjesMoment_two {α : ℝ} (hα : 0 < α) (n : ℕ) :
    stieltjesMoment α 2 n = (n.factorial : ℝ) / α ^ n := by
  rw [stieltjesMoment_def, show -2 * (n : ℝ) / 2 = -(n : ℝ) by ring,
    show 2 * ((n : ℝ) + 1) / 2 = (n : ℝ) + 1 by ring, Real.rpow_neg hα.le, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial, inv_mul_eq_div]
/-- Entire Stieltjes moment generating series `S_{α,m}(ζ) = ∑' n : ℕ, ζ ^ n / s_n(α, m)` on `ℂ`. -/
def stieltjesSeries (α m : ℝ) (ζ : ℂ) : ℂ := ∑' n : ℕ, ζ ^ n / (stieltjesMoment α m n : ℂ)
/-- Definitional equation for `stieltjesSeries`. -/
theorem stieltjesSeries_def (α m : ℝ) (ζ : ℂ) :
    stieltjesSeries α m ζ = ∑' n : ℕ, ζ ^ n / (stieltjesMoment α m n : ℂ) := rfl
/-- Real Stieltjes moment generating series `S_{α,m}(x) = ∑' n : ℕ, x ^ n / s_n(α, m)` on `ℝ`. -/
def stieltjesSeriesReal (α m x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / stieltjesMoment α m n
/-- Definitional equation for `stieltjesSeriesReal`. -/
theorem stieltjesSeriesReal_def (α m x : ℝ) :
    stieltjesSeriesReal α m x = ∑' n : ℕ, x ^ n / stieltjesMoment α m n := rfl
/-- Coercion bridge `(stieltjesSeriesReal α m x : ℂ) = stieltjesSeries α m x`. -/
@[simp, norm_cast] theorem ofReal_stieltjesSeriesReal (α m x : ℝ) :
    (stieltjesSeriesReal α m x : ℂ) = stieltjesSeries α m x := by
  rw [stieltjesSeriesReal_def, stieltjesSeries_def, Complex.ofReal_tsum]; congr 1; ext n
  push_cast; rfl
private lemma stieltjesSeries_term_eq_mittagLeffler_term {α m : ℝ} (hα : 0 < α) (ζ : ℂ) (n : ℕ) :
    ζ ^ n / (stieltjesMoment α m n : ℂ) = (((α ^ (2 / m) : ℝ) : ℂ) * ζ) ^ n /
        Complex.Gamma (((2 / m : ℝ) : ℂ) * (n : ℂ) + ((2 / m : ℝ) : ℂ)) := by
  have hrpow : (α ^ (2 / m)) ^ n = (α ^ (-2 * (n : ℝ) / m))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le, ← Real.rpow_neg hα.le]; congr 1; ring
  have hG : Complex.Gamma (((2 / m : ℝ) : ℂ) * (n : ℂ) + ((2 / m : ℝ) : ℂ)) =
      (Real.Gamma (2 * ((n : ℝ) + 1) / m) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  rw [stieltjesMoment_def, mul_pow, hG, ← Complex.ofReal_pow, hrpow, Complex.ofReal_inv,
    Complex.ofReal_mul, div_mul_eq_div_div, div_eq_inv_mul (ζ ^ n)]
/-- Absolute summability of `stieltjesSeries α m ζ` power series terms (`0 < α`, `0 < m`). -/
theorem summable_norm_stieltjesSeries_term {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (ζ : ℂ) :
    Summable fun n : ℕ ↦ ‖ζ ^ n / (stieltjesMoment α m n : ℂ)‖ := by
  have hre : 0 < (((2 / m : ℝ) : ℂ)).re := by simp [div_pos zero_lt_two hm]
  exact (Complex.summable_norm_mittagLeffler_term hre ((2 / m : ℝ) : ℂ)
    (((α ^ (2 / m) : ℝ) : ℂ) * ζ)).congr fun n ↦
      (congrArg norm (stieltjesSeries_term_eq_mittagLeffler_term hα ζ n)).symm
/-- Convergent power series `HasSum` for `stieltjesSeries α m ζ` (`0 < α`, `0 < m`). -/
theorem hasSum_stieltjesSeries {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦ ζ ^ n / (stieltjesMoment α m n : ℂ)) (stieltjesSeries α m ζ) :=
  (summable_norm_stieltjesSeries_term hα hm ζ).of_norm.hasSum
/-- Exact identification of `stieltjesSeries α m ζ` with `E_{2/m, 2/m}(α ^ (2 / m) * ζ)`. -/
theorem stieltjesSeries_eq_mittagLeffler {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (ζ : ℂ) :
    stieltjesSeries α m ζ = Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)
      (((α ^ (2 / m) : ℝ) : ℂ) * ζ) := by
  have hre : 0 < (((2 / m : ℝ) : ℂ)).re := by simp [div_pos zero_lt_two hm]
  exact (hasSum_stieltjesSeries hα hm ζ).unique
    ((Complex.hasSum_mittagLeffler hre ((2 / m : ℝ) : ℂ) (((α ^ (2 / m) : ℝ) : ℂ) * ζ)).congr_fun
      (stieltjesSeries_term_eq_mittagLeffler_term hα ζ))
/-- Exact identification of `stieltjesSeriesReal α m x` with `Real.mittagLeffler`. -/
theorem stieltjesSeriesReal_eq_mittagLeffler {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (x : ℝ) :
    stieltjesSeriesReal α m x = Real.mittagLeffler (2 / m) (2 / m) (α ^ (2 / m) * x) := by
  apply Complex.ofReal_injective
  rw [ofReal_stieltjesSeriesReal, stieltjesSeries_eq_mittagLeffler hα hm,
    Complex.ofReal_mittagLeffler, Complex.ofReal_mul]
/-- Summability of the real `stieltjesSeriesReal α m x` power series terms (`0 < α`, `0 < m`). -/
theorem summable_stieltjesSeriesReal_term {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (x : ℝ) :
    Summable fun n : ℕ ↦ x ^ n / stieltjesMoment α m n :=
  ((summable_norm_stieltjesSeries_term hα hm (x : ℂ)).congr fun n ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.norm_real]).of_norm
/-- Convergent power series `HasSum` for `stieltjesSeriesReal α m x` (`0 < α`, `0 < m`). -/
theorem hasSum_stieltjesSeriesReal {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / stieltjesMoment α m n) (stieltjesSeriesReal α m x) :=
  (summable_stieltjesSeriesReal_term hα hm x).hasSum
/-- For `0 < α` and `0 < m`, `stieltjesSeries α m` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_stieltjesSeries {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    AnalyticOnNhd ℂ (stieltjesSeries α m) Set.univ := by
  have hre : 0 < (((2 / m : ℝ) : ℂ)).re := by simp [div_pos zero_lt_two hm]
  rw [funext (stieltjesSeries_eq_mittagLeffler hα hm)]
  exact fun _ _ ↦ (Complex.analyticOnNhd_mittagLeffler hre ((2 / m : ℝ) : ℂ) _
    (mem_univ _)).comp (analyticAt_const.mul analyticAt_id)
/-- For `0 < α` and `0 < m`, `stieltjesSeries α m` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_stieltjesSeries {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    Differentiable ℂ (stieltjesSeries α m) :=
  fun ζ ↦ (analyticOnNhd_stieltjesSeries hα hm ζ (mem_univ ζ)).differentiableAt
/-- Continuity of `stieltjesSeries α m` on `ℂ` for `0 < α` and `0 < m`. -/
@[fun_prop] theorem continuous_stieltjesSeries {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    Continuous (stieltjesSeries α m) := (differentiable_stieltjesSeries hα hm).continuous
/-- For `0 < α` and `0 < m`, `stieltjesSeriesReal α m` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_stieltjesSeriesReal {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    ContDiff ℝ (⊤ : ℕ∞) (stieltjesSeriesReal α m) := by
  rw [funext (stieltjesSeriesReal_eq_mittagLeffler hα hm)]
  exact (Real.contDiff_mittagLeffler (div_pos zero_lt_two hm) (2 / m)).comp (by fun_prop)
/-- Complex conjugation symmetry `S_{α,m}(conj ζ) = conj (S_{α,m}(ζ))`. -/
theorem stieltjesSeries_conj (α m : ℝ) (ζ : ℂ) :
    stieltjesSeries α m (conj ζ) = conj (stieltjesSeries α m ζ) := by
  rw [stieltjesSeries_def, stieltjesSeries_def, Complex.conj_tsum]; congr 1; ext n
  rw [map_div₀, map_pow, Complex.conj_ofReal]
/-- Origin evaluation `S_{α,m}(0) = Γ(2 / m)⁻¹` in `ℂ`. -/
@[simp, grind =] theorem stieltjesSeries_zero (α m : ℝ) :
    stieltjesSeries α m 0 = (((Real.Gamma (2 / m))⁻¹ : ℝ) : ℂ) := by
  rw [stieltjesSeries_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simp [stieltjesMoment_zero, one_div]
/-- Origin evaluation `S_{α,m}(0) = Γ(2 / m)⁻¹` in `ℝ`. -/
@[simp, grind =] theorem stieltjesSeriesReal_zero (α m : ℝ) :
    stieltjesSeriesReal α m 0 = (Real.Gamma (2 / m))⁻¹ := by
  rw [stieltjesSeriesReal_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simp [stieltjesMoment_zero, one_div]
/-- Lower bound `Γ(2 / m)⁻¹ ≤ S_{α,m}(x)` for `0 < α`, `0 < m`, and `0 ≤ x`. -/
theorem inv_Gamma_le_stieltjesSeriesReal {α m x : ℝ} (hα : 0 < α) (hm : 0 < m) (hx : 0 ≤ x) :
    (Real.Gamma (2 / m))⁻¹ ≤ stieltjesSeriesReal α m x := by
  simpa only [pow_zero, stieltjesMoment_zero, one_div] using
    le_hasSum (hasSum_stieltjesSeriesReal hα hm x) 0 fun n _ ↦
      div_nonneg (pow_nonneg hx n) (stieltjesMoment_pos hα hm n).le
/-- Strict positivity `0 < S_{α,m}(x)` for `0 < α`, `0 < m`, and `0 ≤ x`. -/
theorem stieltjesSeriesReal_pos {α m x : ℝ} (hα : 0 < α) (hm : 0 < m) (hx : 0 ≤ x) :
    0 < stieltjesSeriesReal α m x :=
  (inv_pos.mpr (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm))).trans_le
    (inv_Gamma_le_stieltjesSeriesReal hα hm hx)
/-- Monotonicity of `stieltjesSeriesReal α m` on `[0, ∞)` when `0 < α` and `0 < m`. -/
theorem monotoneOn_stieltjesSeriesReal {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    MonotoneOn (stieltjesSeriesReal α m) (Ici 0) := fun x hx y _ hxy ↦
  (summable_stieltjesSeriesReal_term hα hm x).tsum_le_tsum
    (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ (mem_Ici.mp hx) hxy n)
      (stieltjesMoment_pos hα hm n).le) (summable_stieltjesSeriesReal_term hα hm y)
/-- Joint continuity of `(α, x) ↦ stieltjesSeriesReal α m x` on `(0, ∞) × ℝ` for `0 < m`. -/
theorem continuousOn_stieltjesSeriesReal_uncurry {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stieltjesSeriesReal p.1 m p.2) (Ioi 0 ×ˢ univ) := by
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (2 / m) * p.2) (Ioi 0 ×ˢ univ) :=
    (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi 0 ×ˢ univ) ↦
      Or.inl (mem_Ioi.mp hp.1).ne').mul continuousOn_snd
  exact ((Real.contDiff_mittagLeffler (div_pos zero_lt_two hm)
    (2 / m)).continuous.comp_continuousOn harg).congr fun p hp ↦
      stieltjesSeriesReal_eq_mittagLeffler (mem_Ioi.mp hp.1) hm p.2
/-- Classical reduction `S_{α,2}(ζ) = exp (α * ζ)` on `ℂ` for `0 < α`. -/
theorem stieltjesSeries_two {α : ℝ} (hα : 0 < α) (ζ : ℂ) :
    stieltjesSeries α 2 ζ = Complex.exp ((α : ℂ) * ζ) := by
  rw [stieltjesSeries_eq_mittagLeffler hα zero_lt_two, div_self two_ne_zero, Real.rpow_one,
    Complex.ofReal_one, Complex.mittagLeffler_one_one]
/-- Classical reduction `S_{α,2}(x) = exp (α * x)` on `ℝ` for `0 < α`. -/
theorem stieltjesSeriesReal_two {α : ℝ} (hα : 0 < α) (x : ℝ) :
    stieltjesSeriesReal α 2 x = Real.exp (α * x) := by
  rw [stieltjesSeriesReal_eq_mittagLeffler hα zero_lt_two, div_self two_ne_zero, Real.rpow_one,
    Real.mittagLeffler_one_one]
/-- Squared-modulus Cauchy series expansion of `‖stieltjesSeries α m ζ‖ ^ 2` (`0 < α`, `0 < m`). -/
theorem hasSum_norm_stieltjesSeries_sq {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (ζ : ℂ) :
    HasSum (fun k : ℕ ↦ ∑ d ∈ Finset.range (k + 1), ζ ^ d * conj ζ ^ (k - d) /
        ((stieltjesMoment α m d : ℂ) * (stieltjesMoment α m (k - d) : ℂ)))
      ((‖stieltjesSeries α m ζ‖ ^ 2 : ℝ) : ℂ) := by
  let f : ℕ → ℂ := fun n ↦ ζ ^ n / (stieltjesMoment α m n : ℂ)
  let g : ℕ → ℂ := fun n ↦ conj ζ ^ n / (stieltjesMoment α m n : ℂ)
  have hf := summable_norm_stieltjesSeries_term hα hm ζ
  have hg := summable_norm_stieltjesSeries_term hα hm (conj ζ)
  have hsum : Summable fun k : ℕ ↦ ∑ d ∈ Finset.range (k + 1), f d * g (k - d) :=
    summable_sum_mul_range_of_summable_mul (summable_mul_of_summable_norm hf hg)
  have htsum : (∑' k : ℕ, ∑ d ∈ Finset.range (k + 1), f d * g (k - d)) =
      ((‖stieltjesSeries α m ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
    change stieltjesSeries α m ζ * stieltjesSeries α m (conj ζ) = _
    rw [stieltjesSeries_conj, Complex.mul_conj', Complex.ofReal_pow]
  rw [← htsum]; exact hsum.hasSum.congr_fun fun k ↦
    Finset.sum_congr rfl fun d _ ↦ (div_mul_div_comm _ _ _ _).symm
/-! ### 4. Weighted Fock Hilbert Space, Projection, Monomial Basis, and Reproducing Kernel -/
/-- Complex linear submodule of `Lp ℂ 2 (weightedFockMeasure α m)` of entire classes. -/
def weightedFockSubmodule (α m : ℝ) : Submodule ℂ (Lp ℂ 2 (weightedFockMeasure α m)) where
  carrier := {u | ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ u =ᵐ[weightedFockMeasure α m] f}
  zero_mem' := ⟨0, differentiable_const 0, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩
@[simp, grind =] theorem mem_weightedFockSubmodule_iff {α m : ℝ}
    {u : Lp ℂ 2 (weightedFockMeasure α m)} : u ∈ weightedFockSubmodule α m ↔
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ u =ᵐ[weightedFockMeasure α m] f := Iff.rfl
private def weightedFockBallConst (α m R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * π * Real.Gamma (2 / m) / (m * α ^ (2 / m))) * Real.exp (α * R ^ m))
private lemma volume_restrict_ball_le_smul_weightedFockMeasure {α m R : ℝ} (hα : 0 < α)
    (hm : 0 < m) : volume.restrict (ball (0 : ℂ) R) ≤
      weightedFockBallConst α m R • (weightedFockMeasure α m).restrict (ball (0 : ℂ) R) := by
  let C := weightedFockBallConst α m R; refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ← setLIntegral_one (μ := volume) (s ∩ ball 0 R), Measure.restrict_apply hs,
    ← setLIntegral_one (μ := weightedFockMeasure α m) (s ∩ ball 0 R),
    setLIntegral_weightedFockMeasure α m (fun _ ↦ 1) (hs.inter isOpen_ball.measurableSet),
    ← lintegral_const_mul C (f := fun z ↦ weightedFockDensity α m z * 1)
      ((measurable_weightedFockDensity α m).mul measurable_const)]
  refine setLIntegral_mono (((measurable_weightedFockDensity α m).mul measurable_const).const_mul C)
    fun z hz ↦ ?_
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz.2
  have hR : 0 < R := (norm_nonneg z).trans_lt hzR
  have hrpow : ‖z‖ ^ m ≤ R ^ m := Real.rpow_le_rpow (norm_nonneg z) hzR.le hm.le
  have hexp : Real.exp (-α * R ^ m) ≤ Real.exp (-α * ‖z‖ ^ m) := Real.exp_le_exp.mpr (by nlinarith)
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  have hαm : 0 < α ^ (2 / m) := Real.rpow_pos_of_pos hα _; dsimp only [C, weightedFockBallConst]
  simp only [mul_one, weightedFockDensity_apply, weightedFockDensityReal_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = ((2 * π * Real.Gamma (2 / m) / (m * α ^ (2 / m))) * Real.exp (α * R ^ m)) *
          ((m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * R ^ m)) := by
        rw [mul_mul_mul_comm, div_mul_div_cancel₀ (by positivity), div_self (by positivity),
          one_mul, ← Real.exp_add]; simp
    _ ≤ ((2 * π * Real.Gamma (2 / m) / (m * α ^ (2 / m))) * Real.exp (α * R ^ m)) *
          ((m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * ‖z‖ ^ m)) := by gcongr
private lemma memLp_restrict_ball_of_memLp_weightedFockMeasure {α m R : ℝ} (hα : 0 < α)
    (hm : 0 < m) {f : ℂ → ℂ} (hf : MemLp f 2 (weightedFockMeasure α m)) :
    MemLp f 2 (volume.restrict (ball (0 : ℂ) R)) :=
  ((hf.restrict (ball 0 R)).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (volume_restrict_ball_le_smul_weightedFockMeasure hα hm)
private lemma norm_toLp_restrict_ball_le {α m R : ℝ} (hα : 0 < α) (hm : 0 < m)
    {u : Lp ℂ 2 (weightedFockMeasure α m)} {f : ℂ → ℂ} (hu : u =ᵐ[weightedFockMeasure α m] f)
    (hmem : MemLp f 2 (volume.restrict (ball (0 : ℂ) R))) :
    ‖hmem.toLp f‖ ≤ √(weightedFockBallConst α m R).toReal * ‖u‖ := by
  let C := weightedFockBallConst α m R
  have heLp : eLpNorm f 2 (volume.restrict (ball (0 : ℂ) R)) ≤
      C ^ (1 / (2 : ℝ)) * eLpNorm u 2 (weightedFockMeasure α m) := by
    rw [eLpNorm_congr_ae hu]
    refine (eLpNorm_mono_measure f (volume_restrict_ball_le_smul_weightedFockMeasure hα hm)).trans
      ((eLpNorm_smul_measure_le _ f 2 _).trans ?_)
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    gcongr; exact Measure.restrict_le_self
  have hfin : C ^ (1 / (2 : ℝ)) * eLpNorm u 2 (weightedFockMeasure α m) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top _); have htr := ENNReal.toReal_mono hfin heLp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Lp.norm_def] at htr
  rw [Lp.norm_toLp]; exact htr
/-- For `0 < α` and `0 < m`, `weightedFockSubmodule α m` is closed in `L²(μ_{α,m})`. -/
theorem isClosed_weightedFockSubmodule {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    IsClosed (weightedFockSubmodule α m : Set (Lp ℂ 2 (weightedFockMeasure α m))) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_; choose f hf hu using hv
  have hunif : ∀ R > (0 : ℝ), ∃ gR : ℂ → ℂ, DifferentiableOn ℂ gR (ball 0 R) ∧
      TendstoLocallyUniformlyOn f gR atTop (ball 0 R) := fun R _ ↦ by
    let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
    have hmem : ∀ n, MemLp (f n) 2 (volume.restrict (U : Set ℂ)) := fun n ↦
      memLp_restrict_ball_of_memLp_weightedFockMeasure hα hm ((Lp.memLp (v n)).ae_eq (hu n))
    let w : ℕ → Lp ℂ 2 (volume.restrict (U : Set ℂ)) := fun n ↦ (hmem n).toLp (f n)
    have hcauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let K : ℝ := √(weightedFockBallConst α m R).toReal
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (K + 1)) (by positivity)
      refine ⟨N, fun k hk n hn ↦ ?_⟩
      have hw_sub : w k - w n = ((hmem k).sub (hmem n)).toLp (f k - f n) := by
        ext1; filter_upwards [Lp.coeFn_sub (w k) (w n), (hmem k).coeFn_toLp, (hmem n).coeFn_toLp,
          ((hmem k).sub (hmem n)).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      rw [dist_eq_norm, hw_sub]
      calc ‖((hmem k).sub (hmem n)).toLp (f k - f n)‖ ≤ K * ‖v k - v n‖ :=
              norm_toLp_restrict_ball_le hα hm ((Lp.coeFn_sub _ _).trans ((hu k).sub (hu n))) _
        _ ≤ (K + 1) * dist (v k) (v n) := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left (hN k hk n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact TauCeti.HolomorphicFunctions.exists_tendstoLocallyUniformlyOn_of_cauchySeq
      (fun n ↦ (hf n).differentiableOn) (fun n ↦ (hmem n).coeFn_toLp) hcauchy
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hloc : TendstoLocallyUniformlyOn f g atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]; intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨gR, _, hgR⟩ := hunif (max R 1) (by positivity)
    have hgR_K : TendstoUniformlyOn f gR atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hgR K
        (hR.trans (ball_subset_ball (le_max_left R 1))) hK
    exact hgR_K.congr_right fun z hz ↦ (hgR_K.tendsto_at hz).limUnder_eq.symm
  refine ⟨g, differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun n ↦ (hf n).differentiableOn) isOpen_univ), ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hu] with z hz hzu
  exact tendsto_nhds_unique hz (((hloc.tendsto_at (mem_univ z)).comp hns.tendsto_atTop).congr
    fun n ↦ (hzu (ns n)).symm)
/-- The weighted Fock space `F_{α,m}^2(ℂ)` of entire functions in `L²(μ_{α,m})`. -/
def WeightedFockSpace (α m : ℝ) : Type := ↥(weightedFockSubmodule α m)
namespace WeightedFockSpace
/-- Normed additive group structure on `WeightedFockSpace α m` inherited from `L²(μ_{α,m})`. -/
instance instNormedAddCommGroup (α m : ℝ) : NormedAddCommGroup (WeightedFockSpace α m) :=
  inferInstanceAs (NormedAddCommGroup ↥(weightedFockSubmodule α m))
/-- Complex inner product structure on `WeightedFockSpace α m` inherited from `L²(μ_{α,m})`. -/
instance instInnerProductSpace (α m : ℝ) : InnerProductSpace ℂ (WeightedFockSpace α m) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(weightedFockSubmodule α m))
/-- Embedding of `WeightedFockSpace α m` into `Lp ℂ 2 (weightedFockMeasure α m)`. -/
def toLp (α m : ℝ) (f : WeightedFockSpace α m) : Lp ℂ 2 (weightedFockMeasure α m) :=
  (f : ↥(weightedFockSubmodule α m)).1
/-- Definitional equation for `WeightedFockSpace.toLp`. -/
theorem toLp_def (α m : ℝ) (f : WeightedFockSpace α m) :
    toLp α m f = (f : ↥(weightedFockSubmodule α m)).1 := rfl
/-- Injectivity of `WeightedFockSpace.toLp α m`. -/
theorem toLp_injective (α m : ℝ) : Function.Injective (toLp α m) := fun _ _ h ↦ Subtype.ext h
@[simp] theorem toLp_zero (α m : ℝ) : toLp α m 0 = 0 := rfl
@[simp] theorem toLp_neg (α m : ℝ) (f : WeightedFockSpace α m) : toLp α m (-f) = -toLp α m f := rfl
@[simp] theorem norm_toLp (α m : ℝ) (f : WeightedFockSpace α m) : ‖toLp α m f‖ = ‖f‖ := rfl
@[simp] theorem toLp_add (α m : ℝ) (f g : WeightedFockSpace α m) :
    toLp α m (f + g) = toLp α m f + toLp α m g := rfl
@[simp] theorem toLp_sub (α m : ℝ) (f g : WeightedFockSpace α m) :
    toLp α m (f - g) = toLp α m f - toLp α m g := rfl
@[simp] theorem toLp_smul (α m : ℝ) (c : ℂ) (f : WeightedFockSpace α m) :
    toLp α m (c • f) = c • toLp α m f := rfl
@[simp] theorem inner_toLp (α m : ℝ) (f g : WeightedFockSpace α m) :
    ⟪toLp α m f, toLp α m g⟫_ℂ = ⟪f, g⟫_ℂ := rfl
/-- Completeness of `WeightedFockSpace α m` as a Hilbert space for `0 < α` and `0 < m`. -/
instance instCompleteSpace (α m : ℝ) [hα : Fact (0 < α)] [hm : Fact (0 < m)] :
    CompleteSpace (WeightedFockSpace α m) :=
  (isClosed_weightedFockSubmodule hα.out hm.out).completeSpace_coe
/-- Locally uniform `L²`-to-pointwise bound for the chosen entire representative. -/
theorem exists_norm_choose_le {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)] (z : ℂ) :
    ∃ C : ℝ, ∀ g : WeightedFockSpace α m,
      ‖(g : ↥(weightedFockSubmodule α m)).2.choose z‖ ≤ C * ‖g‖ := by
  let R : ℝ := ‖z‖ + 2; let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
  let hball : closedBall z 1 ⊆ (U : Set ℂ) := fun w hw ↦ by
    rw [show (U : Set ℂ) = ball 0 R from rfl, mem_ball_zero_iff]
    have hzw : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
    linarith [norm_le_insert' w z]
  let Cvol : ℝ := (volume.real (ball (0 : ℂ) 1))⁻¹ *
    ((volume (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ)).toReal
  refine ⟨Cvol * √(weightedFockBallConst α m R).toReal, fun g ↦ ?_⟩
  let fg := (g : ↥(weightedFockSubmodule α m)).2.choose
  have hfg_ae : toLp α m g =ᵐ[weightedFockMeasure α m] fg :=
    (g : ↥(weightedFockSubmodule α m)).2.choose_spec.2
  have hmem : MemLp fg 2 (volume.restrict (U : Set ℂ)) :=
    memLp_restrict_ball_of_memLp_weightedFockMeasure hα.out hm.out
      ((Lp.memLp (toLp α m g)).ae_eq hfg_ae)
  calc ‖fg z‖ ≤ Cvol * ‖hmem.toLp fg‖ := TauCeti.HolomorphicFunctions.norm_le_Lp_norm
          (g : ↥(weightedFockSubmodule α m)).2.choose_spec.1.differentiableOn hmem.coeFn_toLp
          zero_lt_one hball
    _ ≤ Cvol * (√(weightedFockBallConst α m R).toReal * ‖toLp α m g‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_restrict_ball_le hα.out hm.out hfg_ae hmem)
            (by positivity)
    _ = (Cvol * √(weightedFockBallConst α m R).toReal) * ‖g‖ := by
          dsimp only [Cvol]; rw [norm_toLp]; ring
/-- Scalar reproducing kernel Hilbert space structure on `WeightedFockSpace α m`. -/
instance instRKHS (α m : ℝ) [Fact (0 < α)] [Fact (0 < m)] : RKHS ℂ (WeightedFockSpace α m) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦ LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ (f : ↥(weightedFockSubmodule α m)).2.choose z
      map_add' := fun f g ↦ congrFun (Measure.eq_of_ae_eq
        (((f + g : ↥(weightedFockSubmodule α m)).2.choose_spec.2).symm.trans
          ((Lp.coeFn_add (toLp α m f) (toLp α m g)).trans
            ((f : ↥(weightedFockSubmodule α m)).2.choose_spec.2.add
              (g : ↥(weightedFockSubmodule α m)).2.choose_spec.2)))
        (f + g : ↥(weightedFockSubmodule α m)).2.choose_spec.1.continuous
        ((f : ↥(weightedFockSubmodule α m)).2.choose_spec.1.add
          (g : ↥(weightedFockSubmodule α m)).2.choose_spec.1).continuous) z
      map_smul' := fun c f ↦ by simpa using congrFun (Measure.eq_of_ae_eq
          (((c • f : ↥(weightedFockSubmodule α m)).2.choose_spec.2).symm.trans
            ((Lp.coeFn_smul c (toLp α m f)).trans
              ((f : ↥(weightedFockSubmodule α m)).2.choose_spec.2.const_smul c)))
          (c • f : ↥(weightedFockSubmodule α m)).2.choose_spec.1.continuous
          ((f : ↥(weightedFockSubmodule α m)).2.choose_spec.1.const_smul c).continuous) z }
    (exists_norm_choose_le z)
  coeCLM_injective := fun f g hfg ↦ toLp_injective α m <| Lp.ext <| by
    filter_upwards [(f : ↥(weightedFockSubmodule α m)).2.choose_spec.2,
      (g : ↥(weightedFockSubmodule α m)).2.choose_spec.2] with z hf hg
    have hz : (f : ↥(weightedFockSubmodule α m)).2.choose z =
      (g : ↥(weightedFockSubmodule α m)).2.choose z := congrFun hfg z
    dsimp only [toLp]; rw [hf, hg, hz]
/-- Construct an element of `WeightedFockSpace α m` from an entire `L²(μ_{α,m})` function. -/
def ofEntire {α m : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmem : MemLp f 2 (weightedFockMeasure α m)) : WeightedFockSpace α m :=
  ⟨hmem.toLp f, ⟨f, hf, hmem.coeFn_toLp⟩⟩
/-- Definitional equation for `WeightedFockSpace.ofEntire`. -/
theorem ofEntire_def {α m : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmem : MemLp f 2 (weightedFockMeasure α m)) :
    ofEntire hf hmem = ⟨hmem.toLp f, ⟨f, hf, hmem.coeFn_toLp⟩⟩ := rfl
section RKHSAPI
variable {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)]
/-- Every element of `WeightedFockSpace α m` coerces to an entire function on `ℂ`. -/
@[fun_prop] theorem differentiable (f : WeightedFockSpace α m) : Differentiable ℂ (f : ℂ → ℂ) :=
  (f : ↥(weightedFockSubmodule α m)).2.choose_spec.1
/-- Every element of `WeightedFockSpace α m` coerces to a continuous function on `ℂ`. -/
@[fun_prop] theorem continuous (f : WeightedFockSpace α m) : Continuous (f : ℂ → ℂ) :=
  (differentiable f).continuous
/-- `(f : ℂ → ℂ)` agrees `weightedFockMeasure α m`-almost everywhere with `toLp α m f`. -/
theorem coeFn_ae_eq (f : WeightedFockSpace α m) :
    toLp α m f =ᵐ[weightedFockMeasure α m] (f : ℂ → ℂ) :=
  (f : ↥(weightedFockSubmodule α m)).2.choose_spec.2
/-- Any entire function almost everywhere equal to `toLp α m f` agrees with `f` everywhere. -/
theorem eq_of_ae_eq (f : WeightedFockSpace α m) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hu : toLp α m f =ᵐ[weightedFockMeasure α m] g) : (f : ℂ → ℂ) = g :=
  Measure.eq_of_ae_eq ((coeFn_ae_eq f).symm.trans hu) (continuous f) hg.continuous
/-- Every `f : WeightedFockSpace α m` satisfies `MemLp f 2 (weightedFockMeasure α m)`. -/
theorem memLp (f : WeightedFockSpace α m) : MemLp (f : ℂ → ℂ) 2 (weightedFockMeasure α m) :=
  (Lp.memLp (toLp α m f)).ae_eq (coeFn_ae_eq f)
@[simp, grind =] theorem ofEntire_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmem : MemLp f 2 (weightedFockMeasure α m)) (z : ℂ) : ofEntire hf hmem z = f z :=
  congrFun (eq_of_ae_eq (ofEntire hf hmem) hf hmem.coeFn_toLp) z
@[simp] theorem coe_ofEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmem : MemLp f 2 (weightedFockMeasure α m)) :
    ((ofEntire hf hmem : WeightedFockSpace α m) : ℂ → ℂ) = f := funext (ofEntire_apply hf hmem)
/-- `WeightedFockSpace α m` is nontrivial when `0 < α` and `0 < m`. -/
instance instNontrivial : Nontrivial (WeightedFockSpace α m) :=
  ⟨ofEntire (differentiable_const 1) (memLp_const 1), 0, fun h ↦ by
    simpa using congrArg (fun g : WeightedFockSpace α m ↦ g 0) h⟩
/-- Integrability of `z ↦ ‖f z‖ ^ 2` against `weightedFockMeasure α m`. -/
theorem integrable_norm_sq (f : WeightedFockSpace α m) :
    Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2) (weightedFockMeasure α m) :=
  (memLp_two_iff_integrable_sq_norm (continuous f).aestronglyMeasurable).mp (memLp f)
private lemma inner_toLp_ae_eq (f g : WeightedFockSpace α m) :
    (fun z ↦ ⟪(toLp α m f : ℂ → ℂ) z, (toLp α m g : ℂ → ℂ) z⟫_ℂ) =ᵐ[weightedFockMeasure α m]
      fun z ↦ conj (f z) * g z := by
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg; rw [RCLike.inner_apply, hf, hg,
    mul_comm]
/-- Integrability of `z ↦ conj (f z) * g z` against `weightedFockMeasure α m`. -/
theorem integrable_conj_mul (f g : WeightedFockSpace α m) :
    Integrable (fun z : ℂ ↦ conj (f z) * g z) (weightedFockMeasure α m) :=
  (L2.integrable_inner (𝕜 := ℂ) (toLp α m f) (toLp α m g)).congr (inner_toLp_ae_eq f g)
/-- Inner product on `WeightedFockSpace α m` as an integral against `weightedFockMeasure α m`. -/
theorem inner_eq_integral (f g : WeightedFockSpace α m) :
    ⟪f, g⟫_ℂ = ∫ z : ℂ, conj (f z) * g z ∂weightedFockMeasure α m := by
  rw [← inner_toLp, L2.inner_def]; exact integral_congr_ae (inner_toLp_ae_eq f g)
/-- Squared norm of `f : WeightedFockSpace α m` as an integral against `weightedFockMeasure α m`. -/
theorem norm_sq_eq_integral (f : WeightedFockSpace α m) :
    ‖f‖ ^ 2 = ∫ z : ℂ, ‖f z‖ ^ 2 ∂weightedFockMeasure α m := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_integral, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (integrable_conj_mul f f)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.reCLM_apply]
    exact Complex.ofReal_re _)
end RKHSAPI
end WeightedFockSpace
/-! ### Orthogonal Projection `weightedFockProjection` -/
section Projection
/-- `weightedFockSubmodule α m` admits an orthogonal projection onto itself (`0 < α`, `0 < m`). -/
instance instHasOrthogonalProjectionWeightedFockSubmodule (α m : ℝ) [hα : Fact (0 < α)]
    [hm : Fact (0 < m)] : (weightedFockSubmodule α m).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _
    (weightedFockSubmodule α m) (isClosed_weightedFockSubmodule hα.out hm.out).completeSpace_coe
/-- The orthogonal projection `P_+ : Lp ℂ 2 (weightedFockMeasure α m) →L[ℂ] WeightedFockSpace α m`
onto `WeightedFockSpace α m`. -/
def weightedFockProjection (α m : ℝ) [Fact (0 < α)] [Fact (0 < m)] :
    Lp ℂ 2 (weightedFockMeasure α m) →L[ℂ] WeightedFockSpace α m :=
  (weightedFockSubmodule α m).orthogonalProjectionOnto
variable {α m : ℝ} [Fact (0 < α)] [Fact (0 < m)]
/-- Definitional equation for `weightedFockProjection`. -/
theorem weightedFockProjection_def :
    weightedFockProjection α m = (weightedFockSubmodule α m).orthogonalProjectionOnto := rfl
/-- Adjointness of `weightedFockProjection α m` in the right inner-product slot. -/
theorem inner_weightedFockProjection_right (v : WeightedFockSpace α m)
    (u : Lp ℂ 2 (weightedFockMeasure α m)) :
    ⟪v, weightedFockProjection α m u⟫_ℂ = ⟪WeightedFockSpace.toLp α m v, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v u
@[simp, grind =] theorem weightedFockProjection_toLp (v : WeightedFockSpace α m) :
    weightedFockProjection α m (WeightedFockSpace.toLp α m v) = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
/-- Contractivity `‖weightedFockProjection α m u‖ ≤ ‖u‖`. -/
theorem norm_weightedFockProjection_le (u : Lp ℂ 2 (weightedFockMeasure α m)) :
    ‖weightedFockProjection α m u‖ ≤ ‖u‖ := by
  have h := (weightedFockSubmodule α m).norm_starProjection_apply_le u
  rwa [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe] at h
end Projection
/-! ### Monomial Moments and Orthonormal Monomial Hilbert Basis -/
private lemma circleIntegral_conj_pow_mul_entire_aux {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in -π..π, conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) =
      (2 * π / n.factorial * iteratedDeriv n f 0) * (r : ℂ) ^ (2 * n) := by
  have hper : Function.Periodic
      (fun θ ↦ conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) (2 * π) :=
    fun θ ↦ by simp [periodic_circleMap 0 r θ]
  rw [show (∫ θ in -π..π, conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) =
      ∫ θ in 0..2 * π, conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ) by
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0]
  have hc := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n
    hf.differentiableOn.diffContOnCl (c := 0)
  rw [circleIntegral] at hc; have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
      ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ)) =
      (Complex.I / (r : ℂ) ^ (2 * n)) * (conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) :=
    fun θ ↦ by
      set z := circleMap 0 r θ; have hzn : ‖z‖ = r := by simp [z, abs_of_pos hr]
      have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact hr.ne'
      have hpow : conj z ^ n * z ^ n = (r : ℂ) ^ (2 * n) := by
        rw [← mul_pow, Complex.conj_mul', hzn, ← pow_mul]
      rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, ← hpow, pow_succ]; field_simp [hz0]
      rfl
  simp_rw [hp, intervalIntegral.integral_const_mul, smul_eq_mul] at hc
  rw [← mul_right_inj' (div_ne_zero Complex.I_ne_zero (pow_ne_zero _ hr0)), hc]
  field_simp [hr0, Complex.I_ne_zero]
private lemma circleIntegral_conj_pow_mul_pow_ne {j n : ℕ} (hjn : j ≠ n) (r : ℝ) :
    (∫ θ in -π..π, conj (circleMap 0 r θ) ^ j * circleMap 0 r θ ^ n) = 0 := by
  have hterm : ∀ θ : ℝ, conj (circleMap 0 r θ) ^ j * circleMap 0 r θ ^ n =
      (r ^ (j + n) : ℂ) * Complex.exp ((((n : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) :=
    fun θ ↦ by
      simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, mul_neg]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_mul_mul_comm,
        ← pow_add, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hterm, intervalIntegral.integral_const_mul]; rw [integral_exp_mul_complex
    (mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))) Complex.I_ne_zero)]
  have hexp : Complex.exp (((↑n - ↑j : ℤ) : ℂ) * Complex.I * (π : ℂ)) =
      Complex.exp (((↑n - ↑j : ℤ) : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨(n : ℤ) - (j : ℤ), by push_cast; ring⟩
  rw [hexp, sub_self, zero_div, mul_zero]
/-- Monomials `z ↦ z ^ n` belong to `Lp ℂ 2 (weightedFockMeasure α m)` for `0 < α` and `0 < m`. -/
theorem memLp_pow_weightedFockMeasure {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (n : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ n) 2 (weightedFockMeasure α m) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simpa only [norm_pow, ← pow_mul] using integrable_norm_pow_weightedFockMeasure hα hm (n * 2)
/-- Exact monomial moments under `weightedFockMeasure α m` (`0 < α`, `0 < m`). -/
theorem integral_conj_pow_mul_pow_weightedFockMeasure {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (j n : ℕ) : (∫ z : ℂ, conj z ^ j * z ^ n ∂weightedFockMeasure α m) =
      if j = n then ((stieltjesMoment α m n / Real.Gamma (2 / m) : ℝ) : ℂ) else 0 := by
  rw [integral_weightedFockMeasure hα hm]; by_cases hjn : j = n
  · subst hjn; simp only [↓reduceIte]
    have heq : (fun z : ℂ ↦ weightedFockDensityReal α m z • (conj z ^ j * z ^ j)) =
        fun z : ℂ ↦ RCLike.ofReal ((m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) *
          (‖z‖ ^ (2 * (j : ℝ)) * Real.exp (-α * ‖z‖ ^ m))) := by
      ext z; rw [RCLike.ofReal_eq_complex_ofReal, weightedFockDensityReal_apply, Complex.real_smul,
        ← mul_pow, Complex.conj_mul', ← pow_mul, mul_comm 2 j, ← Complex.ofReal_pow,
        ← Real.rpow_natCast ‖z‖ (j * 2), Nat.cast_mul, Nat.cast_ofNat, mul_comm (j : ℝ) 2]
      push_cast; ring
    rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow_of_pos hm (by linarith : (-2 : ℝ) < 2 * (j : ℝ)) hα]
    congr 1; have hG := (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)).ne'
    rw [stieltjesMoment_def, show (2 * (j : ℝ) + 2) / m = 2 * ((j : ℝ) + 1) / m by ring]
    field_simp [hm.ne', Real.pi_pos.ne', hG]
    rw [← Real.rpow_add hα]; congr 1; ring
  · simp only [hjn, ↓reduceIte]
    have hint : Integrable (fun z ↦ weightedFockDensityReal α m z • (conj z ^ j * z ^ n))
        volume := by
      rw [← integrable_weightedFockMeasure_iff hα hm]
      exact (integrable_norm_pow_weightedFockMeasure hα hm (j + n)).mono' (by fun_prop)
        (ae_of_all _ fun z ↦ by simp [norm_pow, pow_add])
    rw [hint.integral_eq_integral_circleMap 0]
    have hcircle : ∀ r > (0 : ℝ), (∫ θ in -π..π, weightedFockDensityReal α m (circleMap 0 r θ) •
        (conj (circleMap 0 r θ) ^ j * circleMap 0 r θ ^ n)) = 0 := fun r hr ↦ by
      have hrad : ∀ θ, weightedFockDensityReal α m (circleMap 0 r θ) =
          (m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * r ^ m) := fun θ ↦ by
        rw [weightedFockDensityReal_apply, norm_circleMap_zero, abs_of_pos hr]
      simp_rw [hrad, intervalIntegral.integral_smul, circleIntegral_conj_pow_mul_pow_ne hjn r,
        smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hcircle r hr, smul_zero],
      integral_zero]
/-- Squared `L²(μ_{α,m})` norm `‖z ^ n‖²_{α,m} = Γ(2(n + 1) / m) / (Γ(2 / m) * α ^ (2n / m))`. -/
theorem norm_pow_sq_weightedFockMeasure {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (n : ℕ) :
    ‖(memLp_pow_weightedFockMeasure hα hm n).toLp (fun z : ℂ ↦ z ^ n)‖ ^ 2 =
      Real.Gamma (2 * ((n : ℝ) + 1) / m) / (Real.Gamma (2 / m) * α ^ (2 * (n : ℝ) / m)) := by
  let _ : Fact (0 < α) := ⟨hα⟩; let _ : Fact (0 < m) := ⟨hm⟩
  have h0 := (WeightedFockSpace.ofEntire (differentiable_pow n)
    (memLp_pow_weightedFockMeasure hα hm n)).norm_sq_eq_integral
  rw [← WeightedFockSpace.norm_toLp, WeightedFockSpace.coe_ofEntire] at h0
  change ‖(memLp_pow_weightedFockMeasure hα hm n).toLp (fun z : ℂ ↦ z ^ n)‖ ^ 2 = _ at h0
  have hc := integral_conj_pow_mul_pow_weightedFockMeasure hα hm n n; simp only [↓reduceIte] at hc
  have heq : (fun z : ℂ ↦ conj z ^ n * z ^ n) = fun z : ℂ ↦ RCLike.ofReal (‖z ^ n‖ ^ 2) := by
    ext z; rw [RCLike.ofReal_eq_complex_ofReal, ← mul_pow, Complex.conj_mul', norm_pow,
      ← pow_mul, mul_comm 2 n, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal] at hc
  rw [h0, Complex.ofReal_injective hc, stieltjesMoment_def,
    show -2 * (n : ℝ) / m = -(2 * (n : ℝ) / m) by ring, Real.rpow_neg hα.le]; ring
/-- Normalized monomial `e_n(z) = √(Γ(2 / m) / s_n(α, m)) * z ^ n` in `WeightedFockSpace α m`. -/
def weightedFockMonomial (α m : ℝ) [hα : Fact (0 < α)] [hm : Fact (0 < m)] (n : ℕ) :
    WeightedFockSpace α m := WeightedFockSpace.ofEntire
  (f := fun z : ℂ ↦ ((Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m n) : ℝ) : ℂ) * z ^ n)
  (by fun_prop) ((memLp_pow_weightedFockMeasure hα.out hm.out n).const_mul _)
section MonomialAPI
variable {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)]
/-- Definitional equation for `weightedFockMonomial`. -/
theorem weightedFockMonomial_def (n : ℕ) : weightedFockMonomial α m n = WeightedFockSpace.ofEntire
    (f := fun z : ℂ ↦ ((Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m n) : ℝ) : ℂ) * z ^ n)
    (by fun_prop) ((memLp_pow_weightedFockMeasure hα.out hm.out n).const_mul _) := rfl
@[simp, grind =] theorem weightedFockMonomial_apply (n : ℕ) (z : ℂ) : weightedFockMonomial α m n z =
    ((Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m n) : ℝ) : ℂ) * z ^ n := by
  rw [weightedFockMonomial_def, WeightedFockSpace.ofEntire_apply]
/-- Orthonormality of `weightedFockMonomial α m` in `WeightedFockSpace α m`. -/
theorem orthonormal_weightedFockMonomial : Orthonormal ℂ (weightedFockMonomial α m) := by
  have hα0 : 0 < α := hα.out; have hm0 : 0 < m := hm.out
  refine orthonormal_iff_ite.mpr fun j n ↦ ?_; rw [WeightedFockSpace.inner_eq_integral]
  have heq : (fun z : ℂ ↦ conj (weightedFockMonomial α m j z) * weightedFockMonomial α m n z) =
      fun z : ℂ ↦ (((Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m j) *
        Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m n)) : ℝ) : ℂ) *
        (conj z ^ j * z ^ n) := by
    ext z; simp only [weightedFockMonomial_apply, map_mul, Complex.conj_ofReal, map_pow,
      Complex.ofReal_mul]; ring
  rw [heq, integral_const_mul, integral_conj_pow_mul_pow_weightedFockMeasure hα0 hm0 j n]
  by_cases hjn : j = n
  · subst hjn; simp only [↓reduceIte]
    have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm0)
    have hs : 0 < stieltjesMoment α m j := stieltjesMoment_pos hα0 hm0 j
    rw [Real.mul_self_sqrt (by positivity), ← Complex.ofReal_mul,
      div_mul_div_cancel₀ hs.ne', div_self hG.ne', Complex.ofReal_one]
  · simp [hjn]
/-- Taylor derivative formula at `0` for inner products against `weightedFockMonomial α m n`. -/
theorem inner_weightedFockMonomial_left (n : ℕ) (f : WeightedFockSpace α m) :
    ⟪weightedFockMonomial α m n, f⟫_ℂ =
      ((Real.sqrt (stieltjesMoment α m n / Real.Gamma (2 / m)) : ℝ) : ℂ) *
        (iteratedDeriv n (f : ℂ → ℂ) 0 / (n.factorial : ℂ)) := by
  have hα0 : 0 < α := hα.out; have hm0 : 0 < m := hm.out
  let zn := WeightedFockSpace.ofEntire (by fun_prop) (memLp_pow_weightedFockMeasure hα0 hm0 n)
  have hint_f : Integrable (fun z ↦ weightedFockDensityReal α m z • (conj z ^ n * f z)) volume := by
    rw [← integrable_weightedFockMeasure_iff hα0 hm0]; simpa [zn] using zn.integrable_conj_mul f
  have hint_zn : Integrable (fun z ↦ weightedFockDensityReal α m z • (conj z ^ n * z ^ n))
      volume := by
    rw [← integrable_weightedFockMeasure_iff hα0 hm0]; simpa [zn] using zn.integrable_conj_mul zn
  have hm1 := integral_conj_pow_mul_pow_weightedFockMeasure hα0 hm0 n n
  simp only [↓reduceIte] at hm1
  rw [integral_weightedFockMeasure hα0 hm0, hint_zn.integral_eq_integral_circleMap 0] at hm1
  have hmom : (∫ z : ℂ, conj z ^ n * f z ∂weightedFockMeasure α m) =
      (iteratedDeriv n (f : ℂ → ℂ) 0 / (n.factorial : ℂ)) *
        ((stieltjesMoment α m n / Real.Gamma (2 / m) : ℝ) : ℂ) := by
    rw [integral_weightedFockMeasure hα0 hm0, hint_f.integral_eq_integral_circleMap 0,
      setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_,
      integral_const_mul (iteratedDeriv n (f : ℂ → ℂ) 0 / (n.factorial : ℂ)), hm1]
    have hrad : ∀ θ, weightedFockDensityReal α m (circleMap 0 r θ) =
        (m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * Real.exp (-α * r ^ m) := fun θ ↦ by
      rw [weightedFockDensityReal_apply, norm_circleMap_zero, abs_of_pos hr]
    have hc2 : ∀ θ, conj (circleMap 0 r θ) ^ n * circleMap 0 r θ ^ n = (r : ℂ) ^ (2 * n) :=
      fun θ ↦ by rw [← mul_pow, Complex.conj_mul', norm_circleMap_zero, abs_of_pos hr, ← pow_mul]
    simp_rw [hrad, hc2, intervalIntegral.integral_smul,
      circleIntegral_conj_pow_mul_entire_aux f.differentiable n hr,
      intervalIntegral.integral_const, show π - -π = 2 * π by ring, Complex.real_smul]; push_cast
    ring
  have hinner : ⟪weightedFockMonomial α m n, f⟫_ℂ =
      ((Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m n) : ℝ) : ℂ) *
        ∫ z : ℂ, conj z ^ n * f z ∂weightedFockMeasure α m := by
    rw [WeightedFockSpace.inner_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [weightedFockMonomial_apply, map_mul, Complex.conj_ofReal, map_pow]; ring)
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm0)
  have hs : 0 < stieltjesMoment α m n := stieltjesMoment_pos hα0 hm0 n
  have hsqrt : Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment α m n) *
      (stieltjesMoment α m n / Real.Gamma (2 / m)) =
      Real.sqrt (stieltjesMoment α m n / Real.Gamma (2 / m)) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hs.ne', hG.ne']
  rw [hinner, hmom, mul_left_comm, ← Complex.ofReal_mul, hsqrt, mul_comm]
/-- Triviality of the orthogonal complement of the span of `weightedFockMonomial α m`. -/
theorem orthogonal_span_weightedFockMonomial_eq_bot :
    (Submodule.span ℂ (Set.range (weightedFockMonomial α m)))ᗮ = ⊥ := by
  have hα0 : 0 < α := hα.out; have hm0 : 0 < m := hm.out; rw [Submodule.eq_bot_iff]; intro f hf
  have hderiv : ∀ n : ℕ, iteratedDeriv n (f : ℂ → ℂ) 0 = 0 := fun n ↦ by
    have horth := (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [inner_weightedFockMonomial_left n f, mul_eq_zero, div_eq_zero_iff] at horth
    have hG := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm0)
    have hs := stieltjesMoment_pos hα0 hm0 n
    have hsq_ne : ((Real.sqrt (stieltjesMoment α m n / Real.Gamma (2 / m)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (horth.resolve_left hsq_ne).resolve_right (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  ext z; rw [RKHS.coe_zero, Pi.zero_apply]
  have htaylor := Complex.hasSum_taylorSeries_of_entire f.differentiable 0 z
  simp only [hderiv, smul_zero] at htaylor; exact htaylor.unique hasSum_zero
end MonomialAPI
/-- Orthonormal monomial `HilbertBasis` of `WeightedFockSpace α m` (`0 < α`, `0 < m`). -/
def weightedFockMonomialBasis (α m : ℝ) [Fact (0 < α)] [Fact (0 < m)] :
    HilbertBasis ℕ ℂ (WeightedFockSpace α m) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_weightedFockMonomial
    orthogonal_span_weightedFockMonomial_eq_bot
@[simp] theorem coe_weightedFockMonomialBasis {α m : ℝ} [Fact (0 < α)] [Fact (0 < m)] :
    ⇑(weightedFockMonomialBasis α m) = weightedFockMonomial α m :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _
/-! ### Reproducing Kernel `weightedFockKernel` -/
/-- Square-summability in `ℓ²` of `n ↦ conj (weightedFockMonomial α m n z)` (`0 < α`, `0 < m`). -/
theorem memℓp_conj_weightedFockMonomial {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)]
    (z : ℂ) : Memℓp (fun n : ℕ ↦ conj (weightedFockMonomial α m n z)) 2 := by
  apply memℓp_gen; rw [ENNReal.toReal_ofNat]
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm.out)
  refine ((summable_stieltjesSeriesReal_term hα.out hm.out (‖z‖ ^ 2)).mul_left
    (Real.Gamma (2 / m))).congr fun n ↦ ?_
  have hs : 0 < stieltjesMoment α m n := stieltjesMoment_pos hα.out hm.out n
  rw [Real.rpow_two, RCLike.norm_conj, weightedFockMonomial_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← pow_mul, mul_comm 2 n, pow_mul]; ring
/-- The reproducing kernel `K_{α,m}(·, z)` in `WeightedFockSpace α m` (`0 < α`, `0 < m`). -/
def weightedFockKernel (α m : ℝ) [Fact (0 < α)] [Fact (0 < m)] (z : ℂ) : WeightedFockSpace α m :=
  (weightedFockMonomialBasis α m).repr.symm
    ⟨fun n : ℕ ↦ conj (weightedFockMonomial α m n z), memℓp_conj_weightedFockMonomial z⟩
section KernelAPI
variable {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)]
/-- Definitional equation for `weightedFockKernel`. -/
theorem weightedFockKernel_def (z : ℂ) : weightedFockKernel α m z =
    (weightedFockMonomialBasis α m).repr.symm
      ⟨fun n : ℕ ↦ conj (weightedFockMonomial α m n z), memℓp_conj_weightedFockMonomial z⟩ := rfl
private lemma hasSum_weightedFockKernel (z : ℂ) :
    HasSum (fun n : ℕ ↦ conj (weightedFockMonomial α m n z) • weightedFockMonomial α m n)
      (weightedFockKernel α m z) := by
  simpa only [coe_weightedFockMonomialBasis, weightedFockKernel_def] using
    (weightedFockMonomialBasis α m).hasSum_repr_symm
      ⟨fun n : ℕ ↦ conj (weightedFockMonomial α m n z), memℓp_conj_weightedFockMonomial z⟩
/-- Pointwise monomial series expansion of `weightedFockKernel α m z w`. -/
theorem hasSum_weightedFockKernel_apply (z w : ℂ) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (2 / m) : ℂ) * ((w * conj z) ^ n / (stieltjesMoment α m n : ℂ)))
      (weightedFockKernel α m z w) := by
  have hev := (RKHS.eval (WeightedFockSpace α m) w).hasSum
    (hasSum_weightedFockKernel (α := α) (m := m) z); rw [RKHS.eval_apply] at hev
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm.out)
  refine hev.congr_fun fun n ↦ ?_
  have hs : 0 < stieltjesMoment α m n := stieltjesMoment_pos hα.out hm.out n
  rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, weightedFockMonomial_apply,
    weightedFockMonomial_apply, map_mul, Complex.conj_ofReal, map_pow, mul_mul_mul_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_div, mul_pow]; ring
/-- Pointwise evaluation `weightedFockKernel α m z w = Γ(2 / m) * S_{α,m}(w * conj z)`. -/
@[simp, grind =] theorem weightedFockKernel_apply (z w : ℂ) :
    weightedFockKernel α m z w = (Real.Gamma (2 / m) : ℂ) * stieltjesSeries α m (w * conj z) :=
  (hasSum_weightedFockKernel_apply z w).unique
    ((hasSum_stieltjesSeries hα.out hm.out (w * conj z)).mul_left (Real.Gamma (2 / m) : ℂ))
/-- Reproducing property on the left: `⟪weightedFockKernel α m z, g⟫_ℂ = g z`. -/
@[simp, grind =] theorem inner_weightedFockKernel_left (z : ℂ) (g : WeightedFockSpace α m) :
    ⟪weightedFockKernel α m z, g⟫_ℂ = g z := by
  let b := weightedFockMonomialBasis α m
  have hb_inner : ∀ n : ℕ, ⟪weightedFockKernel α m z, b n⟫_ℂ = b n z := fun n ↦ by
    have hrepr : b.repr (weightedFockKernel α m z) n = conj (b n z) := by
      rw [weightedFockKernel_def, LinearIsometryEquiv.apply_symm_apply]
      simp only [b, coe_weightedFockMonomialBasis]
    rw [b.repr_apply_apply] at hrepr; rw [← inner_conj_symm, hrepr, RCLike.conj_conj]
  have h1 := (innerSL ℂ (weightedFockKernel α m z)).hasSum (b.hasSum_repr g)
  have h2 := (RKHS.eval (WeightedFockSpace α m) z).hasSum (b.hasSum_repr g)
  rw [innerSL_apply_apply] at h1; rw [RKHS.eval_apply] at h2
  refine h1.unique (h2.congr_fun fun n ↦ ?_); rw [innerSL_apply_apply, inner_smul_right,
    hb_inner n, RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
/-- Reproducing property on the right: `⟪g, weightedFockKernel α m z⟫_ℂ = conj (g z)`. -/
theorem inner_weightedFockKernel_right (g : WeightedFockSpace α m) (z : ℂ) :
    ⟪g, weightedFockKernel α m z⟫_ℂ = conj (g z) := by
  rw [← inner_conj_symm, inner_weightedFockKernel_left]
/-- Identification of `weightedFockKernel α m z` with `RKHS.kerFun (WeightedFockSpace α m) z 1`. -/
theorem weightedFockKernel_eq_kerFun (z : ℂ) :
    weightedFockKernel α m z = RKHS.kerFun (WeightedFockSpace α m) z 1 :=
  ext_inner_right ℂ fun g ↦ by simp [RKHS.kerFun_inner]
/-- Diagonal evaluation `K_{α,m}(z, z) = Γ(2 / m) * S_{α,m}(‖z‖ ^ 2)`. -/
theorem weightedFockKernel_diag (z : ℂ) : weightedFockKernel α m z z =
    ((Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [weightedFockKernel_apply, Complex.mul_conj', ← Complex.ofReal_pow,
    ← ofReal_stieltjesSeriesReal, Complex.ofReal_mul]
/-- Squared Hilbert-space norm `‖weightedFockKernel α m z‖ ^ 2 = Γ(2 / m) * S_{α,m}(‖z‖ ^ 2)`. -/
theorem norm_weightedFockKernel_sq (z : ℂ) :
    ‖weightedFockKernel α m z‖ ^ 2 = Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_weightedFockKernel_left, weightedFockKernel_diag]
  exact Complex.ofReal_re _
/-- Every reproducing kernel vector `weightedFockKernel α m z` is nonzero. -/
theorem weightedFockKernel_ne_zero (z : ℂ) : weightedFockKernel α m z ≠ 0 := fun h ↦ by
  have h0 : ‖weightedFockKernel α m z‖ ^ 2 = 0 := by simp [h]
  rw [norm_weightedFockKernel_sq] at h0; exact (mul_pos
    (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm.out))
    (stieltjesSeriesReal_pos hα.out hm.out (sq_nonneg ‖z‖))).ne' h0
/-- Continuity of `z ↦ weightedFockKernel α m z` into `WeightedFockSpace α m`. -/
@[fun_prop] theorem continuous_weightedFockKernel : Continuous (weightedFockKernel α m) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let F : ℂ → ℝ := fun z ↦ Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2) -
    2 * ((Real.Gamma (2 / m) : ℂ) * stieltjesSeries α m (z * conj z₀)).re +
    Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z₀‖ ^ 2)
  have hF_eq : ∀ z : ℂ, ‖weightedFockKernel α m z - weightedFockKernel α m z₀‖ = √(F z) :=
    fun z ↦ by rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ), norm_weightedFockKernel_sq,
      norm_weightedFockKernel_sq, inner_weightedFockKernel_left, weightedFockKernel_apply]; rfl
  have hF_cont : Continuous F := by
    have hc1 := (contDiff_stieltjesSeriesReal hα.out hm.out).continuous
    have hc2 := continuous_stieltjesSeries hα.out hm.out; dsimp only [F]; fun_prop
  have hF_z0 : F z₀ = 0 := by
    dsimp only [F]; rw [Complex.mul_conj', ← Complex.ofReal_pow, ← ofReal_stieltjesSeriesReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  simp_rw [hF_eq]; simpa only [hF_z0, Real.sqrt_zero] using (hF_cont.sqrt.continuousAt
    (x := z₀)).tendsto
end KernelAPI
end Papers.arxiv_2510_07887
