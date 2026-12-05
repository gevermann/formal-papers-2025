module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12447.HuberExclusivity
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Skewness of Asymmetric Laplace Noise and Huber Scope Sharpness

Section 3.3 (`\label{prop:laplace}`, lines 302–358, and the Scope and Sharpness remark, lines
394–395) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): translation and reflection invariance of `huberScore`,
`huberRoot`, and `IsStrictlySkewedNoise`; regularity (`HasRegularNoiseDensity`) of the canonical
`TauCeti.Probability.asymmetricLaplaceMeasure` family; the three-step analytical proof of
Proposition 1 (`prop_asymmetricLaplace_strictlySkewed`); instantiation of Theorem 3
(`asymmetricLaplace_huber_exclusivity`) and an unconditional witness; and an explicit
convex-$C^1$ noncanonical loss sharing its optimal rule with $L_{\kappa'}$ for $\kappa' \neq 1$.
-/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_12447

/-! ### Translation and reflection invariance (`\label{prop:laplace}`, line 309) -/

/-- Translating $Z$ by $m$ shifts the Huber score argument by $m$:
$g_{\mathrm{Law}(m + Z)}(b, \kappa) = g_{\mathrm{Law}(Z)}(b - m, \kappa)$. -/
theorem huberScore_map_add (P_Z : Measure ℝ) (κ b m : ℝ) :
    huberScore (P_Z.map (fun z ↦ m + z)) κ b = huberScore P_Z κ (b - m) := by
  have hm : Measurable (fun z : ℝ ↦ m + z) := measurable_const.add measurable_id
  have hf : AEStronglyMeasurable (fun z : ℝ ↦ huberDeriv κ (z - b))
      (P_Z.map (fun z ↦ m + z)) :=
    ((continuous_huberDeriv κ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [huberScore_def, huberScore_def, integral_map hm.aemeasurable hf]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [show (m + z) - b = z - (b - m) by ring]

/-- Reflecting $Z \mapsto -Z$ negates the Huber score and reflects $b$:
$g_{\mathrm{Law}(-Z)}(b, \kappa) = -g_{\mathrm{Law}(Z)}(-b, \kappa)$ for $\kappa \ge 0$. -/
theorem huberScore_map_neg (P_Z : Measure ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (b : ℝ) :
    huberScore (P_Z.map Neg.neg) κ b = -huberScore P_Z κ (-b) := by
  have hf : AEStronglyMeasurable (fun z : ℝ ↦ huberDeriv κ (z - b)) (P_Z.map Neg.neg) :=
    ((continuous_huberDeriv κ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [huberScore_def, huberScore_def, integral_map measurable_neg.aemeasurable hf, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [show -z - b = -(z - (-b)) by ring, huberDeriv_neg hκ]

theorem hasRegularNoiseDensity_map_add {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hreg : HasRegularNoiseDensity P_Z p_Z) (m : ℝ) :
    HasRegularNoiseDensity (P_Z.map (fun z ↦ m + z)) (fun z ↦ p_Z (z - m)) := by
  have : IsProbabilityMeasure P_Z := hreg.isProbabilityMeasure
  obtain ⟨hcont, hpos, hint, h1, hP, hZ⟩ := hasRegularNoiseDensity_iff.mp hreg
  have hm : Measurable (fun z : ℝ ↦ m + z) := measurable_const.add measurable_id
  have hcont' : Continuous (fun z : ℝ ↦ p_Z (z - m)) :=
    hcont.comp (continuous_id.sub continuous_const)
  have hint' : Integrable (fun z : ℝ ↦ p_Z (z - m)) volume := by
    have hemb : MeasurableEmbedding (fun z : ℝ ↦ z - m) :=
      (Homeomorph.subRight m).measurableEmbedding
    have hmp : MeasurePreserving (fun z : ℝ ↦ z - m) volume volume :=
      measurePreserving_sub_right volume m
    exact hmp.integrable_comp_emb hemb |>.mpr hint
  have h1' : (∫ z : ℝ, p_Z (z - m)) = 1 := by
    rw [integral_sub_right_eq_self p_Z m, h1]
  have hP' : P_Z.map (fun z ↦ m + z) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (p_Z (z - m))) := by
    ext s hs
    rw [Measure.map_apply hm hs, hP, withDensity_apply _ (hm hs), withDensity_apply _ hs]
    calc (∫⁻ z in (fun z : ℝ ↦ m + z) ⁻¹' s, ENNReal.ofReal (p_Z z))
        = ∫⁻ z in (fun z : ℝ ↦ m + z) ⁻¹' s, ENNReal.ofReal (p_Z ((m + z) - m)) := by
            simp [add_sub_cancel_left]
      _ = ∫⁻ z in s, ENNReal.ofReal (p_Z (z - m)) ∂(Measure.map (fun z ↦ m + z) volume) :=
            (setLIntegral_map hs hcont'.measurable.ennreal_ofReal hm).symm
      _ = ∫⁻ z in s, ENNReal.ofReal (p_Z (z - m)) := by
            rw [(measurePreserving_add_left volume m).map_eq]
  have hZ' : Integrable id (P_Z.map (fun z ↦ m + z)) := by
    rw [integrable_map_measure continuous_id.aestronglyMeasurable hm.aemeasurable]
    exact (integrable_const m).add hZ
  exact hasRegularNoiseDensity_iff.mpr ⟨hcont', fun z ↦ hpos (z - m), hint', h1', hP', hZ'⟩

theorem hasRegularNoiseDensity_map_neg {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hreg : HasRegularNoiseDensity P_Z p_Z) :
    HasRegularNoiseDensity (P_Z.map Neg.neg) (fun z ↦ p_Z (-z)) := by
  have : IsProbabilityMeasure P_Z := hreg.isProbabilityMeasure
  obtain ⟨hcont, hpos, hint, h1, hP, hZ⟩ := hasRegularNoiseDensity_iff.mp hreg
  have hcont' : Continuous (fun z : ℝ ↦ p_Z (-z)) := hcont.comp continuous_neg
  have hint' : Integrable (fun z : ℝ ↦ p_Z (-z)) volume := hint.comp_neg
  have h1' : (∫ z : ℝ, p_Z (-z)) = 1 := by
    rw [integral_neg_eq_self p_Z volume, h1]
  have hP' : P_Z.map Neg.neg = volume.withDensity (fun z ↦ ENNReal.ofReal (p_Z (-z))) := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, hP, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    calc (∫⁻ z in (Neg.neg : ℝ → ℝ) ⁻¹' s, ENNReal.ofReal (p_Z z))
        = ∫⁻ z in (Neg.neg : ℝ → ℝ) ⁻¹' s, ENNReal.ofReal (p_Z (-(-z))) := by simp
      _ = ∫⁻ z in s, ENNReal.ofReal (p_Z (-z)) ∂(Measure.map (Neg.neg : ℝ → ℝ) volume) :=
            (setLIntegral_map hs hcont'.measurable.ennreal_ofReal measurable_neg).symm
      _ = ∫⁻ z in s, ENNReal.ofReal (p_Z (-z)) := by
            rw [Measure.map_neg_eq_self (volume : Measure ℝ)]
  have hZ' : Integrable id (P_Z.map Neg.neg) := by
    rw [integrable_map_measure continuous_id.aestronglyMeasurable measurable_neg.aemeasurable]
    exact hZ.neg
  exact hasRegularNoiseDensity_iff.mpr ⟨hcont', fun z ↦ hpos (-z), hint', h1', hP', hZ'⟩

/-- Translating $Z$ by $m$ translates the unique Huber root $b_\kappa$ by $m$
(`\label{prop:laplace}`). -/
theorem huberRoot_map_add {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hreg : HasRegularNoiseDensity P_Z p_Z) (m : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    huberRoot (P_Z.map (fun z ↦ m + z)) κ = huberRoot P_Z κ + m := by
  refine (huberRoot_eq_of_huberScore_eq_zero (hasRegularNoiseDensity_map_add hreg m) hκ ?_).symm
  rw [huberScore_map_add, add_sub_cancel_right, huberScore_huberRoot hreg hκ]

/-- Reflecting $Z \mapsto -Z$ negates the unique Huber root $b_\kappa$ (`\label{prop:laplace}`). -/
theorem huberRoot_map_neg {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hreg : HasRegularNoiseDensity P_Z p_Z) {κ : ℝ} (hκ : 0 < κ) :
    huberRoot (P_Z.map Neg.neg) κ = -huberRoot P_Z κ := by
  refine (huberRoot_eq_of_huberScore_eq_zero (hasRegularNoiseDensity_map_neg hreg) hκ ?_).symm
  rw [huberScore_map_neg P_Z hκ.le, neg_neg, huberScore_huberRoot hreg hκ, neg_zero]

theorem tailDiff_huberRoot_map_add {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hreg : HasRegularNoiseDensity P_Z p_Z) (m : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    let P' := P_Z.map (fun z ↦ m + z)
    P'.real (Set.Ioi (huberRoot P' κ + κ)) - P'.real (Set.Iio (huberRoot P' κ - κ)) =
      P_Z.real (Set.Ioi (huberRoot P_Z κ + κ)) - P_Z.real (Set.Iio (huberRoot P_Z κ - κ)) := by
  intro P'
  have hm : Measurable (fun z : ℝ ↦ m + z) := measurable_const.add measurable_id
  have hpre1 : (fun z : ℝ ↦ m + z) ⁻¹' Set.Ioi (huberRoot P' κ + κ) =
      Set.Ioi (huberRoot P_Z κ + κ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, P', huberRoot_map_add hreg m hκ]
    constructor <;> intro h <;> linarith
  have hpre2 : (fun z : ℝ ↦ m + z) ⁻¹' Set.Iio (huberRoot P' κ - κ) =
      Set.Iio (huberRoot P_Z κ - κ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iio, P', huberRoot_map_add hreg m hκ]
    constructor <;> intro h <;> linarith
  rw [Measure.real, Measure.real, Measure.map_apply hm measurableSet_Ioi,
    Measure.map_apply hm measurableSet_Iio, hpre1, hpre2]
  rfl

theorem tailDiff_huberRoot_map_neg {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hreg : HasRegularNoiseDensity P_Z p_Z) {κ : ℝ} (hκ : 0 < κ) :
    let P' := P_Z.map Neg.neg
    P'.real (Set.Ioi (huberRoot P' κ + κ)) - P'.real (Set.Iio (huberRoot P' κ - κ)) =
      -(P_Z.real (Set.Ioi (huberRoot P_Z κ + κ)) - P_Z.real (Set.Iio (huberRoot P_Z κ - κ))) := by
  intro P'
  have hpre1 : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (huberRoot P' κ + κ) =
      Set.Iio (huberRoot P_Z κ - κ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, P', huberRoot_map_neg hreg hκ]
    constructor <;> intro h <;> linarith
  have hpre2 : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (huberRoot P' κ - κ) =
      Set.Ioi (huberRoot P_Z κ + κ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, P', huberRoot_map_neg hreg hκ]
    constructor <;> intro h <;> linarith
  rw [Measure.real, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi,
    Measure.map_apply measurable_neg measurableSet_Iio, hpre1, hpre2]
  simp only [Measure.real_def]
  ring

theorem isStrictlySkewedNoise_map_add {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hskew : IsStrictlySkewedNoise P_Z p_Z) (m : ℝ) :
    IsStrictlySkewedNoise (P_Z.map (fun z ↦ m + z)) (fun z ↦ p_Z (z - m)) := by
  obtain ⟨hreg, σ, hσ, hsign⟩ := isStrictlySkewedNoise_iff.mp hskew
  refine isStrictlySkewedNoise_iff.mpr ⟨hasRegularNoiseDensity_map_add hreg m, σ, hσ, fun κ hκ ↦ ?_⟩
  rw [tailDiff_huberRoot_map_add hreg m hκ]
  exact hsign κ hκ

theorem isStrictlySkewedNoise_map_neg {P_Z : Measure ℝ} {p_Z : ℝ → ℝ}
    (hskew : IsStrictlySkewedNoise P_Z p_Z) :
    IsStrictlySkewedNoise (P_Z.map Neg.neg) (fun z ↦ p_Z (-z)) := by
  obtain ⟨hreg, σ, hσ, hsign⟩ := isStrictlySkewedNoise_iff.mp hskew
  refine isStrictlySkewedNoise_iff.mpr ⟨hasRegularNoiseDensity_map_neg hreg, -σ, ?_, fun κ hκ ↦ ?_⟩
  · rcases hσ with rfl | rfl <;> simp
  · rw [tailDiff_huberRoot_map_neg hreg hκ, neg_mul_neg]
    exact hsign κ hκ

/-! ### Regularity and symmetries of `TauCeti.Probability.asymmetricLaplaceMeasure` -/

/-- Continuity of the asymmetric Laplace density `TauCeti.Probability.asymmetricLaplacePDFReal`
when $l, r > 0$. -/
theorem continuous_asymmetricLaplacePDFReal {m l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    Continuous (TauCeti.Probability.asymmetricLaplacePDFReal m l r) := by
  have hfun : TauCeti.Probability.asymmetricLaplacePDFReal m l r =
      fun x : ℝ ↦ if x ≤ m then l * r / (l + r) * Real.exp (l * (x - m))
        else l * r / (l + r) * Real.exp (-(r * (x - m))) := by
    ext x
    split_ifs with hx
    · exact TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr hx
    · exact TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr (lt_of_not_ge hx)
  rw [hfun]
  refine continuous_if_le continuous_id continuous_const ?_ ?_ fun x hx ↦ ?_
  · exact (continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  · exact (continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)).neg)).continuousOn
  · simp [show x = m from hx]

/-- Every asymmetric Laplace law with $l, r > 0$ satisfies `HasRegularNoiseDensity`. -/
theorem hasRegularNoiseDensity_asymmetricLaplace {m l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    HasRegularNoiseDensity
      (TauCeti.Probability.asymmetricLaplaceMeasure m l r)
      (TauCeti.Probability.asymmetricLaplacePDFReal m l r) := by
  refine hasRegularNoiseDensity_iff.mpr ⟨continuous_asymmetricLaplacePDFReal hl hr,
    fun z ↦ TauCeti.Probability.asymmetricLaplacePDFReal_pos hl hr m z,
    TauCeti.Probability.integrable_asymmetricLaplacePDFReal m l r,
    TauCeti.Probability.integral_asymmetricLaplacePDFReal hl hr m, ?_,
    TauCeti.Probability.integrable_id_asymmetricLaplaceMeasure m l r⟩
  rw [TauCeti.Probability.asymmetricLaplaceMeasure_eq_withDensity]
  congr 1
  ext z
  exact TauCeti.Probability.asymmetricLaplacePDF_eq_ofReal m l r z

/-- Translating a centered asymmetric Laplace law by $m$ yields location $m$. -/
theorem asymmetricLaplaceMeasure_map_add (m l r : ℝ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).map (fun z ↦ m + z) =
      TauCeti.Probability.asymmetricLaplaceMeasure m l r := by
  have hm1 : Measurable (fun z : ℝ ↦ m + z) := measurable_const.add measurable_id
  have hm2 : Measurable (fun z : ℝ × ℝ ↦ (0 : ℝ) + z.1 - z.2) :=
    (measurable_const.add measurable_fst).sub measurable_snd
  rw [TauCeti.Probability.asymmetricLaplaceMeasure_eq_map,
    TauCeti.Probability.asymmetricLaplaceMeasure_eq_map,
    Measure.map_map hm1 hm2]
  congr 1
  ext ⟨x, y⟩
  dsimp only [Function.comp_apply]
  ring

private theorem asymmetricLaplacePDFReal_zero_neg (l r z : ℝ) :
    TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z =
      TauCeti.Probability.asymmetricLaplacePDFReal 0 r l (-z) := by
  rcases le_or_gt l 0 with hl | hl
  · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_nonpos_left hl,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_nonpos_right hl]
  · rcases le_or_gt r 0 with hr | hr
    · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_nonpos_right hr,
        TauCeti.Probability.asymmetricLaplacePDFReal_of_nonpos_left hr]
    · rcases lt_trichotomy z 0 with hz | rfl | hz
      · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr hz.le,
          TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hr hl (neg_pos.mpr hz)]
        ring_nf
      · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr le_rfl,
          TauCeti.Probability.asymmetricLaplacePDFReal_of_le hr hl (by simp)]
        ring_nf
      · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr hz,
          TauCeti.Probability.asymmetricLaplacePDFReal_of_le hr hl (neg_nonpos.mpr hz.le)]
        ring_nf

/-- Reflecting a centered asymmetric Laplace law swaps its left and right decay rates. -/
theorem asymmetricLaplaceMeasure_zero_map_neg (l r : ℝ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).map Neg.neg =
      TauCeti.Probability.asymmetricLaplaceMeasure 0 r l := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    TauCeti.Probability.asymmetricLaplaceMeasure_eq_withDensity,
    TauCeti.Probability.asymmetricLaplaceMeasure_eq_withDensity,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  calc (∫⁻ z in (Neg.neg : ℝ → ℝ) ⁻¹' s, TauCeti.Probability.asymmetricLaplacePDF 0 l r z)
      = ∫⁻ z in (Neg.neg : ℝ → ℝ) ⁻¹' s,
          TauCeti.Probability.asymmetricLaplacePDF 0 r l (-z) := by
          refine setLIntegral_congr_fun (measurable_neg hs) fun z _ ↦ ?_
          rw [TauCeti.Probability.asymmetricLaplacePDF_eq_ofReal,
            TauCeti.Probability.asymmetricLaplacePDF_eq_ofReal,
            asymmetricLaplacePDFReal_zero_neg]
    _ = ∫⁻ z in s, TauCeti.Probability.asymmetricLaplacePDF 0 r l z
          ∂(Measure.map (Neg.neg : ℝ → ℝ) volume) :=
          (setLIntegral_map hs
            (TauCeti.Probability.measurable_asymmetricLaplacePDF 0 r l)
            measurable_neg).symm
    _ = ∫⁻ z in s, TauCeti.Probability.asymmetricLaplacePDF 0 r l z := by
          rw [Measure.map_neg_eq_self (volume : Measure ℝ)]

/-! ### Proof of Proposition 1 (`\label{prop:laplace}`, lines 302–356) -/

private theorem asymmetricLaplace_zero_measureReal_Ioi {l r t : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : 0 ≤ t) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real (Set.Ioi t) =
      l / (l + r) * Real.exp (-(r * t)) := by
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  rw [hreg.measureReal_eq_setIntegral measurableSet_Ioi,
    TauCeti.Probability.integral_asymmetricLaplacePDFReal_Ioi hl hr ht, sub_zero]

private theorem asymmetricLaplace_zero_measureReal_Iio {l r t : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : t ≤ 0) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real (Set.Iio t) =
      r / (l + r) * Real.exp (l * t) := by
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  rw [hreg.measureReal_Iio_eq_Iic, hreg.measureReal_eq_setIntegral measurableSet_Iic,
    TauCeti.Probability.integral_asymmetricLaplacePDFReal_Iic hl hr ht, sub_zero]

private theorem huberScore_asymmetricLaplace_zero_at_zero {l r κ : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hlr : l < r) (hκ : 0 < κ) :
    huberScore (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ 0 < 0 := by
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  obtain ⟨hcont, hpos, hint, _, _, _⟩ := hasRegularNoiseDensity_iff.mp hreg
  let A : ℝ := l * r / (l + r)
  have hA : 0 < A := by positivity
  have hint_all : Integrable
      (fun z : ℝ ↦ TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * huberDeriv κ z)
      volume := by
    refine (hint.const_mul κ).mono'
      (hcont.mul (continuous_huberDeriv κ)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos z)]
    calc TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * |huberDeriv κ z|
        ≤ TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * κ :=
          mul_le_mul_of_nonneg_left (abs_huberDeriv_le hκ.le z) (hpos z).le
      _ = κ * TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z := mul_comm _ _
  have hsplit : huberScore (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ 0 =
      (∫ z in Set.Iic (0 : ℝ),
        TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * huberDeriv κ z) +
      ∫ z in Set.Ioi (0 : ℝ),
        TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * huberDeriv κ z := by
    rw [huberScore_def, hreg.integral_eq]
    simp only [sub_zero]
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn]
  have hneg : (∫ z in Set.Iic (0 : ℝ),
      TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * huberDeriv κ z) =
      ∫ z in Set.Ioi (0 : ℝ), -(A * huberDeriv κ z * Real.exp (-(l * z))) := by
    have hswap := integral_comp_neg_Iic (0 : ℝ)
      (fun z ↦ TauCeti.Probability.asymmetricLaplacePDFReal 0 l r (-z) * huberDeriv κ (-z))
    simp only [neg_neg, neg_zero] at hswap
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr (by linarith),
      huberDeriv_neg hκ.le]
    simp only [A, sub_zero]
    ring
  have hpos_int : (∫ z in Set.Ioi (0 : ℝ),
      TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z * huberDeriv κ z) =
      ∫ z in Set.Ioi (0 : ℝ), A * huberDeriv κ z * Real.exp (-(r * z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr (Set.mem_Ioi.mp hz)]
    simp only [A, sub_zero]
    ring
  have hint_pos_side : IntegrableOn
      (fun z : ℝ ↦ A * huberDeriv κ z * Real.exp (-(r * z))) (Set.Ioi 0) volume := by
    refine hint_all.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr (Set.mem_Ioi.mp hz)]
    simp only [A, sub_zero]
    ring
  have hint_neg_side : IntegrableOn
      (fun z : ℝ ↦ -(A * huberDeriv κ z * Real.exp (-(l * z)))) (Set.Ioi 0) volume := by
    have hcomp : Integrable
        (fun z : ℝ ↦ TauCeti.Probability.asymmetricLaplacePDFReal 0 l r (-z) * huberDeriv κ (-z))
        volume := hint_all.comp_neg
    refine hcomp.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr (by linarith [Set.mem_Ioi.mp hz]),
      huberDeriv_neg hκ.le]
    simp only [A, sub_zero]
    ring
  rw [hsplit, hneg, hpos_int, ← integral_add hint_neg_side hint_pos_side]
  let diff : ℝ → ℝ := fun z ↦
    A * huberDeriv κ z * (Real.exp (-(l * z)) - Real.exp (-(r * z)))
  have hdiff_eq : (∫ z in Set.Ioi (0 : ℝ),
      -(A * huberDeriv κ z * Real.exp (-(l * z))) +
        A * huberDeriv κ z * Real.exp (-(r * z))) = -(∫ z in Set.Ioi (0 : ℝ), diff z) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    dsimp only [diff]
    ring
  rw [hdiff_eq, neg_lt_zero]
  have hint_diff : IntegrableOn diff (Set.Ioi 0) volume := by
    refine (hint_neg_side.add hint_pos_side).neg.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only [diff, Pi.neg_apply, Pi.add_apply]
    ring
  have hpos_on : ∀ z ∈ Set.Ioi (0 : ℝ), 0 < diff z := by
    intro z hz
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    have hψ : 0 < huberDeriv κ z := by
      rw [huberDeriv_def, max_eq_right (by linarith)]
      exact lt_min hκ hz0
    have hexp : Real.exp (-(r * z)) < Real.exp (-(l * z)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_pos (mul_pos hA hψ) (sub_pos.mpr hexp)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ (hpos_on z hz).le))
    hint_diff]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support diff ∩ Set.Ioi 0 :=
    fun z hz ↦ ⟨Function.mem_support.mpr (hpos_on z hz).ne', hz⟩
  calc (0 : ℝ≥0∞) < volume (Set.Ioi (0 : ℝ)) := by simp
    _ ≤ volume (Function.support diff ∩ Set.Ioi 0) := measure_mono hsub

/-- Step 1 of Proposition 1 (`\label{prop:laplace}`): when $m = 0$ and $l < r$,
the Huber root $b_\kappa$ is strictly negative for every $\kappa > 0$. -/
theorem huberRoot_asymmetricLaplace_zero_neg {l r κ : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hlr : l < r) (hκ : 0 < κ) :
    huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ < 0 := by
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  have hanti := strictAnti_huberScore hreg hκ
  by_contra hge
  push Not at hge
  have hle : huberScore (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ
      (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ) ≤
      huberScore (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ 0 :=
    hanti.antitone hge
  rw [huberScore_huberRoot hreg hκ] at hle
  exact absurd (huberScore_asymmetricLaplace_zero_at_zero hl hr hlr hκ) (not_lt.mpr hle)

private theorem mul_cosh_sub_sinh_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x := by
  let h : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := fun t ↦ by
    have ht : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have hc : HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh t
    have hs : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    convert (ht.mul hc).sub hs using 1
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t).deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h0 : h 0 = 0 := by simp [h]
  rw [← h0]
  exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx.le hx

private theorem asymmetricLaplace_zero_tailDiff_neg_of_le {l r κ : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hκ : 0 < κ) (hle : κ ≤ -huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Ioi (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Iio (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ - κ)) < 0 := by
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  set P_Z := TauCeti.Probability.asymmetricLaplaceMeasure 0 l r
  set b := huberRoot P_Z κ
  let A : ℝ := l * r / (l + r)
  have hA : 0 < A := by positivity
  have hcore_pos : 0 < ∫ z in (b - κ)..(b + κ), (z - b) *
      TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z := by
    have hshift : (∫ z in (b - κ)..(b + κ), (z - b) *
        TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z) =
        ∫ u in (-κ)..κ, u * (A * Real.exp (l * (b + u))) := by
      have hsub : (∫ z in (b - κ)..(b + κ), (z - b) *
          TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z) =
          ∫ z in (b - κ)..(b + κ), (z - b) * (A * Real.exp (l * z)) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hz
        rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr (by linarith [hz.2])]
        simp [A, sub_zero]
      rw [hsub]
      have hc := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ ↦ u * (A * Real.exp (l * (b + u)))) (a := b - κ) (b := b + κ) b
      simpa [add_sub_cancel_left, sub_sub_cancel_left, add_sub_cancel] using hc
    let F : ℝ → ℝ := fun u ↦ (u / l - 1 / l ^ 2) * Real.exp (l * u)
    have hF : ∀ u ∈ Set.uIcc (-κ) κ, HasDerivAt F (u * Real.exp (l * u)) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x / l - 1 / l ^ 2) (1 / l) u := by
        simpa using ((hasDerivAt_id u).div_const l).sub_const (1 / l ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (l * x)) (Real.exp (l * u) * l) u := by
        simpa using ((hasDerivAt_id u).const_mul l).exp
      convert hd1.mul hd2 using 1
      field_simp [hl.ne']
      ring
    have hint_u : IntervalIntegrable (fun u : ℝ ↦ u * Real.exp (l * u)) volume (-κ) κ :=
      (continuous_id.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable (-κ) κ
    have hI : (∫ u in (-κ)..κ, u * Real.exp (l * u)) =
        (2 / l ^ 2) * (l * κ * Real.cosh (l * κ) - Real.sinh (l * κ)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_u]
      dsimp only [F]
      rw [Real.cosh_eq, Real.sinh_eq]
      have hexp : Real.exp (l * (-κ)) = Real.exp (-(l * κ)) := by ring_nf
      rw [hexp]
      field_simp [hl.ne']
      ring
    have hpull : (∫ u in (-κ)..κ, u * (A * Real.exp (l * (b + u)))) =
        A * Real.exp (l * b) * ∫ u in (-κ)..κ, u * Real.exp (l * u) := by
      have hfun : (fun u : ℝ ↦ u * (A * Real.exp (l * (b + u)))) =
          fun u ↦ (A * Real.exp (l * b)) * (u * Real.exp (l * u)) := by
        ext u
        rw [mul_add, Real.exp_add]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hshift, hpull, hI]
    exact mul_pos (mul_pos hA (Real.exp_pos _))
      (mul_pos (by positivity) (mul_cosh_sub_sinh_pos (mul_pos hl hκ)))
  have h0 : huberScore P_Z κ b = 0 := huberScore_huberRoot hreg hκ
  rw [huberScore_eq_decomp hreg hκ b] at h0
  nlinarith

private theorem asymmetricLaplace_zero_tailDiff_formula {l r κ c' : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hc'_pos : 0 ≤ c') (hc'_lt : c' ≤ κ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real (Set.Ioi (-c' + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real (Set.Iio (-c' - κ)) =
      l / (l + r) * Real.exp (-(r * (κ - c'))) - r / (l + r) * Real.exp (-(l * (κ + c'))) := by
  rw [asymmetricLaplace_zero_measureReal_Ioi hl hr (by linarith),
    asymmetricLaplace_zero_measureReal_Iio hl hr (by linarith)]
  ring_nf

private theorem asymmetricLaplace_zero_tailDiff_lt_zero_iff {l r κ c' : ℝ} (hl : 0 < l)
    (hr : 0 < r) (hc'_pos : 0 ≤ c') (hc'_lt : c' ≤ κ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real (Set.Ioi (-c' + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real (Set.Iio (-c' - κ)) < 0 ↔
      c' < ((r - l) * κ + Real.log (r / l)) / (r + l) := by
  rw [asymmetricLaplace_zero_tailDiff_formula hl hr hc'_pos hc'_lt, sub_lt_zero]
  have h1 : 0 < l / (l + r) * Real.exp (-(r * (κ - c'))) := by positivity
  have h2 : 0 < r / (l + r) * Real.exp (-(l * (κ + c'))) := by positivity
  rw [← Real.log_lt_log_iff h1 h2, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_div hl.ne' (by positivity), Real.log_div hr.ne' (by positivity)]
  have hlog : Real.log r - Real.log l = Real.log (r / l) :=
    (Real.log_div hr.ne' hl.ne').symm
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

private theorem log_sub_two_mul_div_pos {x : ℝ} (hx : 1 < x) :
    0 < Real.log x - 2 * (x - 1) / (x + 1) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt ψ ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := fun t ht ↦ by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (u - 1) / (u + 1))
        ((2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ ↦ 2 * (u - 1)) 2 t := by
        convert ((hasDerivAt_id t).sub_const 1).const_mul 2 using 1
        · ext u; simp
        · ring
      have hden : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := by
        convert (hasDerivAt_id t).add_const 1 using 1
        ext u; simp
      exact hnum.div hden ht1
    convert hd1.sub hd2 using 1
    field_simp [ht0.ne', ht1]
    ring
  have hcont : ContinuousOn ψ (Set.Ici 1) := by
    refine ContinuousOn.sub
      (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [Set.mem_Ici.mp ht])) ?_
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).div
      (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ ne_of_gt (by linarith [Set.mem_Ici.mp ht])
  have hmono : StrictMonoOn ψ (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t (Set.mem_Ioi.mpr (by linarith))).deriv]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr ht))
      (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
  have h1 : ψ 1 = 0 := by simp [ψ]
  rw [← h1]
  exact hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hx.le hx

private theorem huberScore_asymmetricLaplace_zero_cStar_pos {l r κ : ℝ} (hl : 0 < l)
    (hr : 0 < r) (hlr : l < r) (hκ₀ : Real.log (r / l) / (2 * l) < κ) :
    0 < huberScore (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ
      (-(((r - l) * κ + Real.log (r / l)) / (r + l))) := by
  set P_Z := TauCeti.Probability.asymmetricLaplaceMeasure 0 l r
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  let κ₀ : ℝ := Real.log (r / l) / (2 * l)
  let cFun : ℝ → ℝ := fun t ↦ ((r - l) * t + Real.log (r / l)) / (r + l)
  let E0Fun : ℝ → ℝ := fun t ↦ l / (l + r) * Real.exp (-(r * (t - cFun t)))
  let phi : ℝ → ℝ := fun t ↦ cFun t - (1 / l - 1 / r) * (1 - E0Fun t)
  have hphi_eq : ∀ t : ℝ, κ₀ < t → huberScore P_Z t (-cFun t) = phi t := fun t ht ↦ by
    have ht_pos : 0 < t :=
      lt_trans (div_pos (Real.log_pos ((one_lt_div hl).mpr hlr)) (by positivity)) ht
    have h2l : Real.log (r / l) < 2 * l * t := by
      have h := mul_lt_mul_of_pos_right ht (by positivity : 0 < 2 * l)
      have h' : Real.log (r / l) < t * (2 * l) := by
        simpa [κ₀, div_mul_cancel₀ _ (by positivity : (2 * l : ℝ) ≠ 0)] using h
      linarith
    have hc_lt : cFun t < t := by
      dsimp only [cFun]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hc_pos : 0 < cFun t := by
      dsimp only [cFun]
      have hlog : 0 < Real.log (r / l) := Real.log_pos ((one_lt_div hl).mpr hlr)
      exact div_pos (by nlinarith) (by linarith)
    have hE0_eq : l / (l + r) * Real.exp (-(r * (t - cFun t))) =
        r / (l + r) * Real.exp (-(l * (t + cFun t))) := by
      have hdiff_exp : l * (t + cFun t) - r * (t - cFun t) = Real.log (r / l) := by
        dsimp only [cFun]
        field_simp [(by linarith : l + r ≠ 0)]
        ring
      have hratio : Real.exp (l * (t + cFun t) - r * (t - cFun t)) = r / l := by
        rw [hdiff_exp, Real.exp_log (div_pos hr hl)]
      have hexp_mul : Real.exp (-(r * (t - cFun t))) =
          (r / l) * Real.exp (-(l * (t + cFun t))) := by
        rw [← hratio, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_mul]
      field_simp [hl.ne', hr.ne', (by linarith : l + r ≠ 0)]
    have hN : P_Z.real (Set.Ioi (-cFun t + t)) - P_Z.real (Set.Iio (-cFun t - t)) = 0 := by
      dsimp only [P_Z]
      rw [asymmetricLaplace_zero_tailDiff_formula hl hr hc_pos.le hc_lt.le, hE0_eq, sub_self]
    rw [huberScore_eq_decomp hreg ht_pos (-cFun t)]
    dsimp only [P_Z] at hN ⊢
    have hN' : t * P_Z.real (Set.Ioi (-cFun t + t)) -
        t * P_Z.real (Set.Iio (-cFun t - t)) = 0 := by
      rw [← mul_sub]; dsimp only [P_Z]; rw [hN, mul_zero]
    rw [add_sub_assoc, hN', add_zero]
    have hsplit : (∫ z in (-cFun t - t)..(-cFun t + t),
        (z - -cFun t) * TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z) =
        (∫ z in (-cFun t - t)..0,
          (z + cFun t) * (l * r / (l + r) * Real.exp (l * z))) +
        (∫ z in 0..(-cFun t + t),
          (z + cFun t) * (l * r / (l + r) * Real.exp (-(r * z)))) := by
      have hc1 : IntervalIntegrable (fun z : ℝ ↦ (z - -cFun t) *
          TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z) volume (-cFun t - t) 0 :=
        ((continuous_id.sub continuous_const).mul
          (continuous_asymmetricLaplacePDFReal hl hr)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun z : ℝ ↦ (z - -cFun t) *
          TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z) volume 0 (-cFun t + t) :=
        ((continuous_id.sub continuous_const).mul
          (continuous_asymmetricLaplacePDFReal hl hr)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
      congr 1
      · refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hz
        rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr hz.2, sub_zero, sub_neg_eq_add]
      · refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hz
        have hpz : TauCeti.Probability.asymmetricLaplacePDFReal 0 l r z =
            l * r / (l + r) * Real.exp (-(r * z)) := by
          rcases eq_or_lt_of_le hz.1 with rfl | hz0
          · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr le_rfl]; simp
          · rw [TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr hz0, sub_zero]
        rw [hpz, sub_neg_eq_add]
    let Fl : ℝ → ℝ := fun z ↦ (r / (l + r)) * (z + cFun t - 1 / l) * Real.exp (l * z)
    let Fr : ℝ → ℝ := fun z ↦ -(l / (l + r)) * (z + cFun t + 1 / r) * Real.exp (-(r * z))
    have hFl : ∀ z ∈ Set.uIcc (-cFun t - t) 0,
        HasDerivAt Fl ((z + cFun t) * (l * r / (l + r) * Real.exp (l * z))) z := fun z _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ r / (l + r) * (u + cFun t - 1 / l))
          (r / (l + r)) z := by
        simpa using
          (((hasDerivAt_id z).add_const (cFun t)).sub_const (1 / l)).const_mul (r / (l + r))
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (l * u)) (Real.exp (l * z) * l) z := by
        simpa using ((hasDerivAt_id z).const_mul l).exp
      convert hd1.mul hd2 using 1
      field_simp [hl.ne', (by linarith : l + r ≠ 0)]
      ring
    have hFr : ∀ z ∈ Set.uIcc 0 (-cFun t + t),
        HasDerivAt Fr ((z + cFun t) * (l * r / (l + r) * Real.exp (-(r * z)))) z := fun z _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ -(l / (l + r)) * (u + cFun t + 1 / r))
          (-(l / (l + r))) z := by
        simpa using (((hasDerivAt_id z).add_const (cFun t)).add_const (1 / r)).const_mul
          (-(l / (l + r)))
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(r * u))) (Real.exp (-(r * z)) * (-r)) z := by
        simpa using ((hasDerivAt_id z).const_mul r).neg.exp
      convert hd1.mul hd2 using 1
      field_simp [hr.ne', (by linarith : l + r ≠ 0)]
      ring
    have hint_l : IntervalIntegrable
        (fun z : ℝ ↦ (z + cFun t) * (l * r / (l + r) * Real.exp (l * z))) volume
        (-cFun t - t) 0 :=
      ((continuous_id.add continuous_const).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hint_r : IntervalIntegrable
        (fun z : ℝ ↦ (z + cFun t) * (l * r / (l + r) * Real.exp (-(r * z)))) volume
        0 (-cFun t + t) :=
      ((continuous_id.add continuous_const).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt hFl hint_l,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFr hint_r]
    dsimp only [Fl, Fr, phi, E0Fun]
    have hE_l : Real.exp (l * (-cFun t - t)) = Real.exp (-(l * (t + cFun t))) := by ring_nf
    have hE_r : Real.exp (-(r * (-cFun t + t))) = Real.exp (-(r * (t - cFun t))) := by ring_nf
    have hE_swap : Real.exp (-(l * (t + cFun t))) =
        (l / r) * Real.exp (-(r * (t - cFun t))) := by
      have h := congr_arg (fun u : ℝ ↦ ((l + r) / r) * u) hE0_eq.symm
      field_simp [hl.ne', hr.ne', (by linarith : l + r ≠ 0)] at h ⊢
      linarith
    rw [hE_l, hE_r, hE_swap]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add]
    field_simp [hl.ne', hr.ne', (by linarith : l + r ≠ 0)]
    ring
  have hphi_deriv : ∀ t : ℝ, HasDerivAt phi ((r - l) / (r + l) * (1 - 2 * E0Fun t)) t := by
    intro t
    have hcD : HasDerivAt cFun ((r - l) / (r + l)) t := by
      have h : HasDerivAt (fun u : ℝ ↦ ((r - l) * u + Real.log (r / l)) / (r + l))
          (((r - l) * 1) / (r + l)) t :=
        ((((hasDerivAt_id t).const_mul (r - l)).add_const (Real.log (r / l))).div_const (r + l))
      simpa [cFun] using h
    have hsubD : HasDerivAt (fun u : ℝ ↦ u - cFun u) (1 - (r - l) / (r + l)) t :=
      (hasDerivAt_id t).sub hcD
    have hE0D : HasDerivAt E0Fun
        (l / (l + r) * (Real.exp (-(r * (t - cFun t))) * (-(r * (1 - (r - l) / (r + l)))))) t :=
      ((hsubD.const_mul r).neg.exp).const_mul (l / (l + r))
    have h1sub : HasDerivAt (fun u : ℝ ↦ 1 - E0Fun u)
        (-(l / (l + r) * (Real.exp (-(r * (t - cFun t))) *
          (-(r * (1 - (r - l) / (r + l))))))) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hE0D using 1
      ring
    have htermD : HasDerivAt (fun u : ℝ ↦ (1 / l - 1 / r) * (1 - E0Fun u))
        ((1 / l - 1 / r) *
          (-(l / (l + r) * (Real.exp (-(r * (t - cFun t))) *
            (-(r * (1 - (r - l) / (r + l)))))))) t :=
      h1sub.const_mul (1 / l - 1 / r)
    convert hcD.sub htermD using 1
    dsimp only [E0Fun]
    field_simp [hl.ne', hr.ne', (by linarith : l + r ≠ 0)]
    ring
  have hphi_mono : StrictMonoOn phi (Set.Ici κ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici κ₀)
      (fun t _ ↦ (hphi_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hphi_deriv t).deriv]
    have hexp_le : Real.exp (-(r * (t - cFun t))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have hsub_nn : 0 ≤ t - cFun t := by
        dsimp only [cFun]
        have h2l : Real.log (r / l) ≤ 2 * l * t := by
          have h := mul_le_mul_of_nonneg_right ht.le (by positivity : 0 ≤ 2 * l)
          have h' : Real.log (r / l) ≤ t * (2 * l) := by
            simpa [κ₀, div_mul_cancel₀ _ (by positivity : (2 * l : ℝ) ≠ 0)] using h
          linarith
        rw [sub_nonneg, div_le_iff₀ (by linarith)]
        linarith
      exact mul_nonneg hr.le hsub_nn
    have hE0_lt : E0Fun t < 1 / 2 := by
      dsimp only [E0Fun]
      calc l / (l + r) * Real.exp (-(r * (t - cFun t))) ≤ l / (l + r) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = l / (l + r) := mul_one _
        _ < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
    exact mul_pos (div_pos (sub_pos.mpr hlr) (by linarith)) (by linarith)
  have hphi_κ₀_pos : 0 < phi κ₀ := by
    have hcκ₀ : cFun κ₀ = κ₀ := by
      dsimp only [cFun, κ₀]
      field_simp [hl.ne', (by linarith : l + r ≠ 0)]
      ring
    have hE0κ₀ : E0Fun κ₀ = l / (l + r) := by
      dsimp only [E0Fun]
      rw [hcκ₀, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hval : phi κ₀ =
        (1 / (2 * l)) * (Real.log (r / l) - 2 * (r / l - 1) / (r / l + 1)) := by
      dsimp only [phi]
      rw [hcκ₀, hE0κ₀]
      dsimp only [κ₀]
      field_simp [hl.ne', hr.ne', (by linarith : l + r ≠ 0)]
      ring
    rw [hval]
    exact mul_pos (by positivity) (log_sub_two_mul_div_pos ((one_lt_div hl).mpr hlr))
  have hlt : phi κ₀ < phi κ := hphi_mono (by simp : κ₀ ∈ Set.Ici κ₀) hκ₀.le hκ₀
  have hscore_eq : huberScore P_Z κ (-cFun κ) = phi κ := hphi_eq κ hκ₀
  dsimp only [cFun] at hscore_eq
  rw [hscore_eq]
  exact hphi_κ₀_pos.trans hlt

private theorem asymmetricLaplace_zero_tailDiff_neg_of_gt_neg {l r κ : ℝ} (hl : 0 < l)
    (hr : 0 < r) (hlr : l < r) (hκ : 0 < κ)
    (hlt : -huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ < κ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Ioi (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Iio (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ - κ)) < 0 := by
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  set P_Z := TauCeti.Probability.asymmetricLaplaceMeasure 0 l r
  set b := huberRoot P_Z κ
  have hb_neg : b < 0 := huberRoot_asymmetricLaplace_zero_neg hl hr hlr hκ
  set c : ℝ := -b
  have hc_pos : 0 < c := neg_pos.mpr hb_neg
  have hb_eq : b = -c := (neg_neg b).symm
  rw [hb_eq]
  rw [asymmetricLaplace_zero_tailDiff_lt_zero_iff hl hr hc_pos.le hlt.le]
  let κ₀ : ℝ := Real.log (r / l) / (2 * l)
  let cStar : ℝ := ((r - l) * κ + Real.log (r / l)) / (r + l)
  rcases le_or_gt κ κ₀ with hle | hgt
  · have hcStar_ge : κ ≤ cStar := by
      have hmul : 2 * l * κ ≤ Real.log (r / l) := by
        have h := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * l)
        have h' : κ * (2 * l) ≤ Real.log (r / l) := by
          simpa [κ₀, div_mul_cancel₀ _ (by positivity : (2 * l : ℝ) ≠ 0)] using h
        linarith
      dsimp only [cStar]
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact lt_of_lt_of_le hlt hcStar_ge
  · have hscore_pos : 0 < huberScore P_Z κ (-cStar) :=
      huberScore_asymmetricLaplace_zero_cStar_pos hl hr hlr hgt
    have hscore_b : huberScore P_Z κ b = 0 := huberScore_huberRoot hreg hκ
    have hanti := strictAnti_huberScore hreg hκ
    have hlt_b : -cStar < b := by
      by_contra hle
      push Not at hle
      have hle_score := hanti.antitone hle
      rw [hscore_b] at hle_score
      linarith
    linarith [show c = -b from rfl]

private theorem asymmetricLaplace_zero_tailDiff_neg {l r κ : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hlr : l < r) (hκ : 0 < κ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Ioi (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Iio (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ - κ)) < 0 := by
  rcases le_or_gt κ (-huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ) with
    hle | hlt
  · exact asymmetricLaplace_zero_tailDiff_neg_of_le hl hr hκ hle
  · exact asymmetricLaplace_zero_tailDiff_neg_of_gt_neg hl hr hlr hκ hlt

/-- Signed tail difference (`\label{prop:laplace}`): when $l < r$ ($r > l$), the tail
difference $N(b_\kappa, \kappa) = P(Z - b_\kappa > \kappa) - P(Z - b_\kappa < -\kappa)$ is
strictly negative for all $\kappa > 0$ and all locations $m \in \mathbb{R}$. -/
theorem asymmetricLaplace_tailDiff_neg_of_lt (m : ℝ) {l r κ : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hlr : l < r) (hκ : 0 < κ) :
    (TauCeti.Probability.asymmetricLaplaceMeasure m l r).real
      (Set.Ioi (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure m l r) κ + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure m l r).real
      (Set.Iio (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure m l r) κ - κ)) < 0 := by
  have hreg0 := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  have h0 := asymmetricLaplace_zero_tailDiff_neg hl hr hlr hκ
  have htd := tailDiff_huberRoot_map_add hreg0 m hκ
  dsimp only at htd
  rw [asymmetricLaplaceMeasure_map_add] at htd
  rw [htd]
  exact h0

/-- Signed tail difference (`\label{prop:laplace}`): when $r < l$, the tail difference
$N(b_\kappa, \kappa) = P(Z - b_\kappa > \kappa) - P(Z - b_\kappa < -\kappa)$ is strictly
positive for all $\kappa > 0$ and all locations $m \in \mathbb{R}$. -/
theorem asymmetricLaplace_tailDiff_pos_of_gt (m : ℝ) {l r κ : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hrl : r < l) (hκ : 0 < κ) :
    0 < (TauCeti.Probability.asymmetricLaplaceMeasure m l r).real
      (Set.Ioi (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure m l r) κ + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure m l r).real
      (Set.Iio (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure m l r) κ - κ)) := by
  have hreg0 := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hr hl
  have hneg := tailDiff_huberRoot_map_neg hreg0 hκ
  dsimp only at hneg
  rw [asymmetricLaplaceMeasure_zero_map_neg] at hneg
  have h0_pos : 0 < (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Ioi (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ + κ)) -
      (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r).real
      (Set.Iio (huberRoot (TauCeti.Probability.asymmetricLaplaceMeasure 0 l r) κ - κ)) := by
    rw [hneg, neg_pos]
    exact asymmetricLaplace_zero_tailDiff_neg hr hl hrl hκ
  have hregm := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  have htd := tailDiff_huberRoot_map_add hregm m hκ
  dsimp only at htd
  rw [asymmetricLaplaceMeasure_map_add] at htd
  rw [htd]
  exact h0_pos

/-- Proposition 1 (`\label{prop:laplace}`): every asymmetric Laplace law with $l, r > 0$ and
$l \neq r$ is strictly skewed (`IsStrictlySkewedNoise`), with $\sigma = -1$ when $l < r$ and
$\sigma = +1$ when $r < l$. -/
theorem prop_asymmetricLaplace_strictlySkewed (m : ℝ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hne : l ≠ r) :
    IsStrictlySkewedNoise
      (TauCeti.Probability.asymmetricLaplaceMeasure m l r)
      (TauCeti.Probability.asymmetricLaplacePDFReal m l r) := by
  refine isStrictlySkewedNoise_iff.mpr ⟨hasRegularNoiseDensity_asymmetricLaplace hl hr, ?_⟩
  rcases hne.lt_or_gt with hlr | hrl
  · refine ⟨-1, Or.inr rfl, fun κ hκ ↦ ?_⟩
    have hlt := asymmetricLaplace_tailDiff_neg_of_lt m hl hr hlr hκ
    linarith
  · refine ⟨1, Or.inl rfl, fun κ hκ ↦ ?_⟩
    have hgt := asymmetricLaplace_tailDiff_pos_of_gt m hl hr hrl hκ
    linarith

/-! ### Instantiation of Theorem 3 (`\label{thm:huber}`) and Non-Vacuity Witness -/

/-- Theorem 3 (`\label{thm:huber}`) holds unconditionally on every asymmetric Laplace location
model with $l \neq r$: each $L_\kappa$ has unique optimal equivariant rule $\delta_{b_\kappa}$,
$\kappa \mapsto b_\kappa$ is $C^1$ and strictly monotone (strictly decreasing when $l < r$,
strictly increasing when $r < l$), and the canonical Huber rays form a realizable total
exclusivity partition of $\mathcal{K}_{\mathrm{H}}$. -/
theorem asymmetricLaplace_huber_exclusivity (m : ℝ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hne : l ≠ r) :
    let P_Z := TauCeti.Probability.asymmetricLaplaceMeasure m l r
    (∀ (κ : ℝ) (hκ : 0 < κ),
      oracleOptimality (locationModel P_Z) equivariantRuleSet (canonicalHuberLoss κ hκ) =
        {equivariantRule (huberRoot P_Z κ)}) ∧
    ContDiffOn ℝ 1 (huberRoot P_Z) (Set.Ioi 0) ∧
    (∀ κ : ℝ, 0 < κ →
      HasDerivAt (huberRoot P_Z)
        ((P_Z.real (Set.Ioi (huberRoot P_Z κ + κ)) - P_Z.real (Set.Iio (huberRoot P_Z κ - κ))) /
          P_Z.real (Set.Icc (huberRoot P_Z κ - κ) (huberRoot P_Z κ + κ))) κ) ∧
    (if l < r then StrictAntiOn (huberRoot P_Z) (Set.Ioi 0)
      else StrictMonoOn (huberRoot P_Z) (Set.Ioi 0)) ∧
    IsTotalExclusivityPartition
      (oracleOptimality (locationModel P_Z) equivariantRuleSet)
      CanonicalHuberCone
      (fun κ : Set.Ioi (0 : ℝ) ↦ CanonicalHuberRay κ.1 κ.2) ∧
    IsRealizableExclusivityPartition
      (oracleOptimality (locationModel P_Z) equivariantRuleSet)
      CanonicalHuberCone
      (fun κ : Set.Ioi (0 : ℝ) ↦ CanonicalHuberRay κ.1 κ.2) := by
  intro P_Z
  have hmain := thm_canonical_huber_thresholds (prop_asymmetricLaplace_strictlySkewed m hl hr hne)
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := m) hl hr
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩
  split_ifs with hlr
  · exact strictAntiOn_huberRoot_of_neg hreg
      (fun κ hκ ↦ asymmetricLaplace_tailDiff_neg_of_lt m hl hr hlr hκ)
  · have hrl : r < l := lt_of_le_of_ne (not_lt.mp hlr) hne.symm
    exact strictMonoOn_huberRoot_of_pos hreg
      (fun κ hκ ↦ asymmetricLaplace_tailDiff_pos_of_gt m hl hr hrl hκ)

/-- Unconditional non-vacuity witness for `IsStrictlySkewedNoise` and Theorem 3
(`\label{thm:huber}`): asymmetric Laplace noise with $m = 0$, $l = 2/5$, $r = 5/2$. -/
theorem exists_strictlySkewed_huber_exclusivity_witness :
    ∃ (P_Z : Measure ℝ) (p_Z : ℝ → ℝ),
      IsStrictlySkewedNoise P_Z p_Z ∧
      StrictAntiOn (huberRoot P_Z) (Set.Ioi 0) ∧
      IsTotalExclusivityPartition
        (oracleOptimality (locationModel P_Z) equivariantRuleSet)
        CanonicalHuberCone
        (fun κ : Set.Ioi (0 : ℝ) ↦ CanonicalHuberRay κ.1 κ.2) ∧
      IsRealizableExclusivityPartition
        (oracleOptimality (locationModel P_Z) equivariantRuleSet)
        CanonicalHuberCone
        (fun κ : Set.Ioi (0 : ℝ) ↦ CanonicalHuberRay κ.1 κ.2) := by
  have hl : (0 : ℝ) < 2 / 5 := by norm_num
  have hr : (0 : ℝ) < 5 / 2 := by norm_num
  have hlr : (2 / 5 : ℝ) < 5 / 2 := by norm_num
  have h := asymmetricLaplace_huber_exclusivity 0 hl hr hlr.ne
  dsimp only at h
  simp only [hlr, ↓reduceIte] at h
  exact ⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 (2 / 5) (5 / 2),
    TauCeti.Probability.asymmetricLaplacePDFReal 0 (2 / 5) (5 / 2),
    prop_asymmetricLaplace_strictlySkewed 0 hl hr hlr.ne,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Scope and Sharpness Remark (lines 394–395) -/

private noncomputable def leftTailQuad (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (max 0 (-1 - u)) ^ 2

private theorem hasDerivAt_leftTailQuad (u : ℝ) :
    HasDerivAt leftTailQuad (min 0 (u + 1)) u := by
  rcases lt_trichotomy u (-1) with hlt | rfl | hgt
  · have hev : leftTailQuad =ᶠ[𝓝 u] fun x : ℝ ↦ (1 / 2 : ℝ) * (-1 - x) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      have hx' : 0 ≤ -1 - x := by linarith [Set.mem_Iio.mp hx]
      simp [leftTailQuad, max_eq_right hx']
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (-1 - x) ^ 2) (u + 1) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (-1 : ℝ)
      convert ((h1.pow 2).const_mul (1 / 2 : ℝ)) using 1
      ring
    rw [min_eq_right (by linarith)]
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hzero : leftTailQuad (-1) = 0 := by simp [leftTailQuad]
    simp only [hzero, sub_zero, min_eq_left (by linarith : (0 : ℝ) ≤ -1 + 1), smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hle : (max 0 (-1 - (-1 + h))) ^ 2 ≤ |h| ^ 2 := by
      have h1 : -1 - (-1 + h) = -h := by ring
      rw [h1, sq_abs]
      rcases le_total 0 (-h) with hpos | hneg
      · rw [max_eq_right hpos]; ring_nf; exact le_rfl
      · rw [max_eq_left hneg]; norm_num; positivity
    have hlt' : (1 / 2 : ℝ) * |h| ≤ c := by linarith [abs_nonneg h]
    calc ‖leftTailQuad (-1 + h)‖
        = (1 / 2 : ℝ) * (max 0 (-1 - (-1 + h))) ^ 2 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [leftTailQuad]; positivity)]; rfl
      _ ≤ (1 / 2 : ℝ) * |h| ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * |h|) * |h| := by ring
      _ ≤ c * ‖h‖ := by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hlt' (abs_nonneg h)
  · have hev : leftTailQuad =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      have hx' : -1 - x ≤ 0 := by linarith [Set.mem_Ioi.mp hx]
      simp [leftTailQuad, max_eq_left hx']
    rw [min_eq_left (by linarith)]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

/-- Scope and sharpness remark (lines 394–395): for a regular strictly skewed location model
(asymmetric Laplace $m = 0, l = 1, r = 2$), there exists a convex $C^1$ shift-invariant loss
$L(\theta, a) = \ell(a - \theta)$ whose derivative satisfies $\ell'(u) = u$ on $[-1, 1]$
(and $\ell'(u) \neq u$ for $|u| > 1$, so `huberThreshold L = 1`), yet $L$ shares its unique
optimal equivariant rule $\delta_{b_{\kappa'}}$ with the canonical Huber loss $L_{\kappa'}$ for
$\kappa' = 2 \neq 1$. -/
theorem huber_noncanonical_core_collapse_example :
    ∃ (P_Z : Measure ℝ) (p_Z : ℝ → ℝ) (ℓ : ℝ → ℝ) (L : Loss ℝ ℝ) (κ' : ℝ) (hκ' : 0 < κ'),
      HasRegularNoiseDensity P_Z p_Z ∧
      IsStrictlySkewedNoise P_Z p_Z ∧
      κ' ≠ 1 ∧
      (∀ θ a : ℝ, L θ a = ℓ (a - θ)) ∧
      ConvexOn ℝ Set.univ ℓ ∧
      ContDiff ℝ 1 ℓ ∧
      (∀ u : ℝ, |u| ≤ 1 → deriv ℓ u = u) ∧
      (∀ u : ℝ, 1 < |u| → deriv ℓ u ≠ u) ∧
      huberThreshold L = 1 ∧
      huberThreshold (canonicalHuberLoss κ' hκ') = κ' ∧
      oracleOptimality (locationModel P_Z) equivariantRuleSet L =
        {equivariantRule (huberRoot P_Z κ')} ∧
      oracleOptimality (locationModel P_Z) equivariantRuleSet (canonicalHuberLoss κ' hκ') =
        {equivariantRule (huberRoot P_Z κ')} ∧
      IsCompatible (oracleOptimality (locationModel P_Z) equivariantRuleSet)
        L (canonicalHuberLoss κ' hκ') := by
  let P_Z := TauCeti.Probability.asymmetricLaplaceMeasure 0 1 2
  let p_Z := TauCeti.Probability.asymmetricLaplacePDFReal 0 1 2
  have hl : (0 : ℝ) < 1 := by norm_num
  have hr : (0 : ℝ) < 2 := by norm_num
  have hlr : (1 : ℝ) < 2 := by norm_num
  have hreg := hasRegularNoiseDensity_asymmetricLaplace (m := 0) hl hr
  have hskew := prop_asymmetricLaplace_strictlySkewed 0 hl hr hlr.ne
  have hexcl := asymmetricLaplace_huber_exclusivity 0 hl hr hlr.ne
  dsimp only at hexcl
  simp only [hlr, ↓reduceIte] at hexcl
  have : IsProbabilityMeasure P_Z := hreg.isProbabilityMeasure
  obtain ⟨_, hpos, _, _, _, hZ1⟩ := hasRegularNoiseDensity_iff.mp hreg
  have hZ2 : Integrable (fun z : ℝ ↦ z ^ 2) P_Z :=
    (TauCeti.Probability.memLp_id_asymmetricLaplaceMeasure 0 1 2).integrable_sq
  let b₁ : ℝ := huberRoot P_Z 1
  let b₂ : ℝ := huberRoot P_Z 2
  have hb₂_lt : b₂ < b₁ := hexcl.2.2.2.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 : ℝ) < 2)
  let c₀ : ℝ := huberScore P_Z 1 b₂
  have hc₀_pos : 0 < c₀ := by
    have h := (strictAnti_huberScore hreg zero_lt_one) hb₂_lt
    rwa [huberScore_huberRoot hreg zero_lt_one] at h
  let tailScore : ℝ → ℝ := fun b ↦ ∫ z, min 0 (z - b + 1) ∂P_Z
  have hint_tail : ∀ b : ℝ, Integrable (fun z : ℝ ↦ min 0 (z - b + 1)) P_Z := fun b ↦ by
    have hm : Continuous (fun z : ℝ ↦ min 0 (z - b + 1)) :=
      continuous_const.min ((continuous_id.sub continuous_const).add continuous_const)
    refine ((hZ1.norm.add (integrable_const (|b| + 1)))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
    refine ⟨?_, ?_⟩
    · have h1 : -(|z| + (|b| + 1)) ≤ z - b + 1 := by linarith [neg_abs_le z, le_abs_self b]
      exact le_min (by linarith [abs_nonneg z, abs_nonneg b]) h1
    · exact le_trans (min_le_left 0 _) (by linarith [abs_nonneg z, abs_nonneg b])
  let c₁ : ℝ := tailScore b₂
  have hc₁_neg : c₁ < 0 := by
    dsimp only [c₁, tailScore]
    rw [hreg.integral_eq, ← neg_pos, ← integral_neg]
    have hint_neg : Integrable (fun z : ℝ ↦ -(p_Z z * min 0 (z - b₂ + 1))) volume := by
      have h := (TauCeti.Probability.integrable_asymmetricLaplaceMeasure_iff 0 1 2).mp
        ((hint_tail b₂).neg)
      simpa only [smul_eq_mul, Pi.neg_apply, mul_neg] using h
    have hnn : ∀ z : ℝ, 0 ≤ -(p_Z z * min 0 (z - b₂ + 1)) := fun z ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos z).le (min_le_left 0 _))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnn) hint_neg]
    have hsub : Set.Iio (b₂ - 1) ⊆ Function.support fun z ↦ -(p_Z z * min 0 (z - b₂ + 1)) := by
      intro z hz
      rw [Function.mem_support]
      have hz1 : z - b₂ + 1 < 0 := by linarith [Set.mem_Iio.mp hz]
      have hval : 0 < -(p_Z z * min 0 (z - b₂ + 1)) := by
        rw [min_eq_right hz1.le]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (hpos z) hz1)
      exact hval.ne'
    calc (0 : ℝ≥0∞) < volume (Set.Iio (b₂ - 1)) := by simp
      _ ≤ volume (Function.support fun z ↦ -(p_Z z * min 0 (z - b₂ + 1))) := measure_mono hsub
  have hc_sum_neg : c₀ + c₁ < 0 := by
    have h2 : huberScore P_Z 2 b₂ = 0 := huberScore_huberRoot hreg (by norm_num)
    have hint1 := integrable_huberDeriv_sub P_Z zero_le_one b₂
    have hint2 := integrable_huberDeriv_sub P_Z (by norm_num : (0 : ℝ) ≤ 2) b₂
    have hsum : c₀ + c₁ =
        ∫ z, (huberDeriv 1 (z - b₂) - huberDeriv 2 (z - b₂) + min 0 (z - b₂ + 1)) ∂P_Z := by
      calc c₀ + c₁
          = (∫ z, huberDeriv 1 (z - b₂) ∂P_Z - ∫ z, huberDeriv 2 (z - b₂) ∂P_Z) +
              ∫ z, min 0 (z - b₂ + 1) ∂P_Z := by
            dsimp only [c₀, c₁, tailScore]
            rw [huberScore_def,
              show ∫ z, huberDeriv 2 (z - b₂) ∂P_Z = 0 from by rwa [← huberScore_def],
              sub_zero]
        _ = ∫ z, (huberDeriv 1 (z - b₂) - huberDeriv 2 (z - b₂) + min 0 (z - b₂ + 1)) ∂P_Z := by
            have hadd := integral_add (hint1.sub hint2) (hint_tail b₂)
            dsimp only [Pi.add_apply, Pi.sub_apply] at hadd
            rw [← integral_sub hint1 hint2, ← hadd]
    rw [hsum, hreg.integral_eq, ← neg_pos, ← integral_neg]
    let g_cmp : ℝ → ℝ := fun u ↦ -(huberDeriv 1 u - huberDeriv 2 u + min 0 (u + 1))
    have hg_nn : ∀ u : ℝ, 0 ≤ g_cmp u := fun u ↦ by
      dsimp only [g_cmp]
      rw [huberDeriv_def, huberDeriv_def]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    have hg_pos : ∀ u : ℝ, 1 < u → 0 < g_cmp u := fun u hu ↦ by
      dsimp only [g_cmp]
      rw [huberDeriv_def, huberDeriv_def]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    have hint_g : Integrable
        (fun z : ℝ ↦ -(p_Z z * (huberDeriv 1 (z - b₂) - huberDeriv 2 (z - b₂) +
          min 0 (z - b₂ + 1))))
        volume := by
      convert (TauCeti.Probability.integrable_asymmetricLaplaceMeasure_iff 0 1 2).mp
        (((hint1.sub hint2).add (hint_tail b₂)).neg) using 1
      ext z
      simp only [smul_eq_mul, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z ↦ mul_nonneg (hpos z).le (hg_nn (z - b₂)) |>.trans_eq (by ring))
      hint_g]
    have hsub : Set.Ioi (b₂ + 1) ⊆ Function.support
        fun z ↦ -(p_Z z * (huberDeriv 1 (z - b₂) - huberDeriv 2 (z - b₂) + min 0 (z - b₂ +
          1))) := by
      intro z hz
      rw [Function.mem_support]
      have hval : 0 < p_Z z * g_cmp (z - b₂) :=
        mul_pos (hpos z) (hg_pos (z - b₂) (by linarith [Set.mem_Ioi.mp hz]))
      dsimp only [g_cmp] at hval
      linarith
    calc (0 : ℝ≥0∞) < volume (Set.Ioi (b₂ + 1)) := by simp
      _ ≤ volume _ := measure_mono hsub
  let M : ℝ := c₀ / (-c₁)
  have hM_pos : 0 < M := div_pos hc₀_pos (neg_pos.mpr hc₁_neg)
  have hM_lt : M < 1 := (div_lt_one (neg_pos.mpr hc₁_neg)).mpr (by linarith)
  have hM_eq : c₀ + M * c₁ = 0 := by
    dsimp only [M]
    field_simp [hc₁_neg.ne]
    ring
  let ℓ : ℝ → ℝ := fun u ↦ huberLoss 1 u + M * leftTailQuad u
  let ψ : ℝ → ℝ := fun u ↦ huberDeriv 1 u + M * min 0 (u + 1)
  have hℓ_nn : ∀ u : ℝ, 0 ≤ ℓ u := fun u ↦
    add_nonneg (huberLoss_nonneg zero_le_one u)
      (mul_nonneg hM_pos.le (by dsimp [leftTailQuad]; positivity))
  have hderiv_ℓ : ∀ u : ℝ, HasDerivAt ℓ (ψ u) u := fun u ↦
    (hasDerivAt_huberLoss zero_le_one u).add ((hasDerivAt_leftTailQuad u).const_mul M)
  have hcont_ψ : Continuous ψ :=
    (continuous_huberDeriv 1).add
      (continuous_const.mul (continuous_const.min (continuous_id.add continuous_const)))
  have hC1 : ContDiff ℝ 1 ℓ := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hderiv_ℓ u).differentiableAt, by
      have hEq : deriv ℓ = ψ := funext fun u ↦ (hderiv_ℓ u).deriv
      rwa [hEq]⟩
  have hmono_ψ : Monotone ψ :=
    (monotone_huberDeriv 1).add ((monotone_const.min (monotone_id.add_const 1)).const_mul hM_pos.le)
  have hconv : ConvexOn ℝ Set.univ ℓ :=
    MonotoneOn.convexOn_of_deriv convex_univ hC1.continuous.continuousOn
      (fun u _ ↦ (hderiv_ℓ u).differentiableAt.differentiableWithinAt) fun u _ v _ huv ↦ by
      rw [(hderiv_ℓ u).deriv, (hderiv_ℓ v).deriv]
      exact hmono_ψ huv
  let L : Loss ℝ ℝ :=
    { toFun := fun θ a ↦ ℓ (a - θ)
      measurable_toFun := hC1.continuous.measurable.comp (measurable_snd.sub measurable_fst)
      nonneg := fun θ a ↦ hℓ_nn (a - θ)
      continuous_snd := fun θ ↦ hC1.continuous.comp (continuous_id.sub continuous_const) }
  have hL_core : ∀ u : ℝ, |u| ≤ 1 → deriv ℓ u = u := fun u hu ↦ by
    rw [(hderiv_ℓ u).deriv]
    dsimp only [ψ]
    rw [huberDeriv_of_abs_le hu, min_eq_left (by linarith [(abs_le.mp hu).1])]
    ring
  have hL_out : ∀ u : ℝ, 1 < |u| → deriv ℓ u ≠ u := fun u hu ↦ by
    rw [(hderiv_ℓ u).deriv]
    dsimp only [ψ]
    rcases lt_abs.mp hu with hu1 | hu1
    · rw [huberDeriv_of_le zero_le_one hu1.le, min_eq_left (by linarith)]
      linarith
    · have hu_neg : u < -1 := by linarith
      rw [huberDeriv_of_le_neg zero_le_one hu_neg.le, min_eq_right (by linarith)]
      nlinarith
  have hThr : huberThreshold L = 1 := by
    rw [huberThreshold_def]
    refine IsGreatest.csSup_eq ⟨⟨zero_le_one, 1, zero_lt_one, fun u hu ↦ ?_⟩, fun r hr ↦ ?_⟩
    · have hq : leftTailQuad u = 0 := by
        have hx : -1 - u ≤ 0 := by linarith [(abs_le.mp hu).1]
        simp [leftTailQuad, max_eq_left hx]
      simp only [L, sub_zero, ℓ, hq, mul_zero, add_zero, huberLoss_of_abs_le hu]
      ring
    · obtain ⟨_, c', _, hquad⟩ := hr
      by_contra hgt
      push Not at hgt
      have hlt1 : (1 : ℝ) < r := hgt
      have h1 := hquad 1 (by simpa using hlt1.le)
      have hq1 : leftTailQuad 1 = 0 := by simp [leftTailQuad]
      have hc'1 : c' = 1 := by
        simp only [L, sub_zero, ℓ, hq1, mul_zero, add_zero,
          huberLoss_of_abs_le (by simp : |(1 : ℝ)| ≤ 1)] at h1
        linarith
      have hr_pos : 0 < r := zero_lt_one.trans hlt1
      have hr_eq := hquad r (by rw [abs_of_pos hr_pos])
      have hqr : leftTailQuad r = 0 := by
        simp [leftTailQuad, max_eq_left (by linarith : -1 - r ≤ 0)]
      dsimp only [L, ℓ] at hr_eq
      rw [sub_zero, hqr, mul_zero, add_zero,
        huberLoss_of_lt_abs (by rwa [abs_of_pos hr_pos]), abs_of_pos hr_pos, hc'1] at hr_eq
      nlinarith [sq_pos_of_pos (sub_pos.mpr hlt1)]
  have hint_ℓ : ∀ b : ℝ, Integrable (fun z : ℝ ↦ ℓ (z - b)) P_Z := fun b ↦ by
    have hdom1 : Integrable (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - b) ^ 2) P_Z := by
      have hpoly : (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - b) ^ 2) =
          fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 - b * z + (1 / 2 : ℝ) * b ^ 2 := by ext z; ring
      rw [hpoly]
      exact ((hZ2.const_mul (1 / 2)).sub (hZ1.const_mul b)).add (integrable_const _)
    have hdom2 : Integrable (fun z : ℝ ↦ (M / 2 : ℝ) * (z - b + 1) ^ 2) P_Z := by
      have hpoly : (fun z : ℝ ↦ (M / 2 : ℝ) * (z - b + 1) ^ 2) =
          fun z : ℝ ↦ (M / 2 : ℝ) * z ^ 2 + (M * (1 - b)) * z + (M / 2 * (1 - b) ^ 2) := by
        ext z; ring
      rw [hpoly]
      exact ((hZ2.const_mul (M / 2)).add (hZ1.const_mul (M * (1 - b)))).add (integrable_const _)
    refine (hdom1.add hdom2).mono'
      ((hC1.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓ_nn _)]
    have hq_le : leftTailQuad (z - b) ≤ (1 / 2 : ℝ) * (z - b + 1) ^ 2 := by
      dsimp only [leftTailQuad]
      rcases le_total 0 (-1 - (z - b)) with hle | hge
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hge, zero_pow two_ne_zero, mul_zero]; positivity
    calc ℓ (z - b) = huberLoss 1 (z - b) + M * leftTailQuad (z - b) := rfl
      _ ≤ (1 / 2 : ℝ) * (z - b) ^ 2 + M * ((1 / 2 : ℝ) * (z - b + 1) ^ 2) :=
            add_le_add (huberLoss_le_half_sq 1 _) (mul_le_mul_of_nonneg_left hq_le hM_pos.le)
      _ = (1 / 2 : ℝ) * (z - b) ^ 2 + (M / 2 : ℝ) * (z - b + 1) ^ 2 := by ring
  let R : ℝ → ℝ := fun b ↦ ∫ z, ℓ (z - b) ∂P_Z
  let G : ℝ → ℝ := fun b ↦ ∫ z, ψ (z - b) ∂P_Z
  have hint_ψ : ∀ b : ℝ, Integrable (fun z : ℝ ↦ ψ (z - b)) P_Z := fun b ↦
    (integrable_huberDeriv_sub P_Z zero_le_one b).add ((hint_tail b).const_mul M)
  have hG_b₂ : G b₂ = 0 := by
    dsimp only [G, ψ]
    rw [integral_add (integrable_huberDeriv_sub P_Z zero_le_one b₂) ((hint_tail b₂).const_mul M),
      integral_const_mul, ← huberScore_def]
    exact hM_eq
  have hG_anti : StrictAnti G := fun a₁ a₂ ha ↦ by
    have hsub_int : Integrable (fun z : ℝ ↦ ψ (z - a₁) - ψ (z - a₂)) P_Z :=
      (hint_ψ a₁).sub (hint_ψ a₂)
    rw [← sub_pos]
    dsimp only [G]
    rw [← integral_sub (hint_ψ a₁) (hint_ψ a₂), hreg.integral_eq,
      MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
    · have hlt_on : ∀ z : ℝ, z < a₁ + 1 → 0 < p_Z z * (ψ (z - a₁) - ψ (z - a₂)) := fun z hz ↦ by
        refine mul_pos (hpos z) (sub_pos.mpr ?_)
        have hu₁ : z - a₁ < 1 := by linarith
        have hu₂ : z - a₂ < z - a₁ := by linarith
        dsimp only [ψ]
        rcases le_or_gt (z - a₁) (-1) with h1 | h1
        · have h2 : z - a₂ ≤ -1 := by linarith
          rw [huberDeriv_of_le_neg zero_le_one h1, huberDeriv_of_le_neg zero_le_one h2,
            min_eq_right (by linarith : z - a₁ + 1 ≤ 0),
            min_eq_right (by linarith : z - a₂ + 1 ≤ 0)]
          nlinarith
        · rw [huberDeriv_of_abs_le (abs_le.mpr ⟨h1.le, hu₁.le⟩),
            min_eq_left (by linarith : (0 : ℝ) ≤ z - a₁ + 1)]
          rcases le_or_gt (z - a₂) (-1) with h2 | h2
          · rw [huberDeriv_of_le_neg zero_le_one h2,
              min_eq_right (by linarith : z - a₂ + 1 ≤ 0)]
            nlinarith
          · rw [huberDeriv_of_abs_le (abs_le.mpr ⟨h2.le, (hu₂.trans hu₁).le⟩),
              min_eq_left (by linarith : (0 : ℝ) ≤ z - a₂ + 1)]
            linarith
      have hsub : Set.Iio (a₁ + 1) ⊆
          Function.support fun z ↦ p_Z z * (ψ (z - a₁) - ψ (z - a₂)) :=
        fun z hz ↦ Function.mem_support.mpr (hlt_on z (Set.mem_Iio.mp hz)).ne'
      calc (0 : ℝ≥0∞) < volume (Set.Iio (a₁ + 1)) := by simp
        _ ≤ volume (Function.support fun z ↦ p_Z z * (ψ (z - a₁) - ψ (z - a₂))) :=
            measure_mono hsub
    · exact Eventually.of_forall fun z ↦
        mul_nonneg (hpos z).le (sub_nonneg.mpr (hmono_ψ (by linarith)))
    · have h := (TauCeti.Probability.integrable_asymmetricLaplaceMeasure_iff 0 1 2).mp hsub_int
      simpa only [smul_eq_mul] using h
  have hR_deriv : ∀ b₀ : ℝ, HasDerivAt R (-G b₀) b₀ := fun b₀ ↦ by
    let bound : ℝ → ℝ := fun z ↦ 1 + M * (|z| + |b₀| + 2)
    have hbound_int : Integrable bound P_Z := by
      have h := (integrable_const (1 : ℝ)).add
        ((hZ1.norm.add (integrable_const (|b₀| + 2))).const_mul M)
      convert h using 1
      ext z
      simp only [bound, Pi.add_apply, id_eq, Real.norm_eq_abs]
      ring
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun b z ↦ ℓ (z - b)) (F' := fun b z ↦ -ψ (z - b))
      (bound := bound) (x₀ := b₀) (s := Metric.ball b₀ 1) (Metric.ball_mem_nhds b₀ zero_lt_one)
      (Eventually.of_forall fun b ↦
        (hC1.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (hint_ℓ b₀)
      ((hcont_ψ.comp (continuous_id.sub continuous_const)).neg.aestronglyMeasurable)
      (Eventually.of_forall fun z b hb ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hb
        rw [Real.norm_eq_abs, abs_neg]
        have h1 : |huberDeriv 1 (z - b)| ≤ 1 := abs_huberDeriv_le zero_le_one (z - b)
        have h2 : |min 0 (z - b + 1)| ≤ |z| + |b₀| + 2 := by
          rw [abs_le]
          have hbb : |b| ≤ |b₀| + 1 := by
            have := abs_sub_abs_le_abs_sub b b₀; linarith
          refine ⟨?_, ?_⟩
          · exact le_min (by linarith [abs_nonneg z, abs_nonneg b₀])
              (by linarith [neg_abs_le z, le_abs_self b])
          · exact le_trans (min_le_left 0 _) (by linarith [abs_nonneg z, abs_nonneg b₀])
        calc |ψ (z - b)| ≤ |huberDeriv 1 (z - b)| + |M * min 0 (z - b + 1)| := abs_add_le _ _
          _ = |huberDeriv 1 (z - b)| + M * |min 0 (z - b + 1)| := by
                rw [abs_mul, abs_of_pos hM_pos]
          _ ≤ 1 + M * (|z| + |b₀| + 2) :=
                add_le_add h1 (mul_le_mul_of_nonneg_left h2 hM_pos.le))
      hbound_int
      (Eventually.of_forall fun z b _ ↦ by
        have hd1 : HasDerivAt (fun y : ℝ ↦ z - y) (-1) b := by
          simpa using (hasDerivAt_id b).const_sub z
        have hcmp : HasDerivAt (fun y : ℝ ↦ ℓ (z - y)) (ψ (z - b) * -1) b :=
          (hderiv_ℓ (z - b)).comp b hd1
        simpa [mul_neg_one] using hcmp)
    have hneg : (∫ z, -ψ (z - b₀) ∂P_Z) = -G b₀ := integral_neg _
    simpa [R, hneg] using hmain.2
  have hR_min : ∀ b : ℝ, b ≠ b₂ → R b₂ < R b := fun b hne ↦ by
    have hR_cont : Continuous R :=
      continuous_iff_continuousAt.mpr fun t ↦ (hR_deriv t).continuousAt
    rcases hne.lt_or_gt with hlt | hgt
    · have hanti : StrictAntiOn R (Set.Iic b₂) := by
        refine strictAntiOn_of_deriv_neg (convex_Iic b₂) hR_cont.continuousOn fun t ht ↦ ?_
        rw [interior_Iic, Set.mem_Iio] at ht
        rw [(hR_deriv t).deriv, neg_lt_zero, ← hG_b₂]
        exact hG_anti ht
      exact hanti hlt.le (by simp : b₂ ∈ Set.Iic b₂) hlt
    · have hmono : StrictMonoOn R (Set.Ici b₂) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici b₂) hR_cont.continuousOn fun t ht ↦ ?_
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hR_deriv t).deriv, neg_pos, ← hG_b₂]
        exact hG_anti ht
      exact hmono (by simp : b₂ ∈ Set.Ici b₂) hgt.le hgt
  have hrisk_L : ∀ (b θ : ℝ),
      risk (locationModel P_Z) L (equivariantRule b) θ = ENNReal.ofReal (R b) := fun b θ ↦ by
    have hm : Measurable (fun z : ℝ ↦ θ + z) := measurable_const.add measurable_id
    have hf : Measurable (fun x : ℝ ↦ ENNReal.ofReal (L θ (equivariantRule b x))) :=
      ((L.measurable_eval θ).comp (equivariantRule b).measurable_toFun).ennreal_ofReal
    have hlhs : (∫⁻ a, ENNReal.ofReal (L.toFun θ ((equivariantRule b).toFun (θ + a))) ∂P_Z) =
        ∫⁻ z, ENNReal.ofReal (ℓ (z - b)) ∂P_Z := by
      refine lintegral_congr fun z ↦ ?_
      rw [equivariantRule_apply]
      dsimp only [L]
      ring_nf
    rw [risk_def, locationModel_def, lintegral_map hf hm, hlhs,
      ← ofReal_integral_eq_lintegral_ofReal (hint_ℓ b)
        (Eventually.of_forall fun z ↦ hℓ_nn (z - b))]
  have hopt_L : oracleOptimality (locationModel P_Z) equivariantRuleSet L =
      {equivariantRule b₂} := by
    ext δ
    rw [mem_oracleOptimality_iff, mem_equivariantRuleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨b, rfl⟩, hmin⟩
      by_contra hne
      have hne_b : b ≠ b₂ := fun h ↦ hne (congrArg equivariantRule h)
      have hle := hmin (equivariantRule b₂) (mem_equivariantRuleSet_iff.mpr ⟨b₂, rfl⟩) 0
      rw [hrisk_L b 0, hrisk_L b₂ 0,
        ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦ hℓ_nn (z - b₂))] at hle
      exact absurd (hR_min b hne_b) (not_lt.mpr hle)
    · rintro rfl
      refine ⟨⟨b₂, rfl⟩, fun δ' hδ' θ ↦ ?_⟩
      obtain ⟨b', rfl⟩ := mem_equivariantRuleSet_iff.mp hδ'
      rw [hrisk_L b₂ θ, hrisk_L b' θ]
      apply ENNReal.ofReal_le_ofReal
      rcases eq_or_ne b' b₂ with rfl | hne
      · exact le_rfl
      · exact (hR_min b' hne).le
  have hκ₂ : (0 : ℝ) < 2 := by norm_num
  have hopt_H := hexcl.1 2 hκ₂
  have hsmul : (canonicalHuberLoss 2 hκ₂).smulPos 1 zero_lt_one = canonicalHuberLoss 2 hκ₂ := by
    ext θ a; simp
  have hThr₂ : huberThreshold (canonicalHuberLoss 2 hκ₂) = 2 :=
    hsmul ▸ huberThreshold_smulPos_canonicalHuberLoss 2 hκ₂ 1 zero_lt_one
  refine ⟨P_Z, p_Z, ℓ, L, 2, hκ₂, hreg, hskew, by norm_num, fun _ _ ↦ rfl, hconv, hC1,
    hL_core, hL_out, hThr, hThr₂, hopt_L, hopt_H, ?_⟩
  rw [isCompatible_iff, hopt_L, hopt_H, Set.inter_self]
  exact Set.singleton_nonempty _

end Papers.arxiv_2507_12447

