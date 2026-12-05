module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.GaussianWasserstein

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Tanaka `W₂`-Contraction, `W₁` Non-Expansiveness, and Moment Interpolation

This module formalizes Tanaka's `1 / √2` contraction inequality in `W₂` for the sexual reproduction
operator on equal-mean laws, non-expansiveness in `W₁` for arbitrary probability measures, the
Kantorovich–Rubinstein duality bound for `1`-Lipschitz observables, and `W₂`-to-`W₁` interpolation
inequalities via `2k`-th central moments for `arXiv:2501.07379` (*Eco-evolutionary dynamics of
trait-structured, sexually reproducing interacting populations with time-dependent birth and
mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold under
standard Lean axioms.

## Main results

* `wassersteinEDist_two_reproductionMeasure_le`: Tanaka's `1 / √2` `W₂`-contraction for equal-mean
  probability measures with finite second moments.
* `wassersteinEDist_one_reproductionMeasure_le`: `W₁` non-expansiveness of `reproductionMeasure ε`
  for arbitrary probability measures.
* `abs_integral_sub_reproductionMeasure_le_wasserstein_two`: Kantorovich–Rubinstein bound on
  `1`-Lipschitz observable differences after sexual reproduction.
* `wassersteinEDist_two_sq_le_interp_one_evenMoment`,
  `toReal_wassersteinEDist_two_le_interp_one_evenMoment`: extended-real and real-valued `W₂`-to-`W₁`
  interpolation inequalities via `2k`-th central moments (`k ≥ 2`).
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal MeasureTheory

private theorem edist_real_eq_ofReal_abs (x y : ℝ) :
    edist x y = ENNReal.ofReal |x - y| := by
  rw [edist_dist, Real.dist_eq]

private theorem ofReal_rpow_half_eq_sqrt {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt a) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]

private noncomputable def coupledMidpointMap (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (midpointMap (w.1.1, w.2.1), midpointMap (w.1.2, w.2.2))

private theorem measurable_coupledMidpointMap : Measurable coupledMidpointMap := by
  change Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
    (midpointMap (w.1.1, w.2.1), midpointMap (w.1.2, w.2.2))
  fun_prop

private theorem isCoupling_coupledMidpoint {π : Measure (ℝ × ℝ)} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁]
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) :
    TauCeti.IsCoupling ((π.prod π).map coupledMidpointMap)
      ((μ₁.prod μ₁).map midpointMap) ((μ₂.prod μ₂).map midpointMap) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hmap := (hπ.prodProdProdComm hπ).map measurable_midpointMap measurable_midpointMap
  have hmeas_perm : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((w.1.1, w.2.1), (w.1.2, w.2.2))) := by
    fun_prop
  rw [Measure.map_map (measurable_midpointMap.prodMap measurable_midpointMap) hmeas_perm] at hmap
  exact hmap

/-- **Tanaka's `W₂`-contraction for the sexual reproduction operator** (Tanaka 1978, Raoul 2017):
for equal-mean probability measures `μ₁, μ₂` on `ℝ` with finite second moments,
`W₂(reproductionMeasure ε μ₁, reproductionMeasure ε μ₂) ≤ (1 / √2) * W₂(μ₁, μ₂)`. -/
theorem wassersteinEDist_two_reproductionMeasure_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    (hmean : ∫ y, y ∂μ₁ = ∫ y, y ∂μ₂) (ε : ℝ) :
    TauCeti.wassersteinEDist 2 (reproductionMeasure ε μ₁) (reproductionMeasure ε μ₂) ≤
      ENNReal.ofReal (1 / Real.sqrt 2) * TauCeti.wassersteinEDist 2 μ₁ μ₂ := by
  have : IsProbabilityMeasure ((μ₁.prod μ₁).map midpointMap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_midpointMap.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((μ₂.prod μ₂).map midpointMap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_midpointMap.aemeasurable).mpr inferInstance
  have hconv :
      TauCeti.wassersteinEDist 2 (reproductionMeasure ε μ₁) (reproductionMeasure ε μ₂) ≤
        TauCeti.wassersteinEDist 2 ((μ₁.prod μ₁).map midpointMap)
          ((μ₂.prod μ₂).map midpointMap) := by
    rw [reproductionMeasure_apply, reproductionMeasure_apply]
    exact TauCeti.wassersteinEDist_conv_left_le measurable_edist _ _ (offspringMeasure ε)
  refine hconv.trans ?_
  obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) (by norm_num) μ₁ μ₂ ⟨μ₁.prod μ₂, TauCeti.isCoupling_prod μ₁ μ₂⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine (TauCeti.wassersteinEDist_le (isCoupling_coupledMidpoint hπ) 2).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
    measurable_coupledMidpointMap.aemeasurable]
  have hsq_real : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) π := by
    have hsq := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (π := π)
      (by simpa [hπ.fst_eq] using hμ₁) (by simpa [hπ.snd_eq] using hμ₂)
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hdiff_int : Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2) π := by
    have hsub := (TauCeti.memLp_sub_of_hasFiniteMoment (π := π) (p := 2)
      (by simpa [hπ.fst_eq] using hμ₁) (by simpa [hπ.snd_eq] using hμ₂)).neg
    have hfn : (-fun z : ℝ × ℝ ↦ z.2 - z.1) = fun z : ℝ × ℝ ↦ z.1 - z.2 := by
      ext z
      simp [Pi.neg_apply]
    rw [hfn] at hsub
    exact hsub.integrable one_le_two
  have hdiff_zero : ∫ z : ℝ × ℝ, (z.1 - z.2) ∂π = 0 := by
    have hf1 : Integrable (fun z : ℝ × ℝ ↦ z.1) π :=
      hπ.integrable_comp_fst (hμ₁.memLp_id.integrable one_le_two)
    have hf2 : Integrable (fun z : ℝ × ℝ ↦ z.2) π :=
      hπ.integrable_comp_snd (hμ₂.memLp_id.integrable one_le_two)
    have hi1 : ∫ z : ℝ × ℝ, z.1 ∂π = ∫ y, y ∂μ₁ :=
      hπ.integral_comp_fst (f := id) aestronglyMeasurable_id
    have hi2 : ∫ z : ℝ × ℝ, z.2 ∂π = ∫ y, y ∂μ₂ :=
      hπ.integral_comp_snd (f := id) aestronglyMeasurable_id
    rw [integral_sub hf1 hf2, hi1, hi2, hmean, sub_self]
  let f1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦ (1 / 4 : ℝ) * (w.1.1 - w.1.2) ^ 2
  let f2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦ (1 / 4 : ℝ) * (w.2.1 - w.2.2) ^ 2
  let f3 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦ (1 / 2 : ℝ) * ((w.1.1 - w.1.2) * (w.2.1 - w.2.2))
  have hf1 : Integrable f1 (π.prod π) := (hsq_real.comp_fst (ν := π)).const_mul (1 / 4)
  have hf2 : Integrable f2 (π.prod π) := (hsq_real.comp_snd (μ := π)).const_mul (1 / 4)
  have hf3 : Integrable f3 (π.prod π) := (hdiff_int.mul_prod hdiff_int).const_mul (1 / 2)
  have hexpand :
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (midpointMap (w.1.1, w.2.1) - midpointMap (w.1.2, w.2.2)) ^ 2) =
        fun w ↦ (f1 w + f2 w) + f3 w := by
    ext w
    simp [f1, f2, f3, midpointMap_apply]
    ring
  have hprod_int :
      Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (midpointMap (w.1.1, w.2.1) - midpointMap (w.1.2, w.2.2)) ^ 2) (π.prod π) := by
    rw [hexpand]
    exact (hf1.add hf2).add hf3
  have hprod_eval :
      ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          (midpointMap (w.1.1, w.2.1) - midpointMap (w.1.2, w.2.2)) ^ 2 ∂(π.prod π) =
        (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π := by
    have hadd1 := integral_add (hf1.add hf2) hf3
    have hadd2 := integral_add hf1 hf2
    rw [hexpand]
    change ∫ w, ((f1 + f2) w + f3 w) ∂(π.prod π) = _
    rw [hadd1]
    change (∫ w, (f1 w + f2 w) ∂(π.prod π)) + ∫ w, f3 w ∂(π.prod π) = _
    rw [hadd2]
    change (∫ w, (1 / 4 : ℝ) * (w.1.1 - w.1.2) ^ 2 ∂(π.prod π)) +
        (∫ w, (1 / 4 : ℝ) * (w.2.1 - w.2.2) ^ 2 ∂(π.prod π)) +
        (∫ w, (1 / 2 : ℝ) * ((w.1.1 - w.1.2) * (w.2.1 - w.2.2)) ∂(π.prod π)) = _
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (fun z : ℝ × ℝ ↦ z.1 - z.2) (fun z : ℝ × ℝ ↦ z.1 - z.2), hdiff_zero]
    have h1 : ∫ w : (ℝ × ℝ) × (ℝ × ℝ), (w.1.1 - w.1.2) ^ 2 ∂(π.prod π) =
        ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π := by
      simpa using integral_prod_mul (μ := π) (ν := π) (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (fun _ : ℝ × ℝ ↦ (1 : ℝ))
    have h2 : ∫ w : (ℝ × ℝ) × (ℝ × ℝ), (w.2.1 - w.2.2) ^ 2 ∂(π.prod π) =
        ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π := by
      simpa using integral_prod_mul (μ := π) (ν := π) (fun _ : ℝ × ℝ ↦ (1 : ℝ))
        (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
    rw [h1, h2]
    ring
  have hI_nn : 0 ≤ ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π := integral_nonneg fun z ↦ sq_nonneg _
  have hLHS :
      eLpNorm ((fun z : ℝ × ℝ ↦ edist z.1 z.2) ∘ coupledMidpointMap) 2 (π.prod π) =
        ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (measurable_edist.comp measurable_coupledMidpointMap).aestronglyMeasurable]
    have hlint :
        ∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ),
            ‖((fun z : ℝ × ℝ ↦ edist z.1 z.2) ∘ coupledMidpointMap) w‖ₑ ^ (2 : ℝ≥0∞).toReal
            ∂(π.prod π) =
          ENNReal.ofReal ((1 / 2 : ℝ) * ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π) := by
      rw [← hprod_eval, ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun w ↦ sq_nonneg _)]
      refine lintegral_congr fun w ↦ ?_
      simp only [Function.comp_apply, coupledMidpointMap, eNorm_eq_self, ENNReal.toReal_ofNat,
        edist_real_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlint, ENNReal.toReal_ofNat]
    exact ofReal_rpow_half_eq_sqrt (mul_nonneg (by norm_num) hI_nn)
  have hRHS :
      TauCeti.wassersteinEDist 2 μ₁ μ₂ =
        ENNReal.ofReal (Real.sqrt (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π)) := by
    rw [← hopt, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      measurable_edist.aestronglyMeasurable]
    have hlint :
        ∫⁻ z : ℝ × ℝ, ‖edist z.1 z.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂π =
          ENNReal.ofReal (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq_real
        (Eventually.of_forall fun z ↦ sq_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      simp only [eNorm_eq_self, ENNReal.toReal_ofNat, edist_real_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlint, ENNReal.toReal_ofNat]
    exact ofReal_rpow_half_eq_sqrt hI_nn
  rw [hLHS, hRHS, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Non-expansiveness of `reproductionMeasure ε` in `W₁` for arbitrary probability measures
(with possibly unequal means). -/
theorem wassersteinEDist_one_reproductionMeasure_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (ε : ℝ) :
    TauCeti.wassersteinEDist 1 (reproductionMeasure ε μ₁) (reproductionMeasure ε μ₂) ≤
      TauCeti.wassersteinEDist 1 μ₁ μ₂ := by
  have : IsProbabilityMeasure ((μ₁.prod μ₁).map midpointMap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_midpointMap.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((μ₂.prod μ₂).map midpointMap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_midpointMap.aemeasurable).mpr inferInstance
  have hconv :
      TauCeti.wassersteinEDist 1 (reproductionMeasure ε μ₁) (reproductionMeasure ε μ₂) ≤
        TauCeti.wassersteinEDist 1 ((μ₁.prod μ₁).map midpointMap)
          ((μ₂.prod μ₂).map midpointMap) := by
    rw [reproductionMeasure_apply, reproductionMeasure_apply]
    exact TauCeti.wassersteinEDist_conv_left_le measurable_edist _ _ (offspringMeasure ε)
  refine hconv.trans ?_
  by_cases htop : TauCeti.wassersteinEDist 1 μ₁ μ₂ = ∞
  · rw [htop]
    exact le_top
  · obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (p := 1) one_ne_zero ENNReal.one_ne_top μ₁ μ₂ ⟨μ₁.prod μ₂, TauCeti.isCoupling_prod μ₁ μ₂⟩
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    refine (TauCeti.wassersteinEDist_le (isCoupling_coupledMidpoint hπ) 1).trans ?_
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      measurable_coupledMidpointMap.aemeasurable,
      eLpNorm_one_eq_lintegral_eNorm
        (measurable_edist.comp measurable_coupledMidpointMap).aestronglyMeasurable,
      ← hopt, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    have hpt :
        ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
          ‖((fun z : ℝ × ℝ ↦ edist z.1 z.2) ∘ coupledMidpointMap) w‖ₑ ≤
            ENNReal.ofReal (1 / 2) * edist w.1.1 w.1.2 +
              ENNReal.ofReal (1 / 2) * edist w.2.1 w.2.2 := by
      intro w
      simp only [Function.comp_apply, coupledMidpointMap, midpointMap_apply, eNorm_eq_self,
        edist_real_eq_ofReal_abs]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |(w.1.1 + w.2.1) / 2 - (w.1.2 + w.2.2) / 2| =
          |(1 / 2 : ℝ) * (w.1.1 - w.1.2) + (1 / 2 : ℝ) * (w.2.1 - w.2.2)| := by
        congr 1
        ring
      rw [htri]
      calc
        |(1 / 2 : ℝ) * (w.1.1 - w.1.2) + (1 / 2 : ℝ) * (w.2.1 - w.2.2)|
            ≤ |(1 / 2 : ℝ) * (w.1.1 - w.1.2)| + |(1 / 2 : ℝ) * (w.2.1 - w.2.2)| :=
          abs_add_le _ _
        _ = 1 / 2 * |w.1.1 - w.1.2| + 1 / 2 * |w.2.1 - w.2.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    have hm1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist w.1.1 w.1.2) :=
      measurable_edist.comp measurable_fst
    have hm2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist w.2.1 w.2.2) :=
      measurable_edist.comp measurable_snd
    calc
      ∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ),
          ‖((fun z : ℝ × ℝ ↦ edist z.1 z.2) ∘ coupledMidpointMap) w‖ₑ ∂(π.prod π)
          ≤ ∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ),
              (ENNReal.ofReal (1 / 2) * edist w.1.1 w.1.2 +
                ENNReal.ofReal (1 / 2) * edist w.2.1 w.2.2) ∂(π.prod π) :=
        lintegral_mono hpt
      _ = ENNReal.ofReal (1 / 2) *
            (∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ), edist w.1.1 w.1.2 ∂(π.prod π)) +
            ENNReal.ofReal (1 / 2) *
              (∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ), edist w.2.1 w.2.2 ∂(π.prod π)) := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2]
      _ = ENNReal.ofReal (1 / 2) * (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π) +
            ENNReal.ofReal (1 / 2) * (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π) := by
        have hfst : ∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ), edist w.1.1 w.1.2 ∂(π.prod π) =
            ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π := by
          simpa using lintegral_prod_mul (μ := π) (ν := π)
            (f := fun z : ℝ × ℝ ↦ edist z.1 z.2) (g := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))
            measurable_edist.aemeasurable aemeasurable_const
        have hsnd : ∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ), edist w.2.1 w.2.2 ∂(π.prod π) =
            ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π := by
          simpa using lintegral_prod_mul (μ := π) (ν := π)
            (f := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (g := fun z : ℝ × ℝ ↦ edist z.1 z.2)
            aemeasurable_const measurable_edist.aemeasurable
        rw [hfst, hsnd]
      _ = ∫⁻ z : ℝ × ℝ, ‖edist z.1 z.2‖ₑ ∂π := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- **Kantorovich–Rubinstein duality corollary of Tanaka's contraction**: for any `1`-Lipschitz
observable `φ : ℝ → ℝ` and equal-mean probability measures `μ₁, μ₂` with finite second moments,
`|∫ x, φ x ∂(reproductionMeasure ε μ₁) - ∫ x, φ x ∂(reproductionMeasure ε μ₂)| ≤
(1 / √2) * (W₂(μ₁, μ₂)).toReal`. -/
theorem abs_integral_sub_reproductionMeasure_le_wasserstein_two {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    (hmean : ∫ y, y ∂μ₁ = ∫ y, y ∂μ₂) (ε : ℝ) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    |∫ x, φ x ∂(reproductionMeasure ε μ₁) - ∫ x, φ x ∂(reproductionMeasure ε μ₂)| ≤
      (1 / Real.sqrt 2) * (TauCeti.wassersteinEDist 2 μ₁ μ₂).toReal := by
  have : IsProbabilityMeasure (reproductionMeasure ε μ₁) :=
    isProbabilityMeasure_reproductionMeasure ε μ₁
  have : IsProbabilityMeasure (reproductionMeasure ε μ₂) :=
    isProbabilityMeasure_reproductionMeasure ε μ₂
  have hfin2 : TauCeti.wassersteinEDist 2 μ₁ μ₂ ≠ ∞ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμ₁ hμ₂
  have hfin_rep : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      TauCeti.HasFiniteMoment 2 ν → TauCeti.HasFiniteMoment 1 (reproductionMeasure ε ν) := by
    intro ν _ hν2
    have : IsProbabilityMeasure (reproductionMeasure ε (approxGaussianMeasure ε 0)) :=
      isProbabilityMeasure_reproductionMeasure ε (approxGaussianMeasure ε 0)
    have : IsProbabilityMeasure (reproductionMeasure ε ν) :=
      isProbabilityMeasure_reproductionMeasure ε ν
    have hν1 : TauCeti.HasFiniteMoment 1 ν := by
      rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
        measurable_edist_right.aestronglyMeasurable] at hν2 ⊢
      exact hν2.mono_exponent one_le_two
    have hrep_gauss :
        TauCeti.HasFiniteMoment 1 (reproductionMeasure ε (approxGaussianMeasure ε 0)) := by
      rw [reproductionMeasure_approxGaussianMeasure]
      exact hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε 0
    have hdist_ne_top :
        TauCeti.wassersteinEDist 1 (reproductionMeasure ε (approxGaussianMeasure ε 0))
          (reproductionMeasure ε ν) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (wassersteinEDist_one_reproductionMeasure_le ε) ?_)
      exact (wassersteinEDist_ne_top_of_hasFiniteMoment
        (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε 0) hν1).lt_top
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hrep_gauss).mpr hdist_ne_top
  have hint₁ := (hfin_rep μ₁ hμ₁).integrable_of_lipschitzWith hφ
  have hint₂ := (hfin_rep μ₂ hμ₂).integrable_of_lipschitzWith hφ
  have hW1_le :
      TauCeti.wassersteinEDist 1 (reproductionMeasure ε μ₁) (reproductionMeasure ε μ₂) ≤
        ENNReal.ofReal (1 / Real.sqrt 2) * TauCeti.wassersteinEDist 2 μ₁ μ₂ :=
    (TauCeti.wassersteinEDist_mono_exponent one_le_two _ _).trans
      (wassersteinEDist_two_reproductionMeasure_le hμ₁ hμ₂ hmean ε)
  have hbound : ∀ (ψ : ℝ → ℝ), LipschitzWith 1 ψ →
      Integrable ψ (reproductionMeasure ε μ₁) → Integrable ψ (reproductionMeasure ε μ₂) →
      ∫ x, ψ x ∂(reproductionMeasure ε μ₁) - ∫ x, ψ x ∂(reproductionMeasure ε μ₂) ≤
        (1 / Real.sqrt 2) * (TauCeti.wassersteinEDist 2 μ₁ μ₂).toReal := by
    intro ψ hψ hψ₁ hψ₂
    have hle := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hψ hψ₁ hψ₂).trans
      hW1_le
    have hne : ENNReal.ofReal (1 / Real.sqrt 2) * TauCeti.wassersteinEDist 2 μ₁ μ₂ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2
    have hinv_nn : 0 ≤ (1 : ℝ) / Real.sqrt 2 := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
    have htoReal := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hinv_nn] at htoReal
    by_cases hsign :
        0 ≤ ∫ x, ψ x ∂(reproductionMeasure ε μ₁) - ∫ x, ψ x ∂(reproductionMeasure ε μ₂)
    · rwa [ENNReal.toReal_ofReal hsign] at htoReal
    · push Not at hsign
      exact hsign.le.trans (mul_nonneg hinv_nn ENNReal.toReal_nonneg)
  rw [abs_le]
  refine ⟨?_, hbound φ hφ hint₁ hint₂⟩
  have hneg : LipschitzWith 1 (fun x ↦ -φ x) := by simpa [LipschitzWith] using hφ
  have h := hbound (fun x ↦ -φ x) hneg hint₁.neg hint₂.neg
  rw [integral_neg, integral_neg] at h
  linarith

/-- **`W₂`-to-`W₁` interpolation via `2k`-th central moments (`k ≥ 2`)**:
for any probability measures `μ₁, μ₂` on `ℝ`, any integer `k ≥ 2`, and any `m : ℝ`,
`W₂(μ₁, μ₂)²` is bounded by `W₁(μ₁, μ₂)^((2k - 2)/(2k - 1))` times the `1/(2k - 1)` power of
`2^(2k - 1) * (M_{2k}(μ₁, m) + M_{2k}(μ₂, m))`. -/
theorem wassersteinEDist_two_sq_le_interp_one_evenMoment {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {k : ℕ} (hk : 2 ≤ k) (m : ℝ) :
    TauCeti.wassersteinEDist 2 μ₁ μ₂ ^ (2 : ℝ) ≤
      TauCeti.wassersteinEDist 1 μ₁ μ₂ ^ (((2 * k - 2 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1)) *
          ((∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂μ₁) +
            (∫⁻ y, edist y m ^ ((2 * k : ℕ) : ℝ) ∂μ₂))) ^ (1 / ((2 * k - 1 : ℕ) : ℝ)) := by
  have hdenom_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < ((2 * k - 2 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) hdenom_pos
  have hq_pos : (0 : ℝ) < 1 / ((2 * k - 1 : ℕ) : ℝ) := div_pos one_pos hdenom_pos
  set θ : ℝ := ((2 * k - 2 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)
  set η : ℝ := 1 / ((2 * k - 1 : ℕ) : ℝ)
  have hθη : θ + η = 1 := by
    have hnum : ((2 * k - 2 : ℕ) : ℝ) + 1 = ((2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (2 * k - 2) + 1 = 2 * k - 1 by omega)
    dsimp only [θ, η]
    rw [← add_div, hnum, div_self hdenom_pos.ne']
  have hconj : Real.HolderConjugate (1 / θ) (1 / η) :=
    Real.holderConjugate_one_div hp_pos hq_pos hθη
  by_cases htop : TauCeti.wassersteinEDist 1 μ₁ μ₂ = ∞
  · by_cases hzero :
        (ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1)) *
          ((∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂μ₁) +
            (∫⁻ y, edist y m ^ ((2 * k : ℕ) : ℝ) ∂μ₂))) ^ η = 0
    · rw [ENNReal.rpow_eq_zero_iff] at hzero
      have hsum0 :
          (∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂μ₁) +
            (∫⁻ y, edist y m ^ ((2 * k : ℕ) : ℝ) ∂μ₂) = 0 := by
        rcases hzero with ⟨hmul0, _⟩ | ⟨_, hη_neg⟩
        · rw [mul_eq_zero] at hmul0
          rcases hmul0 with hc0 | hsum0
          · exfalso
            exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1))).ne'
              hc0
          · exact hsum0
        · exfalso; linarith
      have hdirac_of_zero : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          ∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂ν = 0 → ν = Measure.dirac m := by
        intro ν _ hν0
        have hae := (lintegral_eq_zero_iff (measurable_edist_left.pow_const _)).mp hν0
        have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hae_eq : ∀ᵐ x ∂ν, x = m := hae.mono fun x hx ↦ by
          dsimp only [Pi.zero_apply] at hx
          rw [ENNReal.rpow_eq_zero_iff] at hx
          rcases hx with ⟨h0, _⟩ | ⟨_, hneg⟩
          · exact edist_eq_zero.mp h0
          · linarith
        refine Measure.ext fun s hs ↦ ?_
        rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
          lintegral_dirac' _ (measurable_one.indicator hs)]
        calc
          ∫⁻ x, s.indicator 1 x ∂ν = ∫⁻ _x, s.indicator 1 m ∂ν :=
            lintegral_congr_ae (hae_eq.mono fun x hx ↦ by rw [hx])
          _ = s.indicator 1 m := by simp
      rw [hdirac_of_zero μ₁ (add_eq_zero.mp hsum0).1, hdirac_of_zero μ₂ (add_eq_zero.mp hsum0).2,
        TauCeti.wassersteinEDist_self, ENNReal.zero_rpow_of_pos two_pos]
      exact zero_le
    · rw [htop, ENNReal.top_rpow_of_pos hp_pos, ENNReal.top_mul hzero]
      exact le_top
  · obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (p := 1) one_ne_zero ENNReal.one_ne_top μ₁ μ₂ ⟨μ₁.prod μ₂, TauCeti.isCoupling_prod μ₁ μ₂⟩
    have hW2_le :
        TauCeti.wassersteinEDist 2 μ₁ μ₂ ^ (2 : ℝ) ≤
          ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
      simpa using TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) measurable_edist
        (by norm_num) (by norm_num) hπ
    refine hW2_le.trans ?_
    have hexp : θ + ((2 * k : ℕ) : ℝ) * η = 2 := by
      have hnum : ((2 * k - 2 : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ) = 2 * ((2 * k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show (2 * k - 2) + 2 * k = 2 * (2 * k - 1) by omega)
      dsimp only [θ, η]
      rw [mul_one_div, ← add_div, hnum, mul_div_cancel_right₀ _ hdenom_pos.ne']
    have hsplit :
        ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π =
          ∫⁻ z : ℝ × ℝ, (edist z.1 z.2 ^ θ) * (edist z.1 z.2 ^ (((2 * k : ℕ) : ℝ) * η)) ∂π := by
      refine lintegral_congr fun z ↦ ?_
      rw [← ENNReal.rpow_add_of_nonneg θ (((2 * k : ℕ) : ℝ) * η) hp_pos.le
        (mul_nonneg (Nat.cast_nonneg _) hq_pos.le), hexp]
    rw [hsplit]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq π hconj
      (measurable_edist.pow_const θ).aemeasurable
      (measurable_edist.pow_const (((2 * k : ℕ) : ℝ) * η)).aemeasurable
    have hp_simp :
        (∫⁻ z : ℝ × ℝ, (edist z.1 z.2 ^ θ) ^ (1 / θ) ∂π) ^ (1 / (1 / θ)) =
          TauCeti.wassersteinEDist 1 μ₁ μ₂ ^ θ := by
      rw [one_div_one_div, ← hopt,
        eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun z ↦ ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, eNorm_eq_self]
    have hq_simp :
        (∫⁻ z : ℝ × ℝ, (edist z.1 z.2 ^ (((2 * k : ℕ) : ℝ) * η)) ^ (1 / η) ∂π) ^ (1 / (1 / η)) =
          (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ ((2 * k : ℕ) : ℝ) ∂π) ^ η := by
      rw [one_div_one_div]
      congr 1
      refine lintegral_congr fun z ↦ ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp only [η]
      field_simp [hdenom_pos.ne']
    rw [hp_simp, hq_simp] at hholder
    refine hholder.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hq_pos.le) _)
    have hpt :
        ∀ z : ℝ × ℝ,
          edist z.1 z.2 ^ ((2 * k : ℕ) : ℝ) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1)) *
              (edist z.1 m ^ ((2 * k : ℕ) : ℝ) + edist z.2 m ^ ((2 * k : ℕ) : ℝ)) := by
      intro z
      rw [edist_real_eq_ofReal_abs, edist_real_eq_ofReal_abs, edist_real_eq_ofReal_abs,
        ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |z.1 - z.2| ≤ |z.1 - m| + |z.2 - m| := by
        have h := abs_sub_le z.1 m z.2
        rwa [abs_sub_comm m z.2] at h
      refine (pow_le_pow_left₀ (abs_nonneg _) htri (2 * k)).trans ?_
      have hconv_pow :
          ((|z.1 - m| + |z.2 - m|) / 2) ^ (2 * k) ≤
            (|z.1 - m| ^ (2 * k) + |z.2 - m| ^ (2 * k)) / 2 := by
        have hc := (convexOn_pow (2 * k)).2 (Set.mem_Ici.mpr (abs_nonneg (z.1 - m)))
          (Set.mem_Ici.mpr (abs_nonneg (z.2 - m)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        simp only [smul_eq_mul] at hc
        have hlhs : (|z.1 - m| + |z.2 - m|) / 2 =
            (1 / 2 : ℝ) * |z.1 - m| + (1 / 2 : ℝ) * |z.2 - m| := by ring
        rw [hlhs]
        linarith
      have h2eq : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
      have hmul := mul_le_mul_of_nonneg_left hconv_pow
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * k))
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), h2eq] at hmul
      linarith
    have hm1 : Measurable (fun z : ℝ × ℝ ↦ edist z.1 m ^ ((2 * k : ℕ) : ℝ)) :=
      (measurable_edist_left.comp measurable_fst).pow_const _
    have hm2 : Measurable (fun z : ℝ × ℝ ↦ edist z.2 m ^ ((2 * k : ℕ) : ℝ)) :=
      (measurable_edist_left.comp measurable_snd).pow_const _
    have hm12 : Measurable (fun z : ℝ × ℝ ↦
        edist z.1 m ^ ((2 * k : ℕ) : ℝ) + edist z.2 m ^ ((2 * k : ℕ) : ℝ)) := hm1.add hm2
    calc
      ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ ((2 * k : ℕ) : ℝ) ∂π
          ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1)) *
              (edist z.1 m ^ ((2 * k : ℕ) : ℝ) + edist z.2 m ^ ((2 * k : ℕ) : ℝ)) ∂π :=
        lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1)) *
            ((∫⁻ z : ℝ × ℝ, edist z.1 m ^ ((2 * k : ℕ) : ℝ) ∂π) +
              (∫⁻ z : ℝ × ℝ, edist z.2 m ^ ((2 * k : ℕ) : ℝ) ∂π)) := by
        rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1)) *
            ((∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂μ₁) +
              (∫⁻ y, edist y m ^ ((2 * k : ℕ) : ℝ) ∂μ₂)) := by
        rw [hπ.lintegral_comp_fst (measurable_edist_left.pow_const _).aemeasurable,
          hπ.lintegral_comp_snd (measurable_edist_left.pow_const _).aemeasurable]

/-- Real-valued `W₂`-to-`W₁` interpolation for `k ≥ 2` from finite `2k`-th central moments. -/
theorem toReal_wassersteinEDist_two_le_interp_one_evenMoment {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {k : ℕ} (hk : 2 ≤ k) (m : ℝ)
    (hm₁ : Integrable (fun x : ℝ ↦ (x - m) ^ (2 * k)) μ₁)
    (hm₂ : Integrable (fun y : ℝ ↦ (y - m) ^ (2 * k)) μ₂) :
    (TauCeti.wassersteinEDist 2 μ₁ μ₂).toReal ≤
      (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal ^ (((k - 1 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (2 * k - 1) *
          ((∫ x, (x - m) ^ (2 * k) ∂μ₁) + (∫ y, (y - m) ^ (2 * k) ∂μ₂))) ^
            (1 / (2 * ((2 * k - 1 : ℕ) : ℝ))) := by
  have heven_nn : ∀ u : ℝ, 0 ≤ u ^ (2 * k) := fun u ↦ by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg u) k
  have hlint_eq : ∀ (ν : Measure ℝ), Integrable (fun x : ℝ ↦ (x - m) ^ (2 * k)) ν →
      ∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂ν = ENNReal.ofReal (∫ x, (x - m) ^ (2 * k) ∂ν) := by
    intro ν hν
    rw [ofReal_integral_eq_lintegral_ofReal hν (Eventually.of_forall fun x ↦ heven_nn (x - m))]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_real_eq_ofReal_abs, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
      pow_mul, pow_mul, sq_abs]
  have hlint₁ := hlint_eq μ₁ hm₁
  have hlint₂ := hlint_eq μ₂ hm₂
  have hI₁_nn : 0 ≤ ∫ x, (x - m) ^ (2 * k) ∂μ₁ := integral_nonneg fun x ↦ heven_nn (x - m)
  have hI₂_nn : 0 ≤ ∫ y, (y - m) ^ (2 * k) ∂μ₂ := integral_nonneg fun y ↦ heven_nn (y - m)
  have hfin1_of_2k : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂ν ≠ ∞ → TauCeti.HasFiniteMoment 1 ν := by
    intro ν _ hν_fin
    have h2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfin2k : TauCeti.HasFiniteMoment ((2 * k : ℕ) : ℝ≥0∞) ν := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top h2k_ne0
        (ENNReal.natCast_ne_top _) m, ENNReal.toReal_natCast]
      have hsymm :
          ∫⁻ y, edist m y ^ ((2 * k : ℕ) : ℝ) ∂ν = ∫⁻ x, edist x m ^ ((2 * k : ℕ) : ℝ) ∂ν :=
        lintegral_congr fun y ↦ by rw [edist_comm]
      rwa [hsymm]
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := m)
      measurable_edist_right.aestronglyMeasurable] at hfin2k ⊢
    refine hfin2k.mono_exponent ?_
    have h1le : (1 : ℕ) ≤ 2 * k := by omega
    exact_mod_cast h1le
  have hfin1₁ : TauCeti.HasFiniteMoment 1 μ₁ :=
    hfin1_of_2k μ₁ (by rw [hlint₁]; exact ENNReal.ofReal_ne_top)
  have hfin1₂ : TauCeti.HasFiniteMoment 1 μ₂ :=
    hfin1_of_2k μ₂ (by rw [hlint₂]; exact ENNReal.ofReal_ne_top)
  have hW1_ne_top : TauCeti.wassersteinEDist 1 μ₁ μ₂ ≠ ∞ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hfin1₁ hfin1₂
  have hbase := wassersteinEDist_two_sq_le_interp_one_evenMoment (μ₁ := μ₁) (μ₂ := μ₂) hk m
  rw [hlint₁, hlint₂, ← ENNReal.ofReal_add hI₁_nn hI₂_nn,
    ← ENNReal.ofReal_mul (by positivity)] at hbase
  have hM_nn : 0 ≤ (2 : ℝ) ^ (2 * k - 1) *
      ((∫ x, (x - m) ^ (2 * k) ∂μ₁) + (∫ y, (y - m) ^ (2 * k) ∂μ₂)) := by positivity
  have hrhs_ne_top :
      TauCeti.wassersteinEDist 1 μ₁ μ₂ ^ (((2 * k - 2 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 1) *
          ((∫ x, (x - m) ^ (2 * k) ∂μ₁) + (∫ y, (y - m) ^ (2 * k) ∂μ₂)))) ^
            (1 / ((2 * k - 1 : ℕ) : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hW1_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hsq_real := ENNReal.toReal_mono hrhs_ne_top hbase
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM_nn] at hsq_real
  have hhalf := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg 2) hsq_real
    (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg hM_nn _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hM_nn] at hhalf
  have hexp1 :
      (((2 * k - 2 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) * (1 / 2) =
        ((k - 1 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by
    have hnum : ((2 * k - 2 : ℕ) : ℝ) = 2 * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * k - 2 = 2 * (k - 1) by omega)
    rw [hnum]
    ring
  have hexp2 :
      (1 / ((2 * k - 1 : ℕ) : ℝ)) * (1 / 2) = 1 / (2 * ((2 * k - 1 : ℕ) : ℝ)) := by ring
  rwa [hexp1, hexp2] at hhalf

end Papers.arxiv_2501_07379
