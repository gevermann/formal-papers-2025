/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268 (v2),
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.ExistenceBoundedness
public import Papers.arxiv_2503_17268.DimensionReduction
public import Papers.arxiv_2503_17268.InvariantDomain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Quantitative GBB Approximation Error and Accuracy Bounds (v2 Section 4.1)

This module formalizes the Section 4.1 GBB accuracy results introduced in `arXiv:2503.17268v2`:
- Weighted spread (`weightedAbsDev`), weighted variance (`weightedVariance`), essential supremum
  weighted degree (`essSupWeightedDegree`), and GBB residual (`gbbResidual`).
- **Proposition 1**: sharp $L^1$ bounds (`prop_1_self_absDev`,
  `prop_1_coupling_absDev`, `abs_gbbResidual_le_absDev`) and weighted-$L^2$ variance bounds
  (`prop_1_self_variance`, `prop_1_coupling_variance`, `abs_gbbResidual_le_variance`).
- **Theorem 4**: exponential-in-time error bounds comparing `gbbOp W (x t)`
  with `xeff t` (`theorem_accuracy_absDev`, `theorem_accuracy_variance`).
- **Case-1 counterexamples** to literal `\eqref{eq_variance}` under `\sqrt{\cdot}`
  (`prop_1_literal_self_counterexample`, `prop_1_literal_coupling_counterexample`,
  `theorem_accuracy_literal_counterexample`).
- **Joint non-vacuity witness** (`witness_gbb_accuracy_sis_modular`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Weighted Spread, Weighted Variance, Essential Supremum Degree, and Residual -/

section Definitions

private lemma integrable_s (W : Graphon I (volume : Measure I)) :
    Integrable (graphonWeightedDegree W) (volume : Measure I) :=
  (memLp_graphonWeightedDegree W 1).integrable le_rfl

private lemma volume_real_univ_I : (volume : Measure I).real Set.univ = 1 := by
  simp [measureReal_def]

private lemma abs_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g

private lemma integrable_W_slice (W : Graphon I (volume : Measure I)) (y : I) :
    Integrable (fun y' : I ↦ W y y') volume :=
  Integrable.of_bound
    (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (ae_of_all _ fun y' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg y y')]; exact W.le_one y y')

private lemma integral_W_eq_s (W : Graphon I (volume : Measure I)) (y : I) :
    ∫ y' : I, W y y' = graphonWeightedDegree W y := by rw [graphonWeightedDegree_def]

/-- `gbbOp W` as a bounded linear functional on `Lp ℝ 2 (volume : Measure I)`. -/
def gbbOpCLM (W : Graphon I (volume : Measure I)) : Lp ℝ 2 (volume : Measure I) →L[ℝ] ℝ :=
  (∫ y : I, graphonWeightedDegree W y)⁻¹ • innerSL ℝ (graphonWeightedDegreeLp W)

theorem gbbOpCLM_def (W : Graphon I (volume : Measure I)) :
    gbbOpCLM W = (∫ y : I,
      graphonWeightedDegree W y)⁻¹ • innerSL ℝ (graphonWeightedDegreeLp W) := by rw [gbbOpCLM]

/-- Inner-product ratio formula for `gbbOp W u`. -/
theorem gbbOp_eq_inner_div (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) :
    gbbOp W u = ⟪graphonWeightedDegreeLp W, u⟫_ℝ / (∫ y : I, graphonWeightedDegree W y) := by
  rw [gbbOp_def, L2.inner_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [coeFn_graphonWeightedDegreeLp W] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]

@[simp, grind =]
theorem gbbOpCLM_apply (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) :
    gbbOpCLM W u = gbbOp W u := by
  rw [gbbOpCLM_def, smul_apply, smul_eq_mul, innerSL_apply_apply, gbbOp_eq_inner_div,
    div_eq_inv_mul]

/-- Continuity of `gbbOp W` on `L^2(I)`. -/
theorem continuous_gbbOp (W : Graphon I (volume : Measure I)) : Continuous (gbbOp W) :=
  (gbbOpCLM W).continuous.congr fun u ↦ gbbOpCLM_apply W u

/-- Weighted $L^1$ absolute deviation `\eqref{eq_variance}`. -/
def weightedAbsDev (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) : ℝ :=
  (∫ y : I, graphonWeightedDegree W y * |u y - gbbOp W u|) / (∫ y : I, graphonWeightedDegree W y)

theorem weightedAbsDev_def (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) :
    weightedAbsDev W u = (∫ y : I, graphonWeightedDegree W y * |u y - gbbOp W u|) /
      (∫ y : I, graphonWeightedDegree W y) := by rw [weightedAbsDev]

theorem weightedAbsDev_nonneg (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) : 0 ≤ weightedAbsDev W u :=
  div_nonneg (integral_nonneg fun y ↦ mul_nonneg (graphonWeightedDegree_nonneg W y) (abs_nonneg _))
    (integral_nonneg fun y ↦ graphonWeightedDegree_nonneg W y)

private def centerGbbCLM (W : Graphon I (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I)) -
    (gbbOpCLM W).smulRight (Lp.const 2 (volume : Measure I) (1 : ℝ))

private lemma coeFn_centerGbbCLM (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    (centerGbbCLM W u : I → ℝ) =ᵐ[volume] fun y ↦ u y - gbbOp W u := by
  filter_upwards [Lp.coeFn_sub u ((gbbOpCLM W).smulRight (Lp.const 2 volume (1 : ℝ)) u),
    Lp.coeFn_smul (gbbOpCLM W u) (Lp.const 2 (volume : Measure I) (1 : ℝ)),
    Lp.coeFn_const 2 (volume : Measure I) (1 : ℝ)] with y hsub hs h1
  rw [centerGbbCLM, sub_apply, ContinuousLinearMap.id_apply, hsub, Pi.sub_apply]
  change u y - ((gbbOpCLM W u • Lp.const 2 volume (1 : ℝ) : Lp ℝ 2 volume) : I → ℝ) y = _
  rw [hs, Pi.smul_apply, h1, Function.const_apply, smul_eq_mul, mul_one, gbbOpCLM_apply]

private lemma integrable_weighted_absDev_num (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun y : I ↦ graphonWeightedDegree W y * |u y - gbbOp W u|) volume :=
  (memLp_graphonWeightedDegree W 2).integrable_mul
    ((Lp.memLp u).sub (memLp_const (gbbOp W u))).norm

theorem continuous_weightedAbsDev (W : Graphon I (volume : Measure I)) :
    Continuous (weightedAbsDev W) := by
  have hnum : Continuous fun u : Lp ℝ 2 (volume : Measure I) ↦
      ∫ y : I, graphonWeightedDegree W y * |u y - gbbOp W u| := by
    rw [Metric.continuous_iff]; intro u ε hε
    let L : ℝ := ‖centerGbbCLM W‖ + 1; have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun v hv ↦ ?_⟩; rw [Real.dist_eq]
    let d := centerGbbCLM W (v - u)
    have hpt : ∀ᵐ y : I ∂volume, |(graphonWeightedDegree W y * |v y - gbbOp W v| -
        graphonWeightedDegree W y * |u y - gbbOp W u|)| ≤ |(d : I → ℝ) y| := by
      filter_upwards [coeFn_centerGbbCLM W (v - u), Lp.coeFn_sub v u] with y hcv huv
      have hgbb : gbbOp W (v - u) = gbbOp W v - gbbOp W u := by
        simp only [← gbbOpCLM_apply, map_sub]
      rw [hcv, huv, Pi.sub_apply, hgbb, ← mul_sub, abs_mul,
        abs_of_nonneg (graphonWeightedDegree_nonneg W y)]
      exact (mul_le_mul (graphonWeightedDegree_le_one W y) (abs_abs_sub_abs_le_abs_sub _ _)
        (abs_nonneg _) zero_le_one).trans_eq (by rw [one_mul]; ring_nf)
    calc |(∫ y : I, graphonWeightedDegree W y * |v y - gbbOp W v|) -
            (∫ y : I, graphonWeightedDegree W y * |u y - gbbOp W u|)|
        = |∫ y : I, (graphonWeightedDegree W y * |v y - gbbOp W v| -
            graphonWeightedDegree W y * |u y - gbbOp W u|)| := by
          rw [← integral_sub (integrable_weighted_absDev_num W v)
            (integrable_weighted_absDev_num W u)]
      _ ≤ ∫ y : I, |(graphonWeightedDegree W y * |v y - gbbOp W v| -
            graphonWeightedDegree W y * |u y - gbbOp W u|)| := abs_integral_le _
      _ ≤ ∫ y : I, |(d : I → ℝ) y| := integral_mono_ae ((integrable_weighted_absDev_num W v).sub
            (integrable_weighted_absDev_num W u)).norm
            (((Lp.memLp d).integrable one_le_two).norm) hpt
      _ ≤ ‖d‖ := by simpa only [Real.norm_eq_abs, measure_univ, ENNReal.one_rpow,
            ENNReal.toReal_one, one_mul] using MeasureTheory.Lp.integral_norm_le_mul_norm d
      _ ≤ ‖centerGbbCLM W‖ * dist v u := by rw [dist_eq_norm]; exact (centerGbbCLM W).le_opNorm _
      _ < L * (ε / L) := (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith)
            dist_nonneg).trans_lt (mul_lt_mul_of_pos_left hv hL)
      _ = ε := mul_div_cancel₀ ε hL.ne'
  rw [show weightedAbsDev W = fun u ↦ (∫ y : I, graphonWeightedDegree W y * |u y - gbbOp W u|) /
      (∫ y : I, graphonWeightedDegree W y) from funext (weightedAbsDev_def W)]
  exact hnum.div_const _

/-- Weighted $L^2$ variance used in the proofs of `\eqref{eq_Lf-bdd}` and `\eqref{eq_I1-bdd}`. -/
def weightedVariance (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) : ℝ :=
  (∫ y : I, graphonWeightedDegree W y * (u y - gbbOp W u) ^ 2) /
    (∫ y : I, graphonWeightedDegree W y)

theorem weightedVariance_def (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    weightedVariance W u = (∫ y : I, graphonWeightedDegree W y * (u y - gbbOp W u) ^ 2) /
      (∫ y : I, graphonWeightedDegree W y) := by rw [weightedVariance]

theorem weightedVariance_nonneg (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) : 0 ≤ weightedVariance W u :=
  div_nonneg (integral_nonneg fun y ↦ mul_nonneg (graphonWeightedDegree_nonneg W y) (sq_nonneg _))
    (integral_nonneg fun y ↦ graphonWeightedDegree_nonneg W y)

private lemma sqrtWeightedDegree_norm_le (W : Graphon I (volume : Measure I)) (y : I) (r : ℝ) :
    ‖Real.sqrt (graphonWeightedDegree W y) * r‖ ≤ ‖r‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (Real.sqrt_le_one.mpr (graphonWeightedDegree_le_one W y))

private lemma memLp_sqrtWeightedDegree_mul (W : Graphon I (volume : Measure I))
    (h : Lp ℝ 2 (volume : Measure I)) :
    MemLp (fun y : I ↦ Real.sqrt (graphonWeightedDegree W y) * (h : I → ℝ) y) 2 volume :=
  (Lp.memLp h).norm.mono' ((measurable_graphonWeightedDegree W).sqrt.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable h)) (ae_of_all _ fun y ↦ sqrtWeightedDegree_norm_le W y (h y))

private def sqrtWeightedDegreeCLM (W : Graphon I (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_sqrtWeightedDegree_mul W h).toLp _
      map_add' := fun h₁ h₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_sqrtWeightedDegree_mul W (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_sqrtWeightedDegree_mul W h₁).toLp _)
            ((memLp_sqrtWeightedDegree_mul W h₂).toLp _),
          (memLp_sqrtWeightedDegree_mul W h₁).coeFn_toLp,
          (memLp_sqrtWeightedDegree_mul W h₂).coeFn_toLp, Lp.coeFn_add h₁ h₂] with y a b c d e
        rw [a, b, Pi.add_apply, c, d, e, Pi.add_apply, mul_add]
      map_smul' := fun c h ↦ Lp.ext <| by
        filter_upwards [(memLp_sqrtWeightedDegree_mul W (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_sqrtWeightedDegree_mul W h).toLp _),
          (memLp_sqrtWeightedDegree_mul W h).coeFn_toLp, Lp.coeFn_smul c h] with y a b d e
        rw [RingHom.id_apply, a, b, Pi.smul_apply, d, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_sqrtWeightedDegree_mul W h).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
        (eLpNorm_mono_ae (memLp_sqrtWeightedDegree_mul W h).aestronglyMeasurable
          (ae_of_all _ fun y ↦ sqrtWeightedDegree_norm_le W y (h y)))

theorem continuous_weightedVariance (W : Graphon I (volume : Measure I)) :
    Continuous (weightedVariance W) := by
  let L := (sqrtWeightedDegreeCLM W).comp (centerGbbCLM W)
  have heq : weightedVariance W = fun u ↦ ‖L u‖ ^ 2 / (∫ y : I, graphonWeightedDegree W y) := by
    funext u; rw [weightedVariance_def]; congr 1
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (L u)]; refine integral_congr_ae ?_
    filter_upwards [(memLp_sqrtWeightedDegree_mul W (centerGbbCLM W u)).coeFn_toLp,
      coeFn_centerGbbCLM W u] with y hy hc
    have hLy : (L u : I → ℝ) y =
        Real.sqrt (graphonWeightedDegree W y) * (centerGbbCLM W u : I → ℝ) y := hy
    rw [hLy, hc, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (graphonWeightedDegree_nonneg W y)]
  rw [heq]; exact ((continuous_norm.pow 2).comp L.continuous).div_const _

/-- Essential supremum weighted degree $s_* = \mathrm{ess\,sup}_{y \in I} s(y)$
(`arXiv_v2.tex:431`). -/
def essSupWeightedDegree (W : Graphon I (volume : Measure I)) : ℝ :=
  (eLpNorm (graphonWeightedDegree W) ∞ (volume : Measure I)).toReal

theorem essSupWeightedDegree_def (W : Graphon I (volume : Measure I)) :
    essSupWeightedDegree W = (eLpNorm (graphonWeightedDegree W) ∞ (volume : Measure I)).toReal := by
  rw [essSupWeightedDegree]

theorem essSupWeightedDegree_nonneg (W : Graphon I (volume : Measure I)) :
    0 ≤ essSupWeightedDegree W := by rw [essSupWeightedDegree_def]; exact ENNReal.toReal_nonneg

theorem essSupWeightedDegree_le_one (W : Graphon I (volume : Measure I)) :
    essSupWeightedDegree W ≤ 1 := by
  rw [essSupWeightedDegree_def]
  have hb : eLpNorm (graphonWeightedDegree W) ∞ (volume : Measure I) ≤ ENNReal.ofReal 1 := by
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using
      eLpNorm_le_of_ae_bound (μ := (volume : Measure I))
        (measurable_graphonWeightedDegree W).aestronglyMeasurable (p := ∞) (ae_of_all _ fun y ↦ by
          simpa only [Real.norm_eq_abs] using abs_graphonWeightedDegree_le_one W y)
  rw [ENNReal.ofReal_one] at hb
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hb).trans_eq ENNReal.toReal_one

theorem ae_graphonWeightedDegree_le_essSupWeightedDegree (W : Graphon I (volume : Measure I)) :
    ∀ᵐ y : I ∂(volume : Measure I), graphonWeightedDegree W y ≤ essSupWeightedDegree W := by
  rw [essSupWeightedDegree_def]
  have hne := (memLp_graphonWeightedDegree W ∞).eLpNorm_ne_top
  have htop := eLpNorm_exponent_top (μ := (volume : Measure I))
    (measurable_graphonWeightedDegree W).aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := graphonWeightedDegree W) (μ := (volume : Measure I))]
    with y hy
  rw [← htop, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (graphonWeightedDegree_nonneg W y)] at hy
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hy

/-- Cauchy–Schwarz inequality: $D_s^{\mathrm{abs}}(u) \le \sqrt{D_s^{\mathrm{var}}(u)}$. -/
theorem weightedAbsDev_le_sqrt_weightedVariance (W : Graphon I (volume : Measure I))
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (u : Lp ℝ 2 (volume : Measure I)) :
    weightedAbsDev W u ≤ Real.sqrt (weightedVariance W u) := by
  have hD : 0 < ∫ y : I, graphonWeightedDegree W y := by rwa [integral_graphonWeightedDegree_eq W]
  let f₁ : I → ℝ := fun y ↦ Real.sqrt (graphonWeightedDegree W y)
  let f₂ : I → ℝ := fun y ↦ Real.sqrt (graphonWeightedDegree W y) * |u y - gbbOp W u|
  have hf₁ : MemLp f₁ 2 volume := MemLp.of_bound
    (measurable_graphonWeightedDegree W).sqrt.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      dsimp only [f₁]; simpa only [norm_one, mul_one] using sqrtWeightedDegree_norm_le W y 1)
  have hf₂ : MemLp f₂ 2 volume := ((Lp.memLp u).sub (memLp_const (gbbOp W u))).norm.mono'
    ((measurable_graphonWeightedDegree W).sqrt.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).sub aestronglyMeasurable_const).norm) (ae_of_all _ fun y ↦ by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_abs] using
        sqrtWeightedDegree_norm_le W y |u y - gbbOp W u|)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf₁ hf₂
  rw [show ∫ y : I, f₁ y * f₂ y = ∫ y : I, graphonWeightedDegree W y * |u y - gbbOp W u| from
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [f₁, f₂]; rw [← mul_assoc,
        Real.mul_self_sqrt (graphonWeightedDegree_nonneg W y)]),
    show ∫ y : I, f₁ y ^ 2 = ∫ y : I, graphonWeightedDegree W y from
      integral_congr_ae (ae_of_all _ fun y ↦ Real.sq_sqrt (graphonWeightedDegree_nonneg W y)),
    show ∫ y : I, f₂ y ^ 2 = ∫ y : I, graphonWeightedDegree W y * (u y - gbbOp W u) ^ 2 from
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [f₂]; rw [mul_pow,
        Real.sq_sqrt (graphonWeightedDegree_nonneg W y), sq_abs])] at hcs
  refine Real.le_sqrt_of_sq_le ?_; rw [weightedAbsDev_def, weightedVariance_def, div_pow]
  exact (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq (by field_simp [hD.ne'])

/-- For any `u ∈ invariantDomain (Icc a b) 2` and `0 < ∫ W`, `gbbOp W u ∈ Icc a b`. -/
theorem gbbOp_mem_Icc {a b : ℝ} {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    gbbOp W u ∈ Icc a b := by
  have hu' := (mem_invariantDomain_iff _ _ _).mp hu
  have hD : 0 < ∫ y : I, graphonWeightedDegree W y := by rwa [integral_graphonWeightedDegree_eq W]
  have hint_su : Integrable (fun y : I ↦ graphonWeightedDegree W y * u y) volume :=
    (memLp_graphonWeightedDegree W 2).integrable_mul (Lp.memLp u)
  have ha_le : (∫ y : I, graphonWeightedDegree W y) * a ≤
      ∫ y : I, graphonWeightedDegree W y * u y := by
    rw [← integral_mul_const a (graphonWeightedDegree W)]
    refine integral_mono_ae ((integrable_s W).mul_const a) hint_su ?_
    filter_upwards [hu'] with y hy
    exact mul_le_mul_of_nonneg_left hy.1 (graphonWeightedDegree_nonneg W y)
  have hb_le : ∫ y : I, graphonWeightedDegree W y * u y ≤
      (∫ y : I, graphonWeightedDegree W y) * b := by
    rw [← integral_mul_const b (graphonWeightedDegree W)]
    refine integral_mono_ae hint_su ((integrable_s W).mul_const b) ?_
    filter_upwards [hu'] with y hy
    exact mul_le_mul_of_nonneg_left hy.2 (graphonWeightedDegree_nonneg W y)
  rw [mem_Icc, gbbOp_def]
  exact ⟨(le_div_iff₀ hD).mpr (by simpa only [mul_comm a] using ha_le),
    (div_le_iff₀ hD).mpr (by simpa only [mul_comm b] using hb_le)⟩

/-- GBB residual `\eqref{eq_residu}` at state `u : L^2(I)`. -/
def gbbResidual (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) : ℝ :=
  ((∫ y : I, graphonWeightedDegree W y * f (u y)) +
      ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
    (∫ y : I, graphonWeightedDegree W y) -
    gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (gbbOp W u)

theorem gbbResidual_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    gbbResidual f G W u =
      ((∫ y : I, graphonWeightedDegree W y * f (u y)) +
          ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
        (∫ y : I, graphonWeightedDegree W y) -
        gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (gbbOp W u) := by rw [gbbResidual]

end Definitions

/-! ### 2. Proposition 1 — Sharp $L^1$ and $L^2$ Variance Bounds -/

section Proposition1

private lemma ae_coupling_eq_extend {a b : ℝ} (G : ℝ → ℝ → ℝ)
    {W : Graphon I (volume : Measure I)} {u : Lp ℝ 2 (volume : Measure I)}
    (hu : u ∈ invariantDomain (Icc a b) 2) :
    (fun y : I ↦ ∫ y' : I, W y y' * G (u y) (u y')) =ᵐ[volume]
      graphonCouplingMap W (extendCouplingIcc a b G) u := by
  have hu' := (mem_invariantDomain_iff _ _ _).mp hu
  filter_upwards [hu'] with y hy; rw [graphonCouplingMap_def]; refine integral_congr_ae ?_
  filter_upwards [hu'] with y' hy'; rw [extendCouplingIcc_eq_of_mem G hy hy']

/-- Proposition 1 (`\label{prop_appr-bdd}`, self-dynamics part, sharp $L^1$ form). -/
theorem prop_1_self_absDev {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {Lf : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    |(∫ y : I, graphonWeightedDegree W y * f (u y)) / (∫ y : I, graphonWeightedDegree W y) -
        f (gbbOp W u)| ≤ Lf * weightedAbsDev W u := by
  have hu' := (mem_invariantDomain_iff _ _ _).mp hu
  have hD : 0 < ∫ y : I, graphonWeightedDegree W y := by rwa [integral_graphonWeightedDegree_eq W]
  have hL_mem := gbbOp_mem_Icc hW hu
  have hf_mem : MemLp (fun y : I ↦ f (u y)) 2 volume :=
    (memLp_comp_selfLipschitz (isSelfLipschitz_extendSelfIcc hab hf) u).ae_eq
      (by filter_upwards [hu'] with y hy; exact extendSelfIcc_eq_of_mem f hy)
  have hint_sfu : Integrable (fun y : I ↦ graphonWeightedDegree W y * f (u y)) volume :=
    (memLp_graphonWeightedDegree W 2).integrable_mul hf_mem
  have hint_sfL := (integrable_s W).mul_const (f (gbbOp W u))
  have hdiff_eq : (∫ y : I, graphonWeightedDegree W y * f (u y)) /
        (∫ y : I, graphonWeightedDegree W y) - f (gbbOp W u) =
      (∫ y : I, graphonWeightedDegree W y * (f (u y) - f (gbbOp W u))) /
        (∫ y : I, graphonWeightedDegree W y) := by
    conv_lhs => rw [show f (gbbOp W u) = (∫ y : I, graphonWeightedDegree W y * f (gbbOp W u)) /
      (∫ y : I, graphonWeightedDegree W y) from by
      rw [integral_mul_const, mul_div_cancel_left₀ _ hD.ne']]
    rw [← sub_div, ← integral_sub hint_sfu hint_sfL]
    exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring))
  rw [hdiff_eq, abs_div, abs_of_pos hD, weightedAbsDev_def, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hD.le; rw [← integral_const_mul]
  have hint_diff : Integrable (fun y : I ↦ graphonWeightedDegree W y * (f (u y) - f (gbbOp W u)))
      volume := (hint_sfu.sub hint_sfL).congr (ae_of_all _ fun y ↦ by rw [Pi.sub_apply]; ring)
  refine (abs_integral_le _).trans (integral_mono_ae hint_diff.norm
    ((integrable_weighted_absDev_num W u).const_mul Lf) ?_)
  filter_upwards [hu'] with y hy
  rw [abs_mul, abs_of_nonneg (graphonWeightedDegree_nonneg W y)]
  exact (mul_le_mul_of_nonneg_left (((isSelfLipschitzOn_iff _ _ _).mp hf).2 (u y) hy
    (gbbOp W u) hL_mem) (graphonWeightedDegree_nonneg W y)).trans_eq (by ring)

private lemma integrable_s_mul_W_mul (W : Graphon I (volume : Measure I))
    {g : I × I → ℝ} (hg : Integrable g (volume.prod volume)) :
    Integrable (fun p : I × I ↦ graphonWeightedDegree W p.1 * W p.1 p.2 * g p)
      (volume.prod volume) := by
  refine hg.norm.mono' ((((measurable_graphonWeightedDegree W).aestronglyMeasurable.comp_fst).mul
    W.measurable.aestronglyMeasurable).mul hg.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (graphonWeightedDegree_nonneg W p.1),
    abs_of_nonneg (W.nonneg p.1 p.2), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (W.nonneg p.1 p.2) (graphonWeightedDegree_le_one W p.1)).trans
      (W.le_one p.1 p.2))

private lemma integrable_s_mul_abs (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (L : ℝ) :
    Integrable (fun y : I ↦ graphonWeightedDegree W y * |u y - L|) volume :=
  (memLp_graphonWeightedDegree W 2).integrable_mul ((Lp.memLp u).sub (memLp_const L)).norm

private lemma integrable_s_mul_W_abs_fst (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (L : ℝ) :
    Integrable (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y - L|) volume := by
  have hu_int : Integrable (fun y : I ↦ |u y - L|) volume :=
    (((Lp.memLp u).sub (memLp_const L)).integrable one_le_two).norm
  rw [show (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y - L|) =
      fun y : I ↦ ∫ y' : I, graphonWeightedDegree W y * W y y' * |u y - L| from by
    funext y; rw [← integral_const_mul]; congr 1; funext y'; ring]
  exact (integrable_s_mul_W_mul W (hu_int.comp_fst volume)).integral_prod_left

private lemma integrable_s_mul_W_abs_snd (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (L : ℝ) :
    Integrable (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L|) volume := by
  have hu_int : Integrable (fun y : I ↦ |u y - L|) volume :=
    (((Lp.memLp u).sub (memLp_const L)).integrable one_le_two).norm
  rw [show (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L|) =
      fun y : I ↦ ∫ y' : I, graphonWeightedDegree W y * W y y' * |u y' - L| from by
    funext y; rw [← integral_const_mul]; congr 1; funext y'; ring]
  exact (integrable_s_mul_W_mul W (hu_int.comp_snd volume)).integral_prod_left

private lemma integrable_s_mul_graphonCouplingMap {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun y : I ↦ graphonWeightedDegree W y * graphonCouplingMap W G u y) volume :=
  (memLp_graphonWeightedDegree W 2).integrable_mul (memLp_graphonCouplingMap hG W u)

private lemma prop_1_coupling_I1 (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (L : ℝ) :
    ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y - L| ≤
      essSupWeightedDegree W * ∫ y : I, graphonWeightedDegree W y * |u y - L| := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_s_mul_W_abs_fst W u L)
    ((integrable_s_mul_abs W u L).const_mul _) ?_
  filter_upwards [ae_graphonWeightedDegree_le_essSupWeightedDegree W] with y hy
  rw [integral_mul_const, integral_W_eq_s, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy
    (graphonWeightedDegree_nonneg W y)) (abs_nonneg (u y - L))).trans_eq (by ring)

private lemma prop_1_coupling_I2 (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (L : ℝ) :
    ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L| ≤
      essSupWeightedDegree W * ∫ y : I, graphonWeightedDegree W y * |u y - L| := by
  have hu_int : Integrable (fun y : I ↦ |u y - L|) volume :=
    (((Lp.memLp u).sub (memLp_const L)).integrable one_le_two).norm
  have hint_prod := integrable_s_mul_W_mul W (hu_int.comp_snd volume)
  have hrew : ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L| =
      ∫ y' : I, ∫ y : I, graphonWeightedDegree W y * W y y' * |u y' - L| := by
    rw [show (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L|) =
        fun y : I ↦ ∫ y' : I, graphonWeightedDegree W y * W y y' * |u y' - L| from by
      funext y; rw [← integral_const_mul]; congr 1; funext y'; ring]
    rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
  rw [hrew, ← integral_const_mul]
  refine integral_mono_ae hint_prod.integral_prod_right ((integrable_s_mul_abs W u L).const_mul _)
    (ae_of_all _ fun y' ↦ ?_)
  have hint_l : Integrable (fun y : I ↦ graphonWeightedDegree W y * W y y') volume :=
    (integrable_s W).mono' ((measurable_graphonWeightedDegree W).aestronglyMeasurable.mul
      (W.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (graphonWeightedDegree_nonneg W y),
          abs_of_nonneg (W.nonneg y y')]
        exact mul_le_of_le_one_right (graphonWeightedDegree_nonneg W y) (W.le_one y y'))
  have hint_r : Integrable (fun y : I ↦ essSupWeightedDegree W * W y y') volume :=
    Integrable.of_bound (measurable_const.mul (W.measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable (essSupWeightedDegree W)
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (essSupWeightedDegree_nonneg W),
          abs_of_nonneg (W.nonneg y y')]
        exact mul_le_of_le_one_right (essSupWeightedDegree_nonneg W) (W.le_one y y'))
  have hpt : ∫ y : I, graphonWeightedDegree W y * W y y' ≤
      essSupWeightedDegree W * graphonWeightedDegree W y' := by
    refine (integral_mono_ae hint_l hint_r (by
      filter_upwards [ae_graphonWeightedDegree_le_essSupWeightedDegree W] with y hy
      exact mul_le_mul_of_nonneg_right hy (W.nonneg y y'))).trans_eq ?_
    rw [integral_const_mul, ← integral_W_eq_s W y']
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ W.symm y y')
  dsimp only; rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hpt (abs_nonneg _)).trans_eq (by ring)

private lemma coupling_slice_bound {GExt : ℝ → ℝ → ℝ} {LG : ℝ}
    (hGExt : IsCouplingLipschitz GExt LG) (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (L : ℝ) (y : I) :
    graphonWeightedDegree W y * |graphonCouplingMap W GExt u y - ∫ y' : I, W y y' * GExt L L| ≤
      LG * (graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y - L|) +
        LG * (graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L|) := by
  rw [graphonCouplingMap_def]
  have hW_mem := integrable_W_slice W y
  have hu_int : Integrable (fun y' : I ↦ |u y' - L|) volume :=
    (((Lp.memLp u).sub (memLp_const L)).integrable one_le_two).norm
  have hslice_1 : Integrable (fun y' : I ↦ W y y' * GExt (u y) (u y')) volume := by
    have hmeas : AEStronglyMeasurable (fun y' : I ↦ W y y' * GExt (u y) (u y')) volume :=
      (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        ((hGExt.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u))
    refine ((integrable_const (|GExt 0 0| + LG * |u y|)).add
      (((Lp.memLp u).integrable one_le_two).norm.const_mul LG)).mono' hmeas
      (ae_of_all _ fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (W.le_one y y')).trans
      ((hGExt.abs_le (u y) (u y')).trans_eq (by simp only [Pi.add_apply, Real.norm_eq_abs]; ring))
  have hslice_2 := hW_mem.mul_const (GExt L L)
  have hsub_eq : (∫ y' : I, W y y' * GExt (u y) (u y')) - (∫ y' : I, W y y' * GExt L L) =
      ∫ y' : I, W y y' * (GExt (u y) (u y') - GExt L L) := by
    rw [← integral_sub hslice_1 hslice_2]
    exact integral_congr_ae (ae_of_all _ fun y' ↦ by dsimp only; ring)
  have hint_diff : Integrable (fun y' : I ↦ W y y' * (GExt (u y) (u y') - GExt L L)) volume :=
    (hslice_1.sub hslice_2).congr (ae_of_all _ fun y' ↦ by rw [Pi.sub_apply]; ring)
  have h1 := hW_mem.mul_const |u y - L|
  have h2 : Integrable (fun y' : I ↦ W y y' * |u y' - L|) volume := hu_int.mono'
    ((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      hu_int.aestronglyMeasurable)
    (ae_of_all _ fun y' ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y'), abs_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one y y'))
  have hinner : |∫ y' : I, W y y' * (GExt (u y) (u y') - GExt L L)| ≤
      LG * (∫ y' : I, W y y' * |u y - L|) + LG * (∫ y' : I, W y y' * |u y' - L|) := by
    calc |∫ y' : I, W y y' * (GExt (u y) (u y') - GExt L L)|
        ≤ ∫ y' : I, |W y y' * (GExt (u y) (u y') - GExt L L)| := abs_integral_le _
      _ ≤ ∫ y' : I, (LG * (W y y' * |u y - L|) + LG * (W y y' * |u y' - L|)) := by
          refine integral_mono hint_diff.norm ((h1.const_mul LG).add (h2.const_mul LG))
            fun y' ↦ ?_
          rw [abs_mul, abs_of_nonneg (W.nonneg y y')]
          exact (mul_le_mul_of_nonneg_left (hGExt.abs_sub_le_add (u y) (u y') L L)
            (W.nonneg y y')).trans_eq (by ring)
      _ = LG * (∫ y' : I, W y y' * |u y - L|) + LG * (∫ y' : I, W y y' * |u y' - L|) := by
          rw [integral_add (h1.const_mul LG) (h2.const_mul LG), integral_const_mul,
            integral_const_mul]
  rw [hsub_eq]; exact (mul_le_mul_of_nonneg_left hinner (graphonWeightedDegree_nonneg W y)).trans_eq
    (by ring)

/-- Proposition 1 (`\label{prop_appr-bdd}`, coupling part, sharp $L^1$ form). -/
theorem prop_1_coupling_absDev {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitzOn (Icc a b) G LG) {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    |(∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
          (∫ y : I, graphonWeightedDegree W y) -
        gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)| ≤
      2 * LG * essSupWeightedDegree W * weightedAbsDev W u := by
  let L := gbbOp W u; let GExt := extendCouplingIcc a b G
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  have hD : 0 < ∫ y : I, graphonWeightedDegree W y := by rwa [integral_graphonWeightedDegree_eq W]
  have hL_mem := gbbOp_mem_Icc hW hu
  have hG_num_eq : ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y') =
      ∫ y : I, graphonWeightedDegree W y * graphonCouplingMap W GExt u y :=
    integral_congr_ae (by filter_upwards [ae_coupling_eq_extend G hu] with y hy; rw [hy])
  have hβ_eq : gbbOp W (graphonWeightedDegreeLp W) * G L L =
      (∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * GExt L L) /
        (∫ y : I, graphonWeightedDegree W y) := by
    rw [gbbOp_def]
    have h1 : ∫ y : I, graphonWeightedDegree W y * (graphonWeightedDegreeLp W : I → ℝ) y =
        ∫ y : I, graphonWeightedDegree W y * graphonWeightedDegree W y :=
      integral_congr_ae (by filter_upwards [coeFn_graphonWeightedDegreeLp W] with y hy; rw [hy])
    have h2 : ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * GExt L L =
        (∫ y : I, graphonWeightedDegree W y * graphonWeightedDegree W y) * G L L := by
      rw [show (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * GExt L L) =
          fun y : I ↦ graphonWeightedDegree W y * graphonWeightedDegree W y * G L L from by
        funext y; dsimp only [GExt]
        rw [extendCouplingIcc_eq_of_mem G hL_mem hL_mem, integral_mul_const, integral_W_eq_s]
        ring, integral_mul_const]
    rw [h1, h2, div_mul_eq_mul_div]
  have hint_G := integrable_s_mul_graphonCouplingMap hGExt W u
  have hint_GL : Integrable (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * GExt L L)
      volume := by
    rw [show (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * GExt L L) =
        fun y : I ↦ graphonWeightedDegree W y * graphonWeightedDegree W y * GExt L L from by
      funext y; rw [integral_mul_const, integral_W_eq_s]; ring]
    exact ((memLp_graphonWeightedDegree W 2).integrable_mul
      (memLp_graphonWeightedDegree W 2)).mul_const (GExt L L)
  have hdiff_eq : (∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
          (∫ y : I, graphonWeightedDegree W y) - gbbOp W (graphonWeightedDegreeLp W) * G L L =
      (∫ y : I, graphonWeightedDegree W y *
          (graphonCouplingMap W GExt u y - ∫ y' : I, W y y' * GExt L L)) /
        (∫ y : I, graphonWeightedDegree W y) := by
    rw [hG_num_eq, hβ_eq, ← sub_div, ← integral_sub hint_G hint_GL]
    exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring))
  rw [hdiff_eq, abs_div, abs_of_pos hD, weightedAbsDev_def, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hD.le
  have hint_diff : Integrable (fun y : I ↦ graphonWeightedDegree W y *
      (graphonCouplingMap W GExt u y - ∫ y' : I, W y y' * GExt L L)) volume :=
    (hint_G.sub hint_GL).congr (ae_of_all _ fun y ↦ by rw [Pi.sub_apply]; ring)
  have hint_I1 := integrable_s_mul_W_abs_fst W u L; have hint_I2 := integrable_s_mul_W_abs_snd W u L
  calc |∫ y : I, graphonWeightedDegree W y *
          (graphonCouplingMap W GExt u y - ∫ y' : I, W y y' * GExt L L)|
      ≤ ∫ y : I, |graphonWeightedDegree W y *
          (graphonCouplingMap W GExt u y - ∫ y' : I, W y y' * GExt L L)| := abs_integral_le _
    _ ≤ ∫ y : I, (LG * (graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y - L|) +
          LG * (graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L|)) := by
        refine integral_mono hint_diff.norm ((hint_I1.const_mul LG).add (hint_I2.const_mul LG))
          fun y ↦ ?_
        rw [abs_mul, abs_of_nonneg (graphonWeightedDegree_nonneg W y)]
        exact coupling_slice_bound hGExt W u L y
    _ = LG * (∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y - L|) +
          LG * (∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * |u y' - L|) := by
        rw [integral_add (hint_I1.const_mul LG) (hint_I2.const_mul LG), integral_const_mul,
          integral_const_mul]
    _ ≤ LG * (essSupWeightedDegree W * ∫ y : I, graphonWeightedDegree W y * |u y - L|) +
          LG * (essSupWeightedDegree W * ∫ y : I, graphonWeightedDegree W y * |u y - L|) := by
        gcongr
        · exact hG.nonneg
        · exact prop_1_coupling_I1 W u L
        · exact hG.nonneg
        · exact prop_1_coupling_I2 W u L
    _ = 2 * LG * essSupWeightedDegree W * ∫ y : I, graphonWeightedDegree W y * |u y - L| := by ring

/-- Proposition 1 (`\label{prop_appr-bdd}`, self-dynamics part, $L^2$ variance form). -/
theorem prop_1_self_variance {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {Lf : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    |(∫ y : I, graphonWeightedDegree W y * f (u y)) / (∫ y : I, graphonWeightedDegree W y) -
        f (gbbOp W u)| ≤ Lf * Real.sqrt (weightedVariance W u) :=
  (prop_1_self_absDev hab hf hW hu).trans
    (mul_le_mul_of_nonneg_left (weightedAbsDev_le_sqrt_weightedVariance W hW u) hf.nonneg)

/-- Proposition 1 (`\label{prop_appr-bdd}`, coupling part, $L^2$ variance form). -/
theorem prop_1_coupling_variance {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitzOn (Icc a b) G LG) {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    |(∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
          (∫ y : I, graphonWeightedDegree W y) -
        gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)| ≤
      2 * LG * essSupWeightedDegree W * Real.sqrt (weightedVariance W u) :=
  (prop_1_coupling_absDev hab hG hW hu).trans
    (mul_le_mul_of_nonneg_left (weightedAbsDev_le_sqrt_weightedVariance W hW u)
      (mul_nonneg (mul_nonneg (by norm_num) hG.nonneg) (essSupWeightedDegree_nonneg W)))

/-- Combined GBB residual bound `\eqref{eq_resi-bdd}` in sharp $L^1$ form. -/
theorem abs_gbbResidual_le_absDev {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {Lf LG : ℝ} (hf : IsSelfLipschitzOn (Icc a b) f Lf)
    (hG : IsCouplingLipschitzOn (Icc a b) G LG) {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    |gbbResidual f G W u| ≤ (Lf + 2 * essSupWeightedDegree W * LG) * weightedAbsDev W u := by
  rw [gbbResidual_def, gbbReducedRHS_def, show ((∫ y : I, graphonWeightedDegree W y * f (u y)) +
        ∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
      (∫ y : I, graphonWeightedDegree W y) -
      (f (gbbOp W u) + gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)) =
    ((∫ y : I, graphonWeightedDegree W y * f (u y)) /
        (∫ y : I, graphonWeightedDegree W y) - f (gbbOp W u)) +
      ((∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
        (∫ y : I, graphonWeightedDegree W y) -
        gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)) from by rw [add_div]; ring]
  exact (abs_add_le _ _).trans ((add_le_add (prop_1_self_absDev hab hf hW hu)
    (prop_1_coupling_absDev hab hG hW hu)).trans_eq (by ring))

/-- Combined GBB residual bound `\eqref{eq_resi-bdd}` in weighted-$L^2$ variance form. -/
theorem abs_gbbResidual_le_variance {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {Lf LG : ℝ} (hf : IsSelfLipschitzOn (Icc a b) f Lf)
    (hG : IsCouplingLipschitzOn (Icc a b) G LG) {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) :
    |gbbResidual f G W u| ≤
      (Lf + 2 * essSupWeightedDegree W * LG) * Real.sqrt (weightedVariance W u) :=
  (abs_gbbResidual_le_absDev hab hf hG hW hu).trans
    (mul_le_mul_of_nonneg_left (weightedAbsDev_le_sqrt_weightedVariance W hW u)
      (add_nonneg hf.nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (essSupWeightedDegree_nonneg W)) hG.nonneg)))

end Proposition1

/-! ### 3. Theorem 4 — Error Bounds for the 1D GBB Reduction -/

section Theorem4

/-- Time-derivative chain rule `HasDerivWithinAt` for `t ↦ gbbOp W (x t)` on `L^2(I)`. -/
theorem hasDerivWithinAt_gbbOp {W : Graphon I (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} {v : Lp ℝ 2 (volume : Measure I)}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun τ ↦ gbbOp W (x τ)) (gbbOp W v) s t := by
  simpa only [Function.comp_def, gbbOpCLM_apply] using
    (gbbOpCLM W).hasFDerivAt.comp_hasDerivWithinAt t hx

/-- Time-derivative chain rule `HasDerivAt` for `t ↦ gbbOp W (x t)`. -/
theorem hasDerivAt_gbbOp {W : Graphon I (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} {v : Lp ℝ 2 (volume : Measure I)} {t : ℝ}
    (hx : HasDerivAt x v t) : HasDerivAt (fun τ ↦ gbbOp W (x τ)) (gbbOp W v) t := by
  simpa only [Function.comp_def, gbbOpCLM_apply] using (gbbOpCLM W).hasFDerivAt.comp_hasDerivAt t hx

/-- Identifies `gbbOp W v - gbbReducedRHS f G β (gbbOp W u)` with `gbbResidual f G W u`. -/
theorem gbbOp_sub_gbbReducedRHS_eq_gbbResidual {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)} {u v : Lp ℝ 2 (volume : Measure I)}
    (hu : u ∈ invariantDomain (Icc a b) 2)
    (hv : (v : I → ℝ) =ᵐ[volume] graphonRHSMap f G W u) :
    gbbOp W v - gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (gbbOp W u) =
      gbbResidual f G W u := by
  have hu' := (mem_invariantDomain_iff _ _ _).mp hu
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  have hint_f : Integrable (fun y : I ↦ graphonWeightedDegree W y * fExt (u y)) volume :=
    (memLp_graphonWeightedDegree W 2).integrable_mul
      (memLp_comp_selfLipschitz (isSelfLipschitz_extendSelfIcc hab hf) u)
  have hint_G :=
    integrable_s_mul_graphonCouplingMap (isCouplingLipschitz_extendCouplingIcc hab hG) W u
  have h1 : (fun y : I ↦ graphonWeightedDegree W y * v y) =ᵐ[volume]
      fun y : I ↦ graphonWeightedDegree W y * fExt (u y) +
        graphonWeightedDegree W y * graphonCouplingMap W GExt u y := by
    filter_upwards [hv, hu', ae_coupling_eq_extend (W := W) G hu] with y hyv hyu hyG
    rw [hyv, graphonRHSMap_def, graphonCouplingMap_def]; dsimp only
    rw [show f (u y) = fExt (u y) from (extendSelfIcc_eq_of_mem f hyu).symm, hyG, mul_add]
  have h2 : (fun y : I ↦ graphonWeightedDegree W y * f (u y)) =ᵐ[volume]
      fun y : I ↦ graphonWeightedDegree W y * fExt (u y) := by
    filter_upwards [hu'] with y hyu
    rw [show f (u y) = fExt (u y) from (extendSelfIcc_eq_of_mem f hyu).symm]
  have h3 : (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) =ᵐ[volume]
      fun y : I ↦ graphonWeightedDegree W y * graphonCouplingMap W GExt u y := by
    filter_upwards [ae_coupling_eq_extend (W := W) G hu] with y hyG; rw [hyG]
  rw [gbbOp_def, integral_congr_ae h1, integral_add hint_f hint_G, ← integral_congr_ae h2,
    ← integral_congr_ae h3, gbbResidual_def]

private lemma gronwall_abs_bound_of_hasDerivWithinAt {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {e e' b : ℝ → ℝ} (he_cont : ContinuousOn e (Icc 0 T))
    (he_deriv : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt e (e' τ) (Icc 0 T) τ)
    (hb_cont : ContinuousOn b (Icc 0 T)) (hb_nonneg : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ b τ)
    (hbound : ∀ τ ∈ Icc (0 : ℝ) T, |e' τ| ≤ K * |e τ| + b τ) :
    ∀ t ∈ Icc (0 : ℝ) T,
      |e t| ≤ Real.exp (K * t) * |e 0| + ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * b τ := by
  intro t ht
  let rhs := Real.exp (K * t) * |e 0| + ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * b τ
  by_contra hlt; push Not at hlt
  let δ := (|e t| - rhs) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let ε := (δ / Real.exp (K * t)) ^ 2; have hε : 0 < ε := by positivity
  let φ : ℝ → ℝ := fun τ ↦ Real.sqrt (e τ ^ 2 + ε)
  have hφ_pos : ∀ τ : ℝ, 0 < φ τ := fun τ ↦ Real.sqrt_pos.mpr (by positivity)
  have he_le_φ : ∀ τ : ℝ, |e τ| ≤ φ τ := fun τ ↦ Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ (e τ * e' τ / φ τ) (Icc 0 T) τ :=
    fun τ hτ ↦ by
      have hsq : HasDerivWithinAt (fun s ↦ e s ^ 2 + ε) (2 * e τ * e' τ) (Icc 0 T) τ := by
        convert ((he_deriv τ hτ).pow 2).add_const ε using 1; ring
      convert HasDerivWithinAt.sqrt hsq (by positivity : e τ ^ 2 + ε ≠ 0) using 1
      dsimp only [φ]; field_simp [(hφ_pos τ).ne']
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * φ τ
  have hψ_deriv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt ψ (Real.exp (-K * τ) * (e τ * e' τ / φ τ - K * φ τ)) (Icc 0 T) τ :=
    fun τ hτ ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-K * s)) (Real.exp (-K * τ) * (-K)) τ := by
        simpa using ((hasDerivAt_id' τ).const_mul (-K)).exp
      convert hexp.hasDerivWithinAt.mul (hφ_deriv τ hτ) using 1; ring
  let B : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * b τ
  have hB_cont : ContinuousOn B (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hb_cont
  let P : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, B s
  have hP_cont : ContinuousOn P (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := B) (a := 0) (b := T)
      (μ := volume)
    rw [uIcc_of_le hT.le] at h; exact h hB_cont.integrableOn_Icc
  have hP_deriv : ∀ τ ∈ interior (Icc (0 : ℝ) T),
      HasDerivWithinAt P (B τ) (interior (Icc 0 T)) τ := fun τ hτ ↦ by
    rw [interior_Icc] at hτ
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hB_cont.intervalIntegrable_of_Icc hT.le).mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ⟨hτ.1.le, hτ.2.le⟩)))
      ⟨Ioo 0 T, Ioo_mem_nhds hτ.1 hτ.2,
        (hB_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hB_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))).hasDerivWithinAt
  let Φ : ℝ → ℝ := fun τ ↦ ψ τ - P τ
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((he_cont.pow 2).add continuousOn_const).sqrt).sub hP_cont
  have hΦ_nonpos : ∀ τ ∈ interior (Icc (0 : ℝ) T),
      Real.exp (-K * τ) * (e τ * e' τ / φ τ - K * φ τ) - B τ ≤ 0 := fun τ hτ ↦ by
    have hτ_icc := interior_subset hτ
    have h1 : e τ * e' τ ≤ φ τ * (K * φ τ + b τ) :=
      (show e τ * e' τ ≤ |e τ| * |e' τ| from by simpa only [← abs_mul] using le_abs_self _).trans
        ((mul_le_mul_of_nonneg_left (hbound τ hτ_icc) (abs_nonneg _)).trans
          (mul_le_mul (he_le_φ τ) (add_le_add (mul_le_mul_of_nonneg_left (he_le_φ τ) hK) le_rfl)
            (add_nonneg (mul_nonneg hK (abs_nonneg _)) (hb_nonneg τ hτ_icc)) (hφ_pos τ).le))
    have h2 : e τ * e' τ / φ τ - K * φ τ ≤ b τ := by
      rw [sub_le_iff_le_add, div_le_iff₀ (hφ_pos τ)]; linarith [h1]
    dsimp only [B]; linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-K * τ)).le]
  have hΦ_t : Φ t ≤ Φ 0 :=
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hΦ_cont
      (fun τ hτ ↦ ((hψ_deriv τ (interior_subset hτ)).mono interior_subset).sub (hP_deriv τ hτ))
      hΦ_nonpos) ⟨le_rfl, hT.le⟩ ht ht.1
  have hmul_exp : Real.exp (-K * t) * φ t ≤ φ 0 + P t := by
    dsimp only [Φ, ψ] at hΦ_t
    rw [show P 0 = 0 by simp [P], sub_zero, mul_zero, Real.exp_zero, one_mul] at hΦ_t; linarith
  have hscaled : φ t ≤ Real.exp (K * t) * φ 0 + Real.exp (K * t) * P t := by
    have h1 := mul_le_mul_of_nonneg_left hmul_exp (Real.exp_pos (K * t)).le
    rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul] at h1
    exact h1.trans_eq (mul_add _ _ _)
  have hPt_eq : Real.exp (K * t) * P t = ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * b τ := by
    dsimp only [P, B]; rw [← intervalIntegral.integral_const_mul]
    congr 1; funext τ; rw [← mul_assoc, ← Real.exp_add, show K * t + -K * τ = K * (t - τ) by ring]
  have hφ0_le : φ 0 ≤ |e 0| + Real.sqrt ε := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_pow_two, sq_abs, Real.sq_sqrt hε.le]; nlinarith [abs_nonneg (e 0), Real.sqrt_nonneg ε]⟩
  have hfinal : |e t| ≤ rhs + δ := ((he_le_φ t).trans hscaled).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hφ0_le (Real.exp_pos _).le) le_rfl).trans_eq (by
      dsimp only [rhs]; rw [← hPt_eq, show Real.sqrt ε = δ / Real.exp (K * t) from
        Real.sqrt_sq (div_nonneg hδ.le (Real.exp_pos _).le), mul_add,
        mul_div_cancel₀ δ (Real.exp_pos _).ne']; ring))
  dsimp only [δ] at hfinal; linarith

private lemma theorem_accuracy_core {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {T : ℝ} (hT : 0 < T) {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x)
    {xeff : ℝ → ℝ} (hxeff_mem : ∀ t ∈ Icc (0 : ℝ) T, xeff t ∈ Icc a b)
    (hxeff_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt xeff
        (gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t)) (Icc 0 T) t)
    {dev : Lp ℝ 2 (volume : Measure I) → ℝ} (hdev_cont : Continuous dev)
    (hdev_nonneg : ∀ u, 0 ≤ dev u)
    (hres_le : ∀ u ∈ invariantDomain (Icc a b) 2,
      |gbbResidual f G W u| ≤ (Lf + 2 * essSupWeightedDegree W * LG) * dev u) :
    let K : ℝ := Lf + Real.sqrt 2 * |gbbOp W (graphonWeightedDegreeLp W)| * LG
    let sStar : ℝ := essSupWeightedDegree W
    ∀ t ∈ Icc (0 : ℝ) T,
      |gbbOp W (x t) - xeff t| ≤ Real.exp (K * t) * |gbbOp W (x 0) - xeff 0| +
          (Lf + 2 * sStar * LG) * ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * dev (x τ) ∧
        |gbbOp W (x t) - xeff t| ≤ Real.exp (K * T) * |gbbOp W (x 0) - xeff 0| +
          (Lf + 2 * sStar * LG) * ∫ τ in (0 : ℝ)..T, Real.exp (K * (T - τ)) * dev (x τ) := by
  intro K sStar t ht
  rw [isGraphonSolutionOn_iff] at hx; rcases hx with ⟨_, hx_mem, hx_deriv⟩
  let β := gbbOp W (graphonWeightedDegreeLp W); let e : ℝ → ℝ := fun τ ↦ gbbOp W (x τ) - xeff τ
  let e' : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) T then
    gbbOp W (hx_deriv τ hτ).choose - gbbReducedRHS f G β (xeff τ) else 0
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    fun τ hτ ↦ (hx_deriv τ hτ).choose_spec.1.continuousWithinAt
  have he_cont : ContinuousOn e (Icc 0 T) := ((continuous_gbbOp W).comp_continuousOn hx_cont).sub
    (fun τ hτ ↦ (hxeff_deriv τ hτ).continuousWithinAt)
  have he_deriv : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt e (e' τ) (Icc 0 T) τ := fun τ hτ ↦ by
    simp only [e', hτ, ↓reduceDIte]
    exact (hasDerivWithinAt_gbbOp (hx_deriv τ hτ).choose_spec.1).sub (hxeff_deriv τ hτ)
  let C := Lf + 2 * sStar * LG
  have hC : 0 ≤ C := add_nonneg hf.nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (essSupWeightedDegree_nonneg W)) hG.nonneg)
  let b_fn : ℝ → ℝ := fun τ ↦ C * dev (x τ)
  have hb_cont : ContinuousOn b_fn (Icc 0 T) :=
    continuousOn_const.mul (hdev_cont.comp_continuousOn hx_cont)
  have hK : 0 ≤ K := by have := hf.nonneg; have := hG.nonneg; dsimp only [K]; positivity
  have hbound : ∀ τ ∈ Icc (0 : ℝ) T, |e' τ| ≤ K * |e τ| + b_fn τ := fun τ hτ ↦ by
    simp only [e', hτ, ↓reduceDIte]
    have hxτ_mem := hx_mem τ hτ; have hL_mem := gbbOp_mem_Icc hW hxτ_mem
    have hx_eq := gbbOp_sub_gbbReducedRHS_eq_gbbResidual hab hf hG hxτ_mem
      (hx_deriv τ hτ).choose_spec.2
    rw [show gbbOp W (hx_deriv τ hτ).choose - gbbReducedRHS f G β (xeff τ) =
        (gbbReducedRHS f G β (gbbOp W (x τ)) - gbbReducedRHS f G β (xeff τ)) +
          gbbResidual f G W (x τ) by linarith]
    have hLip_red : |gbbReducedRHS f G β (gbbOp W (x τ)) - gbbReducedRHS f G β (xeff τ)| ≤
        K * |e τ| := by
      rw [gbbReducedRHS_def, gbbReducedRHS_def]
      have hG2 := ((isCouplingLipschitzOn_iff _ _ _).mp hG).2 (gbbOp W (x τ)) hL_mem
        (gbbOp W (x τ)) hL_mem (xeff τ) (hxeff_mem τ hτ) (xeff τ) (hxeff_mem τ hτ)
      have hsq : Real.sqrt (e τ ^ 2 + e τ ^ 2) = Real.sqrt 2 * |e τ| := by
        rw [show e τ ^ 2 + e τ ^ 2 = 2 * e τ ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq_eq_abs]
      have hG_le : |G (gbbOp W (x τ)) (gbbOp W (x τ)) - G (xeff τ) (xeff τ)| ≤
          Real.sqrt 2 * LG * |e τ| :=
        hG2.trans_eq (by change LG * Real.sqrt (e τ ^ 2 + e τ ^ 2) = _; rw [hsq]; ring)
      rw [show (f (gbbOp W (x τ)) + β * G (gbbOp W (x τ)) (gbbOp W (x τ))) -
            (f (xeff τ) + β * G (xeff τ) (xeff τ)) = (f (gbbOp W (x τ)) - f (xeff τ)) +
            β * (G (gbbOp W (x τ)) (gbbOp W (x τ)) - G (xeff τ) (xeff τ)) by ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul]
        exact (add_le_add (((isSelfLipschitzOn_iff _ _ _).mp hf).2 (gbbOp W (x τ)) hL_mem
          (xeff τ) (hxeff_mem τ hτ)) (mul_le_mul_of_nonneg_left hG_le (abs_nonneg β))).trans_eq
          (by dsimp only [K, β]; ring))
    exact (abs_add_le _ _).trans (add_le_add hLip_red (hres_le (x τ) hxτ_mem))
  have hgron := gronwall_abs_bound_of_hasDerivWithinAt hT hK he_cont he_deriv hb_cont
    (fun τ _ ↦ mul_nonneg hC (hdev_nonneg (x τ))) hbound t ht
  have ht_bd : |e t| ≤ Real.exp (K * t) * |e 0| +
      C * ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * dev (x τ) :=
    hgron.trans_eq (by
      rw [← intervalIntegral.integral_const_mul]
      exact congrArg (Real.exp (K * t) * |e 0| + ·)
        (intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [b_fn]; ring))
  refine ⟨ht_bd, ?_⟩
  have hint_t : IntervalIntegrable (fun τ ↦ Real.exp (K * (t - τ)) * dev (x τ)) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn).mul (hdev_cont.comp_continuousOn hx_cont)).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2) |>.intervalIntegrable
  have hint_T : IntervalIntegrable (fun τ ↦ Real.exp (K * (T - τ)) * dev (x τ)) volume 0 T :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn).mul
      (hdev_cont.comp_continuousOn hx_cont)).intervalIntegrable_of_Icc hT.le
  have hint_le := (intervalIntegral.integral_mono_on ht.1 hint_t
    (hint_T.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ht))) fun τ _ ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)) (hdev_nonneg (x τ))).trans
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun τ ↦ mul_nonneg (Real.exp_pos _).le (hdev_nonneg (x τ))) hint_T)
  exact ht_bd.trans (add_le_add (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hint_le hC))

/-- Theorem 4 (`\label{thm:accuracy}`, sharp $L^1$ `weightedAbsDev` form). -/
theorem theorem_accuracy_absDev {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {T : ℝ} (hT : 0 < T) {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x)
    {xeff : ℝ → ℝ} (hxeff_mem : ∀ t ∈ Icc (0 : ℝ) T, xeff t ∈ Icc a b)
    (hxeff_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt xeff
        (gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t)) (Icc 0 T) t) :
    let K : ℝ := Lf + Real.sqrt 2 * |gbbOp W (graphonWeightedDegreeLp W)| * LG
    let sStar : ℝ := essSupWeightedDegree W
    ∀ t ∈ Icc (0 : ℝ) T,
      |gbbOp W (x t) - xeff t| ≤ Real.exp (K * t) * |gbbOp W (x 0) - xeff 0| +
          (Lf + 2 * sStar * LG) *
            ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * weightedAbsDev W (x τ) ∧
        |gbbOp W (x t) - xeff t| ≤ Real.exp (K * T) * |gbbOp W (x 0) - xeff 0| +
          (Lf + 2 * sStar * LG) *
            ∫ τ in (0 : ℝ)..T, Real.exp (K * (T - τ)) * weightedAbsDev W (x τ) :=
  theorem_accuracy_core hab hf hG hW hT hx hxeff_mem hxeff_deriv
    (continuous_weightedAbsDev W) (weightedAbsDev_nonneg W)
    (fun _ hu ↦ abs_gbbResidual_le_absDev hab hf hG hW hu)

/-- Theorem 4 (`\label{thm:accuracy}`, weighted-$L^2$ variance form matching `arXiv_v2.tex:524`). -/
theorem theorem_accuracy_variance {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)}
    (hW : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    {T : ℝ} (hT : 0 < T) {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x)
    {xeff : ℝ → ℝ} (hxeff_mem : ∀ t ∈ Icc (0 : ℝ) T, xeff t ∈ Icc a b)
    (hxeff_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt xeff
        (gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t)) (Icc 0 T) t) :
    let K : ℝ := Lf + Real.sqrt 2 * |gbbOp W (graphonWeightedDegreeLp W)| * LG
    let sStar : ℝ := essSupWeightedDegree W
    ∀ t ∈ Icc (0 : ℝ) T,
      |gbbOp W (x t) - xeff t| ≤ Real.exp (K * t) * |gbbOp W (x 0) - xeff 0| +
          (Lf + 2 * sStar * LG) *
            ∫ τ in (0 : ℝ)..t, Real.exp (K * (t - τ)) * Real.sqrt (weightedVariance W (x τ)) ∧
        |gbbOp W (x t) - xeff t| ≤ Real.exp (K * T) * |gbbOp W (x 0) - xeff 0| +
          (Lf + 2 * sStar * LG) *
            ∫ τ in (0 : ℝ)..T, Real.exp (K * (T - τ)) * Real.sqrt (weightedVariance W (x τ)) :=
  theorem_accuracy_core hab hf hG hW hT hx hxeff_mem hxeff_deriv
    (Real.continuous_sqrt.comp (continuous_weightedVariance W))
    (fun u ↦ Real.sqrt_nonneg (weightedVariance W u))
    (fun _ hu ↦ abs_gbbResidual_le_variance hab hf hG hW hu)

end Theorem4

/-! ### 4. Case-1 Counterexamples to Literal `\eqref{eq_variance}` under `\sqrt{\cdot}` -/

section LiteralCounterexamples

private lemma graphonWeightedDegree_const_one (y : I) :
    graphonWeightedDegree (Graphon.const volume (1 : I)) y = 1 := by
  rw [graphonWeightedDegree_def]
  simp only [Graphon.const_apply, Icc.coe_one, integral_const, smul_eq_mul, volume_real_univ_I,
    one_mul]

private lemma integral_s_const_one :
    ∫ y : I, graphonWeightedDegree (Graphon.const volume (1 : I)) y = 1 := by
  simp [graphonWeightedDegree_const_one]

private lemma isGraphonAEContinuous_const_one :
    IsGraphonAEContinuous (Graphon.const volume (1 : I)) := by
  simpa only [erGraphon_def] using isGraphonAEContinuous_erGraphon 1

private lemma integral_const_one_graphon_pos :
    0 < ∫ p : I × I, (Graphon.const volume (1 : I)) p.1 p.2
      ∂((volume : Measure I).prod (volume : Measure I)) := by
  rw [← integral_graphonWeightedDegree_eq, integral_s_const_one]; norm_num

private lemma gbbOp_const_one_weightedDegree :
    gbbOp (Graphon.const volume (1 : I))
      (graphonWeightedDegreeLp (Graphon.const volume (1 : I))) = 1 := by
  have h1 : (fun y : I ↦ graphonWeightedDegree (Graphon.const volume (1 : I)) y *
      (graphonWeightedDegreeLp (Graphon.const volume (1 : I)) : I → ℝ) y) =ᵐ[volume]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [coeFn_graphonWeightedDegreeLp (Graphon.const volume (1 : I))] with y hy
    rw [hy, graphonWeightedDegree_const_one, one_mul]
  rw [gbbOp_def, integral_congr_ae h1, integral_const, smul_eq_mul, volume_real_univ_I, one_mul,
    integral_s_const_one, div_one]

private lemma essSupWeightedDegree_const_one :
    essSupWeightedDegree (Graphon.const volume (1 : I)) = 1 := by
  refine le_antisymm (essSupWeightedDegree_le_one _) ?_
  obtain ⟨y, hy⟩ := (ae_graphonWeightedDegree_le_essSupWeightedDegree
    (Graphon.const volume (1 : I))).exists
  rwa [graphonWeightedDegree_const_one] at hy

private lemma gbbOp_const_one_antisym (c : ℝ) :
    gbbOp (Graphon.const volume (1 : I))
      (stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)) = 0 := by
  have h1 : (fun y : I ↦ graphonWeightedDegree (Graphon.const volume (1 : I)) y *
      (stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c) : I → ℝ) y) =ᵐ[volume]
      stepFun (fun i : Fin 2 ↦ if i = 0 then c else -c) := by
    filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)] with y hy
    rw [graphonWeightedDegree_const_one, one_mul, hy]
  rw [gbbOp_def, integral_congr_ae h1, integral_stepFun, Fin.sum_univ_two, integral_s_const_one,
    div_one]
  norm_num

private lemma weightedAbsDev_const_one_antisym {c : ℝ} (hc : 0 ≤ c) :
    weightedAbsDev (Graphon.const volume (1 : I))
      (stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)) = c := by
  have h1 : (fun y : I ↦ graphonWeightedDegree (Graphon.const volume (1 : I)) y *
      |(stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c) : I → ℝ) y - 0|) =ᵐ[volume]
      fun _ ↦ c := by
    filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)] with y hy
    rw [graphonWeightedDegree_const_one, one_mul, sub_zero, hy, stepFun_apply]
    split_ifs <;> simp [abs_of_nonneg hc]
  rw [weightedAbsDev_def, gbbOp_const_one_antisym c, integral_congr_ae h1, integral_const,
    smul_eq_mul, volume_real_univ_I, one_mul, integral_s_const_one, div_one]

private lemma isGraphonSolutionOn_const_step {Ω : Set ℝ} {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {c T : ℝ} (hmem : c ∈ Ω) (hmem_neg : -c ∈ Ω)
    (hzero : ∀ i : Fin 2, f (if i = 0 then c else -c) +
      ∫ y' : I, (Graphon.const volume (1 : I)) 0 y' *
        G (if i = 0 then c else -c)
          ((stepFunLp 2 (fun j : Fin 2 ↦ if j = 0 then c else -c) : I → ℝ) y') = 0) :
    let u := stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)
    IsGraphonSolutionOn Ω f G (Graphon.const volume (1 : I)) 2 T u (fun _ ↦ u) := by
  intro u; rw [isGraphonSolutionOn_iff]
  have hu_mem : u ∈ invariantDomain Ω 2 := by
    rw [mem_invariantDomain_iff]
    filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)] with y hy
    rw [hy, stepFun_apply]; split_ifs <;> assumption
  refine ⟨rfl, fun _ _ ↦ hu_mem, fun t _ ↦ ⟨0, hasDerivWithinAt_const t _ u, ?_⟩⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 volume,
    coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then c else -c)] with y hy0 hyu
  dsimp only [u]; rw [hy0, Pi.zero_apply, graphonRHSMap_def, graphonCouplingMap_def]; dsimp only
  rw [hyu, stepFun_apply]
  simpa only [Graphon.const_apply, Icc.coe_one] using (hzero (cellFin 2 y)).symm

/-- Case-1 counterexample refuting the literal self-dynamics bound `L_f √D_s` in
`\label{prop_appr-bdd}` under the printed `\eqref{eq_variance}` definition `weightedAbsDev`. -/
theorem prop_1_literal_self_counterexample :
    let W : Graphon I (volume : Measure I) := Graphon.const volume (1 : I)
    let Ω : Set ℝ := Icc (-4 : ℝ) 4
    let f : ℝ → ℝ := fun u ↦ 4 - |u|
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 4 else -4)
    have hf : IsSelfLipschitzOn Ω f 1 := (isSelfLipschitzOn_iff _ _ _).mpr ⟨by norm_num,
      fun x _ x' _ ↦ by
        dsimp only [f]; rw [show (4 - |x|) - (4 - |x'|) = |x'| - |x| by ring, one_mul,
          abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub x x'⟩
    have hG : IsCouplingLipschitzOn Ω G 0 := (isCouplingLipschitzOn_iff _ _ _).mpr ⟨le_rfl,
      fun _ _ _ _ _ _ _ _ ↦ by simp [G]⟩
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      IsPositivelyInvariantDomain (-4) 4 (by norm_num) f G hf hG W 2 ∧
      IsGraphonSolutionOn Ω f G W 2 1 u (fun _ ↦ u) ∧
      weightedAbsDev W u = 4 ∧
      |(∫ y : I, graphonWeightedDegree W y * f (u y)) /
          (∫ y : I, graphonWeightedDegree W y) - f (gbbOp W u)| = 4 ∧
      1 * Real.sqrt (weightedAbsDev W u) = 2 ∧
      1 * Real.sqrt (weightedAbsDev W u) <
        |(∫ y : I, graphonWeightedDegree W y * f (u y)) /
          (∫ y : I, graphonWeightedDegree W y) - f (gbbOp W u)| := by
  intro W Ω f G u hf hG
  have hinv := isPositivelyInvariantDomain_of_inward_pointwise (by norm_num) f G hf hG W 2
    (fun _ _ _ _ ↦ by dsimp only [f, G]; norm_num) (fun _ _ _ _ ↦ by dsimp only [f, G]; norm_num)
  have hx_sol : IsGraphonSolutionOn Ω f G W 2 1 u (fun _ ↦ u) :=
    isGraphonSolutionOn_const_step (by norm_num [Ω]) (by norm_num [Ω]) fun i ↦ by
      dsimp only [f, G]; fin_cases i <;> simp
  have hD : weightedAbsDev W u = 4 := weightedAbsDev_const_one_antisym (by norm_num)
  have hLHS : |(∫ y : I, graphonWeightedDegree W y * f (u y)) /
      (∫ y : I, graphonWeightedDegree W y) - f (gbbOp W u)| = 4 := by
    rw [integral_congr_ae (by
        filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 4 else -4)] with y hy
        rw [hy, stepFun_apply]; dsimp only [f]; split_ifs <;> norm_num :
        (fun y : I ↦ graphonWeightedDegree W y * f (u y)) =ᵐ[volume] fun _ ↦ 0),
      integral_zero, zero_div, zero_sub, abs_neg, gbbOp_const_one_antisym 4]; norm_num [f]
  have hRHS : 1 * Real.sqrt (weightedAbsDev W u) = 2 := by
    rw [hD, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨isGraphonAEContinuous_const_one, integral_const_one_graphon_pos, hinv, hx_sol, hD, hLHS,
    hRHS, by linarith⟩

/-- Case-1 counterexample refuting the literal coupling bound `2 L_G s_* √D_s` in
`\label{prop_appr-bdd}` under the printed `\eqref{eq_variance}` definition `weightedAbsDev`. -/
theorem prop_1_literal_coupling_counterexample :
    let W : Graphon I (volume : Measure I) := Graphon.const volume (1 : I)
    let Ω : Set ℝ := Icc (-9 : ℝ) 9
    let f : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → ℝ → ℝ := fun u _ ↦ 9 - |u|
    let u : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 9 else -9)
    have hf : IsSelfLipschitzOn Ω f 0 := (isSelfLipschitzOn_iff _ _ _).mpr ⟨le_rfl,
      fun _ _ _ _ ↦ by simp [f]⟩
    have hG : IsCouplingLipschitzOn Ω G 1 := (isCouplingLipschitzOn_iff _ _ _).mpr ⟨by norm_num,
      fun x₁ _ _ _ x₂ _ _ _ ↦ by
        dsimp only [G]
        rw [show (9 - |x₁|) - (9 - |x₂|) = |x₂| - |x₁| by ring, one_mul, abs_sub_comm]
        exact (abs_abs_sub_abs_le_abs_sub x₁ x₂).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))⟩
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      IsPositivelyInvariantDomain (-9) 9 (by norm_num) f G hf hG W 2 ∧
      IsGraphonSolutionOn Ω f G W 2 1 u (fun _ ↦ u) ∧
      weightedAbsDev W u = 9 ∧ essSupWeightedDegree W = 1 ∧
      |(∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
            (∫ y : I, graphonWeightedDegree W y) -
          gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)| = 9 ∧
      2 * 1 * essSupWeightedDegree W * Real.sqrt (weightedAbsDev W u) = 6 ∧
      2 * 1 * essSupWeightedDegree W * Real.sqrt (weightedAbsDev W u) <
        |(∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
            (∫ y : I, graphonWeightedDegree W y) -
          gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)| := by
  intro W Ω f G u hf hG
  have hinv := isPositivelyInvariantDomain_of_inward_pointwise (by norm_num) f G hf hG W 2
    (fun _ _ _ _ ↦ by dsimp only [f, G]; norm_num) (fun _ _ _ _ ↦ by dsimp only [f, G]; norm_num)
  have hx_sol : IsGraphonSolutionOn Ω f G W 2 1 u (fun _ ↦ u) :=
    isGraphonSolutionOn_const_step (by norm_num [Ω]) (by norm_num [Ω]) fun i ↦ by
      dsimp only [f, G]; fin_cases i <;> simp
  have hD : weightedAbsDev W u = 9 := weightedAbsDev_const_one_antisym (by norm_num)
  have hsStar : essSupWeightedDegree W = 1 := essSupWeightedDegree_const_one
  have hLHS : |(∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) /
        (∫ y : I, graphonWeightedDegree W y) -
      gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u) (gbbOp W u)| = 9 := by
    rw [integral_congr_ae (by
        filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 9 else -9)] with y hy
        rw [hy, stepFun_apply]; dsimp only [G]; split_ifs <;> simp :
        (fun y : I ↦ graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u y) (u y')) =ᵐ[volume]
          fun _ ↦ 0), integral_zero, zero_div, zero_sub, abs_neg,
      gbbOp_const_one_weightedDegree, gbbOp_const_one_antisym 9]; norm_num [G]
  have hRHS : 2 * 1 * essSupWeightedDegree W * Real.sqrt (weightedAbsDev W u) = 6 := by
    rw [hsStar, hD, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨isGraphonAEContinuous_const_one, integral_const_one_graphon_pos, hinv, hx_sol, hD,
    hsStar, hLHS, hRHS, by linarith⟩

/-- Case-1 counterexample refuting the literal Theorem 4 bound under `\sqrt{D_s^{\mathrm{abs}}}`. -/
theorem theorem_accuracy_literal_counterexample :
    let W : Graphon I (volume : Measure I) := Graphon.const volume (1 : I)
    let Ω : Set ℝ := Icc (-4 : ℝ) 4
    let f : ℝ → ℝ := fun u ↦ 4 - |u|
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 4 else -4)
    let x : ℝ → Lp ℝ 2 (volume : Measure I) := fun _ ↦ u
    let xeff : ℝ → ℝ := fun t ↦ 4 * (1 - Real.exp (-t))
    let T : ℝ := 1 / 4
    let K : ℝ := 1 + Real.sqrt 2 * |gbbOp W (graphonWeightedDegreeLp W)| * 0
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      IsGraphonSolutionOn Ω f G W 2 T u x ∧
      (∀ t ∈ Icc (0 : ℝ) T, xeff t ∈ Ω) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt xeff
          (gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t)) (Icc 0 T) t) ∧
      Real.exp (K * T) * |gbbOp W (x 0) - xeff 0| +
          (1 + 2 * essSupWeightedDegree W * 0) *
            ∫ τ in (0 : ℝ)..T, Real.exp (K * (T - τ)) * Real.sqrt (weightedAbsDev W (x τ)) <
        |gbbOp W (x T) - xeff T| := by
  intro W Ω f G u x xeff T K
  have hx_sol : IsGraphonSolutionOn Ω f G W 2 T u x :=
    isGraphonSolutionOn_const_step (by norm_num [Ω]) (by norm_num [Ω]) fun i ↦ by
      dsimp only [f, G]; fin_cases i <;> simp
  have hxeff_mem : ∀ t ∈ Icc (0 : ℝ) T, xeff t ∈ Ω := fun t ht ↦ by
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    dsimp only [xeff, Ω]; constructor <;> linarith
  have hxeff_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt xeff
        (gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t)) (Icc 0 T) t := by
    intro t ht
    rw [show gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t) = 4 * Real.exp (-t) by
      rw [gbbReducedRHS_def]; dsimp only [f, G, xeff]
      rw [mul_zero, add_zero, abs_of_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1]))))]; ring]
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * (1 - Real.exp (-s))) (4 * Real.exp (-t)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t).neg.exp).const_mul 4 using 1
      simp only [Pi.neg_apply]; ring
    exact h2.hasDerivWithinAt
  have hD : ∀ τ : ℝ, weightedAbsDev W (x τ) = 4 :=
    fun _ ↦ weightedAbsDev_const_one_antisym (by norm_num)
  have hint_eq : ∫ τ in (0 : ℝ)..T, Real.exp (T - τ) * 2 = 2 * (Real.exp T - 1) := by
    rw [show (fun τ : ℝ ↦ Real.exp (T - τ) * 2) = fun τ ↦ 2 * Real.exp (T - τ) by
        funext τ; ring, intervalIntegral.integral_const_mul]
    have hF : ∀ τ ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (T - s)) (Real.exp (T - τ)) τ := fun τ _ ↦ by
      convert ((by simpa using (hasDerivAt_id' τ).const_sub T :
        HasDerivAt (fun s : ℝ ↦ T - s) (-1) τ).exp.neg) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 T),
      sub_self, Real.exp_zero, sub_zero]; ring
  have he_lo : (5 / 4 : ℝ) ≤ Real.exp T := by
    have h := Real.add_one_le_exp T; dsimp only [T] at h ⊢; linarith
  have he_hi : Real.exp T < 13 / 10 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by
    rw [← Real.exp_nat_mul, show (4 : ℕ) * T = 1 by dsimp only [T]; norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num))
  have hLHS_ge : (4 / 5 : ℝ) ≤ |gbbOp W (x T) - xeff T| := by
    rw [gbbOp_const_one_antisym 4, zero_sub, abs_neg]
    have hexp_neg_le : Real.exp (-T) ≤ 4 / 5 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos T) (by norm_num)]; linarith
    dsimp only [xeff]; rw [abs_of_nonneg (by linarith)]; linarith
  have hRHS_lt : Real.exp (K * T) * |gbbOp W (x 0) - xeff 0| +
      (1 + 2 * essSupWeightedDegree W * 0) *
        ∫ τ in (0 : ℝ)..T, Real.exp (K * (T - τ)) * Real.sqrt (weightedAbsDev W (x τ)) < 3 / 5 := by
    rw [show K = 1 by simp [K], gbbOp_const_one_antisym 4]
    simp only [xeff, neg_zero, Real.exp_zero, sub_self, mul_zero, abs_zero, zero_add, one_mul, hD]
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      hint_eq]; linarith
  exact ⟨isGraphonAEContinuous_const_one, integral_const_one_graphon_pos, hx_sol, hxeff_mem,
    hxeff_deriv, by linarith⟩

end LiteralCounterexamples

/-! ### 5. Joint Non-Vacuity Witness for Proposition 1 and Theorem 4 -/

section NonVacuityWitness

/-- Bounded-domain coupling Lipschitz constant `2` for `sisCoupling 1` on `[0, 1]`. -/
theorem isCouplingLipschitzOn_sisCoupling_one :
    IsCouplingLipschitzOn (Icc (0 : ℝ) 1) (sisCoupling 1) 2 := by
  refine (isCouplingLipschitzOn_iff _ _ _).mpr ⟨by norm_num, fun x₁ hx₁ y₁ _ x₂ _ y₂ hy₂ ↦ ?_⟩
  simp only [sisCoupling_apply, one_mul]
  have h1 : |1 - x₁| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx₁.2])]; linarith [hx₁.1]
  have h2 : |y₂| ≤ 1 := by rw [abs_of_nonneg hy₂.1]; exact hy₂.2
  have htri : |(1 - x₁) * y₁ - (1 - x₂) * y₂| ≤ |y₁ - y₂| + |x₁ - x₂| := by
    rw [show (1 - x₁) * y₁ - (1 - x₂) * y₂ = (1 - x₁) * (y₁ - y₂) - y₂ * (x₁ - x₂) by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))).trans_eq (by ring))
  calc |(1 - x₁) * y₁ - (1 - x₂) * y₂| ≤ |y₁ - y₂| + |x₁ - x₂| := htri
    _ = Real.sqrt ((|y₁ - y₂| + |x₁ - x₂|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (4 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) := by
        refine Real.sqrt_le_sqrt ?_; rw [← sq_abs (x₁ - x₂), ← sq_abs (y₁ - y₂)]
        nlinarith [sq_nonneg (|y₁ - y₂| - |x₁ - x₂|), sq_nonneg |x₁ - x₂|, sq_nonneg |y₁ - y₂|]
    _ = 2 * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
        rw [show 4 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) = 2 ^ 2 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) by
          ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma abs_sq_sub_clamp01_error (r δ : ℝ) :
    |(r + δ - clampIcc 0 1 (r + δ)) ^ 2 - (r - clampIcc 0 1 r) ^ 2 -
        2 * (r - clampIcc 0 1 r) * δ| ≤ δ ^ 2 := by
  have hbounds : ∀ u : ℝ, (u - clampIcc 0 1 u = 0 ∧ 0 ≤ u ∧ u ≤ 1) ∨
      (u - clampIcc 0 1 u = u ∧ u < 0) ∨ (u - clampIcc 0 1 u = u - 1 ∧ 1 < u) := fun u ↦ by
    rcases lt_or_ge u 0 with hlt | hge
    · right; left; exact ⟨by rw [clampIcc_apply, min_eq_left (hlt.le.trans zero_le_one),
        max_eq_left hlt.le, sub_zero], hlt⟩
    · rcases le_or_gt u 1 with hle | hgt
      · left; exact ⟨by rw [clampIcc_eq_self ⟨hge, hle⟩, sub_self], hge, hle⟩
      · right; right; exact ⟨by rw [clampIcc_apply, min_eq_right hgt.le,
          max_eq_right zero_le_one], hgt⟩
  rcases hbounds (r + δ) with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases hbounds r with ⟨h2, _, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2, abs_le] <;> constructor <;> nlinarith

private lemma sis_modular_xeff_exists (β : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ∃ xeff : ℝ → ℝ, xeff 0 = x₀ ∧ (∀ t ≥ (0 : ℝ), xeff t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ≥ (0 : ℝ),
        HasDerivAt xeff (gbbReducedRHS (sisSelf 1) (sisCoupling 1) β (xeff t)) t := by
  let fExt := extendSelfIcc 0 1 (sisSelf 1); let GExt := extendCouplingIcc 0 1 (sisCoupling 1)
  let hf : IsSelfLipschitzOn (Icc (0 : ℝ) 1) (sisSelf 1) 1 := by
    simpa only [abs_one] using (isSelfLipschitz_sisSelf 1).isSelfLipschitzOn (Icc 0 1)
  let xeff := gbbReducedSolution fExt GExt (isSelfLipschitz_extendSelfIcc (by norm_num) hf)
    (isCouplingLipschitz_extendCouplingIcc (by norm_num) isCouplingLipschitzOn_sisCoupling_one)
    β x₀
  have hderiv : ∀ t : ℝ, HasDerivAt xeff (gbbReducedRHS fExt GExt β (xeff t)) t :=
    hasDerivAt_gbbReducedSolution _ _ _ _ β x₀
  let Φ : ℝ → ℝ := fun t ↦ (xeff t - clampIcc 0 1 (xeff t)) ^ 2
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (2 * (xeff t - clampIcc 0 1 (xeff t)) * gbbReducedRHS fExt GExt β (xeff t)) t := fun t ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ (r - clampIcc 0 1 r) ^ 2)
        (2 * (xeff t - clampIcc 0 1 (xeff t))) (xeff t) := by
      rw [hasDerivAt_iff_tendsto]
      refine squeeze_zero (fun r ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
        (fun r ↦ ?_) (by simpa only [sub_self, norm_zero] using
          ((continuous_sub_right (xeff t)).norm.tendsto (xeff t)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h0 : |r - xeff t| = 0
      · simp [h0]
      · have hrem := abs_sq_sub_clamp01_error (xeff t) (r - xeff t)
        rw [add_sub_cancel, show 2 * (xeff t - clampIcc 0 1 (xeff t)) * (r - xeff t) =
          (r - xeff t) * (2 * (xeff t - clampIcc 0 1 (xeff t))) by ring] at hrem
        exact (mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (abs_nonneg _))).trans_eq
          (by rw [← sq_abs]; field_simp [h0])
    simpa only [Function.comp_def, smul_eq_mul] using hsub.comp t (hderiv t)
  have hΦ_nonpos : ∀ t : ℝ,
      2 * (xeff t - clampIcc 0 1 (xeff t)) * gbbReducedRHS fExt GExt β (xeff t) ≤ 0 := fun t ↦ by
    rw [gbbReducedRHS_def]; dsimp only [fExt, GExt]
    rw [extendSelfIcc_apply, extendCouplingIcc_apply]; simp only [sisSelf_apply, sisCoupling_apply]
    rcases lt_trichotomy (xeff t) 0 with hlt | heq | hgt
    · rw [clampIcc_apply, min_eq_left (hlt.le.trans zero_le_one), max_eq_left hlt.le]; norm_num
    · rw [clampIcc_eq_self ⟨heq.symm.le, heq ▸ zero_le_one⟩, sub_self, mul_zero, zero_mul]
    · rcases le_or_gt (xeff t) 1 with hle | hgt1
      · rw [clampIcc_eq_self ⟨hgt.le, hle⟩, sub_self, mul_zero, zero_mul]
      · rw [clampIcc_apply, min_eq_right hgt1.le, max_eq_right zero_le_one]; norm_num; nlinarith
  have hΦ_anti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt).continuousOn
    (fun t _ ↦ (hΦ_deriv t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ by rw [(hΦ_deriv t).deriv]; exact hΦ_nonpos t
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ, xeff]
    rw [gbbReducedSolution_zero, clampIcc_eq_self hx₀, sub_self, zero_pow two_ne_zero]
  have hmem : ∀ t ≥ (0 : ℝ), xeff t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have hle : Φ t ≤ 0 := (hΦ_anti (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hΦ0
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))]
    exact clampIcc_mem zero_le_one (xeff t)
  refine ⟨xeff, gbbReducedSolution_zero _ _ _ _ β x₀, hmem, fun t ht ↦ ?_⟩
  have h1 := hderiv t; rw [gbbReducedRHS_def] at h1 ⊢; dsimp only [fExt, GExt] at h1
  rwa [extendSelfIcc_eq_of_mem _ (hmem t ht),
    extendCouplingIcc_eq_of_mem _ (hmem t ht) (hmem t ht)] at h1

/-- Joint non-vacuity witness instantiating Proposition 1 (`prop_1_self_variance`,
`prop_1_coupling_variance`) and Theorem 4 (`theorem_accuracy_variance`) on the SIS model and
modular graphon with non-constant initial state (`weightedAbsDev > 0`, `weightedVariance > 0`). -/
theorem witness_gbb_accuracy_sis_modular :
    let W : Graphon I (volume : Measure I) :=
      modularGraphon (1 / 3) ⟨1 / 5, by norm_num, by norm_num⟩ ⟨1 / 100, by norm_num, by norm_num⟩
    let f : ℝ → ℝ := sisSelf 1
    let G : ℝ → ℝ → ℝ := sisCoupling 1
    let u₀ : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    let hf : IsSelfLipschitzOn (Icc (0 : ℝ) 1) f 1 := by
      simpa only [f, abs_one] using (isSelfLipschitz_sisSelf 1).isSelfLipschitzOn (Icc 0 1)
    let hG : IsCouplingLipschitzOn (Icc (0 : ℝ) 1) G 2 := isCouplingLipschitzOn_sisCoupling_one
    let x := graphonSolutionOn 0 1 (by norm_num) f G hf hG W 2 u₀
    let K := 1 + Real.sqrt 2 * |gbbOp W (graphonWeightedDegreeLp W)| * 2
    let sStar := essSupWeightedDegree W
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      u₀ ∈ invariantDomain (Icc (0 : ℝ) 1) 2 ∧
      0 < weightedAbsDev W u₀ ∧ 0 < weightedVariance W u₀ ∧
      IsGraphonSolutionOn (Icc 0 1) f G W 2 1 u₀ x ∧
      |(∫ y : I, graphonWeightedDegree W y * f (u₀ y)) /
          (∫ y : I, graphonWeightedDegree W y) - f (gbbOp W u₀)| ≤
        1 * Real.sqrt (weightedVariance W u₀) ∧
      |(∫ y : I, graphonWeightedDegree W y * ∫ y' : I, W y y' * G (u₀ y) (u₀ y')) /
            (∫ y : I, graphonWeightedDegree W y) -
          gbbOp W (graphonWeightedDegreeLp W) * G (gbbOp W u₀) (gbbOp W u₀)| ≤
        2 * 2 * sStar * Real.sqrt (weightedVariance W u₀) ∧
      ∃ xeff : ℝ → ℝ,
        xeff 0 = gbbOp W u₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, xeff t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt xeff
            (gbbReducedRHS f G (gbbOp W (graphonWeightedDegreeLp W)) (xeff t)) (Icc 0 1) t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |gbbOp W (x t) - xeff t| ≤
            Real.exp (K * t) * |gbbOp W (x 0) - xeff 0| +
              (1 + 2 * sStar * 2) *
                ∫ τ in (0 : ℝ)..t,
                  Real.exp (K * (t - τ)) * Real.sqrt (weightedVariance W (x τ)) := by
  intro W f G u₀ hf hG x K sStar
  have hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) :=
    integral_modularGraphon_pos (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hu₀_mem : u₀ ∈ invariantDomain (Icc (0 : ℝ) 1) 2 := by
    rw [mem_invariantDomain_iff]
    filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)] with y hy
    rw [hy, stepFun_apply]; split_ifs <;> norm_num
  have hs_lb : ∀ y : I, (1 / 100 : ℝ) ≤ graphonWeightedDegree W y := fun y ↦ by
    rw [graphonWeightedDegree_def]
    simpa only [integral_const, smul_eq_mul, volume_real_univ_I, one_mul] using
      integral_mono (integrable_const (1 / 100 : ℝ)) (integrable_W_slice W y) fun y' ↦ by
        dsimp only [W]; rw [modularGraphon_apply]; split_ifs <;> norm_num
  have hD_pos : 0 < ∫ y : I, graphonWeightedDegree W y := by
    rwa [integral_graphonWeightedDegree_eq W]
  have hdev_pos : 0 < weightedAbsDev W u₀ := by
    rw [weightedAbsDev_def]; refine div_pos ?_ hD_pos
    let c := gbbOp W u₀; let sf : Fin 2 → ℝ := fun i ↦ |(if i = 0 then (0 : ℝ) else 1) - c|
    have hmono : ∫ y : I, (1 / 100 : ℝ) * stepFun sf y ≤
        ∫ y : I, graphonWeightedDegree W y * |u₀ y - c| := by
      refine integral_mono_ae (((memLp_stepFun 1 sf).integrable le_rfl).const_mul _)
        (integrable_weighted_absDev_num W u₀) ?_
      filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)] with y hy
      rw [hy, stepFun_apply,
        stepFun_apply]; exact mul_le_mul_of_nonneg_right (hs_lb y) (abs_nonneg _)
    have hsf_val : ∫ y : I, (1 / 100 : ℝ) * stepFun sf y =
        (1 / 100 : ℝ) * ((2 : ℝ)⁻¹ * (|0 - c| + |1 - c|)) := by
      rw [integral_const_mul, integral_stepFun, Fin.sum_univ_two]; simp [sf]
    have htri : 1 ≤ |0 - c| + |1 - c| := by
      simpa only [show (0 - c) - (1 - c) = -1 by ring, abs_neg, abs_one] using
        abs_sub (0 - c) (1 - c)
    rw [hsf_val] at hmono; linarith
  have hvar_pos : 0 < weightedVariance W u₀ :=
    Real.sqrt_pos.mp (hdev_pos.trans_le (weightedAbsDev_le_sqrt_weightedVariance W hW_pos u₀))
  have hinv : IsPositivelyInvariantDomain 0 1 (by norm_num) f G hf hG W 2 :=
    isPositivelyInvariantDomain_of_inward_pointwise (by norm_num) f G hf hG W 2
      (fun s hs v hv ↦ by
        dsimp only [f, G]; rw [sisSelf_apply, sisCoupling_apply]; nlinarith [hs.1, hv.1])
      (fun s _ v _ ↦ by dsimp only [f, G]; rw [sisSelf_apply, sisCoupling_apply]; norm_num)
  have hx_sol :=
    isGraphonSolutionOn_graphonSolutionOn 0 1 (by norm_num) f G hf hG W 2 hinv 1 hu₀_mem
  obtain ⟨xeff, hxeff0, hxeff_mem, hxeff_deriv⟩ :=
    sis_modular_xeff_exists (gbbOp W (graphonWeightedDegreeLp W)) (gbbOp_mem_Icc hW_pos hu₀_mem)
  have hacc := theorem_accuracy_variance (by norm_num) hf hG hW_pos one_pos hx_sol
    (fun t ht ↦ hxeff_mem t ht.1) (fun t ht ↦ (hxeff_deriv t ht.1).hasDerivWithinAt)
  exact ⟨isGraphonAEContinuous_modularGraphon _ _ _, hW_pos, hu₀_mem, hdev_pos, hvar_pos, hx_sol,
    prop_1_self_variance (by norm_num) hf hW_pos hu₀_mem,
    prop_1_coupling_variance (by norm_num) hG hW_pos hu₀_mem,
    xeff, hxeff0, fun t ht ↦ hxeff_mem t ht.1,
    fun t ht ↦ (hxeff_deriv t ht.1).hasDerivWithinAt, fun t ht ↦ (hacc t ht).1⟩

end NonVacuityWitness

end Papers.arxiv_2503_17268
