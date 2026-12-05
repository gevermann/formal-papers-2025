module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.UnderlyingGame

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Targeted Interventions: Sensitivity, Simultaneous Fixed Point, and Utility Regularity

This module formalizes Lemma 6.1 (`lemma:C_z`, `eq:Tz`), the simultaneous best-response fixed-point
contraction from the proof of Theorem 3.2 (`eq:P`–`eq:prod-norm`), and Lemma 6.2
(`lemma:U-Lipschitz`) from Neuman and Tuschmann, *Stochastic Graphon Games with Interventions*
(`arXiv:2507.00561`), entirely under standard Lean axioms without `sorry`:

1. **Lemma 6.1 (`lemma:C_z`, `eq:Tz`)**: `ae_mem_boundedActionBall_graphonActionOp`,
   `interventionObjDiff`, `hasGateauxDerivAt_interventionObjDiff`,
   `existsUnique_interventionBestResp`, `interventionBestResp`, `interventionBestResp_spec`,
   `eq_interventionBestResp_of_isMaxOn`, `interventionBestResp_isMaxOn_integral`, `lemma_C_z`,
   and `existsUnique_simultaneous_intervention_fixedPoint`.
2. **Lemma 6.2 (`lemma:U-Lipschitz`)**: `IsJointlyLipschitzUtilityOnBalls`,
   `IsJointlyLipschitzUtilityOn`, `not_assumptionU_and_isJointlyLipschitzUtility` (showing global
   `IsJointlyLipschitzUtility` is incompatible with `AssumptionU` on every nontrivial Hilbert
   space), `integrable_utility_of_isJointlyLipschitzUtilityOnBalls`,
   `integrable_utility_of_isJointlyLipschitzUtilityOn`,
   `integrable_utility_of_isJointlyLipschitzUtility`, `lemma_U_lipschitz_on_balls`,
   `lemma_U_lipschitz_on`, and `lemma_U_lipschitz`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace Topology unitInterval

/-! ### 1. Graphon action image bound and Lemma 6.1 (`lemma:C_z`) -/

section InterventionBestResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `a ∈ L^2([0, 1]; H)` takes values almost everywhere in `boundedActionBall M` and `W` is a
graphon (`W ∈ [0, 1]`), then `graphonActionOp W.toSymmKernel a` also takes values almost
everywhere in `boundedActionBall M`. -/
theorem ae_mem_boundedActionBall_graphonActionOp
    (W : GraphonSpace) {M : ℝ}
    {a : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      graphonActionOp W.toSymmKernel a x ∈ boundedActionBall M := by
  rw [graphonActionOp_def]
  filter_upwards [coeFn_kernelVectorL2CLM W.toSymmKernel a] with x hx
  rw [hx, mem_boundedActionBall_iff]
  have hW_mem : MemLp (fun y : unitInterval ↦ W.toSymmKernel x y) 2
      (volume : Measure unitInterval) :=
    MemLp.of_bound
      (W.toSymmKernel.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        change |W x y| ≤ 1
        rw [abs_of_nonneg (W.nonneg x y)]
        exact W.le_one x y)
  have hint_norm : Integrable (fun y : unitInterval ↦ ‖W.toSymmKernel x y • a y‖) volume :=
    (memLp_one_iff_integrable.mp (hW_mem.smul (Lp.memLp a))).norm
  calc ‖∫ y : unitInterval, W.toSymmKernel x y • a y ∂volume‖
      ≤ ∫ y : unitInterval, ‖W.toSymmKernel x y • a y‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : unitInterval, M ∂volume := by
        refine integral_mono_ae hint_norm (integrable_const M) ?_
        filter_upwards [ha] with y hy
        rw [mem_boundedActionBall_iff] at hy
        rw [norm_smul, Real.norm_eq_abs]
        change |W x y| * ‖a y‖ ≤ M
        rw [abs_of_nonneg (W.nonneg x y)]
        calc W x y * ‖a y‖ ≤ 1 * M :=
              mul_le_mul (W.le_one x y) hy (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = M := by rw [integral_const, probReal_univ, one_smul]

private def clampBall (M : ℝ) (v : H) : H :=
  if 0 < M then (M / max M ‖v‖) • v else 0

private theorem clampBall_mem {M : ℝ} (hM : 0 ≤ M) (v : H) :
    clampBall M v ∈ boundedActionBall M := by
  rw [mem_boundedActionBall_iff]
  dsimp only [clampBall]
  split_ifs with hpos
  · have hmax_pos : 0 < max M ‖v‖ := lt_of_lt_of_le hpos (le_max_left M ‖v‖)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le hmax_pos.le),
      div_mul_eq_mul_div, div_le_iff₀ hmax_pos]
    exact mul_le_mul_of_nonneg_left (le_max_right M ‖v‖) hpos.le
  · simpa only [norm_zero] using hM

private theorem clampBall_eq_self {M : ℝ} (hM : 0 ≤ M) {v : H} (hv : v ∈ boundedActionBall M) :
    clampBall M v = v := by
  rw [mem_boundedActionBall_iff] at hv
  dsimp only [clampBall]
  split_ifs with hpos
  · rw [max_eq_left hv, div_self hpos.ne', one_smul]
  · have hM0 : M = 0 := le_antisymm (not_lt.mp hpos) hM
    have hv0 : v = 0 := norm_le_zero_iff.mp (hM0 ▸ hv)
    exact hv0.symm

private theorem continuous_clampBall (M : ℝ) : Continuous (clampBall (H := H) M) := by
  change Continuous (fun v : H ↦ if 0 < M then (M / max M ‖v‖) • v else 0)
  by_cases hpos : 0 < M
  · simp only [hpos, ↓reduceIte]
    exact (continuous_const.div (continuous_const.max continuous_norm)
      fun v ↦ (lt_of_lt_of_le hpos (le_max_left M ‖v‖)).ne').smul continuous_id
  · simp only [hpos, ↓reduceIte]
    exact continuous_const

private theorem continuous_gradθ_clamped {M ℓ_a ℓ_z : ℝ} {gradθ : H → H → H → H}
    (hM : 0 ≤ M) (hℓa : 0 ≤ ℓ_a) (hℓz : 0 ≤ ℓ_z)
    (hcont : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      Continuous (fun θ' ↦ gradθ a z θ'))
    (hlipa : ∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M,
      ∀ z ∈ boundedActionBall M, ∀ θ', ‖gradθ a₁ z θ' - gradθ a₂ z θ'‖ ≤ ℓ_a * ‖a₁ - a₂‖)
    (hlipz : ∀ a ∈ boundedActionBall M, ∀ z₁ ∈ boundedActionBall M,
      ∀ z₂ ∈ boundedActionBall M, ∀ θ', ‖gradθ a z₁ θ' - gradθ a z₂ θ'‖ ≤ ℓ_z * ‖z₁ - z₂‖) :
    Continuous (fun p : H × H × H ↦ gradθ (clampBall M p.1) (clampBall M p.2.1) p.2.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (Metric.continuous_iff.mp
    (hcont (clampBall M p.1) (clampBall_mem hM p.1)
      (clampBall M p.2.1) (clampBall_mem hM p.2.1))) p.2.2 (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := (Metric.continuous_iff.mp (continuous_clampBall (H := H) M))
    p.1 (ε / (3 * (ℓ_a + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := (Metric.continuous_iff.mp (continuous_clampBall (H := H) M))
    p.2.1 (ε / (3 * (ℓ_z + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun q hq ↦ ?_⟩
  have hq1 : dist q.1 p.1 < δ₂ :=
    lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _)))
  have hq2 : dist q.2.1 p.2.1 < δ₃ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _)))
  have hq3 : dist q.2.2 p.2.2 < δ₁ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
      (lt_of_lt_of_le hq (min_le_left _ _))
  set a₁ := clampBall M q.1
  set a₀ := clampBall M p.1
  set z₁ := clampBall M q.2.1
  set z₀ := clampBall M p.2.1
  have h1 : ‖gradθ a₁ z₁ q.2.2 - gradθ a₀ z₁ q.2.2‖ < ε / 3 := by
    have hca : ‖a₁ - a₀‖ < ε / (3 * (ℓ_a + 1)) := (dist_eq_norm a₁ a₀).symm ▸ hδ₂_spec q.1 hq1
    calc ‖gradθ a₁ z₁ q.2.2 - gradθ a₀ z₁ q.2.2‖
        ≤ ℓ_a * ‖a₁ - a₀‖ :=
          hlipa a₁ (clampBall_mem hM _) a₀ (clampBall_mem hM _) z₁ (clampBall_mem hM _) q.2.2
      _ ≤ (ℓ_a + 1) * ‖a₁ - a₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (ℓ_a + 1) * (ε / (3 * (ℓ_a + 1))) := mul_lt_mul_of_pos_left hca (by linarith)
      _ = ε / 3 := by field_simp [show ℓ_a + 1 ≠ 0 by linarith]
  have h2 : ‖gradθ a₀ z₁ q.2.2 - gradθ a₀ z₀ q.2.2‖ < ε / 3 := by
    have hcz : ‖z₁ - z₀‖ < ε / (3 * (ℓ_z + 1)) := (dist_eq_norm z₁ z₀).symm ▸ hδ₃_spec q.2.1 hq2
    calc ‖gradθ a₀ z₁ q.2.2 - gradθ a₀ z₀ q.2.2‖
        ≤ ℓ_z * ‖z₁ - z₀‖ :=
          hlipz a₀ (clampBall_mem hM _) z₁ (clampBall_mem hM _) z₀ (clampBall_mem hM _) q.2.2
      _ ≤ (ℓ_z + 1) * ‖z₁ - z₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (ℓ_z + 1) * (ε / (3 * (ℓ_z + 1))) := mul_lt_mul_of_pos_left hcz (by linarith)
      _ = ε / 3 := by field_simp [show ℓ_z + 1 ≠ 0 by linarith]
  have h3 : ‖gradθ a₀ z₀ q.2.2 - gradθ a₀ z₀ p.2.2‖ < ε / 3 :=
    (dist_eq_norm (gradθ a₀ z₀ q.2.2) (gradθ a₀ z₀ p.2.2)).symm ▸ hδ₁_spec q.2.2 hq3
  set v₁ := gradθ a₁ z₁ q.2.2 - gradθ a₀ z₁ q.2.2
  set v₂ := gradθ a₀ z₁ q.2.2 - gradθ a₀ z₀ q.2.2
  set v₃ := gradθ a₀ z₀ q.2.2 - gradθ a₀ z₀ p.2.2
  rw [dist_eq_norm, show gradθ a₁ z₁ q.2.2 - gradθ a₀ z₀ p.2.2 = v₁ + v₂ + v₃ by
    dsimp only [v₁, v₂, v₃]; abel]
  have htri : ‖v₁ + v₂ + v₃‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ :=
    (norm_add_le (v₁ + v₂) v₃).trans (by gcongr; exact norm_add_le v₁ v₂)
  linarith

private theorem norm_gradθ_le_of_local_lip {U : H → H → H → ℝ} {M ℓ₀ : ℝ}
    {gradθ : H → H → H → H} (hℓ₀ : 0 ≤ ℓ₀)
    (hlip : ∀ M' : ℝ, 0 ≤ M' →
      ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
        ∀ θ₁ ∈ boundedActionBall M', ∀ θ₂ ∈ boundedActionBall M',
          |U a z θ₁ - U a z θ₂| ≤ ℓ₀ * (1 + M') * ‖θ₁ - θ₂‖)
    (hder : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
      HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ)
    {a z : H} (ha : a ∈ boundedActionBall M) (hz : z ∈ boundedActionBall M) (θ : H) :
    ‖gradθ a z θ‖ ≤ ℓ₀ * (2 + ‖θ‖) := by
  by_cases hg : gradθ a z θ = 0
  · rw [hg, norm_zero]; positivity
  · set v : H := ‖gradθ a z θ‖⁻¹ • gradθ a z θ
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
    have hline := (hasGateauxDerivAt_iff.mp (hder a ha z hz θ)) v
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (U a z (θ + t • v) - U a z θ))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradθ a z θ, v⟫_ℝ) := by
      simpa only [innerSL_apply_apply] using
        (hasLineDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t⁻¹ • (U a z (θ + t • v) - U a z θ) ≤ ℓ₀ * (2 + ‖θ‖) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hM' : 0 ≤ ‖θ‖ + 1 := by positivity
      have hθ1 : θ + t • v ∈ boundedActionBall (‖θ‖ + 1) := by
        rw [mem_boundedActionBall_iff]
        calc ‖θ + t • v‖ ≤ ‖θ‖ + ‖t • v‖ := norm_add_le _ _
          _ = ‖θ‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht.1.le, hv_norm, mul_one]
          _ ≤ ‖θ‖ + 1 := by linarith [ht.2]
      have hθ2 : θ ∈ boundedActionBall (‖θ‖ + 1) := by
        rw [mem_boundedActionBall_iff]; linarith
      have hlip_t := hlip (‖θ‖ + 1) hM' a ha z hz (θ + t • v) hθ1 θ hθ2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hv_norm, mul_one] at hlip_t
      have hle : U a z (θ + t • v) - U a z θ ≤ ℓ₀ * (1 + (‖θ‖ + 1)) * t :=
        (le_abs_self _).trans hlip_t
      rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀' ht.1]
      linarith
    have hbound : ⟪gradθ a z θ, v⟫_ℝ ≤ ℓ₀ * (2 + ‖θ‖) := le_of_tendsto htend hev
    have hinner : ⟪gradθ a z θ, v⟫_ℝ = ‖gradθ a z θ‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
    rwa [hinner] at hbound

private theorem utility_sub_eq_intervalIntegral {U : H → H → H → ℝ} {M : ℝ}
    {gradθ : H → H → H → H}
    (hder : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
      HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ)
    (hcont : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      Continuous (fun θ' ↦ gradθ a z θ'))
    {a z : H} (ha : a ∈ boundedActionBall M) (hz : z ∈ boundedActionBall M) (θ₁ θ₂ : H) :
    U a z (θ₁ + θ₂) - U a z θ₁ =
      ∫ t in (0 : ℝ)..1, ⟪gradθ a z (θ₁ + t • θ₂), θ₂⟫_ℝ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ U a z (θ₁ + s • θ₂)) ⟪gradθ a z (θ₁ + t • θ₂), θ₂⟫_ℝ t := by
    intro t _
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hline := hasLineDerivAt_iff_tendsto_slope_zero.mp
      ((hasGateauxDerivAt_iff.mp (hder a ha z hz (θ₁ + t • θ₂))) θ₂)
    simpa only [innerSL_apply_apply, add_smul, add_assoc] using hline
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪gradθ a z (θ₁ + t • θ₂), θ₂⟫_ℝ) volume 0 1 :=
    (((hcont a ha z hz).comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const).intervalIntegrable 0 1
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Shifted intervention objective functional
$\hat\theta \mapsto \int_0^1 \big(U(a^x, z^x, \theta^x + \hat\theta^x) - U(a^x, z^x,
\theta^x)\big)\,dx$,
which is well-defined and integrable under `AssumptionU2` alone and shares the exact same Gâteaux
derivative and constrained maximizers as $\hat\theta \mapsto \int_0^1 U(a^x, z^x, \theta^x +
\hat\theta^x)\,dx$ whenever $x \mapsto U(a^x, z^x, \theta^x)$ is integrable. -/
def interventionObjDiff (U : H → H → H → ℝ) (θ a z θHat : Lp H 2 (volume : Measure unitInterval)) :
    ℝ :=
  ∫ x : unitInterval, (U (a x) (z x) (θ x + θHat x) - U (a x) (z x) (θ x)) ∂volume

omit [InnerProductSpace ℝ H] in
/-- Definitional formula for `interventionObjDiff`. -/
theorem interventionObjDiff_def (U : H → H → H → ℝ)
    (θ a z θHat : Lp H 2 (volume : Measure unitInterval)) :
    interventionObjDiff U θ a z θHat =
      ∫ x : unitInterval, (U (a x) (z x) (θ x + θHat x) - U (a x) (z x) (θ x)) ∂volume := by
  rfl

private theorem integrable_utility_diff_of_assumptionU2 {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z)
    {a z : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval)) :
    Integrable (fun x : unitInterval ↦ U (a x) (z x) (θ₁ x + θ₂ x) - U (a x) (z x) (θ₁ x))
      volume := by
  rcases (assumptionU2_iff U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z).mp hU2 with
    ⟨_, hℓ₀, hlip, _, hℓa, hℓz, ⟨gradθ, _, hder, hcont, hlipa, hlipz⟩, _⟩
  have hgc := continuous_gradθ_clamped hM hℓa hℓz hcont hlipa hlipz
  let F : (H × H × H × H) × ℝ → ℝ := fun q ↦
    ⟪gradθ (clampBall M q.1.1) (clampBall M q.1.2.1) (q.1.2.2.1 + q.2 • q.1.2.2.2), q.1.2.2.2⟫_ℝ
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun q : (H × H × H × H) × ℝ ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun q : (H × H × H × H) × ℝ ↦ q.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun q : (H × H × H × H) × ℝ ↦ q.1.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have h4 : Continuous (fun q : (H × H × H × H) × ℝ ↦ q.1.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    exact (hgc.comp (h1.prodMk (h2.prodMk (h3.add (continuous_snd.smul h4))))).inner h4
  have hint_cont : Continuous (fun p : H × H × H × H ↦ ∫ t in (0 : ℝ)..1, F (p, t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1
  have hmeas_clamped : AEStronglyMeasurable
      (fun x : unitInterval ↦ ∫ t in (0 : ℝ)..1, F ((a x, z x, θ₁ x, θ₂ x), t)) volume :=
    hint_cont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable a).prodMk ((Lp.aestronglyMeasurable z).prodMk
        ((Lp.aestronglyMeasurable θ₁).prodMk (Lp.aestronglyMeasurable θ₂))))
  have hae_eq : (fun x : unitInterval ↦ ∫ t in (0 : ℝ)..1, F ((a x, z x, θ₁ x, θ₂ x), t))
      =ᵐ[volume] fun x ↦ U (a x) (z x) (θ₁ x + θ₂ x) - U (a x) (z x) (θ₁ x) := by
    filter_upwards [ha, hz] with x hax hzx
    have hFeq : (fun t : ℝ ↦ F ((a x, z x, θ₁ x, θ₂ x), t)) =
        fun t ↦ ⟪gradθ (a x) (z x) (θ₁ x + t • θ₂ x), θ₂ x⟫_ℝ := by
      ext t
      dsimp only [F]
      rw [clampBall_eq_self hM hax, clampBall_eq_self hM hzx]
    rw [hFeq]
    exact (utility_sub_eq_intervalIntegral hder hcont hax hzx (θ₁ x) (θ₂ x)).symm
  have hmeas : AEStronglyMeasurable
      (fun x : unitInterval ↦ U (a x) (z x) (θ₁ x + θ₂ x) - U (a x) (z x) (θ₁ x)) volume :=
    hmeas_clamped.congr hae_eq
  have hdom : Integrable (fun x : unitInterval ↦
      ℓ₀ * (1 + ‖θ₁ x‖ + ‖θ₂ x‖) * ‖θ₂ x‖) volume := by
    have h1 : MemLp (fun x : unitInterval ↦ ℓ₀ * (1 + ‖θ₁ x‖ + ‖θ₂ x‖)) 2 volume :=
      (((memLp_const (1 : ℝ)).add (Lp.memLp θ₁).norm).add (Lp.memLp θ₂).norm).const_mul ℓ₀
    exact h1.integrable_mul (Lp.memLp θ₂).norm
  refine hdom.mono' hmeas ?_
  filter_upwards [ha, hz] with x hax hzx
  rw [Real.norm_eq_abs]
  have hM' : 0 ≤ ‖θ₁ x‖ + ‖θ₂ x‖ := by positivity
  have h1 : θ₁ x + θ₂ x ∈ boundedActionBall (‖θ₁ x‖ + ‖θ₂ x‖) := by
    rw [mem_boundedActionBall_iff]; exact norm_add_le _ _
  have h2 : θ₁ x ∈ boundedActionBall (‖θ₁ x‖ + ‖θ₂ x‖) := by
    rw [mem_boundedActionBall_iff]; linarith [norm_nonneg (θ₂ x)]
  have hbound := hlip (‖θ₁ x‖ + ‖θ₂ x‖) hM' (a x) hax (z x) hzx (θ₁ x + θ₂ x) h1 (θ₁ x) h2
  rw [add_sub_cancel_left] at hbound
  linarith

/-- Square-integrability of the pointwise heterogeneity gradient
`x ↦ gradθ (a x) (z x) (θ x + θHat x)` under the local Lipschitz and continuity clauses of
`AssumptionU2`. -/
theorem memLp_gradθ_of_assumptionU2 {U : H → H → H → ℝ} {M ℓ₀ ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    {gradθ : H → H → H → H} (hℓ₀ : 0 ≤ ℓ₀) (hℓa : 0 ≤ ℓ_a) (hℓz : 0 ≤ ℓ_z)
    (hlip : ∀ M' : ℝ, 0 ≤ M' →
      ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
        ∀ θ₁ ∈ boundedActionBall M', ∀ θ₂ ∈ boundedActionBall M',
          |U a z θ₁ - U a z θ₂| ≤ ℓ₀ * (1 + M') * ‖θ₁ - θ₂‖)
    (hder : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
      HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ)
    (hcont : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      Continuous (fun θ' ↦ gradθ a z θ'))
    (hlipa : ∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M,
      ∀ z ∈ boundedActionBall M, ∀ θ', ‖gradθ a₁ z θ' - gradθ a₂ z θ'‖ ≤ ℓ_a * ‖a₁ - a₂‖)
    (hlipz : ∀ a ∈ boundedActionBall M, ∀ z₁ ∈ boundedActionBall M,
      ∀ z₂ ∈ boundedActionBall M, ∀ θ', ‖gradθ a z₁ θ' - gradθ a z₂ θ'‖ ≤ ℓ_z * ‖z₁ - z₂‖)
    {a z : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (θ θHat : Lp H 2 (volume : Measure unitInterval)) :
    MemLp (fun x : unitInterval ↦ gradθ (a x) (z x) (θ x + θHat x)) 2 volume := by
  have hgc := continuous_gradθ_clamped hM hℓa hℓz hcont hlipa hlipz
  have hmeas_clamped : AEStronglyMeasurable
      (fun x : unitInterval ↦ gradθ (clampBall M (a x)) (clampBall M (z x)) (θ x + θHat x))
      volume :=
    hgc.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable a).prodMk ((Lp.aestronglyMeasurable z).prodMk
        ((Lp.aestronglyMeasurable θ).add (Lp.aestronglyMeasurable θHat))))
  have hmeas : AEStronglyMeasurable
      (fun x : unitInterval ↦ gradθ (a x) (z x) (θ x + θHat x)) volume := by
    refine hmeas_clamped.congr ?_
    filter_upwards [ha, hz] with x hax hzx
    rw [clampBall_eq_self hM hax, clampBall_eq_self hM hzx]
  have hdom : MemLp (fun x : unitInterval ↦ ℓ₀ * (2 + ‖θ x‖ + ‖θHat x‖)) 2 volume :=
    (((memLp_const (2 : ℝ)).add (Lp.memLp θ).norm).add (Lp.memLp θHat).norm).const_mul ℓ₀
  refine hdom.mono' hmeas ?_
  filter_upwards [ha, hz] with x hax hzx
  have hng := norm_gradθ_le_of_local_lip hℓ₀ hlip hder hax hzx (θ x + θHat x)
  have htri : ‖θ x + θHat x‖ ≤ ‖θ x‖ + ‖θHat x‖ := norm_add_le _ _
  nlinarith

/-- Gâteaux differentiability of the integral objective functional `interventionObjDiff U θ a z`
proved via Dominated Convergence (`eq:DCT`–`eq:gateaux2`). -/
theorem hasGateauxDerivAt_interventionObjDiff {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z)
    {gradθ : H → H → H → H}
    (hder : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M, ∀ θ,
      HasGateauxDerivAt (fun θ' ↦ U a z θ') (innerSL ℝ (gradθ a z θ)) θ)
    (hcont : ∀ a ∈ boundedActionBall M, ∀ z ∈ boundedActionBall M,
      Continuous (fun θ' ↦ gradθ a z θ'))
    (hlipa : ∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M,
      ∀ z ∈ boundedActionBall M, ∀ θ', ‖gradθ a₁ z θ' - gradθ a₂ z θ'‖ ≤ ℓ_a * ‖a₁ - a₂‖)
    (hlipz : ∀ a ∈ boundedActionBall M, ∀ z₁ ∈ boundedActionBall M,
      ∀ z₂ ∈ boundedActionBall M, ∀ θ', ‖gradθ a z₁ θ' - gradθ a z₂ θ'‖ ≤ ℓ_z * ‖z₁ - z₂‖)
    {a z : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (θ θHat : Lp H 2 (volume : Measure unitInterval)) :
    let hmem := memLp_gradθ_of_assumptionU2 hM
      ((assumptionU2_iff _ _ _ _ _ _ _ _ _ _).mp hU2).2.1
      ((assumptionU2_iff _ _ _ _ _ _ _ _ _ _).mp hU2).2.2.2.2.1
      ((assumptionU2_iff _ _ _ _ _ _ _ _ _ _).mp hU2).2.2.2.2.2.1
      ((assumptionU2_iff _ _ _ _ _ _ _ _ _ _).mp hU2).2.2.1
      hder hcont hlipa hlipz ha hz θ θHat
    HasGateauxDerivAt (interventionObjDiff U θ a z) (innerSL ℝ (hmem.toLp _)) θHat := by
  intro hmem
  rcases (assumptionU2_iff U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z).mp hU2 with
    ⟨_, hℓ₀, hlip, _, _, _, _, _⟩
  rw [hasGateauxDerivAt_iff]
  intro ξ
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  set gLp : Lp H 2 (volume : Measure unitInterval) := hmem.toLp _
  have hinner_eq : (innerSL ℝ gLp) ξ =
      ∫ x : unitInterval, ⟪gradθ (a x) (z x) (θ x + θHat x), ξ x⟫_ℝ ∂volume := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  rw [hinner_eq]
  let F : ℝ → unitInterval → ℝ := fun t x ↦
    t⁻¹ * (U (a x) (z x) (θ x + θHat x + t • ξ x) - U (a x) (z x) (θ x + θHat x))
  let bound : unitInterval → ℝ := fun x ↦ ℓ₀ * (1 + ‖θ x‖ + ‖θHat x‖ + ‖ξ x‖) * ‖ξ x‖
  have hbound_int : Integrable bound volume := by
    have h1 : MemLp (fun x : unitInterval ↦ ℓ₀ * (1 + ‖θ x‖ + ‖θHat x‖ + ‖ξ x‖)) 2 volume :=
      ((((memLp_const (1 : ℝ)).add (Lp.memLp θ).norm).add (Lp.memLp θHat).norm).add
        (Lp.memLp ξ).norm).const_mul ℓ₀
    exact h1.integrable_mul (Lp.memLp ξ).norm
  have hslope_eq : (fun t : ℝ ↦
      t⁻¹ • (interventionObjDiff U θ a z (θHat + t • ξ) - interventionObjDiff U θ a z θHat))
      =ᶠ[𝓝[≠] (0 : ℝ)] fun t : ℝ ↦ ∫ x : unitInterval, F t x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [interventionObjDiff_def, interventionObjDiff_def, smul_eq_mul,
      ← integral_sub
        (integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ (θHat + t • ξ))
        (integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ θHat),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add θHat (t • ξ), Lp.coeFn_smul t ξ] with x hadd hsmul
    dsimp only [F]
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, add_assoc]
    ring
  refine (tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_).congr'
    hslope_eq.symm
  · filter_upwards [self_mem_nhdsWithin] with t _
    have hint_t : Integrable (fun x : unitInterval ↦
        U (a x) (z x) ((θ + θHat) x + (t • ξ) x) - U (a x) (z x) ((θ + θHat) x)) volume :=
      integrable_utility_diff_of_assumptionU2 hM hU2 ha hz (θ + θHat) (t • ξ)
    have hcongr : (fun x : unitInterval ↦ t⁻¹ *
        (U (a x) (z x) ((θ + θHat) x + (t • ξ) x) - U (a x) (z x) ((θ + θHat) x)))
        =ᵐ[volume] F t := by
      filter_upwards [Lp.coeFn_add θ θHat, Lp.coeFn_smul t ξ] with x h1 h2
      dsimp only [F]; rw [h1, Pi.add_apply, h2, Pi.smul_apply]
    exact (hint_t.const_mul t⁻¹).aestronglyMeasurable.congr hcongr
  · have hnhds : ({(0 : ℝ)}ᶜ ∩ Metric.ball (0 : ℝ) 1) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hnhds] with t ht
    have ht0 : t ≠ 0 := ht.1
    have htabs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht.2
    filter_upwards [ha, hz] with x hax hzx
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    set M' : ℝ := ‖θ x‖ + ‖θHat x‖ + ‖ξ x‖
    have hM' : 0 ≤ M' := by positivity
    have h1 : θ x + θHat x + t • ξ x ∈ boundedActionBall M' := by
      rw [mem_boundedActionBall_iff]
      calc ‖θ x + θHat x + t • ξ x‖ ≤ ‖θ x + θHat x‖ + ‖t • ξ x‖ := norm_add_le _ _
        _ ≤ (‖θ x‖ + ‖θHat x‖) + |t| * ‖ξ x‖ := by
            rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_add_le _ _
        _ ≤ (‖θ x‖ + ‖θHat x‖) + 1 * ‖ξ x‖ := by
            gcongr
        _ = M' := by dsimp only [M']; ring
    have h2 : θ x + θHat x ∈ boundedActionBall M' := by
      rw [mem_boundedActionBall_iff]
      calc ‖θ x + θHat x‖ ≤ ‖θ x‖ + ‖θHat x‖ := norm_add_le _ _
        _ ≤ M' := by dsimp only [M']; linarith [norm_nonneg (ξ x)]
    have hlip_t := hlip M' hM' (a x) hax (z x) hzx (θ x + θHat x + t • ξ x) h1 (θ x + θHat x) h2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip_t
    calc |t|⁻¹ * |U (a x) (z x) (θ x + θHat x + t • ξ x) - U (a x) (z x) (θ x + θHat x)|
        ≤ |t|⁻¹ * (ℓ₀ * (1 + M') * (|t| * ‖ξ x‖)) :=
          mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.mpr (abs_nonneg t))
      _ = ℓ₀ * (1 + ‖θ x‖ + ‖θHat x‖ + ‖ξ x‖) * ‖ξ x‖ := by
          have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht0
          dsimp only [M']
          field_simp [habs_ne]
          ring
  · filter_upwards [ha, hz] with x hax hzx
    have hline := hasLineDerivAt_iff_tendsto_slope_zero.mp
      ((hasGateauxDerivAt_iff.mp (hder (a x) hax (z x) hzx (θ x + θHat x))) (ξ x))
    simpa only [F, smul_eq_mul, innerSL_apply_apply] using hline

private theorem continuous_interventionObjDiff {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z)
    {a z : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    Continuous (interventionObjDiff U θ a z) := by
  rcases (assumptionU2_iff U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z).mp hU2 with
    ⟨_, hℓ₀, hlip, _, _, _, _, _⟩
  rw [Metric.continuous_iff]
  intro θ₁ ε hε
  set K : ℝ := ℓ₀ * (1 + ‖θ‖ + 2 * ‖θ₁‖ + 1) + 1
  have hKpos : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hKpos), fun θ₂ hθ₂ ↦ ?_⟩
  have hdist1 : ‖θ₂ - θ₁‖ < 1 := (dist_eq_norm θ₂ θ₁).symm ▸ lt_of_lt_of_le hθ₂ (min_le_left _ _)
  have hdist2 : ‖θ₂ - θ₁‖ < ε / K :=
    (dist_eq_norm θ₂ θ₁).symm ▸ lt_of_lt_of_le hθ₂ (min_le_right _ _)
  have hθ₂_norm : ‖θ₂‖ ≤ ‖θ₁‖ + 1 := by
    have htri := norm_add_le (θ₂ - θ₁) θ₁
    rw [sub_add_cancel] at htri; linarith
  rw [Real.dist_eq, interventionObjDiff_def, interventionObjDiff_def,
    ← integral_sub
      (integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ θ₂)
      (integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ θ₁)]
  have hfun_eq : (fun x : unitInterval ↦
      (U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x)) -
        (U (a x) (z x) (θ x + θ₁ x) - U (a x) (z x) (θ x))) =
      fun x ↦ U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x + θ₁ x) := by
    ext x; ring
  rw [hfun_eq]
  let g : unitInterval → ℝ := fun x ↦ 1 + ‖θ x‖ + ‖θ₁ x‖ + ‖θ₂ x‖
  have hg_mem : MemLp g 2 (volume : Measure unitInterval) :=
    (((memLp_const (1 : ℝ)).add (Lp.memLp θ).norm).add (Lp.memLp θ₁).norm).add
      (Lp.memLp θ₂).norm
  have hg_norm : ‖hg_mem.toLp g‖ ≤ 1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖ := by
    let g1 : Lp ℝ 2 (volume : Measure unitInterval) :=
      Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
    let gθ : Lp ℝ 2 (volume : Measure unitInterval) := (Lp.memLp θ).norm.toLp _
    let gθ₁ : Lp ℝ 2 (volume : Measure unitInterval) := (Lp.memLp θ₁).norm.toLp _
    let gθ₂ : Lp ℝ 2 (volume : Measure unitInterval) := (Lp.memLp θ₂).norm.toLp _
    have hge : hg_mem.toLp g = g1 + gθ + gθ₁ + gθ₂ := by
      apply Lp.ext
      filter_upwards [hg_mem.coeFn_toLp, Lp.coeFn_add (g1 + gθ + gθ₁) gθ₂,
        Lp.coeFn_add (g1 + gθ) gθ₁, Lp.coeFn_add g1 gθ,
        Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ),
        (Lp.memLp θ).norm.coeFn_toLp, (Lp.memLp θ₁).norm.coeFn_toLp,
        (Lp.memLp θ₂).norm.coeFn_toLp] with x hx h1 h2 h3 hc ht ht1 ht2
      rw [hx, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, hc, Function.const_apply,
        ht, ht1, ht2]
    have hg1_n : ‖g1‖ = 1 := by
      rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real]
    have hnorm_lp : ∀ f : Lp H 2 (volume : Measure unitInterval),
        ‖(Lp.memLp f).norm.toLp _‖ = ‖f‖ := fun f ↦ by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (f : unitInterval →
        H) (Lp.aestronglyMeasurable f)]
    rw [hge]
    calc ‖g1 + gθ + gθ₁ + gθ₂‖ ≤ ‖g1 + gθ + gθ₁‖ + ‖gθ₂‖ := norm_add_le _ _
      _ ≤ ‖g1 + gθ‖ + ‖gθ₁‖ + ‖gθ₂‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖g1‖ + ‖gθ‖ + ‖gθ₁‖ + ‖gθ₂‖ := by gcongr; exact norm_add_le _ _
      _ = 1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖ := by rw [hg1_n, hnorm_lp θ, hnorm_lp θ₁, hnorm_lp θ₂]
  have hprod_int : Integrable (fun x : unitInterval ↦ ℓ₀ * g x * ‖(θ₂ - θ₁) x‖) volume :=
    (hg_mem.const_mul ℓ₀).integrable_mul (Lp.memLp (θ₂ - θ₁)).norm
  have hcs : ∫ x : unitInterval, g x * ‖(θ₂ - θ₁) x‖ ∂volume ≤ ‖hg_mem.toLp g‖ * ‖θ₂ - θ₁‖ := by
    have hinner : ∫ x : unitInterval, g x * ‖(θ₂ - θ₁) x‖ ∂volume =
        ⟪hg_mem.toLp g, (Lp.memLp (θ₂ - θ₁)).norm.toLp (fun x ↦ ‖(θ₂ - θ₁) x‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp, (Lp.memLp (θ₂ - θ₁)).norm.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    have hnorm_n : ‖(Lp.memLp (θ₂ - θ₁)).norm.toLp (fun x ↦ ‖(θ₂ - θ₁) x‖)‖ = ‖θ₂ - θ₁‖ := by
      rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_norm ((θ₂ - θ₁ : Lp H 2 volume) : unitInterval → H) (Lp.aestronglyMeasurable _)]
    rw [hinner, ← hnorm_n]
    exact real_inner_le_norm _ _
  have habs_le : |∫ x : unitInterval,
      (U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x + θ₁ x)) ∂volume| ≤
      ℓ₀ * (1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖) * ‖θ₂ - θ₁‖ := by
    have hint_abs : Integrable (fun x : unitInterval ↦
        |U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x + θ₁ x)|) volume := by
      refine (((integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ θ₂).sub
        (integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ θ₁)).norm).congr
        (.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs]
      congr 1; ring
    calc |∫ x : unitInterval, (U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x + θ₁ x)) ∂volume|
        ≤ ∫ x : unitInterval, |U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x + θ₁ x)| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : unitInterval, ℓ₀ * g x * ‖(θ₂ - θ₁) x‖ ∂volume := by
          refine integral_mono_ae hint_abs hprod_int ?_
          filter_upwards [ha, hz, Lp.coeFn_sub θ₂ θ₁] with x hax hzx hsub
          set M' : ℝ := ‖θ x‖ + ‖θ₁ x‖ + ‖θ₂ x‖
          have h1 : θ x + θ₂ x ∈ boundedActionBall M' := by
            rw [mem_boundedActionBall_iff]
            have htri := norm_add_le (θ x) (θ₂ x)
            dsimp only [M']; linarith [norm_nonneg (θ₁ x)]
          have h2 : θ x + θ₁ x ∈ boundedActionBall M' := by
            rw [mem_boundedActionBall_iff]
            have htri := norm_add_le (θ x) (θ₁ x)
            dsimp only [M']; linarith [norm_nonneg (θ₂ x)]
          have hl := hlip M' (by positivity) (a x) hax (z x) hzx (θ x + θ₂ x) h1 (θ x + θ₁ x) h2
          rw [show (θ x + θ₂ x) - (θ x + θ₁ x) = (θ₂ - θ₁) x by
            rw [hsub, Pi.sub_apply]; abel] at hl
          dsimp only [g, M'] at hl ⊢; linarith
      _ = ℓ₀ * ∫ x : unitInterval, g x * ‖(θ₂ - θ₁) x‖ ∂volume := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x ↦ by ring)
      _ ≤ ℓ₀ * (‖hg_mem.toLp g‖ * ‖θ₂ - θ₁‖) := mul_le_mul_of_nonneg_left hcs hℓ₀
      _ ≤ ℓ₀ * ((1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖) * ‖θ₂ - θ₁‖) := by gcongr
      _ = ℓ₀ * (1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖) * ‖θ₂ - θ₁‖ := by ring
  have hsum_le : 1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖ ≤ 1 + ‖θ‖ + 2 * ‖θ₁‖ + 1 := by linarith
  calc |∫ x : unitInterval, (U (a x) (z x) (θ x + θ₂ x) - U (a x) (z x) (θ x + θ₁ x)) ∂volume|
      ≤ ℓ₀ * (1 + ‖θ‖ + ‖θ₁‖ + ‖θ₂‖) * ‖θ₂ - θ₁‖ := habs_le
    _ ≤ ℓ₀ * (1 + ‖θ‖ + 2 * ‖θ₁‖ + 1) * ‖θ₂ - θ₁‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hℓ₀) (norm_nonneg _)
    _ ≤ K * ‖θ₂ - θ₁‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist2 hKpos
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

private theorem strongConcaveOn_interventionObjDiff {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z)
    {a z : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    StrongConcaveOn Set.univ β_U (interventionObjDiff U θ a z) := by
  rcases (assumptionU2_iff U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z).mp hU2 with
    ⟨_, hℓ₀, hlip, _, hℓa, hℓz, ⟨gradθ, hconc, hder, hcont, hlipa, hlipz⟩, _⟩
  let g : Lp H 2 (volume : Measure unitInterval) → Lp H 2 (volume : Measure unitInterval) :=
    fun θHat ↦ (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
      ha hz θ θHat).toLp _
  have hg_der : ∀ θHat ∈ (Set.univ : Set (Lp H 2 (volume : Measure unitInterval))),
      HasGateauxDerivAt (interventionObjDiff U θ a z) (innerSL ℝ (g θHat)) θHat := fun θHat _ ↦
    hasGateauxDerivAt_interventionObjDiff hM hU2 hder hcont hlipa hlipz ha hz θ θHat
  rw [GameTheory.strongConcaveOn_iff_isStronglyMonotone_neg_gateauxGrad convex_univ hg_der,
    GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro θ₁ _ θ₂ _
  have hinner : ⟪-g θ₁ - -g θ₂, θ₁ - θ₂⟫_ℝ =
      ∫ x : unitInterval,
        ⟪-gradθ (a x) (z x) (θ x + θ₁ x) - -gradθ (a x) (z x) (θ x + θ₂ x),
          θ₁ x - θ₂ x⟫_ℝ ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (-g θ₁) (-g θ₂), Lp.coeFn_neg (g θ₁), Lp.coeFn_neg (g θ₂),
      (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
        ha hz θ θ₁).coeFn_toLp,
      (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
        ha hz θ θ₂).coeFn_toLp,
      Lp.coeFn_sub θ₁ θ₂] with x hsub hneg1 hneg2 hg1 hg2 hθsub
    rw [hsub, Pi.sub_apply, hneg1, hneg2, Pi.neg_apply, Pi.neg_apply, hg1, hg2, hθsub,
      Pi.sub_apply]
  have hnorm_sq : β_U * ‖θ₁ - θ₂‖ ^ 2 =
      ∫ x : unitInterval, β_U * ‖θ₁ x - θ₂ x‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub θ₁ θ₂] with x hsub
    rw [hsub, Pi.sub_apply, real_inner_self_eq_norm_sq]
  rw [hinner, hnorm_sq]
  have hint_lhs : Integrable (fun x : unitInterval ↦
      β_U * ‖θ₁ x - θ₂ x‖ ^ 2) volume := by
    have hsq : Integrable (fun x : unitInterval ↦ ‖(θ₁ - θ₂) x‖ ^ 2) volume :=
      ((Lp.memLp (θ₁ - θ₂)).norm.integrable_mul (Lp.memLp (θ₁ - θ₂)).norm).congr
        (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    refine (hsq.const_mul β_U).congr ?_
    filter_upwards [Lp.coeFn_sub θ₁ θ₂] with x hsub
    rw [hsub, Pi.sub_apply]
  have hint_rhs : Integrable (fun x : unitInterval ↦
      ⟪-gradθ (a x) (z x) (θ x + θ₁ x) - -gradθ (a x) (z x) (θ x + θ₂ x),
        θ₁ x - θ₂ x⟫_ℝ) volume := by
    refine (L2.integrable_inner (-g θ₁ - -g θ₂) (θ₁ - θ₂)).congr ?_
    filter_upwards [Lp.coeFn_sub (-g θ₁) (-g θ₂), Lp.coeFn_neg (g θ₁), Lp.coeFn_neg (g θ₂),
      (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
        ha hz θ θ₁).coeFn_toLp,
      (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
        ha hz θ θ₂).coeFn_toLp,
      Lp.coeFn_sub θ₁ θ₂] with x hsub hneg1 hneg2 hg1 hg2 hθsub
    rw [hsub, Pi.sub_apply, hneg1, hneg2, Pi.neg_apply, Pi.neg_apply, hg1, hg2, hθsub,
      Pi.sub_apply]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [ha, hz] with x hax hzx
  have hmono := GameTheory.isStronglyMonotone_neg_gateauxGrad_of_strongConcaveOn convex_univ
    (hconc (a x) hax (z x) hzx) (fun θ' _ ↦ hder (a x) hax (z x) hzx θ')
  have hpt := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hmono)
    (θ x + θ₁ x) (mem_univ _) (θ x + θ₂ x) (mem_univ _)
  have hsub : (θ x + θ₁ x) - (θ x + θ₂ x) = θ₁ x - θ₂ x := by abel
  rwa [hsub] at hpt

/-- Existence and uniqueness of the central planner's best-response intervention for a fixed
action-aggregate pair `(a, z)` taking values a.e. in `boundedActionBall M`. -/
theorem existsUnique_interventionBestResp [CompleteSpace H] {U : H → H → H → ℝ}
    {W : GraphonSpace} {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z) (C_B : ℝ)
    (θ a z : Lp H 2 (volume : Measure unitInterval))
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M) :
    ∃! θBar : Lp H 2 (volume : Measure unitInterval),
      θBar ∈ Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B) ∧
      IsMaxOn (interventionObjDiff U θ a z)
        (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B)) θBar := by
  have hβ : 0 < β_U := ((assumptionU2_iff _ _ _ _ _ _ _ _ _ _).mp hU2).2.2.2.1
  have hCne : (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval))
      (Real.sqrt C_B)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg C_B)⟩
  have hsc : StrongConcaveOn
      (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B))
      β_U (interventionObjDiff U θ a z) := by
    rw [strongConcaveOn_iff_convex]
    exact (strongConcaveOn_iff_convex.mp
      (strongConcaveOn_interventionObjDiff hM hU2 ha hz θ)).subset
      (subset_univ _) (convex_closedBall _ _)
  exact Optimization.existsUnique_isMaxOn_of_strongConcaveOn hCne Metric.isClosed_closedBall
    (continuous_interventionObjDiff hM hU2 ha hz θ).continuousOn hsc hβ

/-- Central planner's fixed-action best-response operator $\boldsymbol{T}_z(a)$ (`eq:Tz`),
maximizing the intervention welfare objective over the budget ball of radius $\sqrt{C_B}$. -/
def interventionBestResp [CompleteSpace H] {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z) (C_B : ℝ)
    (θ a z : Lp H 2 (volume : Measure unitInterval))
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M) :
    Lp H 2 (volume : Measure unitInterval) :=
  (existsUnique_interventionBestResp hM hU2 C_B θ a z ha hz).choose

/-- `interventionBestResp` lies in the budget ball of radius $\sqrt{C_B}$ and maximizes
`interventionObjDiff U θ a z` on that ball. -/
theorem interventionBestResp_spec [CompleteSpace H] {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z) (C_B : ℝ)
    (θ a z : Lp H 2 (volume : Measure unitInterval))
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M) :
    interventionBestResp hM hU2 C_B θ a z ha hz ∈
        Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B) ∧
      IsMaxOn (interventionObjDiff U θ a z)
        (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B))
        (interventionBestResp hM hU2 C_B θ a z ha hz) :=
  (existsUnique_interventionBestResp hM hU2 C_B θ a z ha hz).choose_spec.1

/-- Uniqueness characterization of `interventionBestResp`. -/
theorem eq_interventionBestResp_of_isMaxOn [CompleteSpace H] {U : H → H → H → ℝ}
    {W : GraphonSpace} {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z) {C_B : ℝ}
    {θ a z θBar : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (hmem : θBar ∈ Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B))
    (hmax : IsMaxOn (interventionObjDiff U θ a z)
      (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B)) θBar) :
    θBar = interventionBestResp hM hU2 C_B θ a z ha hz :=
  (existsUnique_interventionBestResp hM hU2 C_B θ a z ha hz).choose_spec.2 θBar ⟨hmem, hmax⟩

/-- Whenever the baseline utility `x ↦ U (a x) (z x) (θ x)` is integrable, `interventionBestResp`
maximizes the unshifted integral functional `θHat ↦ ∫ x, U (a x) (z x) (θ x + θHat x) ∂volume`
over the budget ball `closedBall 0 (Real.sqrt C_B)`. -/
theorem interventionBestResp_isMaxOn_integral [CompleteSpace H] {U : H → H → H → ℝ}
    {W : GraphonSpace} {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z) (C_B : ℝ)
    (θ a z : Lp H 2 (volume : Measure unitInterval))
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M)
    (hbase : Integrable (fun x : unitInterval ↦ U (a x) (z x) (θ x)) volume) :
    IsMaxOn (fun θHat : Lp H 2 (volume : Measure unitInterval) ↦
        ∫ x : unitInterval, U (a x) (z x) (θ x + θHat x) ∂volume)
      (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B))
      (interventionBestResp hM hU2 C_B θ a z ha hz) := by
  have hshift : ∀ θHat : Lp H 2 (volume : Measure unitInterval),
      ∫ x : unitInterval, U (a x) (z x) (θ x + θHat x) ∂volume =
        interventionObjDiff U θ a z θHat + ∫ x : unitInterval, U (a x) (z x) (θ x) ∂volume := by
    intro θHat
    rw [interventionObjDiff_def, ← integral_add
      (integrable_utility_diff_of_assumptionU2 hM hU2 ha hz θ θHat) hbase]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  intro θHat hθHat
  change (∫ x : unitInterval, U (a x) (z x) (θ x + θHat x) ∂volume) ≤
    ∫ x : unitInterval,
      U (a x) (z x) (θ x + interventionBestResp hM hU2 C_B θ a z ha hz x) ∂volume
  rw [hshift θHat, hshift (interventionBestResp hM hU2 C_B θ a z ha hz)]
  have hmax : interventionObjDiff U θ a z θHat ≤
      interventionObjDiff U θ a z (interventionBestResp hM hU2 C_B θ a z ha hz) :=
    (interventionBestResp_spec hM hU2 C_B θ a z ha hz).2 hθHat
  linarith

private theorem norm_lp_le_of_ae_norm_le_linear' {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : Lp E 2 (volume : Measure unitInterval)}
    {g₁ g₂ : Lp F 2 (volume : Measure unitInterval)} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hae : ∀ᵐ x ∂(volume : Measure unitInterval), ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) :
    ‖f‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
  let μ : Measure unitInterval := volume
  let h₁ : Lp ℝ 2 μ := c₁ • (Lp.memLp g₁).norm.toLp _
  let h₂ : Lp ℝ 2 μ := c₂ • (Lp.memLp g₂).norm.toLp _
  have hle : eLpNorm (f : unitInterval → E) 2 μ ≤ eLpNorm ((h₁ + h₂ : Lp ℝ 2 μ) : unitInterval →
    ℝ) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_
    filter_upwards [hae, Lp.coeFn_add h₁ h₂, Lp.coeFn_smul c₁ ((Lp.memLp g₁).norm.toLp _),
      Lp.coeFn_smul c₂ ((Lp.memLp g₂).norm.toLp _), (Lp.memLp g₁).norm.coeFn_toLp,
      (Lp.memLp g₂).norm.coeFn_toLp] with x hx hadd hs1 hs2 hn1 hn2
    rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hn1, hn2, Real.norm_of_nonneg (add_nonneg (mul_nonneg hc₁ (norm_nonneg _))
        (mul_nonneg hc₂ (norm_nonneg _)))]
    exact hx
  have hf_le : ‖f‖ ≤ ‖h₁ + h₂‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (h₁ + h₂)) hle
  have hh₁ : ‖h₁‖ = c₁ * ‖g₁‖ := by
    dsimp only [h₁]
    rw [norm_smul, Real.norm_of_nonneg hc₁, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (g₁ : unitInterval → F) (Lp.aestronglyMeasurable g₁)]
  have hh₂ : ‖h₂‖ = c₂ * ‖g₂‖ := by
    dsimp only [h₂]
    rw [norm_smul, Real.norm_of_nonneg hc₂, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (g₂ : unitInterval → F) (Lp.aestronglyMeasurable g₂)]
  calc ‖f‖ ≤ ‖h₁ + h₂‖ := hf_le
    _ ≤ ‖h₁‖ + ‖h₂‖ := norm_add_le h₁ h₂
    _ = c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by rw [hh₁, hh₂]

/-- **Lemma 6.1 (`lemma:C_z`)**: joint Lipschitz sensitivity of the central planner's
fixed-action best-response operator `interventionBestResp` with respect to `(a, z)` in $L^2$. -/
theorem lemma_C_z [CompleteSpace H] {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (hM : 0 ≤ M)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z) (C_B : ℝ)
    (θ a₁ a₂ z₁ z₂ : Lp H 2 (volume : Measure unitInterval))
    (ha₁ : ∀ᵐ x ∂(volume : Measure unitInterval), a₁ x ∈ boundedActionBall M)
    (ha₂ : ∀ᵐ x ∂(volume : Measure unitInterval), a₂ x ∈ boundedActionBall M)
    (hz₁ : ∀ᵐ x ∂(volume : Measure unitInterval), z₁ x ∈ boundedActionBall M)
    (hz₂ : ∀ᵐ x ∂(volume : Measure unitInterval), z₂ x ∈ boundedActionBall M) :
    ‖interventionBestResp hM hU2 C_B θ a₁ z₁ ha₁ hz₁ -
        interventionBestResp hM hU2 C_B θ a₂ z₂ ha₂ hz₂‖ ≤
      β_U⁻¹ * (ℓ_a * ‖a₁ - a₂‖ + ℓ_z * ‖z₁ - z₂‖) := by
  rcases (assumptionU2_iff U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z).mp hU2 with
    ⟨_, hℓ₀, hlip, hβ, hℓa, hℓz, ⟨gradθ, _, hder, hcont, hlipa, hlipz⟩, _⟩
  set C : Set (Lp H 2 (volume : Measure unitInterval)) :=
    Metric.closedBall 0 (Real.sqrt C_B)
  set u₁ := interventionBestResp hM hU2 C_B θ a₁ z₁ ha₁ hz₁
  set u₂ := interventionBestResp hM hU2 C_B θ a₂ z₂ ha₂ hz₂
  have hspec₁ := interventionBestResp_spec hM hU2 C_B θ a₁ z₁ ha₁ hz₁
  have hspec₂ := interventionBestResp_spec hM hU2 C_B θ a₂ z₂ ha₂ hz₂
  let g₁ : Lp H 2 (volume : Measure unitInterval) → Lp H 2 (volume : Measure unitInterval) :=
    fun θHat ↦ (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
      ha₁ hz₁ θ θHat).toLp _
  let g₂ : Lp H 2 (volume : Measure unitInterval) → Lp H 2 (volume : Measure unitInterval) :=
    fun θHat ↦ (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
      ha₂ hz₂ θ θHat).toLp _
  have hsc₁ : StrongConcaveOn C β_U (interventionObjDiff U θ a₁ z₁) := by
    rw [strongConcaveOn_iff_convex]
    exact (strongConcaveOn_iff_convex.mp
      (strongConcaveOn_interventionObjDiff hM hU2 ha₁ hz₁ θ)).subset
      (subset_univ C) (convex_closedBall _ _)
  have hsens := GameTheory.norm_sub_le_of_isMaxOn_strongConcaveOn_gateaux
    (g₁ := g₁) (g₂ := g₂) (convex_closedBall _ _) hβ hsc₁
    (fun θHat _ ↦ hasGateauxDerivAt_interventionObjDiff hM hU2 hder hcont hlipa hlipz
      ha₁ hz₁ θ θHat)
    (hasGateauxDerivAt_interventionObjDiff hM hU2 hder hcont hlipa hlipz ha₂ hz₂ θ u₂)
    hspec₁.1 hspec₂.1 hspec₁.2 hspec₂.2
  rw [one_div] at hsens
  have hgrad_le : ‖g₁ u₂ - g₂ u₂‖ ≤ ℓ_a * ‖a₁ - a₂‖ + ℓ_z * ‖z₁ - z₂‖ := by
    refine norm_lp_le_of_ae_norm_le_linear' hℓa hℓz ?_
    filter_upwards [Lp.coeFn_sub (g₁ u₂) (g₂ u₂),
      (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
        ha₁ hz₁ θ u₂).coeFn_toLp,
      (memLp_gradθ_of_assumptionU2 hM hℓ₀ hℓa hℓz hlip hder hcont hlipa hlipz
        ha₂ hz₂ θ u₂).coeFn_toLp,
      ha₁, ha₂, hz₁, hz₂, Lp.coeFn_sub a₁ a₂, Lp.coeFn_sub z₁ z₂]
      with x hsub hg1 hg2 hax1 hax2 hzx1 hzx2 ha_sub hz_sub
    rw [hsub, Pi.sub_apply, hg1, hg2, ha_sub, hz_sub, Pi.sub_apply, Pi.sub_apply]
    calc ‖gradθ (a₁ x) (z₁ x) (θ x + u₂ x) - gradθ (a₂ x) (z₂ x) (θ x + u₂ x)‖
        = ‖(gradθ (a₁ x) (z₁ x) (θ x + u₂ x) - gradθ (a₂ x) (z₁ x) (θ x + u₂ x)) +
            (gradθ (a₂ x) (z₁ x) (θ x + u₂ x) - gradθ (a₂ x) (z₂ x) (θ x + u₂ x))‖ := by
          congr 1; abel
      _ ≤ ‖gradθ (a₁ x) (z₁ x) (θ x + u₂ x) - gradθ (a₂ x) (z₁ x) (θ x + u₂ x)‖ +
            ‖gradθ (a₂ x) (z₁ x) (θ x + u₂ x) - gradθ (a₂ x) (z₂ x) (θ x + u₂ x)‖ :=
          norm_add_le _ _
      _ ≤ ℓ_a * ‖a₁ x - a₂ x‖ + ℓ_z * ‖z₁ x - z₂ x‖ :=
          add_le_add (hlipa _ hax1 _ hax2 _ hzx1 _) (hlipz _ hax2 _ hzx1 _ hzx2 _)
  exact hsens.trans (mul_le_mul_of_nonneg_left hgrad_le (inv_nonneg.mpr hβ.le))

omit [InnerProductSpace ℝ H] in
private theorem isClosed_admissibleGraphonProfiles_const {S₀ : Set H} (hScl : IsClosed S₀) :
    IsClosed (admissibleGraphonProfiles (fun _ : unitInterval ↦ S₀)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u a hu htend
  rw [mem_admissibleGraphonProfiles_iff]
  have hmeas : TendstoInMeasure (volume : Measure unitInterval) (fun n x ↦ u n x) atTop
      (fun x ↦ a x) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top ?_
    have hnorm : Tendsto (fun n ↦ ‖u n - a‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal ‖u n - a‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    refine hofReal.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u n - a))]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (u n) a)
  obtain ⟨ns, _, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure unitInterval), ∀ k, u (ns k) x ∈ S₀ :=
    ae_all_iff.mpr fun k ↦ (mem_admissibleGraphonProfiles_iff _ _).mp (hu (ns k))
  filter_upwards [hns_ae, hall] with x hx hmem
  exact hScl.mem_of_tendsto hx (Eventually.of_forall hmem)

/-- Simultaneous best-response fixed point established by the contraction argument in the proof of
Theorem 3.2 (`eq:P`–`eq:prod-norm`): when the contraction inequality in `AssumptionU2` is strict
(`< 1`), the product operator $\boldsymbol{P}(\hat\theta, a) =
(\boldsymbol{T}_{\boldsymbol{W} a}(a), \boldsymbol{N}(\hat\theta))$ on the product of the budget
ball and admissible action profiles is a strict contraction (`ContractingWith`) in the Hilbert
product norm and admits a unique simultaneous best-response fixed point $(\bar\theta, \bar a)$. -/
theorem existsUnique_simultaneous_intervention_fixedPoint [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {W : GraphonSpace}
    {M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z : ℝ} (C_B : ℝ)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M)
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    (hU2 : AssumptionU2 U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z)
    (hstrict : max ((ℓ_a + ℓ_z * graphonLargestEigenvalue W.toSymmKernel) / β_U)
      (ℓ_θ / (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)) < 1)
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    ∃! p : Lp H 2 (volume : Measure unitInterval) × Lp H 2 (volume : Measure unitInterval),
      p.1 ∈ Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B) ∧
      IsMaxOn (interventionObjDiff U θ p.2 (graphonActionOp W.toSymmKernel p.2))
        (Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B)) p.1 ∧
      IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ + p.1) W.toSymmKernel p.2 := by
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hAx' := (assumptionAx_iff (fun _ ↦ S₀) M).mp hAx
  have hM : 0 ≤ M := by
    obtain ⟨v, hv⟩ := hS0.1
    exact (norm_nonneg v).trans (mem_boundedActionBall_iff.mp (hAx' 0 hv))
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, hℓθ, _⟩
  rcases (assumptionU2_iff U W M α_U ℓ_U ℓ_θ ℓ₀ β_U ℓ_a ℓ_z).mp hU2 with
    ⟨_, _, _, hβ, hℓa, hℓz, _, _⟩
  have hlam_nn : 0 ≤ graphonLargestEigenvalue W.toSymmKernel := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
    exact norm_nonneg _
  have hne_fn : ∀ θHat : Lp H 2 (volume : Measure unitInterval),
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ + θHat) W.toSymmKernel aBar := fun θHat ↦
    (thm_ne_homogeneous hS0.1 hS0.2.2 hS0.2.1 hU (θ + θHat)).1 W hcontr
  let N : Lp H 2 (volume : Measure unitInterval) → Lp H 2 (volume : Measure unitInterval) :=
    fun θHat ↦ (hne_fn θHat).choose
  have hN_spec : ∀ θHat,
      IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ + θHat) W.toSymmKernel (N θHat) :=
    fun θHat ↦ (hne_fn θHat).choose_spec.1
  have hN_uniq : ∀ θHat a,
      IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ + θHat) W.toSymmKernel a → a = N θHat :=
    fun θHat a ha ↦ (hne_fn θHat).choose_spec.2 a ha
  have hN_mem : ∀ θHat, N θHat ∈ admissibleGraphonProfiles (fun _ ↦ S₀) := fun θHat ↦
    (mem_admissibleGraphonProfiles_iff _ _).mpr ((isGraphonNashEquilibrium_iff _ _ _ _ _).mp
      (hN_spec θHat)).1
  have ha_ball : ∀ {a : Lp H 2 (volume : Measure unitInterval)},
      a ∈ admissibleGraphonProfiles (fun _ ↦ S₀) →
      ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M := fun ha ↦ by
    filter_upwards [(mem_admissibleGraphonProfiles_iff _ _).mp ha] with x hx
    exact hAx' x hx
  let E := WithLp 2 (Lp H 2 (volume : Measure unitInterval) ×
    Lp H 2 (volume : Measure unitInterval))
  let D : Set E :=
    {p | p.ofLp.1 ∈ Metric.closedBall (0 : Lp H 2 (volume : Measure unitInterval)) (Real.sqrt C_B) ∧
      p.ofLp.2 ∈ admissibleGraphonProfiles (fun _ ↦ S₀)}
  have hD_closed : IsClosed D := by
    have hcont1 : Continuous (fun p : E ↦ p.ofLp.1) :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hcont2 : Continuous (fun p : E ↦ p.ofLp.2) :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
    exact (Metric.isClosed_closedBall.preimage hcont1).inter
      ((isClosed_admissibleGraphonProfiles_const hS0.2.2).preimage hcont2)
  have : CompleteSpace D := hD_closed.completeSpace_coe
  have : Nonempty D := ⟨⟨WithLp.toLp 2 (0, N 0),
    ⟨Metric.mem_closedBall_self (Real.sqrt_nonneg C_B), hN_mem 0⟩⟩⟩
  let P : D → D := fun p ↦
    ⟨WithLp.toLp 2
      (interventionBestResp hM hU2 C_B θ p.1.ofLp.2 (graphonActionOp W.toSymmKernel p.1.ofLp.2)
        (ha_ball p.2.2) (ae_mem_boundedActionBall_graphonActionOp W (ha_ball p.2.2)),
       N p.1.ofLp.1),
      ⟨(interventionBestResp_spec hM hU2 C_B θ p.1.ofLp.2
          (graphonActionOp W.toSymmKernel p.1.ofLp.2)
          (ha_ball p.2.2) (ae_mem_boundedActionBall_graphonActionOp W (ha_ball p.2.2))).1,
       hN_mem p.1.ofLp.1⟩⟩
  set c₁ : ℝ := (ℓ_a + ℓ_z * graphonLargestEigenvalue W.toSymmKernel) / β_U
  set c₂ : ℝ := ℓ_θ / (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)
  set Kreal : ℝ := max c₁ c₂
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (add_nonneg hℓa (mul_nonneg hℓz hlam_nn)) hβ.le
  have hc₂_nn : 0 ≤ c₂ := div_nonneg hℓθ (sub_pos.mpr hcontr).le
  have hK_nn : 0 ≤ Kreal := le_trans hc₁_nn (le_max_left c₁ c₂)
  let q : ℝ≥0 := Real.toNNReal Kreal
  have hq_lt : q < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hK_nn]
    exact hstrict
  have hP_lip : LipschitzWith q P := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p₁ p₂
    rw [Real.coe_toNNReal _ hK_nn]
    change dist (P p₁).1 (P p₂).1 ≤ Kreal * dist p₁.1 p₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hT_le : ‖(P p₁).1.ofLp.1 - (P p₂).1.ofLp.1‖ ≤ c₁ * ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖ := by
      have hcz := lemma_C_z hM hU2 C_B θ p₁.1.ofLp.2 p₂.1.ofLp.2
        (graphonActionOp W.toSymmKernel p₁.1.ofLp.2)
        (graphonActionOp W.toSymmKernel p₂.1.ofLp.2)
        (ha_ball p₁.2.2) (ha_ball p₂.2.2)
        (ae_mem_boundedActionBall_graphonActionOp W (ha_ball p₁.2.2))
        (ae_mem_boundedActionBall_graphonActionOp W (ha_ball p₂.2.2))
      have hW_le : ‖graphonActionOp W.toSymmKernel p₁.1.ofLp.2 -
          graphonActionOp W.toSymmKernel p₂.1.ofLp.2‖ ≤
          graphonLargestEigenvalue W.toSymmKernel * ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖ := by
        rw [graphonActionOp_def, ← map_sub, graphonLargestEigenvalue_def,
          kernelLargestEigenvalue_graphon_eq_norm]
        exact norm_kernelVectorL2CLM_apply_le W.toSymmKernel (p₁.1.ofLp.2 - p₂.1.ofLp.2)
      calc ‖(P p₁).1.ofLp.1 - (P p₂).1.ofLp.1‖
          ≤ β_U⁻¹ * (ℓ_a * ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖ +
              ℓ_z * (graphonLargestEigenvalue W.toSymmKernel * ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖)) :=
            hcz.trans (by gcongr)
        _ = c₁ * ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖ := by dsimp only [c₁]; field_simp [hβ.ne']
    have hN_le : ‖(P p₁).1.ofLp.2 - (P p₂).1.ofLp.2‖ ≤ c₂ * ‖p₁.1.ofLp.1 - p₂.1.ofLp.1‖ := by
      have hpc := prop_continuity (fun _ ↦ hS0.2.1) hU hAx hcontr
        (hN_spec p₁.1.ofLp.1) (hN_spec p₂.1.ofLp.1)
      rw [sub_self, kernelIntegralCLM_zero, norm_zero, mul_zero, zero_add,
        show (θ + p₁.1.ofLp.1) - (θ + p₂.1.ofLp.1) = p₁.1.ofLp.1 - p₂.1.ofLp.1 by abel] at hpc
      dsimp only [c₂]
      exact hpc.trans_eq (by ring)
    have hsq_lhs : ‖(P p₁).1 - (P p₂).1‖ ^ 2 =
        ‖(P p₁).1.ofLp.1 - (P p₂).1.ofLp.1‖ ^ 2 + ‖(P p₁).1.ofLp.2 - (P p₂).1.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hsq_rhs : ‖p₁.1 - p₂.1‖ ^ 2 =
        ‖p₁.1.ofLp.1 - p₂.1.ofLp.1‖ ^ 2 + ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hsq_le : ‖(P p₁).1 - (P p₂).1‖ ^ 2 ≤ (Kreal * ‖p₁.1 - p₂.1‖) ^ 2 := by
      rw [hsq_lhs, mul_pow, hsq_rhs]
      have h1sq : ‖(P p₁).1.ofLp.1 - (P p₂).1.ofLp.1‖ ^ 2 ≤
          Kreal ^ 2 * ‖p₁.1.ofLp.2 - p₂.1.ofLp.2‖ ^ 2 := by
        have hc : c₁ ≤ Kreal := le_max_left c₁ c₂
        have hle := hT_le.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow] at hpow
      have h2sq : ‖(P p₁).1.ofLp.2 - (P p₂).1.ofLp.2‖ ^ 2 ≤
          Kreal ^ 2 * ‖p₁.1.ofLp.1 - p₂.1.ofLp.1‖ ^ 2 := by
        have hc : c₂ ≤ Kreal := le_max_right c₁ c₂
        have hle := hN_le.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow] at hpow
      linarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg hK_nn (norm_nonneg _))
  have hcw : ContractingWith q P := ⟨hq_lt, hP_lip⟩
  let fp : D := ContractingWith.fixedPoint P hcw
  have hfp_eq : P fp = fp := (ContractingWith.fixedPoint_isFixedPt hcw).eq
  refine ⟨fp.1.ofLp, ⟨fp.2.1, ?_, ?_⟩, ?_⟩
  · have h1 : (P fp).1.ofLp.1 = fp.1.ofLp.1 := congrArg (fun d : D ↦ d.1.ofLp.1) hfp_eq
    rw [← h1]
    exact (interventionBestResp_spec hM hU2 C_B θ fp.1.ofLp.2
      (graphonActionOp W.toSymmKernel fp.1.ofLp.2) (ha_ball fp.2.2)
      (ae_mem_boundedActionBall_graphonActionOp W (ha_ball fp.2.2))).2
  · have h2 : N fp.1.ofLp.1 = fp.1.ofLp.2 := congrArg (fun d : D ↦ d.1.ofLp.2) hfp_eq
    rw [← h2]
    exact hN_spec fp.1.ofLp.1
  · rintro ⟨θ', a'⟩ ⟨hmem', hmax', hne'⟩
    have ha' : a' ∈ admissibleGraphonProfiles (fun _ ↦ S₀) :=
      (mem_admissibleGraphonProfiles_iff _ _).mpr
        ((isGraphonNashEquilibrium_iff _ _ _ _ _).mp hne').1
    have hT' : θ' = interventionBestResp hM hU2 C_B θ a' (graphonActionOp W.toSymmKernel a')
        (ha_ball ha') (ae_mem_boundedActionBall_graphonActionOp W (ha_ball ha')) :=
      eq_interventionBestResp_of_isMaxOn hM hU2 (ha_ball ha')
        (ae_mem_boundedActionBall_graphonActionOp W (ha_ball ha')) hmem' hmax'
    let d' : D := ⟨WithLp.toLp 2 (θ', a'), ⟨hmem', ha'⟩⟩
    have hd'_fix : P d' = d' := by
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · exact hT'.symm
      · exact (hN_uniq θ' a' hne').symm
    exact congrArg (fun d : D ↦ d.1.ofLp) (ContractingWith.fixedPoint_unique hcw hd'_fix)

end InterventionBestResponse

/-! ### 2. Lemma 6.2 (`lemma:U-Lipschitz`) and domain-restricted joint Lipschitz continuity -/

section UtilityLipschitz

variable {H : Type*} [NormedAddCommGroup H]

/-- Asymmetric domain-restricted joint Lipschitz continuity of `U` on
`boundedActionBall M_a × boundedActionBall M_z × H` with respect to the Euclidean product norm.
Used both for dense graphs (`M_a = M_z = M`) and for sparse rescaled simple graphs where actions
stay in `boundedActionBall M` while rescaled aggregates lie in `boundedActionBall (2 * M)`. -/
def IsJointlyLipschitzUtilityOnBalls (M_a M_z : ℝ) (U : H → H → H → ℝ) (L_U : ℝ) : Prop :=
  0 ≤ L_U ∧ ∀ a₁ ∈ boundedActionBall M_a, ∀ a₂ ∈ boundedActionBall M_a,
    ∀ z₁ ∈ boundedActionBall M_z, ∀ z₂ ∈ boundedActionBall M_z, ∀ θ₁ θ₂ : H,
      |U a₁ z₁ θ₁ - U a₂ z₂ θ₂| ≤
        L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2)

/-- Characterization of `IsJointlyLipschitzUtilityOnBalls`. -/
theorem isJointlyLipschitzUtilityOnBalls_iff (M_a M_z : ℝ) (U : H → H → H → ℝ) (L_U : ℝ) :
    IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U ↔
      0 ≤ L_U ∧ ∀ a₁ ∈ boundedActionBall M_a, ∀ a₂ ∈ boundedActionBall M_a,
        ∀ z₁ ∈ boundedActionBall M_z, ∀ z₂ ∈ boundedActionBall M_z, ∀ θ₁ θ₂ : H,
          |U a₁ z₁ θ₁ - U a₂ z₂ θ₂| ≤
            L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
  rfl

/-- Domain-restricted joint Lipschitz continuity of `U` on
`boundedActionBall M × boundedActionBall M × H` with respect to the Euclidean product norm. Unlike
the global `IsJointlyLipschitzUtility`, this predicate is jointly satisfiable with `AssumptionU` on
nontrivial Hilbert spaces. -/
def IsJointlyLipschitzUtilityOn (M : ℝ) (U : H → H → H → ℝ) (L_U : ℝ) : Prop :=
  IsJointlyLipschitzUtilityOnBalls M M U L_U

/-- Characterization of `IsJointlyLipschitzUtilityOn`. -/
theorem isJointlyLipschitzUtilityOn_iff (M : ℝ) (U : H → H → H → ℝ) (L_U : ℝ) :
    IsJointlyLipschitzUtilityOn M U L_U ↔
      0 ≤ L_U ∧ ∀ a₁ ∈ boundedActionBall M, ∀ a₂ ∈ boundedActionBall M,
        ∀ z₁ ∈ boundedActionBall M, ∀ z₂ ∈ boundedActionBall M, ∀ θ₁ θ₂ : H,
          |U a₁ z₁ θ₁ - U a₂ z₂ θ₂| ≤
            L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
  rfl

/-- `IsJointlyLipschitzUtilityOnBalls` is antitone in both ball radii. -/
theorem IsJointlyLipschitzUtilityOnBalls.mono {M_a M_a' M_z M_z' L_U : ℝ} {U : H → H → H → ℝ}
    (h : IsJointlyLipschitzUtilityOnBalls M_a' M_z' U L_U) (ha : M_a ≤ M_a') (hz : M_z ≤ M_z') :
    IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U := by
  rcases (isJointlyLipschitzUtilityOnBalls_iff _ _ _ _).mp h with ⟨hLU, hlip⟩
  refine (isJointlyLipschitzUtilityOnBalls_iff _ _ _ _).mpr ⟨hLU, fun a₁ ha₁ a₂ ha₂ z₁ hz₁ z₂ hz₂ ↦
    hlip a₁ (mem_boundedActionBall_iff.mpr ((mem_boundedActionBall_iff.mp ha₁).trans ha))
      a₂ (mem_boundedActionBall_iff.mpr ((mem_boundedActionBall_iff.mp ha₂).trans ha))
      z₁ (mem_boundedActionBall_iff.mpr ((mem_boundedActionBall_iff.mp hz₁).trans hz))
      z₂ (mem_boundedActionBall_iff.mpr ((mem_boundedActionBall_iff.mp hz₂).trans hz))⟩

/-- Global joint Lipschitz continuity implies domain-restricted joint Lipschitz continuity for
every pair of radii `(M_a, M_z)`. -/
theorem IsJointlyLipschitzUtility.toOnBalls {U : H → H → H → ℝ} {L_U : ℝ}
    (h : IsJointlyLipschitzUtility U L_U) (M_a M_z : ℝ) :
    IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U := by
  rcases (isJointlyLipschitzUtility_iff U L_U).mp h with ⟨hLU, hlip⟩
  exact (isJointlyLipschitzUtilityOnBalls_iff M_a M_z U L_U).mpr
    ⟨hLU, fun a₁ _ a₂ _ z₁ _ z₂ _ θ₁ θ₂ ↦ hlip a₁ a₂ z₁ z₂ θ₁ θ₂⟩

/-- Global joint Lipschitz continuity implies domain-restricted joint Lipschitz continuity for
every radius `M`. -/
theorem IsJointlyLipschitzUtility.toOn {U : H → H → H → ℝ} {L_U : ℝ}
    (h : IsJointlyLipschitzUtility U L_U) (M : ℝ) :
    IsJointlyLipschitzUtilityOn M U L_U :=
  h.toOnBalls M M

/-- Global strong concavity in `a` (`AssumptionU`) and global joint Lipschitz continuity
(`IsJointlyLipschitzUtility`) are mutually incompatible on every nontrivial real inner product
space: strong concavity forces quadratic decay as `‖a‖ → ∞`, contradicting linear growth. -/
theorem not_assumptionU_and_isJointlyLipschitzUtility [InnerProductSpace ℝ H] [Nontrivial H]
    (U : H → H → H → ℝ) (α_U ℓ_U ℓ_θ L_U : ℝ) :
    ¬ (AssumptionU U α_U ℓ_U ℓ_θ ∧ IsJointlyLipschitzUtility U L_U) := by
  rintro ⟨hU, hLip⟩
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, _, _, _, hconc, _, _, _, _⟩
  rcases (isJointlyLipschitzUtility_iff U L_U).mp hLip with ⟨hLU, hlip⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set u : H := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  set t : ℝ := 4 * (L_U + 1) / α_U
  have ht_pos : 0 < t := div_pos (by linarith) hα
  have hcc := (strongConcaveOn_iff_convex.mp (hconc 0 0)).2
    (mem_univ (t • u)) (mem_univ ((-t) • u)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (t • u) + (1 / 2 : ℝ) • ((-t) • u) = 0 := by
    rw [← smul_add, ← add_smul, add_neg_cancel, zero_smul, smul_zero]
  rw [hmid] at hcc
  dsimp only at hcc
  have hnorm_tu : ‖t • u‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one]
  have hnorm_ntu : ‖(-t) • u‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht_pos.le, hu, mul_one]
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hnorm_tu, hnorm_ntu,
    smul_eq_mul, smul_eq_mul] at hcc
  have hlip1 := hlip (t • u) 0 0 0 0 0
  have hlip2 := hlip ((-t) • u) 0 0 0 0 0
  rw [sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, add_zero,
    hnorm_tu, Real.sqrt_sq ht_pos.le] at hlip1
  rw [sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, add_zero,
    hnorm_ntu, Real.sqrt_sq ht_pos.le] at hlip2
  have h1 : U (t • u) 0 0 - U 0 0 0 ≥ -L_U * t := by linarith [(abs_le.mp hlip1).1]
  have h2 : U ((-t) • u) 0 0 - U 0 0 0 ≥ -L_U * t := by linarith [(abs_le.mp hlip2).1]
  have hquad : (α_U / 2) * t ^ 2 ≤ L_U * t := by linarith
  have hlin : (α_U / 2) * t ≤ L_U := by nlinarith
  have hval : (α_U / 2) * t = 2 * (L_U + 1) := by dsimp only [t]; field_simp [hα.ne']; ring
  linarith

private theorem continuous_utility_clamped_of_isJointlyLipschitzUtilityOnBalls
    [InnerProductSpace ℝ H] {M_a M_z L_U : ℝ} {U : H → H → H → ℝ} (hMa : 0 ≤ M_a) (hMz : 0 ≤ M_z)
    (hLip : IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U) :
    Continuous (fun p : H × H × H ↦ U (clampBall M_a p.1) (clampBall M_z p.2.1) p.2.2) := by
  rcases (isJointlyLipschitzUtilityOnBalls_iff M_a M_z U L_U).mp hLip with ⟨hLU, hlip⟩
  rw [Metric.continuous_iff]
  intro p ε hε
  set K : ℝ := L_U + 1
  have hKpos : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (Metric.continuous_iff.mp (continuous_clampBall (H := H) M_a))
    p.1 (ε / (3 * K)) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := (Metric.continuous_iff.mp (continuous_clampBall (H := H) M_z))
    p.2.1 (ε / (3 * K)) (div_pos hε (by positivity))
  refine ⟨min (ε / (3 * K)) (min δ₁ δ₂),
    lt_min (div_pos hε (by positivity)) (lt_min hδ₁ hδ₂), fun q hq ↦ ?_⟩
  have hq1 : dist q.1 p.1 < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _)))
  have hq2 : dist q.2.1 p.2.1 < δ₂ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _)))
  have hq3 : ‖q.2.2 - p.2.2‖ < ε / (3 * K) := (dist_eq_norm q.2.2 p.2.2).symm ▸
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
      (lt_of_lt_of_le hq (min_le_left _ _))
  have hc1 : ‖clampBall M_a q.1 - clampBall M_a p.1‖ < ε / (3 * K) :=
    (dist_eq_norm (clampBall M_a q.1) (clampBall M_a p.1)).symm ▸ hδ₁_spec q.1 hq1
  have hc2 : ‖clampBall M_z q.2.1 - clampBall M_z p.2.1‖ < ε / (3 * K) :=
    (dist_eq_norm (clampBall M_z q.2.1) (clampBall M_z p.2.1)).symm ▸ hδ₂_spec q.2.1 hq2
  rw [Real.dist_eq]
  have hlip_q := hlip (clampBall M_a q.1) (clampBall_mem hMa _)
    (clampBall M_a p.1) (clampBall_mem hMa _) (clampBall M_z q.2.1) (clampBall_mem hMz _)
    (clampBall M_z p.2.1) (clampBall_mem hMz _) q.2.2 p.2.2
  have hsqrt_le : Real.sqrt (‖clampBall M_a q.1 - clampBall M_a p.1‖ ^ 2 +
      ‖clampBall M_z q.2.1 - clampBall M_z p.2.1‖ ^ 2 + ‖q.2.2 - p.2.2‖ ^ 2) ≤
      ‖clampBall M_a q.1 - clampBall M_a p.1‖ + ‖clampBall M_z q.2.1 - clampBall M_z p.2.1‖ +
      ‖q.2.2 - p.2.2‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (clampBall M_a q.1 - clampBall M_a p.1),
      norm_nonneg (clampBall M_z q.2.1 - clampBall M_z p.2.1), norm_nonneg (q.2.2 - p.2.2)]
  calc |U (clampBall M_a q.1) (clampBall M_z q.2.1) q.2.2 -
          U (clampBall M_a p.1) (clampBall M_z p.2.1) p.2.2|
      ≤ L_U * Real.sqrt (‖clampBall M_a q.1 - clampBall M_a p.1‖ ^ 2 +
          ‖clampBall M_z q.2.1 - clampBall M_z p.2.1‖ ^ 2 + ‖q.2.2 - p.2.2‖ ^ 2) := hlip_q
    _ ≤ L_U * (‖clampBall M_a q.1 - clampBall M_a p.1‖ +
          ‖clampBall M_z q.2.1 - clampBall M_z p.2.1‖ + ‖q.2.2 - p.2.2‖) :=
        mul_le_mul_of_nonneg_left hsqrt_le hLU
    _ ≤ K * (‖clampBall M_a q.1 - clampBall M_a p.1‖ +
          ‖clampBall M_z q.2.1 - clampBall M_z p.2.1‖ + ‖q.2.2 - p.2.2‖) :=
        mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)
    _ < K * (ε / (3 * K) + ε / (3 * K) + ε / (3 * K)) :=
        mul_lt_mul_of_pos_left (by linarith) hKpos
    _ = ε := by field_simp [hKpos.ne']; ring

/-- Integrability of `x ↦ U (a x) (z x) (θ x)` for `L^2` profiles under
`IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U` when `a ∈ boundedActionBall M_a` and
`z ∈ boundedActionBall M_z` a.e. -/
theorem integrable_utility_of_isJointlyLipschitzUtilityOnBalls [InnerProductSpace ℝ H]
    {M_a M_z L_U : ℝ} {U : H → H → H → ℝ} (hMa : 0 ≤ M_a) (hMz : 0 ≤ M_z)
    (hLip : IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U)
    {a z θ : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M_a)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M_z) :
    Integrable (fun x : unitInterval ↦ U (a x) (z x) (θ x)) volume := by
  rcases (isJointlyLipschitzUtilityOnBalls_iff M_a M_z U L_U).mp hLip with ⟨hLU, hlip⟩
  have hmeas_c : AEStronglyMeasurable
      (fun x : unitInterval ↦ U (clampBall M_a (a x)) (clampBall M_z (z x)) (θ x)) volume := by
    have hcont := continuous_utility_clamped_of_isJointlyLipschitzUtilityOnBalls hMa hMz hLip
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable a).prodMk ((Lp.aestronglyMeasurable z).prodMk
        (Lp.aestronglyMeasurable θ)))
  have hmeas : AEStronglyMeasurable (fun x : unitInterval ↦ U (a x) (z x) (θ x)) volume := by
    refine hmeas_c.congr ?_
    filter_upwards [ha, hz] with x hax hzx
    rw [clampBall_eq_self hMa hax, clampBall_eq_self hMz hzx]
  have hdom : Integrable (fun x : unitInterval ↦
      |U 0 0 0| + L_U * (‖a x‖ + ‖z x‖ + ‖θ x‖)) volume :=
    (integrable_const _).add
      ((((((Lp.memLp a).norm.integrable one_le_two).add
        ((Lp.memLp z).norm.integrable one_le_two)).add
        ((Lp.memLp θ).norm.integrable one_le_two))).const_mul L_U)
  refine hdom.mono' hmeas ?_
  filter_upwards [ha, hz] with x hax hzx
  rw [Real.norm_eq_abs]
  have hl := hlip (a x) hax 0 (zero_mem_boundedActionBall hMa)
    (z x) hzx 0 (zero_mem_boundedActionBall hMz) (θ x) 0
  rw [sub_zero, sub_zero, sub_zero] at hl
  have hsqrt : Real.sqrt (‖a x‖ ^ 2 + ‖z x‖ ^ 2 + ‖θ x‖ ^ 2) ≤ ‖a x‖ + ‖z x‖ + ‖θ x‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [norm_nonneg (a x), norm_nonneg (z x), norm_nonneg (θ x)]⟩
  have habs : |U (a x) (z x) (θ x)| ≤ |U (a x) (z x) (θ x) - U 0 0 0| + |U 0 0 0| := by
    simpa [sub_add_cancel] using abs_add_le (U (a x) (z x) (θ x) - U 0 0 0) (U 0 0 0)
  have hmul : L_U * Real.sqrt (‖a x‖ ^ 2 + ‖z x‖ ^ 2 + ‖θ x‖ ^ 2) ≤
      L_U * (‖a x‖ + ‖z x‖ + ‖θ x‖) := mul_le_mul_of_nonneg_left hsqrt hLU
  linarith

/-- Integrability of `x ↦ U (a x) (z x) (θ x)` for `L^2` profiles under
`IsJointlyLipschitzUtilityOn M U L_U` when `a, z ∈ boundedActionBall M` a.e. -/
theorem integrable_utility_of_isJointlyLipschitzUtilityOn [InnerProductSpace ℝ H]
    {M L_U : ℝ} {U : H → H → H → ℝ} (hM : 0 ≤ M) (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    {a z θ : Lp H 2 (volume : Measure unitInterval)}
    (ha : ∀ᵐ x ∂(volume : Measure unitInterval), a x ∈ boundedActionBall M)
    (hz : ∀ᵐ x ∂(volume : Measure unitInterval), z x ∈ boundedActionBall M) :
    Integrable (fun x : unitInterval ↦ U (a x) (z x) (θ x)) volume :=
  integrable_utility_of_isJointlyLipschitzUtilityOnBalls hM hM hLip ha hz

/-- Integrability of `x ↦ U (a x) (z x) (θ x)` for arbitrary `L^2` profiles under global
`IsJointlyLipschitzUtility U L_U`. -/
theorem integrable_utility_of_isJointlyLipschitzUtility
    {L_U : ℝ} {U : H → H → H → ℝ} (hLip : IsJointlyLipschitzUtility U L_U)
    (a z θ : Lp H 2 (volume : Measure unitInterval)) :
    Integrable (fun x : unitInterval ↦ U (a x) (z x) (θ x)) volume := by
  rcases (isJointlyLipschitzUtility_iff U L_U).mp hLip with ⟨hLU, hlip⟩
  have hcont : Continuous (fun p : H × H × H ↦ U p.1 p.2.1 p.2.2) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    set K : ℝ := L_U + 1
    have hKpos : 0 < K := by positivity
    refine ⟨ε / (3 * K), div_pos hε (by positivity), fun q hq ↦ ?_⟩
    have hq1 : ‖q.1 - p.1‖ < ε / (3 * K) := (dist_eq_norm q.1 p.1).symm ▸
      lt_of_le_of_lt (le_max_left _ _) hq
    have hq2 : ‖q.2.1 - p.2.1‖ < ε / (3 * K) := (dist_eq_norm q.2.1 p.2.1).symm ▸
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq
    have hq3 : ‖q.2.2 - p.2.2‖ < ε / (3 * K) := (dist_eq_norm q.2.2 p.2.2).symm ▸
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq
    rw [Real.dist_eq]
    have hsqrt : Real.sqrt (‖q.1 - p.1‖ ^ 2 + ‖q.2.1 - p.2.1‖ ^ 2 + ‖q.2.2 - p.2.2‖ ^ 2) ≤
        ‖q.1 - p.1‖ + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [norm_nonneg (q.1 - p.1), norm_nonneg (q.2.1 - p.2.1),
          norm_nonneg (q.2.2 - p.2.2)]⟩
    have hle := (hlip q.1 p.1 q.2.1 p.2.1 q.2.2 p.2.2).trans (mul_le_mul_of_nonneg_left hsqrt hLU)
    have hlt : K * (‖q.1 - p.1‖ + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖) < ε := by
      calc _ < K * (ε / (3 * K) + ε / (3 * K) + ε / (3 * K)) :=
              mul_lt_mul_of_pos_left (by linarith) hKpos
        _ = ε := by field_simp [hKpos.ne']; ring
    have hpos : 0 ≤ ‖q.1 - p.1‖ + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖ := by positivity
    nlinarith [show L_U ≤ K by dsimp only [K]; linarith]
  have hmeas : AEStronglyMeasurable (fun x : unitInterval ↦ U (a x) (z x) (θ x)) volume :=
    hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable a).prodMk ((Lp.aestronglyMeasurable z).prodMk
        (Lp.aestronglyMeasurable θ)))
  have hdom : Integrable (fun x : unitInterval ↦
      |U 0 0 0| + L_U * (‖a x‖ + ‖z x‖ + ‖θ x‖)) volume :=
    (integrable_const _).add
      ((((((Lp.memLp a).norm.integrable one_le_two).add
        ((Lp.memLp z).norm.integrable one_le_two)).add
        ((Lp.memLp θ).norm.integrable one_le_two))).const_mul L_U)
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hl := hlip (a x) 0 (z x) 0 (θ x) 0
  rw [sub_zero, sub_zero, sub_zero] at hl
  have hsqrt : Real.sqrt (‖a x‖ ^ 2 + ‖z x‖ ^ 2 + ‖θ x‖ ^ 2) ≤ ‖a x‖ + ‖z x‖ + ‖θ x‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [norm_nonneg (a x), norm_nonneg (z x), norm_nonneg (θ x)]⟩
  have habs : |U (a x) (z x) (θ x)| ≤ |U (a x) (z x) (θ x) - U 0 0 0| + |U 0 0 0| := by
    simpa [sub_add_cancel] using abs_add_le (U (a x) (z x) (θ x) - U 0 0 0) (U 0 0 0)
  nlinarith [mul_le_mul_of_nonneg_left hsqrt hLU]

private theorem aestronglyMeasurable_sqrt_sq_sum
    (u v w : Lp H 2 (volume : Measure unitInterval)) :
    AEStronglyMeasurable (fun x : unitInterval ↦
      Real.sqrt (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + ‖w x‖ ^ 2)) volume :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    ((((Lp.aestronglyMeasurable u).norm.pow 2).add ((Lp.aestronglyMeasurable v).norm.pow 2)).add
      ((Lp.aestronglyMeasurable w).norm.pow 2))

private theorem integral_sqrt_sq_sum_le [InnerProductSpace ℝ H]
    (u v w : Lp H 2 (volume : Measure unitInterval)) :
    ∫ x : unitInterval, Real.sqrt (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + ‖w x‖ ^ 2) ∂volume ≤
      Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  let g : unitInterval → ℝ := fun x ↦ Real.sqrt (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + ‖w x‖ ^ 2)
  have hg_mem : MemLp g 2 volume := by
    refine (((Lp.memLp u).norm.add (Lp.memLp v).norm).add (Lp.memLp w).norm).mono'
      (aestronglyMeasurable_sqrt_sq_sum u v w) (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [norm_nonneg (u x), norm_nonneg (v x), norm_nonneg (w x)]⟩
  have hcs : ∫ x : unitInterval, g x ∂volume ≤ ‖hg_mem.toLp g‖ := by
    have hinner : ∫ x : unitInterval, g x ∂volume =
        ⟪hg_mem.toLp g, Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp,
        Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ)] with x hx1 hx2
      rw [hx1, hx2, Function.const_apply, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
    have h1 : ‖Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)‖ = 1 := by
      rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real]
    rw [hinner]
    simpa [h1] using real_inner_le_norm (hg_mem.toLp g)
      (Lp.const 2 (volume : Measure unitInterval) (1 : ℝ))
  have hnorm_sq : ‖hg_mem.toLp g‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun x : unitInterval ↦ ⟪hg_mem.toLp g x, hg_mem.toLp g x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 + ‖w x‖ ^ 2 := by
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hsq_int : ∀ f : Lp H 2 (volume : Measure unitInterval),
        Integrable (fun x : unitInterval ↦ ‖f x‖ ^ 2) volume := fun f ↦
      ((Lp.memLp f).norm.integrable_mul (Lp.memLp f).norm).congr
        (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have hsq_eq : ∀ f : Lp H 2 (volume : Measure unitInterval),
        ∫ x : unitInterval, ‖f x‖ ^ 2 ∂volume = ‖f‖ ^ 2 := fun f ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (f x)).symm)
    have hadd12 : Integrable (fun x : unitInterval ↦ ‖u x‖ ^ 2 + ‖v x‖ ^ 2) volume :=
      (hsq_int u).add (hsq_int v)
    rw [integral_congr_ae hcongr, integral_add hadd12 (hsq_int w),
      integral_add (hsq_int u) (hsq_int v), hsq_eq u, hsq_eq v, hsq_eq w]
  calc ∫ x : unitInterval, g x ∂volume ≤ ‖hg_mem.toLp g‖ := hcs
    _ = Real.sqrt (‖hg_mem.toLp g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by rw [hnorm_sq]

private theorem lemma_U_lipschitz_of_ae_bound [InnerProductSpace ℝ H] {L_U : ℝ} {U : H → H → H → ℝ}
    (hLU : 0 ≤ L_U) {a₁ a₂ z₁ z₂ θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval)}
    (hint₁ : Integrable (fun x : unitInterval ↦ U (a₁ x) (z₁ x) (θ₁ x)) volume)
    (hint₂ : Integrable (fun x : unitInterval ↦ U (a₂ x) (z₂ x) (θ₂ x)) volume)
    (hae : ∀ᵐ x ∂(volume : Measure unitInterval),
      |U (a₁ x) (z₁ x) (θ₁ x) - U (a₂ x) (z₂ x) (θ₂ x)| ≤
        L_U * Real.sqrt (‖a₁ x - a₂ x‖ ^ 2 + ‖z₁ x - z₂ x‖ ^ 2 + ‖θ₁ x - θ₂ x‖ ^ 2)) :
    |∫ x : unitInterval, U (a₁ x) (z₁ x) (θ₁ x) ∂volume -
        ∫ x : unitInterval, U (a₂ x) (z₂ x) (θ₂ x) ∂volume| ≤
      L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
  rw [← integral_sub hint₁ hint₂]
  have hsqrt_int : Integrable (fun x : unitInterval ↦
      Real.sqrt (‖(a₁ - a₂) x‖ ^ 2 + ‖(z₁ - z₂) x‖ ^ 2 + ‖(θ₁ - θ₂) x‖ ^ 2)) volume := by
    have hdom : Integrable (fun x : unitInterval ↦
        ‖(a₁ - a₂) x‖ + ‖(z₁ - z₂) x‖ + ‖(θ₁ - θ₂) x‖) volume :=
      (((Lp.memLp (a₁ - a₂)).norm.integrable one_le_two).add
        ((Lp.memLp (z₁ - z₂)).norm.integrable one_le_two)).add
        ((Lp.memLp (θ₁ - θ₂)).norm.integrable one_le_two)
    refine hdom.mono' (aestronglyMeasurable_sqrt_sq_sum (a₁ - a₂) (z₁ - z₂) (θ₁ - θ₂))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [norm_nonneg ((a₁ - a₂) x), norm_nonneg ((z₁ - z₂) x),
        norm_nonneg ((θ₁ - θ₂) x)]⟩
  have hint_abs : Integrable (fun x : unitInterval ↦
      |U (a₁ x) (z₁ x) (θ₁ x) - U (a₂ x) (z₂ x) (θ₂ x)|) volume :=
    (hint₁.sub hint₂).norm.congr (.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs])
  calc |∫ x : unitInterval, (U (a₁ x) (z₁ x) (θ₁ x) - U (a₂ x) (z₂ x) (θ₂ x)) ∂volume|
      ≤ ∫ x : unitInterval, |U (a₁ x) (z₁ x) (θ₁ x) - U (a₂ x) (z₂ x) (θ₂ x)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : unitInterval,
          L_U * Real.sqrt (‖(a₁ - a₂) x‖ ^ 2 + ‖(z₁ - z₂) x‖ ^ 2 + ‖(θ₁ - θ₂) x‖ ^ 2) ∂volume := by
        refine integral_mono_ae hint_abs (hsqrt_int.const_mul L_U) ?_
        filter_upwards [hae, Lp.coeFn_sub a₁ a₂, Lp.coeFn_sub z₁ z₂, Lp.coeFn_sub θ₁ θ₂]
          with x hx ha_s hz_s hθ_s
        rw [ha_s, hz_s, hθ_s, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]; exact hx
    _ = L_U * ∫ x : unitInterval,
          Real.sqrt (‖(a₁ - a₂) x‖ ^ 2 + ‖(z₁ - z₂) x‖ ^ 2 + ‖(θ₁ - θ₂) x‖ ^ 2) ∂volume :=
        integral_const_mul _ _
    _ ≤ L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_sqrt_sq_sum_le (a₁ - a₂) (z₁ - z₂) (θ₁ - θ₂)) hLU

/-- **Lemma 6.2 (`lemma:U-Lipschitz`, asymmetric domain-restricted)**: under
`IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U`, the integrated utility functional is
$L_U$-Lipschitz in the $L^2$ product norm for all `a₁, a₂` taking values a.e. in
`boundedActionBall M_a`, `z₁, z₂` taking values a.e. in `boundedActionBall M_z`, and all
`θ₁, θ₂ ∈ L^2`. -/
theorem lemma_U_lipschitz_on_balls [InnerProductSpace ℝ H] {M_a M_z L_U : ℝ} {U : H → H → H → ℝ}
    (hMa : 0 ≤ M_a) (hMz : 0 ≤ M_z) (hLip : IsJointlyLipschitzUtilityOnBalls M_a M_z U L_U)
    {a₁ a₂ z₁ z₂ : Lp H 2 (volume : Measure unitInterval)}
    (ha₁ : ∀ᵐ x ∂(volume : Measure unitInterval), a₁ x ∈ boundedActionBall M_a)
    (ha₂ : ∀ᵐ x ∂(volume : Measure unitInterval), a₂ x ∈ boundedActionBall M_a)
    (hz₁ : ∀ᵐ x ∂(volume : Measure unitInterval), z₁ x ∈ boundedActionBall M_z)
    (hz₂ : ∀ᵐ x ∂(volume : Measure unitInterval), z₂ x ∈ boundedActionBall M_z)
    (θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval)) :
    |∫ x : unitInterval, U (a₁ x) (z₁ x) (θ₁ x) ∂volume -
        ∫ x : unitInterval, U (a₂ x) (z₂ x) (θ₂ x) ∂volume| ≤
      L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
  rcases (isJointlyLipschitzUtilityOnBalls_iff M_a M_z U L_U).mp hLip with ⟨hLU, hlip⟩
  refine lemma_U_lipschitz_of_ae_bound hLU
    (integrable_utility_of_isJointlyLipschitzUtilityOnBalls hMa hMz hLip ha₁ hz₁ (θ := θ₁))
    (integrable_utility_of_isJointlyLipschitzUtilityOnBalls hMa hMz hLip ha₂ hz₂ (θ := θ₂)) ?_
  filter_upwards [ha₁, ha₂, hz₁, hz₂] with x hax1 hax2 hzx1 hzx2
  exact hlip _ hax1 _ hax2 _ hzx1 _ hzx2 _ _

/-- **Lemma 6.2 (`lemma:U-Lipschitz`, domain-restricted)**: under `IsJointlyLipschitzUtilityOn M U
L_U`, the integrated utility functional is $L_U$-Lipschitz in the $L^2$ product norm for all
profiles `a₁, a₂, z₁, z₂` taking values a.e. in `boundedActionBall M` and all `θ₁, θ₂ ∈ L^2`. -/
theorem lemma_U_lipschitz_on [InnerProductSpace ℝ H] {M L_U : ℝ} {U : H → H → H → ℝ}
    (hM : 0 ≤ M) (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    {a₁ a₂ z₁ z₂ : Lp H 2 (volume : Measure unitInterval)}
    (ha₁ : ∀ᵐ x ∂(volume : Measure unitInterval), a₁ x ∈ boundedActionBall M)
    (ha₂ : ∀ᵐ x ∂(volume : Measure unitInterval), a₂ x ∈ boundedActionBall M)
    (hz₁ : ∀ᵐ x ∂(volume : Measure unitInterval), z₁ x ∈ boundedActionBall M)
    (hz₂ : ∀ᵐ x ∂(volume : Measure unitInterval), z₂ x ∈ boundedActionBall M)
    (θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval)) :
    |∫ x : unitInterval, U (a₁ x) (z₁ x) (θ₁ x) ∂volume -
        ∫ x : unitInterval, U (a₂ x) (z₂ x) (θ₂ x) ∂volume| ≤
      L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) :=
  lemma_U_lipschitz_on_balls hM hM hLip ha₁ ha₂ hz₁ hz₂ θ₁ θ₂

/-- **Lemma 6.2 (`lemma:U-Lipschitz`)**: under global `IsJointlyLipschitzUtility U L_U`, the
integrated utility functional is $L_U$-Lipschitz in the $L^2$ product norm for all
`a₁, a₂, z₁, z₂, θ₁, θ₂ ∈ L^2([0, 1]; H)`. -/
theorem lemma_U_lipschitz [InnerProductSpace ℝ H] {L_U : ℝ} {U : H → H → H → ℝ}
    (hLip : IsJointlyLipschitzUtility U L_U)
    (a₁ a₂ z₁ z₂ θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval)) :
    |∫ x : unitInterval, U (a₁ x) (z₁ x) (θ₁ x) ∂volume -
        ∫ x : unitInterval, U (a₂ x) (z₂ x) (θ₂ x) ∂volume| ≤
      L_U * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
  rcases (isJointlyLipschitzUtility_iff U L_U).mp hLip with ⟨hLU, hlip⟩
  exact lemma_U_lipschitz_of_ae_bound hLU
    (integrable_utility_of_isJointlyLipschitzUtility hLip a₁ z₁ θ₁)
    (integrable_utility_of_isJointlyLipschitzUtility hLip a₂ z₂ θ₂)
    (.of_forall fun x ↦ hlip _ _ _ _ _ _)

end UtilityLipschitz

end Papers.arxiv_2507_00561

end
