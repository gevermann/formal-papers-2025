module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.EnergyIdentity
public import Papers.arxiv_2504_17285.IntegralEstimates
public import Papers.arxiv_2504_17285.SobolevBogovskiiCutoff

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Energy Inequality for the 3D Steady Tropical Climate Model

This module formalizes Section 3 (`\eqref{ine3.4}`–`\eqref{ine3.7}`, lines 585–620) of
Dong–Zhang (`arXiv:2504.17285v1`), combining the cut-off energy identity `\eqref{ine3.1}`,
gradient Young absorption `\eqref{ine3.2}`, the Sobolev `H¹₀(B_t) ↪ L⁶(B_t)` cut-off estimate
`\eqref{ine3.3}`, and the uniform Bogovskii cut-off field `\eqref{ine2.1}`–`\eqref{ine2.2}` from
`SobolevBogovskiiCutoff.lean`:

1. **Combined cut-off bound (`\eqref{ine3.4}`)**: `energy_cutoff_l6_grad_bound`.
2. **Bogovskii cubic velocity absorption (`\eqref{ine3.5}`)**: `bogovskii_cubic_velocity_bound`.
3. **Bogovskii gradient Young absorption (`\eqref{ine3.6}`)**: `bogovskii_grad_young_bound`.
4. **Radial energy step inequality (`\eqref{ine3.7}`)**: `exists_energyBall_step_bound`.

## Main declarations

* `Papers.«arxiv-2504.17285».energy_cutoff_l6_grad_bound`: combined `L⁶` and `L²` cut-off energy
  bound (`\eqref{ine3.4}`).
* `Papers.«arxiv-2504.17285».bogovskii_cubic_velocity_bound`: Bogovskii cubic velocity absorption
  (`\eqref{ine3.5}`).
* `Papers.«arxiv-2504.17285».bogovskii_grad_young_bound`: Bogovskii gradient Young absorption
  (`\eqref{ine3.6}`).
* `Papers.«arxiv-2504.17285».exists_energyBall_step_bound`: radial energy step inequality
  (`\eqref{ine3.7}`).

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 3,
  `\eqref{ine3.4}`–`\eqref{ine3.7}` (lines 585–620).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Pointwise Topology

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma contDiff_fderiv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc3 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)

private lemma contDiff_gradient_infty {f : Euc3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  hf.gradient_right (m := (∞ : ℕ∞ω)) (by simp)

private lemma continuous_integrableOn_ball {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (t : ℝ) :
    IntegrableOn f (Metric.ball 0 t) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set
    ball_subset_closedBall

private lemma continuous_integrableOn_annulus {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (r₁ r₂ : ℝ) :
    IntegrableOn f (annulusSet r₁ r₂) volume :=
  (continuous_integrableOn_ball hf r₂).mono_set Set.sdiff_subset

private lemma integral_ball_mono_of_continuous {f g : Euc3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) (hfg : ∀ x, f x ≤ g x) :
    (∫ x in Metric.ball 0 t, f x) ≤ ∫ x in Metric.ball 0 t, g x :=
  integral_mono_ae (continuous_integrableOn_ball hf t) (continuous_integrableOn_ball hg t)
    (Filter.Eventually.of_forall hfg)

private lemma memLp_of_continuous_subset {F : Type} [NormedAddCommGroup F] {h : Euc3 → F}
    (hc : Continuous h) {E : Set Euc3} (hE_meas : MeasurableSet E) {r : ℝ}
    (hE : E ⊆ Metric.ball 0 r) (p : ℝ≥0∞) : MemLp h p (volume.restrict E) := by
  have hfin : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hE).trans_lt measure_ball_lt_top).ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc3) |r|).exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable.restrict M ?_
  filter_upwards [ae_restrict_mem hE_meas] with x hx
  have hxb : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hE hx
  exact hM x (by simpa [Metric.mem_closedBall, dist_zero_right] using hxb.le.trans (le_abs_self r))

private lemma lpNorm_two_sq_eq_integral_of_memLp {F : Type} [NormedAddCommGroup F] {h : Euc3 → F}
    {μ : Measure Euc3} (hm : MemLp h 2 μ) :
    lpNorm h 2 μ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂μ := by
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma lpNorm_two_sq_eq_setIntegral {F : Type} [NormedAddCommGroup F] (h : Euc3 → F)
    (hc : Continuous h) {E : Set Euc3} (hE_meas : MeasurableSet E) {r : ℝ}
    (hE : E ⊆ Metric.ball 0 r) :
    lpNorm h 2 (volume.restrict E) ^ 2 = ∫ x in E, ‖h x‖ ^ 2 :=
  lpNorm_two_sq_eq_integral_of_memLp (memLp_of_continuous_subset hc hE_meas hE 2)
/-! ## Step Inequalities (`\eqref{ine3.4}`–`\eqref{ine3.7}`) -/

private lemma integral_ball_eq_annulus_of_vanish_inner {f : Euc3 → ℝ} (hf : Continuous f)
    {r t : ℝ} (hrt : r ≤ t) (hzero : ∀ x ∈ Metric.ball 0 r, f x = 0) :
    (∫ x in Metric.ball 0 t, f x) = ∫ x in annulusSet r t, f x := by
  have hsub : Metric.ball (0 : Euc3) r ⊆ Metric.ball 0 t := Metric.ball_subset_ball hrt
  have hsplit := MeasureTheory.setIntegral_union
    disjoint_sdiff_self_right
    (measurableSet_annulusSet r t)
    (continuous_integrableOn_ball hf r)
    (continuous_integrableOn_annulus hf r t)
  change (∫ x in Metric.ball 0 r ∪ (Metric.ball 0 t \ Metric.ball 0 r), f x) = _ at hsplit
  rw [Set.union_sdiff_cancel hsub] at hsplit
  have hb0 : (∫ x in Metric.ball 0 r, f x) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero
  rw [annulusSet_def]; linarith

private lemma setIntegral_ball_le_annulus_of_vanish {f g : Euc3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) {r t : ℝ} (hrt : r ≤ t)
    (hzero : ∀ x ∈ Metric.ball 0 r, f x = 0) (hfg : ∀ x, f x ≤ g x) :
    (∫ x in Metric.ball 0 t, f x) ≤ ∫ x in annulusSet r t, g x := by
  rw [integral_ball_eq_annulus_of_vanish_inner hf hrt hzero]
  exact integral_mono_ae (continuous_integrableOn_annulus hf r t)
    (continuous_integrableOn_annulus hg r t) (Filter.Eventually.of_forall hfg)

private lemma continuous_frobInner_Euc3 {A B : Euc3 → Euc3 →L[ℝ] Euc3}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ frobInner (A x) (B x)) := by
  have hrow (i : Fin 3) : Continuous (fun x ↦
      ⟪A x (EuclideanSpace.single i 1), B x (EuclideanSpace.single i 1)⟫_ℝ) :=
    (hA.clm_apply continuous_const).inner (hB.clm_apply continuous_const)
  have heq : (fun x ↦ frobInner (A x) (B x)) = fun x ↦
      (⟪A x (EuclideanSpace.single 0 1), B x (EuclideanSpace.single 0 1)⟫_ℝ +
        ⟪A x (EuclideanSpace.single 1 1), B x (EuclideanSpace.single 1 1)⟫_ℝ) +
      ⟪A x (EuclideanSpace.single 2 1), B x (EuclideanSpace.single 2 1)⟫_ℝ :=
    funext fun x ↦ by
      rw [frobInner_def, Fin.sum_univ_three]
  rw [heq]; exact ((hrow 0).add (hrow 1)).add (hrow 2)

private lemma continuous_outerProd_Euc3 {a b : Euc3 → Euc3}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x ↦ outerProd (a x) (b x)) :=
  ((ContinuousLinearMap.smulRightL ℝ Euc3 Euc3).isBoundedBilinearMap.continuous).comp
    (((innerSL ℝ).continuous.comp hb).prodMk ha)

private lemma n_eta_le_d_eta {t : ℝ} {u v : Euc3 → Euc3} {θ η : Euc3 → ℝ}
    (hu_cd : ContDiff ℝ ∞ u) (hv_cd : ContDiff ℝ ∞ v)
    (hθ_cd : ContDiff ℝ ∞ θ) (hη_cd : ContDiff ℝ ∞ η) :
    lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • gradient θ x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
      ∫ x in Metric.ball 0 t,
        (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
          frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
          ‖gradient θ x‖ ^ 2 * (η x) ^ 2) := by
  have hfu_c : Continuous (fderiv ℝ u) := (contDiff_fderiv_infty hu_cd).continuous
  have hfv_c : Continuous (fderiv ℝ v) := (contDiff_fderiv_infty hv_cd).continuous
  have hgθ_c : Continuous (gradient θ) := (contDiff_gradient_infty hθ_cd).continuous
  rw [lpNorm_two_sq_eq_setIntegral (fun x ↦ η x • fderiv ℝ u x) (hη_cd.continuous.smul hfu_c)
      Metric.isOpen_ball.measurableSet Subset.rfl,
    lpNorm_two_sq_eq_setIntegral (fun x ↦ η x • fderiv ℝ v x) (hη_cd.continuous.smul hfv_c)
      Metric.isOpen_ball.measurableSet Subset.rfl,
    lpNorm_two_sq_eq_setIntegral (fun x ↦ η x • gradient θ x) (hη_cd.continuous.smul hgθ_c)
      Metric.isOpen_ball.measurableSet Subset.rfl]
  have hi_u : IntegrableOn (fun x ↦ ‖η x • fderiv ℝ u x‖ ^ 2) (Metric.ball 0 t) :=
    continuous_integrableOn_ball ((hη_cd.continuous.smul hfu_c).norm.pow 2) t
  have hi_v : IntegrableOn (fun x ↦ ‖η x • fderiv ℝ v x‖ ^ 2) (Metric.ball 0 t) :=
    continuous_integrableOn_ball ((hη_cd.continuous.smul hfv_c).norm.pow 2) t
  have hi_θ : IntegrableOn (fun x ↦ ‖η x • gradient θ x‖ ^ 2) (Metric.ball 0 t) :=
    continuous_integrableOn_ball ((hη_cd.continuous.smul hgθ_c).norm.pow 2) t
  have hi_uv : IntegrableOn (fun x ↦ ‖η x • fderiv ℝ u x‖ ^ 2 + ‖η x • fderiv ℝ v x‖ ^ 2)
      (Metric.ball 0 t) := hi_u.add hi_v
  rw [← integral_add (f := fun x ↦ ‖η x • fderiv ℝ u x‖ ^ 2)
      (g := fun x ↦ ‖η x • fderiv ℝ v x‖ ^ 2) hi_u hi_v,
    ← integral_add (f := fun x ↦ ‖η x • fderiv ℝ u x‖ ^ 2 + ‖η x • fderiv ℝ v x‖ ^ 2)
      (g := fun x ↦ ‖η x • gradient θ x‖ ^ 2) hi_uv hi_θ]
  refine integral_ball_mono_of_continuous
    ((((hη_cd.continuous.smul hfu_c).norm.pow 2).add
      ((hη_cd.continuous.smul hfv_c).norm.pow 2)).add
      ((hη_cd.continuous.smul hgθ_c).norm.pow 2))
    ((((continuous_frobInner_Euc3 hfu_c hfu_c).mul (hη_cd.continuous.pow 2)).add
      ((continuous_frobInner_Euc3 hfv_c hfv_c).mul (hη_cd.continuous.pow 2))).add
      ((hgθ_c.norm.pow 2).mul (hη_cd.continuous.pow 2))) t fun x ↦ ?_
  have h1 : ‖η x • fderiv ℝ u x‖ ^ 2 ≤ frobNormSq (fderiv ℝ u x) * (η x) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (opNorm_sq_le_frobNormSq _) (sq_nonneg _)
  have h2 : ‖η x • fderiv ℝ v x‖ ^ 2 ≤ frobNormSq (fderiv ℝ v x) * (η x) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (opNorm_sq_le_frobNormSq _) (sq_nonneg _)
  have h3 : ‖η x • gradient θ x‖ ^ 2 = ‖gradient θ x‖ ^ 2 * (η x) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  change ‖η x • fderiv ℝ u x‖ ^ 2 + ‖η x • fderiv ℝ v x‖ ^ 2 + ‖η x • gradient θ x‖ ^ 2 ≤
    frobNormSq (fderiv ℝ u x) * (η x) ^ 2 + frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
      ‖gradient θ x‖ ^ 2 * (η x) ^ 2
  linarith [h1, h2, h3]

private lemma g_eta_eq_lpNorm {R t : ℝ} {u v : Euc3 → Euc3} {θ η : Euc3 → ℝ}
    (hu_cd : ContDiff ℝ ∞ u) (hv_cd : ContDiff ℝ ∞ v)
    (hθ_cd : ContDiff ℝ ∞ θ) (hη_cd : ContDiff ℝ ∞ η) :
    ∫ x in Metric.ball 0 t,
        (‖outerProd (u x) (gradient η x)‖ ^ 2 +
          ‖outerProd (v x) (gradient η x)‖ ^ 2 +
          ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2) =
      lpNorm (fun x ↦ outerProd (u x) (gradient η x)) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ outerProd (v x) (gradient η x)) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ (θ x - thetaMean R θ) • gradient η x) 2
        (volume.restrict (Metric.ball 0 t)) ^ 2 := by
  have hgη_c : Continuous (gradient η) := (contDiff_gradient_infty hη_cd).continuous
  have hθm_c : Continuous (fun x ↦ (θ x - thetaMean R θ) • gradient η x) :=
    (hθ_cd.continuous.sub continuous_const).smul hgη_c
  have hi1 : IntegrableOn (fun x ↦ ‖outerProd (u x) (gradient η x)‖ ^ 2) (Metric.ball 0 t) :=
    continuous_integrableOn_ball ((continuous_outerProd_Euc3 hu_cd.continuous hgη_c).norm.pow 2) t
  have hi2 : IntegrableOn (fun x ↦ ‖outerProd (v x) (gradient η x)‖ ^ 2) (Metric.ball 0 t) :=
    continuous_integrableOn_ball ((continuous_outerProd_Euc3 hv_cd.continuous hgη_c).norm.pow 2) t
  have hi3 : IntegrableOn (fun x ↦ ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2)
      (Metric.ball 0 t) :=
    continuous_integrableOn_ball (hθm_c.norm.pow 2) t
  have hi12 : IntegrableOn (fun x ↦ ‖outerProd (u x) (gradient η x)‖ ^ 2 +
      ‖outerProd (v x) (gradient η x)‖ ^ 2) (Metric.ball 0 t) := hi1.add hi2
  rw [lpNorm_two_sq_eq_setIntegral _ (continuous_outerProd_Euc3 hu_cd.continuous hgη_c)
      Metric.isOpen_ball.measurableSet Subset.rfl,
    lpNorm_two_sq_eq_setIntegral _ (continuous_outerProd_Euc3 hv_cd.continuous hgη_c)
      Metric.isOpen_ball.measurableSet Subset.rfl,
    lpNorm_two_sq_eq_setIntegral _ hθm_c Metric.isOpen_ball.measurableSet Subset.rfl,
    ← integral_add (f := fun x ↦ ‖outerProd (u x) (gradient η x)‖ ^ 2)
      (g := fun x ↦ ‖outerProd (v x) (gradient η x)‖ ^ 2) hi1 hi2,
    ← integral_add (f := fun x ↦ ‖outerProd (u x) (gradient η x)‖ ^ 2 +
      ‖outerProd (v x) (gradient η x)‖ ^ 2)
      (g := fun x ↦ ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2) hi12 hi3]

/-- Combined `L⁶` and `L²` cut-off energy bound (`\eqref{ine3.4}`, lines 586–592 of `main.tex`),
derived from `\eqref{ine3.1}`, `\eqref{ine3.2}`, and `\eqref{ine3.3}`. -/
theorem energy_cutoff_l6_grad_bound {C_η0 : ℝ} (hC_η0 : 0 < C_η0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
        {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        IsSteadyTropicalClimateSolution u pr v θ →
        ∀ {R s t : ℝ}, 0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        ∀ {η : EuclideanSpace ℝ (Fin 3) → ℝ},
          ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
          (∀ x ∈ Metric.closedBall 0 s, η x = 1) →
          tsupport η ⊆ Metric.ball 0 t →
          (∀ x, ‖gradient η x‖ ≤ C_η0 / (t - s)) →
          (∀ x, ‖gradient (fun y ↦ (η y) ^ 2) x‖ ≤ (2 * C_η0) / (t - s)) →
        ∀ {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
          ContDiff ℝ ∞ w →
          tsupport w ⊆ Metric.ball 0 t \ Metric.closedBall 0 (2 * t / 3) →
          (∀ x, divVec w x = ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) →
        lpNorm (fun x ↦ η x • u x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ η x • v x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ (θ x - thetaMean R θ) * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ η x • gradient θ x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
          (C / (t - s) ^ 2) *
            (∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2)) +
          (C / (t - s)) *
            (∫ x in annulusSet s t,
              (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖) +
          C * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) +
          C * (∫ x in annulusSet (2 * t / 3) t,
            (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖) +
          (C / (t - s)) * (∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ|) := by
  obtain ⟨C_S, hC_S, hsob⟩ := sobolev_cutoff_l6_bound
  let C : ℝ := (5 * C_S + 4) * C_η0 ^ 2 + (C_S + 1) * (6 * C_η0 + 6) + 1
  refine ⟨C, by positivity, fun {u pr v θ} hsol {R s t} hR hs hst ht {η} hη_cd _hη_bnd
    hη_one hη_supp hη_g1 hη_g2 {w} hw_cd hw_supp hw_div ↦ ?_⟩
  have ⟨hu_cd, _hpr_cd, hv_cd, hθ_cd, _, _, _, _⟩ := hsol
  have ht_pos : 0 < t := by linarith
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  have h2t3_le_t : 2 * t / 3 ≤ t := by linarith
  have hw_ball : tsupport w ⊆ Metric.ball 0 t := hw_supp.trans sdiff_subset
  let L6_η : ℝ :=
    lpNorm (fun x ↦ η x • u x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
    lpNorm (fun x ↦ η x • v x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
    lpNorm (fun x ↦ (θ x - thetaMean R θ) * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2
  let D_η : ℝ :=
    ∫ x in Metric.ball 0 t,
      (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
        frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
        ‖gradient θ x‖ ^ 2 * (η x) ^ 2)
  let G_η : ℝ :=
    ∫ x in Metric.ball 0 t,
      (‖outerProd (u x) (gradient η x)‖ ^ 2 +
        ‖outerProd (v x) (gradient η x)‖ ^ 2 +
        ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2)
  let N_η : ℝ :=
    lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
    lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
    lpNorm (fun x ↦ η x • gradient θ x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2
  have hfu_c : Continuous (fderiv ℝ u) := (contDiff_fderiv_infty hu_cd).continuous
  have hfw_c : Continuous (fderiv ℝ w) := (contDiff_fderiv_infty hw_cd).continuous
  have hgη_c : Continuous (gradient η) := (contDiff_gradient_infty hη_cd).continuous
  have hgη2_c : Continuous (gradient (fun y ↦ (η y) ^ 2)) :=
    (contDiff_gradient_infty (hη_cd.pow 2)).continuous
  have hfrob_c := @continuous_frobInner_Euc3
  have hout_c := @continuous_outerProd_Euc3
  have hN_le_D : N_η ≤ D_η := n_eta_le_d_eta hu_cd hv_cd hθ_cd hη_cd
  have hG_eq := g_eta_eq_lpNorm (R := R) (t := t) hu_cd hv_cd hθ_cd hη_cd
  have hid := energy_identity_cutoff hsol hR ht_pos hη_cd hη_supp hw_cd hw_ball hw_div
  have hyoung := grad_cutoff_young_bound (R := R) (hu_cd.of_le (by simp))
    (hv_cd.of_le (by simp)) (hθ_cd.of_le (by simp)) (hη_cd.of_le (by simp)) hη_supp
  have hL6 := hsob hR ht_pos hu_cd hv_cd hθ_cd hη_cd hη_supp
  have hL6_lt : L6_η ≤ C_S * (N_η + G_η) := by
    dsimp only [L6_η, N_η, G_η]
    rw [hG_eq]
    nlinarith [hL6]
  let T3 : ℝ := ∫ x in Metric.ball 0 t,
    (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
      ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
  let T4 : ℝ := ∫ x in Metric.ball 0 t, frobInner (fderiv ℝ u x) (fderiv ℝ w x)
  let T5 : ℝ := ∫ x in Metric.ball 0 t,
    frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x))
  let T6 : ℝ := ∫ x in Metric.ball 0 t,
    (θ x - thetaMean R θ) * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
  let T7 : ℝ := ∫ x in Metric.ball 0 t,
    frobInner (outerProd (u x) (u x) + outerProd (v x) (v x)) (fderiv ℝ w x)
  have hD_le : D_η ≤ 4 * G_η + T3 + 2 * T4 + 2 * T5 + 2 * T6 - 2 * T7 := by
    change D_η = _ + (1 / 2 : ℝ) * T3 + T4 + T5 + T6 - T7 at hid
    change _ ≤ (1 / 2 : ℝ) * D_η + 2 * G_η at hyoung
    linarith
  have hL6_N_le : L6_η + N_η ≤ (5 * C_S + 4) * G_η +
      (C_S + 1) * (T3 + 2 * T4 + 2 * T5 + 2 * T6 - 2 * T7) := by
    have h1 : L6_η ≤ C_S * (D_η + G_η) := hL6_lt.trans (mul_le_mul_of_nonneg_left
      (add_le_add hN_le_D le_rfl) hC_S.le)
    nlinarith
  have hgη_ball_s : ∀ x ∈ Metric.ball 0 s, gradient η x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx)
        fun y hy ↦ hη_one y (ball_subset_closedBall hy)
    rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hgη2_ball_s : ∀ x ∈ Metric.ball 0 s, gradient (fun y ↦ (η y) ^ 2) x = 0 := fun x hx ↦ by
    have hev : (fun y : Euc3 ↦ (η y) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx)
        fun y hy ↦ by rw [hη_one y (ball_subset_closedBall hy)]; norm_num
    rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hdw_ball_2t3 : ∀ x ∈ Metric.ball 0 (2 * t / 3), fderiv ℝ w x = 0 := fun x hx ↦ by
    apply fderiv_of_notMem_tsupport ℝ
    intro hm; have hmem := (hw_supp hm).2
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_zero_right] at hx; linarith
  have hquad_c : Continuous (fun x : Euc3 ↦ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) :=
    ((hu_cd.continuous.norm.pow 2).add (hv_cd.continuous.norm.pow 2)).add
      ((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).abs.pow 2)
  have hG_bd : G_η ≤ (C_η0 ^ 2 / (t - s) ^ 2) *
      ∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) := by
    dsimp only [G_η]; rw [← integral_const_mul]
    refine setIntegral_ball_le_annulus_of_vanish
      ((((hout_c hu_cd.continuous hgη_c).norm.pow 2).add
        ((hout_c hv_cd.continuous hgη_c).norm.pow 2)).add
        (((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).smul hgη_c).norm.pow 2))
      ((continuous_const (y := C_η0 ^ 2 / (t - s) ^ 2)).mul hquad_c) hst.le
      (fun x hx ↦ by simp [hgη_ball_s x hx, outerProd_def]) fun x ↦ ?_
    change ‖outerProd (u x) (gradient η x)‖ ^ 2 + ‖outerProd (v x) (gradient η x)‖ ^ 2 +
        ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2 ≤
      (C_η0 ^ 2 / (t - s) ^ 2) * (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2)
    rw [norm_outerProd, norm_outerProd, norm_smul, Real.norm_eq_abs]
    have hg_sq : ‖gradient η x‖ ^ 2 ≤ C_η0 ^ 2 / (t - s) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hη_g1 x) 2; rwa [div_pow] at h1
    calc (‖u x‖ * ‖gradient η x‖) ^ 2 + (‖v x‖ * ‖gradient η x‖) ^ 2 +
          (|θ x - thetaMean R θ| * ‖gradient η x‖) ^ 2
        = ‖gradient η x‖ ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) := by ring
      _ ≤ (C_η0 ^ 2 / (t - s) ^ 2) * (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) :=
          mul_le_mul_of_nonneg_right hg_sq (by positivity)
  let I_cub : ℝ := ∫ x in annulusSet s t,
    (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖
  have hT3_bd : T3 ≤ ((2 * C_η0) / (t - s)) * I_cub := by
    dsimp only [T3, I_cub]; rw [← integral_const_mul]
    refine setIntegral_ball_le_annulus_of_vanish
      ((((hu_cd.continuous.norm.pow 2).add (hv_cd.continuous.norm.pow 2)).add
        ((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).pow 2)).mul
          (hu_cd.continuous.inner hgη2_c))
      ((continuous_const (y := (2 * C_η0) / (t - s))).mul (hquad_c.mul hu_cd.continuous.norm))
      hst.le (fun x hx ↦ show (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
          ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ = 0 by
        rw [hgη2_ball_s x hx, inner_zero_right, mul_zero]) fun x ↦ ?_
    change (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
        ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ ≤
      ((2 * C_η0) / (t - s)) * ((‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖)
    have h1 : (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
        ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ ≤
        (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) *
          |⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ| := by
      rw [sq_abs]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h2 : |⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ| ≤ ((2 * C_η0) / (t - s)) * ‖u x‖ := by
      calc |⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ|
          ≤ ‖u x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u x‖ * ((2 * C_η0) / (t - s)) := mul_le_mul_of_nonneg_left (hη_g2 x) (norm_nonneg _)
        _ = ((2 * C_η0) / (t - s)) * ‖u x‖ := mul_comm _ _
    calc (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
          ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
        ≤ (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) *
            (((2 * C_η0) / (t - s)) * ‖u x‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((2 * C_η0) / (t - s)) *
            ((‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖) := by ring
  have hT5_bd : T5 ≤ ((2 * C_η0) / (t - s)) * I_cub := by
    dsimp only [T5, I_cub]; rw [← integral_const_mul]
    refine setIntegral_ball_le_annulus_of_vanish
      (hfrob_c (hout_c hv_cd.continuous hv_cd.continuous) (hout_c hu_cd.continuous hgη2_c))
      ((continuous_const (y := (2 * C_η0) / (t - s))).mul (hquad_c.mul hu_cd.continuous.norm))
      hst.le (fun x hx ↦ by simp [hgη2_ball_s x hx, outerProd_def, frobInner_def]) fun x ↦ ?_
    have hid_vv : frobInner (outerProd (v x) (v x))
        (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) =
        ⟪v x, u x⟫_ℝ * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ := by
      rw [frobInner_eq_sum]
      simp_rw [outerProd_apply, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul,
        starRingEnd_apply, star_trivial, one_mul]
      have hterm (i j : Fin 3) :
          (v x).ofLp j * (v x).ofLp i * ((gradient (fun y ↦ (η y) ^ 2) x).ofLp j * (u x).ofLp i) =
            ((v x).ofLp i * (u x).ofLp i) *
              ((v x).ofLp j * (gradient (fun y ↦ (η y) ^ 2) x).ofLp j) := by ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, PiLp.inner_apply,
        RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm ((u x).ofLp _) ((v x).ofLp _),
        mul_comm ((gradient (fun y ↦ (η y) ^ 2) x).ofLp _) ((v x).ofLp _)]
    have h1_sharp : frobInner (outerProd (v x) (v x))
        (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) ≤
        ‖v x‖ ^ 2 * ‖u x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖ := by
      rw [hid_vv]
      calc ⟪v x, u x⟫_ℝ * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
          ≤ |⟪v x, u x⟫_ℝ * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ| := le_abs_self _
        _ = |⟪v x, u x⟫_ℝ| * |⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ| := abs_mul _ _
        _ ≤ (‖v x‖ * ‖u x‖) * (‖v x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
        _ = ‖v x‖ ^ 2 * ‖u x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖ := by ring
    calc frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x))
        ≤ ‖v x‖ ^ 2 * ‖u x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖ := h1_sharp
      _ ≤ ‖v x‖ ^ 2 * ‖u x‖ * ((2 * C_η0) / (t - s)) :=
          mul_le_mul_of_nonneg_left (hη_g2 x) (by positivity)
      _ ≤ ((2 * C_η0) / (t - s)) *
            ((‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖) := by
          have hnn : 0 ≤ (2 * C_η0) / (t - s) := by positivity
          have hv_le : ‖v x‖ ^ 2 ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2 :=
            le_add_of_le_of_nonneg
              (le_add_of_nonneg_of_le (sq_nonneg _) le_rfl) (sq_nonneg _)
          rw [mul_comm _ ((2 * C_η0) / (t - s))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)) hnn
  have hT6_bd : T6 ≤ ((2 * C_η0) / (t - s)) *
      ∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ| := by
    dsimp only [T6]; rw [← integral_const_mul]
    refine setIntegral_ball_le_annulus_of_vanish
      ((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).mul
        (hv_cd.continuous.inner hgη2_c))
      ((continuous_const (y := (2 * C_η0) / (t - s))).mul
        (hv_cd.continuous.norm.mul
          (hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).abs))
      hst.le (fun x hx ↦ by
        change (θ x - thetaMean R θ) * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ = 0
        rw [hgη2_ball_s x hx, inner_zero_right, mul_zero]) fun x ↦ ?_
    calc (θ x - thetaMean R θ) * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
        ≤ |(θ x - thetaMean R θ) * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ| := le_abs_self _
      _ = |θ x - thetaMean R θ| * |⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ| := abs_mul _ _
      _ ≤ |θ x - thetaMean R θ| * (‖v x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |θ x - thetaMean R θ| * (‖v x‖ * ((2 * C_η0) / (t - s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hη_g2 x) (norm_nonneg _))
            (abs_nonneg _)
      _ = ((2 * C_η0) / (t - s)) * (‖v x‖ * |θ x - thetaMean R θ|) := by ring
  have hT4_bd : T4 ≤ 3 * ∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖ := by
    dsimp only [T4]; rw [← integral_const_mul]
    exact setIntegral_ball_le_annulus_of_vanish (hfrob_c hfu_c hfw_c)
      ((continuous_const (y := (3 : ℝ))).mul (hfu_c.norm.mul hfw_c.norm)) h2t3_le_t
      (fun x hx ↦ by simp [hdw_ball_2t3 x hx, frobInner_def])
      fun _ ↦ (le_abs_self _).trans (abs_frobInner_le_three_mul_opNorm _ _)
  have hT7_bd : -T7 ≤ 3 * ∫ x in annulusSet (2 * t / 3) t,
      (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖ := by
    dsimp only [T7]; rw [← integral_neg, ← integral_const_mul]
    refine setIntegral_ball_le_annulus_of_vanish
      ((hfrob_c ((hout_c hu_cd.continuous hu_cd.continuous).add
        (hout_c hv_cd.continuous hv_cd.continuous)) hfw_c).neg)
      ((continuous_const (y := (3 : ℝ))).mul (((hu_cd.continuous.norm.pow 2).add
        (hv_cd.continuous.norm.pow 2)).mul hfw_c.norm)) h2t3_le_t
      (fun x hx ↦ by simp [hdw_ball_2t3 x hx, frobInner_def]) fun x ↦ ?_
    have h1 : -(frobInner (outerProd (u x) (u x) + outerProd (v x) (v x)) (fderiv ℝ w x)) ≤
        3 * (‖outerProd (u x) (u x) + outerProd (v x) (v x)‖ * ‖fderiv ℝ w x‖) :=
      (neg_le_abs _).trans (abs_frobInner_le_three_mul_opNorm _ _)
    have h2 : ‖outerProd (u x) (u x) + outerProd (v x) (v x)‖ ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 := by
      calc ‖outerProd (u x) (u x) + outerProd (v x) (v x)‖
          ≤ ‖outerProd (u x) (u x)‖ + ‖outerProd (v x) (v x)‖ := norm_add_le _ _
        _ = ‖u x‖ ^ 2 + ‖v x‖ ^ 2 := by rw [norm_outerProd, norm_outerProd]; ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by norm_num))
  have hc1 : (5 * C_S + 4) * (C_η0 ^ 2 / (t - s) ^ 2) ≤ C / (t - s) ^ 2 := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    dsimp only [C]
    have hnn1 : 0 ≤ (C_S + 1) * (6 * C_η0 + 6) := mul_nonneg (by linarith) (by linarith)
    linarith only [hnn1]
  have hc2 : (C_S + 1) * (3 * ((2 * C_η0) / (t - s))) ≤ C / (t - s) := by
    rw [show (C_S + 1) * (3 * ((2 * C_η0) / (t - s))) =
      ((C_S + 1) * (6 * C_η0)) / (t - s) by ring]
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    dsimp only [C]
    have hnn1 : 0 ≤ (5 * C_S + 4) * C_η0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg C_η0)
    have hle1 : (C_S + 1) * (6 * C_η0) ≤ (C_S + 1) * (6 * C_η0 + 6) :=
      mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
    linarith only [hnn1, hle1]
  have hc3 : (C_S + 1) * (2 * 3) ≤ C := by
    dsimp only [C]
    have hnn1 : 0 ≤ (5 * C_S + 4) * C_η0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg C_η0)
    have hle1 : (C_S + 1) * (2 * 3) ≤ (C_S + 1) * (6 * C_η0 + 6) :=
      mul_le_mul_of_nonneg_left (by linarith [hC_η0]) (by linarith)
    linarith only [hnn1, hle1]
  have hc5 : (C_S + 1) * (2 * ((2 * C_η0) / (t - s))) ≤ C / (t - s) := by
    rw [show (C_S + 1) * (2 * ((2 * C_η0) / (t - s))) =
      ((C_S + 1) * (4 * C_η0)) / (t - s) by ring]
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    dsimp only [C]
    have hnn1 : 0 ≤ (5 * C_S + 4) * C_η0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg C_η0)
    have hle1 : (C_S + 1) * (4 * C_η0) ≤ (C_S + 1) * (6 * C_η0 + 6) :=
      mul_le_mul_of_nonneg_left (by linarith [hC_η0]) (by linarith)
    linarith only [hnn1, hle1]
  have hI1 : 0 ≤ ∫ x in annulusSet s t,
      (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) :=
    setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity
  have hI2 : 0 ≤ I_cub := setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity
  have hI3 : 0 ≤ ∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖ :=
    setIntegral_nonneg (measurableSet_annulusSet (2 * t / 3) t) fun _ _ ↦ by positivity
  have hI4 : 0 ≤ ∫ x in annulusSet (2 * t / 3) t,
      (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖ :=
    setIntegral_nonneg (measurableSet_annulusSet (2 * t / 3) t) fun _ _ ↦ by positivity
  have hI5 : 0 ≤ ∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ| :=
    setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity
  let J_1 : ℝ := ∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2)
  let J_3 : ℝ := ∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖
  let J_4 : ℝ := ∫ x in annulusSet (2 * t / 3) t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖
  let J_5 : ℝ := ∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ|
  have hT_comb : (5 * C_S + 4) * G_η + (C_S + 1) * (T3 + 2 * T4 + 2 * T5 + 2 * T6 - 2 * T7) ≤
      (5 * C_S + 4) * ((C_η0 ^ 2 / (t - s) ^ 2) * J_1) +
      (C_S + 1) * (((6 * C_η0) / (t - s)) * I_cub + 6 * J_3 + 6 * J_4 +
        ((4 * C_η0) / (t - s)) * J_5) := by
    have hCS1 : 0 ≤ C_S + 1 := by linarith only [hC_S]
    have h5CS : 0 ≤ 5 * C_S + 4 := by linarith only [hC_S]
    have hG_le : G_η ≤ (C_η0 ^ 2 / (t - s) ^ 2) * J_1 := hG_bd
    have hT3' : T3 ≤ ((2 * C_η0) / (t - s)) * I_cub := hT3_bd
    have hT4' : T4 ≤ 3 * J_3 := hT4_bd
    have hT5' : T5 ≤ ((2 * C_η0) / (t - s)) * I_cub := hT5_bd
    have hT6' : T6 ≤ ((2 * C_η0) / (t - s)) * J_5 := hT6_bd
    have hT7' : -T7 ≤ 3 * J_4 := hT7_bd
    have hlin : T3 + 2 * T4 + 2 * T5 + 2 * T6 - 2 * T7 ≤
        3 * (((2 * C_η0) / (t - s)) * I_cub) + 2 * (3 * J_3) + 2 * (3 * J_4) +
          2 * (((2 * C_η0) / (t - s)) * J_5) := by linarith only [hT3', hT4', hT5', hT6', hT7']
    have hinner : T3 + 2 * T4 + 2 * T5 + 2 * T6 - 2 * T7 ≤
        ((6 * C_η0) / (t - s)) * I_cub + 6 * J_3 + 6 * J_4 + ((4 * C_η0) / (t - s)) * J_5 :=
      hlin.trans_eq (by ring)
    exact add_le_add (mul_le_mul_of_nonneg_left hG_le h5CS) (mul_le_mul_of_nonneg_left hinner hCS1)
  have hfinal_le :
      (5 * C_S + 4) * ((C_η0 ^ 2 / (t - s) ^ 2) * J_1) +
      (C_S + 1) * (((6 * C_η0) / (t - s)) * I_cub + 6 * J_3 + 6 * J_4 +
        ((4 * C_η0) / (t - s)) * J_5) ≤
      (C / (t - s) ^ 2) * J_1 + (C / (t - s)) * I_cub + C * J_3 + C * J_4 +
        (C / (t - s)) * J_5 := by
    have hsplit : (5 * C_S + 4) * ((C_η0 ^ 2 / (t - s) ^ 2) * J_1) +
        (C_S + 1) * (((6 * C_η0) / (t - s)) * I_cub + 6 * J_3 + 6 * J_4 +
          ((4 * C_η0) / (t - s)) * J_5) =
        ((5 * C_S + 4) * (C_η0 ^ 2 / (t - s) ^ 2)) * J_1 +
        ((C_S + 1) * (3 * ((2 * C_η0) / (t - s)))) * I_cub +
        ((C_S + 1) * (2 * 3)) * J_3 + ((C_S + 1) * (2 * 3)) * J_4 +
        ((C_S + 1) * (2 * ((2 * C_η0) / (t - s)))) * J_5 := by ring
    rw [hsplit]
    exact add_le_add
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hc1 hI1) (mul_le_mul_of_nonneg_right hc2 hI2))
          (mul_le_mul_of_nonneg_right hc3 hI3))
        (mul_le_mul_of_nonneg_right hc3 hI4))
      (mul_le_mul_of_nonneg_right hc5 hI5)
  exact ((show _ = L6_η + N_η by dsimp only [L6_η, N_η]; ring).le.trans
    ((hL6_N_le.trans hT_comb).trans hfinal_le))

/-- Bogovskii cubic velocity absorption (`\eqref{ine3.5}`, lines 594–599 of `main.tex`). -/
theorem bogovskii_cubic_velocity_bound {C_bog3 : ℝ} (hC_bog3 : 0 < C_bog3)
    {R s t : ℝ} (hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t)
    {u w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hbog3 : lpNorm (fderiv ℝ w) (ENNReal.ofReal 3) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
      (C_bog3 / (t - s)) * lpNorm u (ENNReal.ofReal 3) (volume.restrict (annulusSet s t))) :
    (1 / (t - s)) * (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
      (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖) ≤
      ((C_bog3 + 1) / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3) := by
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  have hR_le_s : R ≤ s := by linarith
  have hR_le_2t3 : R ≤ 2 * t / 3 := by linarith
  have hfw_c : Continuous (fderiv ℝ w) := (contDiff_fderiv_infty hw).continuous
  have hsub_st : annulusSet s t ⊆ annulusSet R t :=
    fun _ hx ↦ ⟨hx.1, fun hm ↦ hx.2 (Metric.ball_subset_ball hR_le_s hm)⟩
  have hsub_2t3 : annulusSet (2 * t / 3) t ⊆ annulusSet R t :=
    fun _ hx ↦ ⟨hx.1, fun hm ↦ hx.2 (Metric.ball_subset_ball hR_le_2t3 hm)⟩
  have h1 : (∫ x in annulusSet s t, ‖u x‖ ^ 3) ≤ ∫ x in annulusSet R t, ‖u x‖ ^ 3 :=
    setIntegral_mono_set (continuous_integrableOn_annulus (hu.continuous.norm.pow 3) R t)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hsub_st.eventuallySubset
  let μA : Measure Euc3 := volume.restrict (annulusSet (2 * t / 3) t)
  have hmem_u3 {E : Set Euc3} (hE_meas : MeasurableSet E) (hE : E ⊆ Metric.ball 0 t) :
      MemLp u 3 (volume.restrict E) :=
    memLp_of_continuous_subset hu.continuous hE_meas hE 3
  have hmem_u2 : MemLp (fun x : Euc3 ↦ ‖u x‖ ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) μA :=
    memLp_of_continuous_subset (hu.continuous.norm.pow 2) (measurableSet_annulusSet _ _)
      Set.sdiff_subset (ENNReal.ofReal (3 / 2 : ℝ))
  have hmem_dw : MemLp (fderiv ℝ w) (ENNReal.ofReal 3) μA :=
    memLp_of_continuous_subset hfw_c (measurableSet_annulusSet _ _) Set.sdiff_subset
      (ENNReal.ofReal 3)
  have hconj : Real.conjExponent (3 / 2 : ℝ) = 3 := by
    rw [Real.conjExponent]; norm_num
  have hmem_dw_conj :
      MemLp (fun x ↦ ‖fderiv ℝ w x‖) (ENNReal.ofReal (Real.conjExponent (3 / 2 : ℝ))) μA := by
    rw [hconj]; exact hmem_dw.norm
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 3 / 2))
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hmem_u2 hmem_dw_conj
  rw [hconj] at hhold
  have hu2_rpow : (∫ x in annulusSet (2 * t / 3) t, (‖u x‖ ^ 2) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
      lpNorm u 3 μA ^ 2 := by
    have h_in : (fun x : Euc3 ↦ (‖u x‖ ^ 2) ^ (3 / 2 : ℝ)) = fun x ↦ ‖u x‖ ^ (3 : ℝ) := by
      ext x; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [h_in, MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hmem_u3 (measurableSet_annulusSet _ _) Set.sdiff_subset).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; norm_num
  have hdw_rpow : (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ w x‖ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) =
      lpNorm (fderiv ℝ w) (ENNReal.ofReal 3) μA := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hmem_dw.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), one_div]
    rfl
  rw [hu2_rpow, hdw_rpow] at hhold
  have hu3_mono {E : Set Euc3} (hE : E ⊆ annulusSet R t) :
      lpNorm u 3 (volume.restrict E) ≤ lpNorm u 3 (volume.restrict (annulusSet R t)) :=
    ENNReal.toReal_mono
      (hmem_u3 (measurableSet_annulusSet R t) Set.sdiff_subset).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure u (Measure.restrict_mono hE le_rfl))
  have hlp3_cube : lpNorm u 3 (volume.restrict (annulusSet R t)) ^ 3 =
      ∫ x in annulusSet R t, ‖u x‖ ^ 3 := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hmem_u3 (measurableSet_annulusSet R t) Set.sdiff_subset).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    norm_num
  have h2 : (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖) ≤
      (C_bog3 / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3) := by
    have h_a : lpNorm u 3 μA ^ 2 ≤ lpNorm u 3 (volume.restrict (annulusSet R t)) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg (hu3_mono hsub_2t3) 2
    have h_b : lpNorm (fderiv ℝ w) (ENNReal.ofReal 3) μA ≤
        (C_bog3 / (t - s)) * lpNorm u 3 (volume.restrict (annulusSet R t)) := by
      have h3eq : ENNReal.ofReal 3 = 3 := by norm_num
      refine hbog3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [h3eq]; exact hu3_mono hsub_st
    calc (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖)
        ≤ lpNorm u 3 μA ^ 2 * lpNorm (fderiv ℝ w) (ENNReal.ofReal 3) μA := hhold
      _ ≤ lpNorm u 3 (volume.restrict (annulusSet R t)) ^ 2 *
            ((C_bog3 / (t - s)) * lpNorm u 3 (volume.restrict (annulusSet R t))) :=
          mul_le_mul h_a h_b lpNorm_nonneg (sq_nonneg _)
      _ = (C_bog3 / (t - s)) * lpNorm u 3 (volume.restrict (annulusSet R t)) ^ 3 := by ring
      _ = (C_bog3 / (t - s)) * ∫ x in annulusSet R t, ‖u x‖ ^ 3 := by rw [hlp3_cube]
  calc (1 / (t - s)) * (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
        (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖)
      ≤ (1 / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3) +
          (C_bog3 / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    _ = ((C_bog3 + 1) / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3) := by ring

/-- Bogovskii gradient Young absorption (`\eqref{ine3.6}`, lines 601–606 of `main.tex`),
absorbing `C_0 ∫_{B_t \ B_{2t/3}} ‖Du‖ ‖Dw‖` into `(1/2) ‖Du‖_{L²(B_t \ B_R)}²` plus
`(C / (t - s)²) ∫_{B_t \ B_s} ‖u‖²`. -/
theorem bogovskii_grad_young_bound {C_0 C_bog2 : ℝ} (hC_0 : 0 < C_0) (_hC_bog2 : 0 < C_bog2)
    {R s t : ℝ} (_hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t)
    {u w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hbog2 : lpNorm (fderiv ℝ w) (ENNReal.ofReal 2) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
      (C_bog2 / (t - s)) * lpNorm u (ENNReal.ofReal 2) (volume.restrict (annulusSet s t))) :
    C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) ≤
      (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
        (C_0 ^ 2 * C_bog2 ^ 2 / 2) * ((1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖u x‖ ^ 2) := by
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  have hR_le_2t3 : R ≤ 2 * t / 3 := by linarith
  have hfu_c : Continuous (fderiv ℝ u) := (contDiff_fderiv_infty hu).continuous
  have hfw_c : Continuous (fderiv ℝ w) := (contDiff_fderiv_infty hw).continuous
  have hsub_2t3 : annulusSet (2 * t / 3) t ⊆ annulusSet R t :=
    fun _ hx ↦ ⟨hx.1, fun hm ↦ hx.2 (Metric.ball_subset_ball hR_le_2t3 hm)⟩
  have h1 : (∫ x in annulusSet (2 * t / 3) t,
      C_0 * (‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖)) ≤
      (1 / 2 : ℝ) * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ ^ 2) +
        (C_0 ^ 2 / 2) * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ w x‖ ^ 2) := by
    have hi_u :=
      (continuous_integrableOn_annulus (hfu_c.norm.pow 2) (2 * t / 3) t).const_mul (1 / 2)
    have hi_w :=
      (continuous_integrableOn_annulus (hfw_c.norm.pow 2) (2 * t / 3) t).const_mul (C_0 ^ 2 / 2)
    conv_rhs =>
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (f := fun x ↦ (1 / 2 : ℝ) * ‖fderiv ℝ u x‖ ^ 2)
          (g := fun x ↦ (C_0 ^ 2 / 2) * ‖fderiv ℝ w x‖ ^ 2) hi_u hi_w]
    refine integral_mono_ae
      ((continuous_integrableOn_annulus (hfu_c.norm.mul hfw_c.norm) (2 * t / 3) t).const_mul C_0)
      (hi_u.add hi_w)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    nlinarith [sq_nonneg (‖fderiv ℝ u x‖ - C_0 * ‖fderiv ℝ w x‖)]
  have hdu_mono : (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ ^ 2) ≤
      lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 := by
    rw [lpNorm_two_sq_eq_setIntegral (fderiv ℝ u) hfu_c (measurableSet_annulusSet R t)
      Set.sdiff_subset]
    exact setIntegral_mono_set (continuous_integrableOn_annulus (hfu_c.norm.pow 2) R t)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub_2t3.eventuallySubset
  have hdw_sq : (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ w x‖ ^ 2) ≤
      (C_bog2 ^ 2 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖u x‖ ^ 2 := by
    have h2eq : ENNReal.ofReal 2 = 2 := by norm_num
    rw [← lpNorm_two_sq_eq_setIntegral (fderiv ℝ w) hfw_c (measurableSet_annulusSet _ _)
        Set.sdiff_subset,
      ← lpNorm_two_sq_eq_setIntegral u hu.continuous (measurableSet_annulusSet _ _)
        Set.sdiff_subset]
    rw [h2eq] at hbog2
    have hsq := pow_le_pow_left₀ lpNorm_nonneg hbog2 2
    rwa [mul_pow, div_pow] at hsq
  rw [integral_const_mul] at h1
  calc C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖)
      ≤ (1 / 2 : ℝ) * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ ^ 2) +
          (C_0 ^ 2 / 2) * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ w x‖ ^ 2) := h1
    _ ≤ (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_0 ^ 2 / 2) * ((C_bog2 ^ 2 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖u x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hdu_mono (by norm_num))
          (mul_le_mul_of_nonneg_left hdw_sq (by positivity))
    _ = (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_0 ^ 2 * C_bog2 ^ 2 / 2) * ((1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖u x‖ ^ 2) := by
        ring

/-- **Radial energy step inequality (`\eqref{ine3.7}`, lines 613–620 of `main.tex`):**
for any smooth solution `(u, pr, v, θ)` of the 3D steady tropical climate system and any
`R > 0`, `3R / 2 ≤ s < t ≤ 2R`, there exists a smooth Bogovskii test field `w` satisfying
the uniform `W^{1,q}` bound (`1 < q`) and
`energyBall R s u v θ ≤ (1 / 2) ‖Du‖_{L²(B_t \ B_R)}² + C (J₁ + J₂ + J₃ + J₄ + J₅)`. -/
theorem exists_energyBall_step_bound :
    ∃ (C : ℝ) (C_bog : ℝ → ℝ),
      0 < C ∧ (∀ {q : ℝ}, 1 < q → 0 < C_bog q) ∧
      ∀ {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
        {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        IsSteadyTropicalClimateSolution u pr v θ →
        ∀ {R s t : ℝ}, 0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
          ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
            ContDiff ℝ ∞ w ∧
            (∀ {q : ℝ}, 1 < q →
              lpNorm (fderiv ℝ w) (ENNReal.ofReal q)
                (volume.restrict (annulusSet (2 * t / 3) t)) ≤
                (C_bog q / (t - s)) *
                  lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t))) ∧
            energyBall R s u v θ ≤
              (1 / 2 : ℝ) *
                lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
              C * (termJ1 R s t u v θ + termJ2 R s t u + termJ3 s t u v w +
                termJ4 R s t u θ + termJ5 R s t v θ) := by
  obtain ⟨C_cut, hC_cut, hcut⟩ := exists_shell_cutoff
  obtain ⟨C_bog, hC_bog, hbog⟩ := exists_bogovskii_cutoff_field_all_q (mul_pos two_pos hC_cut)
  obtain ⟨C_0, hC_0, hstep4⟩ := energy_cutoff_l6_grad_bound hC_cut
  let C : ℝ := C_0 + C_0 ^ 2 * C_bog 2 ^ 2 / 2 + C_0 * (C_bog 3 + 1) + 1
  have hC_pos : 0 < C := by
    have h2 := hC_bog (by norm_num : (1 : ℝ) < 2)
    have h3 := hC_bog (by norm_num : (1 : ℝ) < 3)
    dsimp only [C]; positivity
  refine ⟨C, C_bog, hC_pos, fun hq ↦ hC_bog hq,
    fun {u pr v θ} hsol {R s t} hR hs hst ht ↦ ?_⟩
  have ⟨hu_cd, _hpr_cd, hv_cd, hθ_cd, _, _, _, hdiv_u⟩ := hsol
  obtain ⟨η, hη_cd, _hη_cs, hη_bnd, hη_one, hη_supp, hη_g1, _hη_g2nd, hη_g2⟩ :=
    hcut hR hs hst ht
  obtain ⟨w, hw_cd, _hw_cs, hw_supp, hw_div, hw_bog⟩ :=
    hbog hR hs hst ht hu_cd hdiv_u hη_cd hη_one hη_supp hη_g2
  refine ⟨w, hw_cd, fun hq ↦ hw_bog hq, ?_⟩
  have hst_le : s ≤ t := hst.le
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  have hfu_c : Continuous (fderiv ℝ u) := (contDiff_fderiv_infty hu_cd).continuous
  have hfv_c : Continuous (fderiv ℝ v) := (contDiff_fderiv_infty hv_cd).continuous
  have hgθ_c : Continuous (gradient θ) := (contDiff_gradient_infty hθ_cd).continuous
  have hlp6_mono {F : Type} [NormedAddCommGroup F] (f1 f2 : Euc3 → F)
      (hf2 : Continuous f2) (heq : EqOn f1 f2 (Metric.ball 0 s)) :
      lpNorm f1 6 (volume.restrict (Metric.ball 0 s)) ^ 2 ≤
        lpNorm f2 6 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
    have hm2 : MemLp f2 6 (volume.restrict (Metric.ball 0 t)) :=
      memLp_of_continuous_subset hf2 Metric.isOpen_ball.measurableSet Subset.rfl 6
    have hae : f1 =ᵐ[volume.restrict (Metric.ball 0 s)] f2 :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Filter.Eventually.of_forall heq)
    have hle : lpNorm f1 6 (volume.restrict (Metric.ball 0 s)) ≤
        lpNorm f2 6 (volume.restrict (Metric.ball 0 t)) := by
      rw [lpNorm, lpNorm, eLpNorm_congr_ae hae]
      exact ENNReal.toReal_mono hm2.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure f2 (Measure.restrict_mono (Metric.ball_subset_ball hst_le) le_rfl))
    exact pow_le_pow_left₀ lpNorm_nonneg hle 2
  have henergy_le : energyBall R s u v θ ≤
      lpNorm (fun x ↦ η x • u x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • v x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ (θ x - thetaMean R θ) * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • gradient θ x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
    rw [energyBall_def]
    have hu6 := hlp6_mono u (fun x ↦ η x • u x) (hη_cd.continuous.smul hu_cd.continuous)
      fun x hx ↦ by simp [hη_one x (ball_subset_closedBall hx)]
    have hv6 := hlp6_mono v (fun x ↦ η x • v x) (hη_cd.continuous.smul hv_cd.continuous)
      fun x hx ↦ by simp [hη_one x (ball_subset_closedBall hx)]
    have hθ6 := hlp6_mono (fun x ↦ θ x - thetaMean R θ) (fun x ↦ (θ x - thetaMean R θ) * η x)
      ((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).mul hη_cd.continuous)
      fun x hx ↦ by simp [hη_one x (ball_subset_closedBall hx)]
    have hgrad_mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Euc3 → F)
        (hg : Continuous g) :
        lpNorm g 2 (volume.restrict (Metric.ball 0 s)) ^ 2 ≤
          lpNorm (fun x ↦ η x • g x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
      rw [lpNorm_two_sq_eq_setIntegral g hg Metric.isOpen_ball.measurableSet Subset.rfl,
        lpNorm_two_sq_eq_setIntegral (fun x ↦ η x • g x) (hη_cd.continuous.smul hg)
          Metric.isOpen_ball.measurableSet Subset.rfl]
      have heq_s : (∫ x in Metric.ball 0 s, ‖g x‖ ^ 2) =
          ∫ x in Metric.ball 0 s, ‖η x • g x‖ ^ 2 :=
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
          simp [hη_one x (ball_subset_closedBall hx)]
      rw [heq_s]
      exact setIntegral_mono_set
        (continuous_integrableOn_ball ((hη_cd.continuous.smul hg).norm.pow 2) t)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Metric.ball_subset_ball hst_le).eventuallySubset
    linarith [hgrad_mono (fderiv ℝ u) hfu_c, hgrad_mono (fderiv ℝ v) hfv_c,
      hgrad_mono (gradient θ) hgθ_c]
  have h4 := hstep4 hsol hR hs hst ht hη_cd hη_bnd hη_one hη_supp hη_g1 hη_g2
    hw_cd hw_supp hw_div
  have h5 := bogovskii_cubic_velocity_bound (hC_bog (by norm_num : (1 : ℝ) < 3))
    hR hs hst hu_cd hw_cd (hw_bog (by norm_num : (1 : ℝ) < 3))
  have h6 := bogovskii_grad_young_bound hC_0 (hC_bog (by norm_num : (1 : ℝ) < 2))
    hR hs hst hu_cd hw_cd (hw_bog (by norm_num : (1 : ℝ) < 2))
  have hsplit_cub : (∫ x in annulusSet s t,
      (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖) =
      (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
      (∫ x in annulusSet s t, ‖v x‖ ^ 2 * ‖u x‖) +
      (∫ x in annulusSet s t, |θ x - thetaMean R θ| ^ 2 * ‖u x‖) := by
    have hpt : (fun x : Euc3 ↦
        (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖) =
        fun x ↦ (‖u x‖ ^ 3 + ‖v x‖ ^ 2 * ‖u x‖) + |θ x - thetaMean R θ| ^ 2 * ‖u x‖ := by
      ext x; ring
    have hi1 : IntegrableOn (fun x ↦ ‖u x‖ ^ 3) (annulusSet s t) :=
      continuous_integrableOn_annulus (hu_cd.continuous.norm.pow 3) s t
    have hi2 : IntegrableOn (fun x ↦ ‖v x‖ ^ 2 * ‖u x‖) (annulusSet s t) :=
      continuous_integrableOn_annulus
        ((hv_cd.continuous.norm.pow 2).mul hu_cd.continuous.norm) s t
    have hi3 : IntegrableOn (fun x ↦ |θ x - thetaMean R θ| ^ 2 * ‖u x‖) (annulusSet s t) :=
      continuous_integrableOn_annulus
        (((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).abs.pow 2).mul
          hu_cd.continuous.norm) s t
    have hi12 : IntegrableOn (fun x ↦ ‖u x‖ ^ 3 + ‖v x‖ ^ 2 * ‖u x‖) (annulusSet s t) :=
      hi1.add hi2
    rw [hpt, integral_add (f := fun x ↦ ‖u x‖ ^ 3 + ‖v x‖ ^ 2 * ‖u x‖)
        (g := fun x ↦ |θ x - thetaMean R θ| ^ 2 * ‖u x‖) hi12 hi3,
      integral_add (f := fun x ↦ ‖u x‖ ^ 3) (g := fun x ↦ ‖v x‖ ^ 2 * ‖u x‖) hi1 hi2]
  have hsplit_w : (∫ x in annulusSet (2 * t / 3) t,
      (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖) =
      (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖) +
      (∫ x in annulusSet (2 * t / 3) t, ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖) := by
    have hfw_c : Continuous (fderiv ℝ w) := (contDiff_fderiv_infty hw_cd).continuous
    have hpt : (fun x : Euc3 ↦ (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖) =
        fun x ↦ ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖ + ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖ := by
      ext x; ring
    have hiw1 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖) (annulusSet (2 * t / 3) t) :=
      continuous_integrableOn_annulus ((hu_cd.continuous.norm.pow 2).mul hfw_c.norm) (2 * t / 3) t
    have hiw2 : IntegrableOn (fun x ↦ ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖) (annulusSet (2 * t / 3) t) :=
      continuous_integrableOn_annulus ((hv_cd.continuous.norm.pow 2).mul hfw_c.norm) (2 * t / 3) t
    rw [hpt, integral_add (f := fun x ↦ ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖)
      (g := fun x ↦ ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖) hiw1 hiw2]
  have hu2_le_J1 : (1 / (t - s) ^ 2) * (∫ x in annulusSet s t, ‖u x‖ ^ 2) ≤
      termJ1 R s t u v θ := by
    rw [termJ1_def]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae
      (continuous_integrableOn_annulus (hu_cd.continuous.norm.pow 2) s t)
      (continuous_integrableOn_annulus (((hu_cd.continuous.norm.pow 2).add
        (hv_cd.continuous.norm.pow 2)).add
        ((hθ_cd.continuous.sub (continuous_const (y := thetaMean R θ))).abs.pow 2)) s t)
      (Filter.Eventually.of_forall fun x ↦ by
        nlinarith [sq_nonneg ‖v x‖, sq_nonneg |θ x - thetaMean R θ|])) (by positivity)
  have hcomb : (C_0 / (t - s) ^ 2) *
        (∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2)) +
      (C_0 / (t - s)) *
        (∫ x in annulusSet s t,
          (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) * ‖u x‖) +
      C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) +
      C_0 * (∫ x in annulusSet (2 * t / 3) t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2) * ‖fderiv ℝ w x‖) +
      (C_0 / (t - s)) * (∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ|) ≤
      (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
        C * (termJ1 R s t u v θ + termJ2 R s t u + termJ3 s t u v w +
          termJ4 R s t u θ + termJ5 R s t v θ) := by
    rw [hsplit_cub, hsplit_w]
    have h_rew : (C_0 / (t - s) ^ 2) *
          (∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2)) +
        (C_0 / (t - s)) *
          ((∫ x in annulusSet s t, ‖u x‖ ^ 3) +
            (∫ x in annulusSet s t, ‖v x‖ ^ 2 * ‖u x‖) +
            (∫ x in annulusSet s t, |θ x - thetaMean R θ| ^ 2 * ‖u x‖)) +
        C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) +
        C_0 * ((∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖) +
          (∫ x in annulusSet (2 * t / 3) t, ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖)) +
        (C_0 / (t - s)) * (∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ|) =
        C_0 * termJ1 R s t u v θ +
        C_0 * ((1 / (t - s)) * (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
          (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖)) +
        C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) +
        C_0 * termJ3 s t u v w + C_0 * termJ4 R s t u θ + C_0 * termJ5 R s t v θ := by
      rw [termJ1_def, termJ3_def, termJ4_def, termJ5_def]; ring
    rw [h_rew]
    have h5_mul : C_0 * ((1 / (t - s)) * (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
        (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖)) ≤
        (C_0 * (C_bog 3 + 1)) * termJ2 R s t u := by
      rw [termJ2_def]
      calc C_0 * ((1 / (t - s)) * (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
            (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖))
          ≤ C_0 * (((C_bog 3 + 1) / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3)) :=
            mul_le_mul_of_nonneg_left h5 hC_0.le
        _ = (C_0 * (C_bog 3 + 1)) * ((1 / (t - s)) * (∫ x in annulusSet R t, ‖u x‖ ^ 3)) := by
            ring
    have h6_bd : C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) ≤
        (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_0 ^ 2 * C_bog 2 ^ 2 / 2) * termJ1 R s t u v θ :=
      h6.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hu2_le_J1 (by positivity : 0 ≤ C_0 ^ 2 * C_bog 2 ^ 2 / 2)))
    have hJ1 : 0 ≤ termJ1 R s t u v θ := by
      rw [termJ1_def]; exact mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity)
    have hJ2 : 0 ≤ termJ2 R s t u := by
      rw [termJ2_def]; exact mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_annulusSet R t) fun _ _ ↦ by positivity)
    have hJ3 : 0 ≤ termJ3 s t u v w := by
      rw [termJ3_def]; exact add_nonneg
        (setIntegral_nonneg (measurableSet_annulusSet (2 * t / 3) t) fun _ _ ↦ by positivity)
        (mul_nonneg (by positivity)
          (setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity))
    have hJ4 : 0 ≤ termJ4 R s t u θ := by
      rw [termJ4_def]; exact mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity)
    have hJ5 : 0 ≤ termJ5 R s t v θ := by
      rw [termJ5_def]; exact mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_annulusSet s t) fun _ _ ↦ by positivity)
    have hb2_pos := hC_bog (by norm_num : (1 : ℝ) < 2)
    have hb3_pos := hC_bog (by norm_num : (1 : ℝ) < 3)
    have hq_nn : 0 ≤ C_0 ^ 2 * C_bog 2 ^ 2 / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg C_0) (sq_nonneg (C_bog 2))) zero_le_two
    have hc3_nn : 0 ≤ C_0 * (C_bog 3 + 1) :=
      mul_nonneg hC_0.le (add_nonneg hb3_pos.le zero_le_one)
    have hc1_le : C_0 + C_0 ^ 2 * C_bog 2 ^ 2 / 2 ≤ C := by dsimp only [C]; linarith
    have hc2_le : C_0 * (C_bog 3 + 1) ≤ C := by dsimp only [C]; linarith
    have hc3_le : C_0 ≤ C := by dsimp only [C]; linarith
    calc C_0 * termJ1 R s t u v θ +
          C_0 * ((1 / (t - s)) * (∫ x in annulusSet s t, ‖u x‖ ^ 3) +
            (∫ x in annulusSet (2 * t / 3) t, ‖u x‖ ^ 2 * ‖fderiv ℝ w x‖)) +
          C_0 * (∫ x in annulusSet (2 * t / 3) t, ‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖) +
          C_0 * termJ3 s t u v w + C_0 * termJ4 R s t u θ + C_0 * termJ5 R s t v θ
        ≤ C_0 * termJ1 R s t u v θ +
            (C_0 * (C_bog 3 + 1)) * termJ2 R s t u +
            ((1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
              (C_0 ^ 2 * C_bog 2 ^ 2 / 2) * termJ1 R s t u v θ) +
            C_0 * termJ3 s t u v w + C_0 * termJ4 R s t u θ + C_0 * termJ5 R s t v θ := by
          linarith [h5_mul, h6_bd]
      _ = (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
            ((C_0 + C_0 ^ 2 * C_bog 2 ^ 2 / 2) * termJ1 R s t u v θ +
              (C_0 * (C_bog 3 + 1)) * termJ2 R s t u +
              C_0 * termJ3 s t u v w + C_0 * termJ4 R s t u θ + C_0 * termJ5 R s t v θ) := by
          ring
      _ ≤ (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
            (C * termJ1 R s t u v θ + C * termJ2 R s t u + C * termJ3 s t u v w +
              C * termJ4 R s t u θ + C * termJ5 R s t v θ) := by
          gcongr
      _ = (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet R t)) ^ 2 +
            C * (termJ1 R s t u v θ + termJ2 R s t u + termJ3 s t u v w +
              termJ4 R s t u θ + termJ5 R s t v θ) := by
          ring
  exact (henergy_le.trans h4).trans hcomb

end Papers.arxiv_2504_17285

end
end
