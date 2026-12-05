module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.ProjectedGeodesic

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Model Extremals, Normality Criterion, Bracket Generation, and Interior Degeneracy

This module computes the projected Levi-Civita Christoffel symbols of the model metric
`modelMetric a α` along `modelGamma`, proves abnormality and **Corollary 2.5**
(`\label{thm:abnormal-normal}`), establishes bracket generation (`\label{eq:b-gen-condition}`),
computes the length-three iterated Lie brackets of `modelFrame b`, proves interior degeneracy at
`t = 0` for `1 ≤ b` (`main.tex:89–93`), and exhibits the `b = 0` Montgomery–Martinet counterexample
together with `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Papers.«arxiv-2505.11284».christoffelSecondKind_projectedBilinField_modelMetric`,
  `Papers.«arxiv-2505.11284».christoffelSecondKind_ne_neg_alpha_mul_pow`.
- `Papers.«arxiv-2505.11284».isAbnormalCurveOn_modelGamma_Ioo`,
  `Papers.«arxiv-2505.11284».isAbnormalCurveOn_modelGamma_Icc`.
- `Papers.«arxiv-2505.11284».isNormalCurveOn_modelGamma_Icc_iff`,
  `Papers.«arxiv-2505.11284».isStrictlyAbnormalCurveOn_modelGamma_Icc_iff`.
- `Papers.«arxiv-2505.11284».satisfiesMixedPartialConditionOn_modelPsi`.
- `Papers.«arxiv-2505.11284».lieBracket_modelFrame`,
  `Papers.«arxiv-2505.11284».lieBracket_modelFrame_zero_iterated`,
  `Papers.«arxiv-2505.11284».lieBracket_modelFrame_one_iterated`,
  `Papers.«arxiv-2505.11284».lieBracket_modelFrame_iterated_modelGamma_zero_of_pos`,
  `Papers.«arxiv-2505.11284».not_isNonDegenerateAbnormalAt_modelGamma_zero`,
  `Papers.«arxiv-2505.11284».not_isNonDegenerateAbnormalLiftAt_modelGamma_zero`,
  `Papers.«arxiv-2505.11284».isNonDegenerateAbnormalAt_modelGamma_zero_of_eq_zero`,
  `Papers.«arxiv-2505.11284».isNonDegenerateAbnormalLiftAt_modelGamma_zero_of_eq_zero`,
  `Papers.«arxiv-2505.11284».witnesses_normal_and_strictlyAbnormal`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{eq:non-degenerate-assumption}`, `main.tex:60–62, 89–93`):
    `Papers.«arxiv-2505.11284».isAbnormalCurveOn_modelGamma_Ioo`,
    `Papers.«arxiv-2505.11284».lieBracket_modelFrame_iterated_modelGamma_zero_of_pos`,
    `Papers.«arxiv-2505.11284».not_isNonDegenerateAbnormalAt_modelGamma_zero`,
    `Papers.«arxiv-2505.11284».not_isNonDegenerateAbnormalLiftAt_modelGamma_zero`,
    `Papers.«arxiv-2505.11284».isNonDegenerateAbnormalAt_modelGamma_zero_of_eq_zero`,
    `Papers.«arxiv-2505.11284».isNonDegenerateAbnormalLiftAt_modelGamma_zero_of_eq_zero`.
  - Section 2 (`\label{eq:b-gen-condition}`, Corollary 2.5 `\label{thm:abnormal-normal}`,
    `\label{eq:condition-riem-geodesic}`, `main.tex:209, 367–391`):
    `Papers.«arxiv-2505.11284».satisfiesMixedPartialConditionOn_modelPsi`,
    `Papers.«arxiv-2505.11284».christoffelSecondKind_projectedBilinField_modelMetric`,
    `Papers.«arxiv-2505.11284».christoffelSecondKind_ne_neg_alpha_mul_pow`,
    `Papers.«arxiv-2505.11284».isNormalCurveOn_modelGamma_Icc_iff`,
    `Papers.«arxiv-2505.11284».isStrictlyAbnormalCurveOn_modelGamma_Icc_iff`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Christoffel Computation, Abnormality, and Normality Characterization -/

/-- Explicit Levi-Civita Christoffel symbol `Γ((0, 1), (0, 1))` of the projected model metric
`projectedBilinField (modelMetric a α)` along `(0, t)` for `t ∈ (-1, 1)`: its first component is
`(1 / 2) * α t * t ^ a` and its second component is `0`. -/
theorem christoffelSecondKind_projectedBilinField_modelMetric (a : ℕ) {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    TauCeti.Manifold.christoffelSecondKind (projectedBilinField (modelMetric a α))
      (0, t) (0, 1) (0, 1) = ((1 / 2 : ℝ) * α t * t ^ a, 0) := by
  have hg := isSmoothHorizMetricOn_modelMetric a hα
  have hqt : ((0 : ℝ), t) ∈ modelBaseOpens :=
    mem_modelBaseOpens_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hnd := nondegenerate_projectedBilinField hg hqt
  let gbar := projectedBilinField (modelMetric a α)
  let B₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hgbar_eq : gbar = fun q : ℝ × ℝ ↦ B₁ + (1 - q.1 * (α q.2 * q.2 ^ a)) • B₂ := by
    funext q
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only [gbar]
    rw [projectedBilinField_apply, modelMetric_apply, modelPhi_apply]
    simp only [add_apply, smul_apply, B₁, B₂, smulRight_apply, coe_fst', coe_snd', smul_eq_mul]
    ring
  have hα_diff : DifferentiableAt ℝ α t :=
    ((isSmoothAlpha_iff.mp hα).1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hk_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ α q.2 * q.2 ^ a) (0, t) :=
    (hα_diff.comp (0, t) differentiableAt_snd).mul
      ((hasDerivAt_pow a t).differentiableAt.comp (0, t) differentiableAt_snd)
  have hprod_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (α q.2 * q.2 ^ a))
      ((α t * t ^ a) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, t) := by
    simpa only [zero_smul, zero_add] using hasFDerivAt_fst.fun_mul hk_diff.hasFDerivAt
  have hφ_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1 * (α q.2 * q.2 ^ a))
      (-((α t * t ^ a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, t) := by
    simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) (0, t)).fun_sub hprod_fd
  have hgbar_fd : HasFDerivAt gbar
      ((-((α t * t ^ a) • ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight B₂) (0, t) := by
    let : NormedAddCommGroup ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) := inferInstance
    let : NormedSpace ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) := inferInstance
    rw [hgbar_eq]
    simpa only [zero_add] using (hasFDerivAt_const B₁ (0, t)).fun_add (hφ_fd.smul_const B₂)
  refine sub_eq_zero.mp (hnd.1 _ fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply,
    TauCeti.Manifold.apply_christoffelSecondKind hnd,
    TauCeti.Manifold.christoffelFirstKind_apply]
  change (fderiv ℝ gbar (0, t) (0, 1) (0, 1) w + fderiv ℝ gbar (0, t) (0, 1) (0, 1) w -
      fderiv ℝ gbar (0, t) w (0, 1) (0, 1)) / 2 -
      projectedBilinField (modelMetric a α) (0, t) ((1 / 2 : ℝ) * α t * t ^ a, 0) w = 0
  rw [hgbar_fd.fderiv, projectedBilinField_apply, modelMetric_apply, modelPhi_apply]
  simp [B₂]
  ring

/-- Counterexample witness showing that the first component of the projected Christoffel symbol
`Γ((0, 1), (0, 1))` of `modelMetric a (fun _ ↦ 1)` at `(0, 1 / 2)` differs from
`-(1 : ℝ) * (1 / 2 : ℝ) ^ a`. -/
theorem christoffelSecondKind_ne_neg_alpha_mul_pow (a : ℕ) :
    (TauCeti.Manifold.christoffelSecondKind
      (projectedBilinField (modelMetric a (fun _ ↦ (1 : ℝ))))
      (0, (1 / 2 : ℝ)) (0, 1) (0, 1)).1 ≠ -(1 : ℝ) * (1 / 2 : ℝ) ^ a := by
  have hα : IsSmoothAlpha (fun _ ↦ (1 : ℝ)) :=
    isSmoothAlpha_iff.mpr ⟨contDiffOn_const, fun _ _ ↦ by norm_num⟩
  rw [christoffelSecondKind_projectedBilinField_modelMetric a hα ⟨by norm_num, by norm_num⟩]
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  dsimp only
  linarith

private lemma modelPsi_and_fderiv_modelGamma (b : ℕ) (t : ℝ) :
    modelPsi b (modelGamma t) = 0 ∧ fderiv ℝ (modelPsi b) (modelGamma t) = 0 := by
  refine ⟨by simp, ?_⟩
  have hfst0 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (modelGamma t) := hasFDerivAt_fst
  have hsq : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1 ^ 2) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      (modelGamma t) := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1 * x.1) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
        (modelGamma t) := by
      simpa using hfst0.fun_mul hfst0
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x : ℝ × ℝ × ℝ ↦ by dsimp; ring)
  have hpow : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ ↦ x.2.1 ^ b) (modelGamma t) := by
    let L₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    exact (hasDerivAt_pow b (modelGamma t).2.1).differentiableAt.comp (modelGamma t)
      L₂.differentiableAt
  have hmul : HasFDerivAt (modelPsi b) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (modelGamma t) := by
    rw [funext (modelPsi_apply b)]
    simpa using hsq.fun_mul hpow.hasFDerivAt
  exact hmul.fderiv

/-- For every `b : ℕ`, the reference curve `modelGamma` is abnormal on `(-1, 1)` with respect to
`modelPsi b` and its canonical annihilating `1`-form. -/
theorem isAbnormalCurveOn_modelGamma_Ioo (b : ℕ) :
    IsAbnormalCurveOn (modelPsi b)
      (annihilatorOneForm modelBaseOpens (modelPsi b) (contDiff_modelPsi b).contDiffOn)
      modelGamma (Ioo (-1 : ℝ) 1) := by
  let ζ := annihilatorOneForm modelBaseOpens (modelPsi b) (contDiff_modelPsi b).contDiffOn
  rw [isAbnormalCurveOn_iff]
  refine ⟨isHorizontalOnInterval_modelGamma_Ioo b, fun t ht hx ↦ ?_⟩
  rw [mem_martinetSurface_iff, coe_martinetThreeForm]
  let x₀ : modelManifoldOpens := ⟨modelGamma t, hx⟩
  suffices hd0 : TauCeti.mextDeriv ζ.1 x₀ = 0 by
    ext v; rw [TauCeti.RoughForm.wedge_apply, hd0]; simp
  let gfun : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), modelManifoldOpens; ℝ⟯ :=
    ⟨fun x ↦ modelPsi b x.1, fun x ↦
      ContMDiffAt.comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ)) x
        (f := fun y : modelManifoldOpens ↦ (y : ℝ × ℝ × ℝ)) (g := modelPsi b)
        (((contDiff_modelPsi b).contDiffOn x.1 x.2).contDiffAt
          (modelManifoldOpens.isOpen.mem_nhds x.2)).contMDiffAt
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := modelManifoldOpens) x)⟩
  have hζ_eq : TauCeti.mextDeriv ζ.1 =
      (TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (coordOneFormX3 modelBaseOpens) -
        TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1
          (TauCeti.SmoothForm.funSMulₗ gfun (coordOneFormX2 modelBaseOpens))).1 := by
    rw [← TauCeti.mextDerivₗ_apply 𝓘(ℝ, ℝ × ℝ × ℝ) 1 ζ]
    dsimp only [ζ]
    rw [annihilatorOneForm_def, map_sub]
  have hc3 := (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
    (isClosed_coordOneFormX3 modelBaseOpens)
  have hc2 := (TauCeti.SmoothForm.isClosed_def _).mp (isClosed_coordOneFormX2 modelBaseOpens)
  rw [hζ_eq, hc3, zero_sub, TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, neg_eq_zero,
    TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_funSMulₗ]
  ext u
  rw [show u = ![u 0, u 1] from funext fun i ↦ by fin_cases i <;> rfl]
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun y : modelManifoldOpens ↦ gfun y) x₀ :=
    (gfun.contMDiff x₀).mdifferentiableAt (by simp)
  rw [TauCeti.mextDeriv_fun_smul_apply hg_md
    ((coordOneFormX2 modelBaseOpens).mdifferentiableAt x₀), hc2]
  have hmv0 : ∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x₀,
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : modelManifoldOpens ↦ modelPsi b y.1) x₀ w = 0 := fun w ↦ by
    have hd_psi : DifferentiableAt ℝ (modelPsi b) (x₀ : ℝ × ℝ × ℝ) :=
      ((contDiff_modelPsi b (n := 1)).differentiable one_ne_zero) _
    have hcomp := mvfderiv_comp_apply x₀ hd_psi.mdifferentiableAt
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) w
    change mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : modelManifoldOpens ↦ modelPsi b y.1) x₀ w = _ at hcomp
    rw [hcomp, TauCeti.mvfderiv_eq_fderiv_apply, (modelPsi_and_fderiv_modelGamma b t).2]
    rfl
  change mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : modelManifoldOpens ↦ modelPsi b y.1) x₀ (u 0) * _ -
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : modelManifoldOpens ↦ modelPsi b y.1) x₀ (u 1) * _ + _ = 0
  rw [hmv0 (u 0), hmv0 (u 1)]
  simp

/-- For every `b : ℕ` and compact subinterval `[t₁, t₂] ⊆ (-1, 1)` with `t₁ ≤ t₂`, `modelGamma`
is abnormal on `Icc t₁ t₂`. -/
theorem isAbnormalCurveOn_modelGamma_Icc (b : ℕ) {t₁ t₂ : ℝ} (ht₁ : -1 < t₁) (hle : t₁ ≤ t₂)
    (ht₂ : t₂ < 1) :
    IsAbnormalCurveOn (modelPsi b)
      (annihilatorOneForm modelBaseOpens (modelPsi b) (contDiff_modelPsi b).contDiffOn)
      modelGamma (Icc t₁ t₂) := by
  have habn := isAbnormalCurveOn_modelGamma_Ioo b
  rw [isAbnormalCurveOn_iff] at habn ⊢
  exact ⟨(isHorizontalOnInterval_Icc_iff hle).mpr (isHorizontalACCurveOn_modelGamma b ht₁ hle ht₂),
    fun t ht hx ↦ habn.2 t ⟨lt_of_lt_of_le ht₁ ht.1, lt_of_le_of_lt ht.2 ht₂⟩ hx⟩

/-- Normality criterion for `modelGamma`: for all `a b : ℕ`, `α` satisfying `IsSmoothAlpha α`, and
`-1 < t₁ < t₂ < 1`, the curve `modelGamma` is normal on `[t₁, t₂]` if and only if `α(t) = 0` for
all `t ∈ [t₁, t₂]`. -/
theorem isNormalCurveOn_modelGamma_Icc_iff (a b : ℕ) {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {t₁ t₂ : ℝ} (ht₁ : -1 < t₁) (hlt : t₁ < t₂) (ht₂ : t₂ < 1) :
    IsNormalCurveOn modelBaseOpens (modelPsi b) (modelMetric a α) modelGamma (Icc t₁ t₂) ↔
      ∀ t ∈ Icc t₁ t₂, α t = 0 := by
  let q₀ : modelBaseOpens := ⟨(0, 0), by rw [mem_modelBaseOpens_iff]; norm_num⟩
  have habn := isAbnormalCurveOn_modelGamma_Icc b ht₁ hlt.le ht₂
  have hg := isSmoothHorizMetricOn_modelMetric a hα
  have hg_inv := isMetricVerticalInvariantOn_modelMetric a α
  have hI : UniqueDiffOn ℝ (Icc t₁ t₂) := uniqueDiffOn_Icc hlt
  rw [isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn_projToOpens q₀
    (contDiff_modelPsi b).contDiffOn hg hg_inv hI habn
    (fun t _ ↦ modelPsi_and_fderiv_modelGamma b t),
    isProjectedRiemannianGeodesicOn_iff_christoffel hg hI]
  let f : ℝ → ℝ × ℝ := fun s ↦ (projToOpens modelBaseOpens q₀ modelGamma s : ℝ × ℝ)
  have hf_eq : EqOn f (fun s : ℝ ↦ ((0 : ℝ), s)) (Icc t₁ t₂) := fun s hs ↦ by
    have hmem :=
      modelGamma_mem_modelManifoldOpens ⟨lt_of_lt_of_le ht₁ hs.1, lt_of_le_of_lt hs.2 ht₂⟩
    dsimp only [f]; rw [coe_projToOpens_of_mem q₀ hmem, modelGamma_apply, baseProj_apply]
  have hf_cd : ContDiffOn ℝ 2 f (Icc t₁ t₂) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn.congr hf_eq
  have hdf1 : EqOn (derivWithin f (Icc t₁ t₂)) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) (Icc t₁ t₂) :=
    fun s hs ↦ by
      have hd : HasDerivWithinAt (fun r : ℝ ↦ ((0 : ℝ), r)) ((0 : ℝ), (1 : ℝ)) (Icc t₁ t₂) s :=
        (hasDerivWithinAt_const s (Icc t₁ t₂) (0 : ℝ)).prodMk (hasDerivWithinAt_id s (Icc t₁ t₂))
      exact (hd.congr hf_eq (hf_eq hs)).derivWithin (hI s hs)
  have hdf2 : ∀ t ∈ Icc t₁ t₂, derivWithin (derivWithin f (Icc t₁ t₂)) (Icc t₁ t₂) t = (0, 0) :=
    fun t ht ↦ ((hasDerivWithinAt_const t (Icc t₁ t₂)
      ((0 : ℝ), (1 : ℝ))).congr hdf1 (hdf1 ht)).derivWithin (hI t ht)
  rw [and_iff_right hf_cd]
  have hchr : (∀ t ∈ Icc t₁ t₂, derivWithin (derivWithin f (Icc t₁ t₂)) (Icc t₁ t₂) t +
      TauCeti.Manifold.christoffelSecondKind (projectedBilinField (modelMetric a α))
        (f t) (derivWithin f (Icc t₁ t₂) t) (derivWithin f (Icc t₁ t₂) t) = 0) ↔
      ∀ t ∈ Icc t₁ t₂, (1 / 2 : ℝ) * α t * t ^ a = 0 :=
    forall₂_congr fun t ht ↦ by
      rw [hdf2 t ht, hf_eq ht, hdf1 ht, christoffelSecondKind_projectedBilinField_modelMetric a hα
        ⟨lt_of_lt_of_le ht₁ ht.1, lt_of_le_of_lt ht.2 ht₂⟩]
      simp
  rw [hchr]
  refine ⟨fun h0 t ht ↦ ?_, fun h0 t ht ↦ by rw [h0 t ht, mul_zero, zero_mul]⟩
  have hnz : ∀ s ∈ Icc t₁ t₂, s ≠ 0 → α s = 0 := fun s hs hs0 ↦ by
    rcases mul_eq_zero.mp (h0 s hs) with h1 | h2
    · rcases mul_eq_zero.mp h1 with hhalf | hαs
      · norm_num at hhalf
      · exact hαs
    · exact absurd h2 (pow_ne_zero a hs0)
  rcases ne_or_eq t 0 with ht0 | rfl
  · exact hnz t ht ht0
  · have hα_cont : ContinuousAt α 0 := ((isSmoothAlpha_iff.mp hα).1.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)).continuousAt
    let c : ℝ := if 0 < t₂ then t₂ else t₁
    let seq : ℕ → ℝ := fun n ↦ c / ((n : ℝ) + 2)
    have hseq : ∀ n, seq n ∈ Icc t₁ t₂ ∧ seq n ≠ 0 := fun n ↦ by
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      by_cases ht2_pos : 0 < t₂
      · have hc : c = t₂ := ite_eq_left ht2_pos
        have hpos : 0 < seq n := by dsimp [seq]; rw [hc]; exact div_pos ht2_pos hden_pos
        have hle2 : seq n ≤ t₂ := by dsimp [seq]; rw [hc]; exact div_le_self ht2_pos.le hden.le
        exact ⟨⟨ht.1.trans hpos.le, hle2⟩, hpos.ne'⟩
      · have hc : c = t₁ := ite_eq_right ht2_pos
        have ht1_neg : t₁ < 0 := by linarith [ht.2]
        have hneg : seq n < 0 := by
          dsimp [seq]; rw [hc]; exact div_neg_of_neg_of_pos ht1_neg hden_pos
        have hge1 : t₁ ≤ seq n := by
          dsimp [seq]; rw [hc, le_div_iff₀ hden_pos]; nlinarith
        exact ⟨⟨hge1, hneg.le.trans ht.2⟩, hneg.ne⟩
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      simpa [seq] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hα_tend0 : Tendsto (α ∘ seq) atTop (𝓝 0) := by
      rw [show (α ∘ seq) = fun _ ↦ (0 : ℝ) from funext fun n ↦ hnz _ (hseq n).1 (hseq n).2]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hα_cont.tendsto.comp hseq_tend) hα_tend0

/-- Strict abnormality characterization for `modelGamma`: for all `a b : ℕ`, `α` satisfying
`IsSmoothAlpha α`, and `-1 < t₁ < t₂ < 1`, `modelGamma` is strictly abnormal on `[t₁, t₂]` if and
only if `∃ t ∈ [t₁, t₂], α(t) ≠ 0`. -/
theorem isStrictlyAbnormalCurveOn_modelGamma_Icc_iff (a b : ℕ) {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {t₁ t₂ : ℝ} (ht₁ : -1 < t₁) (hlt : t₁ < t₂) (ht₂ : t₂ < 1) :
    IsStrictlyAbnormalCurveOn (modelPsi b) (modelMetric a α)
      (annihilatorOneForm modelBaseOpens (modelPsi b) (contDiff_modelPsi b).contDiffOn)
      modelGamma (Icc t₁ t₂) ↔ ∃ t ∈ Icc t₁ t₂, α t ≠ 0 := by
  rw [isStrictlyAbnormalCurveOn_iff,
    and_iff_right (isAbnormalCurveOn_modelGamma_Icc b ht₁ hlt.le ht₂),
    isNormalCurveOn_modelGamma_Icc_iff a b hα ht₁ hlt ht₂]
  push Not
  rfl

/-! ### Section 2: Bracket-Generating Condition, Iterated Lie Brackets, and Degeneracy -/

private lemma partialX2_iterate_pow (b : ℕ) :
    ∀ c : ℝ, partialX2^[b] (fun y : ℝ × ℝ × ℝ ↦ c * y.2.1 ^ b) =
      fun _ ↦ c * (Nat.factorial b : ℝ) := by
  induction b with
  | zero => intro c; funext y; simp
  | succ b ih =>
    intro c
    have hstep : partialX2 (fun y : ℝ × ℝ × ℝ ↦ c * y.2.1 ^ (b + 1)) =
        fun y ↦ (c * ((b + 1 : ℕ) : ℝ)) * y.2.1 ^ b := by
      funext y; rw [partialX2_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ (b + 1))
          (c * (((b + 1 : ℕ) : ℝ) * y.2.1 ^ b)) y.2.1 := by
        simpa using (hasDerivAt_pow (b + 1) y.2.1).const_mul c
      rw [hd.deriv]; ring
    rw [Function.iterate_succ_apply, hstep, ih (c * ((b + 1 : ℕ) : ℝ))]
    funext _; rw [Nat.factorial_succ]; push_cast; ring

/-- `modelPsi b` satisfies the bracket-generating mixed partial derivative condition on
`modelBaseOpens` for every `b : ℕ` (witnessed by `n = 2, m = b`). -/
theorem satisfiesMixedPartialConditionOn_modelPsi (b : ℕ) :
    SatisfiesMixedPartialConditionOn modelBaseOpens (modelPsi b) := by
  rw [satisfiesMixedPartialConditionOn_iff]
  have hp1 : partialX1 (modelPsi b) = fun y : ℝ × ℝ × ℝ ↦ 2 * y.1 * y.2.1 ^ b := by
    funext y; rw [partialX1_apply]
    simp only [modelPsi_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 * y.2.1 ^ b) (2 * y.1 * y.2.1 ^ b) y.1 := by
      simpa using (hasDerivAt_pow 2 y.1).mul_const (y.2.1 ^ b)
    exact hd.deriv
  have hp2 : partialX1^[2] (modelPsi b) = fun y : ℝ × ℝ × ℝ ↦ 2 * y.2.1 ^ b := by
    change partialX1 (partialX1 (modelPsi b)) = _
    rw [hp1]; funext y; rw [partialX1_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s * y.2.1 ^ b) (2 * y.2.1 ^ b) y.1 := by
      simpa using ((hasDerivAt_id y.1).const_mul (2 : ℝ)).mul_const (y.2.1 ^ b)
    exact hd.deriv
  intro x _
  refine ⟨2, b, ?_⟩
  rw [hp2, partialX2_iterate_pow b 2]
  have hpos : (0 : ℝ) < 2 * (Nat.factorial b : ℝ) := by positivity [Nat.factorial_pos b]
  exact hpos.ne'

private lemma modelFrame_zero_eq (b : ℕ) :
    modelFrame b 0 = fun _ : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
  funext (horizFrame_zero (modelPsi b))

private lemma modelFrame_one_eq (b : ℕ) :
    modelFrame b 1 = fun y : ℝ × ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ), modelPsi b y) :=
  funext (horizFrame_one (modelPsi b))

private lemma fderiv_prod_const_const {c₁ c₂ : ℝ} {φ : (ℝ × ℝ × ℝ) → ℝ} {x : ℝ × ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ x) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ × ℝ ↦ (c₁, c₂, φ y)) x v = (0, 0, fderiv ℝ φ x v) := by
  have hfd := (hasFDerivAt_const c₁ x).prodMk ((hasFDerivAt_const c₂ x).prodMk hφ.hasFDerivAt)
  rw [hfd.fderiv]; rfl

private lemma hasFDerivAt_two_x1_x2_pow (b : ℕ) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ 2 * y.1 * y.2.1 ^ b)
      ((2 * x.2.1 ^ b) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * (b : ℝ) * x.1 * x.2.1 ^ (b - 1)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) x := by
  let L₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have ha : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ 2 * y.1) ((2 : ℝ) • L₁) x :=
    L₁.hasFDerivAt.const_smul (2 : ℝ)
  have hb : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.2.1 ^ b) (((b : ℝ) * x.2.1 ^ (b - 1)) • L₂) x := by
    have h1 := ((hasDerivAt_pow b x.2.1).hasFDerivAt).comp x L₂.hasFDerivAt
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [L₂, mul_comm])
  exact (ha.fun_mul hb).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [L₁, L₂]; ring)

/-- First Lie bracket `[X₁, X₂](x) = (0, 0, 2 x₁ x₂^b)` of `modelFrame b` on `ℝ³`. -/
theorem lieBracket_modelFrame (b : ℕ) (x : ℝ × ℝ × ℝ) :
    VectorField.lieBracket ℝ (modelFrame b 0) (modelFrame b 1) x =
      (0, 0, 2 * x.1 * x.2.1 ^ b) := by
  rw [VectorField.lieBracket, modelFrame_zero_eq, modelFrame_one_eq, fderiv_const_apply,
    zero_apply, sub_zero]
  have hdψ : DifferentiableAt ℝ (modelPsi b) x :=
    ((contDiff_modelPsi b (n := 1)).differentiable one_ne_zero) x
  rw [fderiv_prod_const_const hdψ, ← partialX1_eq_fderiv hdψ, partialX1_apply]
  simp only [modelPsi_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 * x.2.1 ^ b) (2 * x.1 * x.2.1 ^ b) x.1 := by
    simpa using (hasDerivAt_pow 2 x.1).mul_const (x.2.1 ^ b)
  rw [hd.deriv]

/-- Length-three iterated Lie bracket `[X₁, [X₁, X₂]](x) = (0, 0, 2 x₂^b)` of `modelFrame b`. -/
theorem lieBracket_modelFrame_zero_iterated (b : ℕ) (x : ℝ × ℝ × ℝ) :
    VectorField.lieBracket ℝ (modelFrame b 0)
      (VectorField.lieBracket ℝ (modelFrame b 0) (modelFrame b 1)) x =
      (0, 0, 2 * x.2.1 ^ b) := by
  rw [funext (lieBracket_modelFrame b), VectorField.lieBracket, modelFrame_zero_eq,
    fderiv_const_apply, zero_apply, sub_zero]
  have hfd := hasFDerivAt_two_x1_x2_pow b x
  rw [fderiv_prod_const_const hfd.differentiableAt, hfd.fderiv]
  simp

/-- Length-three iterated Lie bracket `[X₂, [X₁, X₂]](x) = (0, 0, 2 b x₁ x₂^(b - 1))` of
`modelFrame b` for every `b : ℕ`. -/
theorem lieBracket_modelFrame_one_iterated (b : ℕ) (x : ℝ × ℝ × ℝ) :
    VectorField.lieBracket ℝ (modelFrame b 1)
      (VectorField.lieBracket ℝ (modelFrame b 0) (modelFrame b 1)) x =
      (0, 0, 2 * (b : ℝ) * x.1 * x.2.1 ^ (b - 1)) := by
  rw [funext (lieBracket_modelFrame b), VectorField.lieBracket, modelFrame_one_eq]
  have hdψ : DifferentiableAt ℝ (modelPsi b) x :=
    ((contDiff_modelPsi b (n := 1)).differentiable one_ne_zero) x
  have hp3 : partialX3 (modelPsi b) x = 0 := by
    rw [partialX3_apply]; simp only [modelPsi_apply]; exact deriv_const x.2.2 _
  rw [fderiv_prod_const_const hdψ, fderiv_apply_eq_partials hdψ, hp3]
  have hfd := hasFDerivAt_two_x1_x2_pow b x
  rw [fderiv_prod_const_const hfd.differentiableAt, hfd.fderiv]
  ext <;> simp

/-- Interior Lie-bracket degeneracy for `1 ≤ b`: both length-three iterated Lie brackets
`[X₁, [X₁, X₂]]` and `[X₂, [X₁, X₂]]` vanish at `modelGamma 0 = (0, 0, 0)`. -/
theorem lieBracket_modelFrame_iterated_modelGamma_zero_of_pos {b : ℕ} (hb : 1 ≤ b) :
    VectorField.lieBracket ℝ (modelFrame b 0)
      (VectorField.lieBracket ℝ (modelFrame b 0) (modelFrame b 1)) (modelGamma 0) = 0 ∧
    VectorField.lieBracket ℝ (modelFrame b 1)
      (VectorField.lieBracket ℝ (modelFrame b 0) (modelFrame b 1)) (modelGamma 0) = 0 := by
  rw [lieBracket_modelFrame_zero_iterated, lieBracket_modelFrame_one_iterated, modelGamma_apply]
  have hb0 : b ≠ 0 := by omega
  exact ⟨by ext <;> simp [zero_pow hb0], by ext <;> simp⟩

/-- For `1 ≤ b` and every ambient covector curve `lam : ℝ → ℝ³ →L[ℝ] ℝ`, the length-three
Lie-bracket non-degeneracy condition fails at `t = 0`. -/
theorem not_isNonDegenerateAbnormalAt_modelGamma_zero {b : ℕ} (hb : 1 ≤ b)
    (lam : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    ¬ IsNonDegenerateAbnormalAt (modelFrame b 0) (modelFrame b 1) modelGamma lam 0 := by
  obtain ⟨hz0, hz1⟩ := lieBracket_modelFrame_iterated_modelGamma_zero_of_pos hb
  rw [isNonDegenerateAbnormalAt_iff, hz0, hz1, map_zero, abs_zero, max_self]
  exact not_not.mpr rfl

/-- Cotangent-bundle version of `not_isNonDegenerateAbnormalAt_modelGamma_zero` at `t = 0`. -/
theorem not_isNonDegenerateAbnormalLiftAt_modelGamma_zero {b : ℕ} (hb : 1 ≤ b)
    (lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens) :
    ¬ IsNonDegenerateAbnormalLiftAt (modelFrame b 0) (modelFrame b 1) modelGamma lam 0 := by
  rw [isNonDegenerateAbnormalLiftAt_iff]
  exact not_isNonDegenerateAbnormalAt_modelGamma_zero hb _

/-- Hypothesis-sharpness counterexample at `b = 0` (classical Montgomery–Martinet): when `b = 0`,
`[X₁, [X₁, X₂]](modelGamma 0) = (0, 0, 2) ≠ 0`, and the constant adjoint covector
`TauCeti.martinetCovector` (`dx₃`) satisfies `IsNonDegenerateAbnormalAt` at `t = 0`. -/
theorem isNonDegenerateAbnormalAt_modelGamma_zero_of_eq_zero :
    VectorField.lieBracket ℝ (modelFrame 0 0)
      (VectorField.lieBracket ℝ (modelFrame 0 0) (modelFrame 0 1)) (modelGamma 0) = (0, 0, 2) ∧
    IsNonDegenerateAbnormalAt (modelFrame 0 0) (modelFrame 0 1) modelGamma
      (fun _ ↦ TauCeti.martinetCovector) 0 := by
  have hb0 : VectorField.lieBracket ℝ (modelFrame 0 0)
      (VectorField.lieBracket ℝ (modelFrame 0 0) (modelFrame 0 1)) (modelGamma 0) = (0, 0, 2) := by
    rw [lieBracket_modelFrame_zero_iterated, modelGamma_apply]; simp
  refine ⟨hb0, ?_⟩
  rw [isNonDegenerateAbnormalAt_iff, hb0, lieBracket_modelFrame_one_iterated, modelGamma_apply]
  simp [TauCeti.martinetCovector_apply]

/-- Cotangent-bundle sharpness counterexample at `b = 0`: `modelGamma` admits a cotangent lift on
`(-1, 1)` in `T*modelManifoldOpens` satisfying `IsNonDegenerateAbnormalLiftAt` at `t = 0`. -/
theorem isNonDegenerateAbnormalLiftAt_modelGamma_zero_of_eq_zero :
    ∃ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens,
      IsCotangentLiftOn modelManifoldOpens lam modelGamma (Ioo (-1 : ℝ) 1) ∧
      IsNonDegenerateAbnormalLiftAt (modelFrame 0 0) (modelFrame 0 1) modelGamma lam 0 := by
  have hx₀ : modelGamma 0 ∈ modelManifoldOpens :=
    modelGamma_mem_modelManifoldOpens ⟨by norm_num, by norm_num⟩
  let lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens := fun s ↦ by
    classical
    exact if hs : modelGamma s ∈ modelManifoldOpens then
      cotangentOfCoord modelManifoldOpens (modelGamma s) hs TauCeti.martinetCovector
    else cotangentOfCoord modelManifoldOpens (modelGamma 0) hx₀ TauCeti.martinetCovector
  refine ⟨lam, isCotangentLiftOn_iff.mpr fun s hs ↦ ?_, ?_⟩
  · have hmem : modelGamma s ∈ modelManifoldOpens := modelGamma_mem_modelManifoldOpens hs
    have hdef : lam s =
        cotangentOfCoord modelManifoldOpens (modelGamma s) hmem TauCeti.martinetCovector := by
      dsimp only [lam]; exact dite_eq_left hmem
    rw [hdef, proj_cotangentOfCoord]
  · rw [isNonDegenerateAbnormalLiftAt_iff]
    have hdef0 : lam 0 =
        cotangentOfCoord modelManifoldOpens (modelGamma 0) hx₀ TauCeti.martinetCovector := by
      dsimp only [lam]; exact dite_eq_left hx₀
    have hcov0 : (TauCeti.CotangentBundle.openInclusion modelManifoldOpens (lam 0)).2.comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (lam 0).proj.1).symm.toContinuousLinearMap =
        TauCeti.martinetCovector := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hc := congrArg Prod.snd
        (cotangentCoord_cotangentOfCoord modelManifoldOpens (modelGamma 0) hx₀
          TauCeti.martinetCovector)
      rw [← hdef0] at hc
      change (TauCeti.CotangentBundle.openInclusion modelManifoldOpens (lam 0)).2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (lam 0).proj.1).symm v) = _
      rw [← cotangentCoord_snd_apply, hc]
    rw [isNonDegenerateAbnormalAt_iff, hcov0]
    exact isNonDegenerateAbnormalAt_iff.mp isNonDegenerateAbnormalAt_modelGamma_zero_of_eq_zero.2

/-! ### Section 3: Positive and Negative `[Nontrivial]` Witnesses -/

/-- Positive and negative witnesses on `[Nontrivial]` carriers for `IsNormalCurveOn`,
`IsStrictlyAbnormalCurveOn`, and `IsNonDegenerateAbnormalAt`. -/
theorem witnesses_normal_and_strictlyAbnormal :
    (IsNormalCurveOn modelBaseOpens (modelPsi 1) (modelMetric 1 (fun _ ↦ 0))
        modelGamma (Icc (-1 / 2) (1 / 2)) ∧
      ¬ IsNormalCurveOn modelBaseOpens (modelPsi 1) (modelMetric 1 (fun _ ↦ 1))
        modelGamma (Icc (-1 / 2) (1 / 2))) ∧
    (IsStrictlyAbnormalCurveOn (modelPsi 1) (modelMetric 1 (fun _ ↦ 1))
        (annihilatorOneForm modelBaseOpens (modelPsi 1) (contDiff_modelPsi 1).contDiffOn)
        modelGamma (Icc (-1 / 2) (1 / 2)) ∧
      ¬ IsStrictlyAbnormalCurveOn (modelPsi 1) (modelMetric 1 (fun _ ↦ 0))
        (annihilatorOneForm modelBaseOpens (modelPsi 1) (contDiff_modelPsi 1).contDiffOn)
        modelGamma (Icc (-1 / 2) (1 / 2))) ∧
    (IsNonDegenerateAbnormalAt (modelFrame 0 0) (modelFrame 0 1) modelGamma
        (fun _ ↦ TauCeti.martinetCovector) 0 ∧
      ¬ IsNonDegenerateAbnormalAt (modelFrame 1 0) (modelFrame 1 1) modelGamma
        (fun _ ↦ TauCeti.martinetCovector) 0) := by
  have hα0 : IsSmoothAlpha (fun _ ↦ (0 : ℝ)) :=
    isSmoothAlpha_iff.mpr ⟨contDiffOn_const, fun _ _ ↦ by norm_num⟩
  have hα1 : IsSmoothAlpha (fun _ ↦ (1 : ℝ)) :=
    isSmoothAlpha_iff.mpr ⟨contDiffOn_const, fun _ _ ↦ by norm_num⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨isNonDegenerateAbnormalAt_modelGamma_zero_of_eq_zero.2,
      not_isNonDegenerateAbnormalAt_modelGamma_zero le_rfl _⟩⟩
  · exact (isNormalCurveOn_modelGamma_Icc_iff 1 1 hα0 (by norm_num) (by norm_num)
      (by norm_num)).mpr fun _ _ ↦ rfl
  · rw [isNormalCurveOn_modelGamma_Icc_iff 1 1 hα1 (by norm_num) (by norm_num) (by norm_num)]
    intro h; have h0 := h 0 ⟨by norm_num, by norm_num⟩; norm_num at h0
  · rw [isStrictlyAbnormalCurveOn_modelGamma_Icc_iff 1 1 hα1 (by norm_num) (by norm_num)
      (by norm_num)]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, one_ne_zero⟩
  · rw [isStrictlyAbnormalCurveOn_modelGamma_Icc_iff 1 1 hα0 (by norm_num) (by norm_num)
      (by norm_num)]
    rintro ⟨_, _, hne⟩; exact hne rfl

end Papers.arxiv_2505_11284
