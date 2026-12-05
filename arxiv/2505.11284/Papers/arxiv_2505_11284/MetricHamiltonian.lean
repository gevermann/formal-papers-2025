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

public import Papers.arxiv_2505_11284.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Topology.Algebra.Module.BilinearForm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Sub-Riemannian Metrics, Projected Geodesics, Distances, and Geodesic Curves

Sub-Riemannian metrics, projected planar Riemannian metrics, and Carnot–Carathéodory lengths,
distances, length-minimizers, and geodesics for rank-`2` cylinder structures `(M, 𝒟, g)`:

1. **Smooth horizontal metrics and projected planar Riemannian geometry**:
   `Papers.«arxiv-2505.11284».IsSmoothHorizMetricOn`,
   `Papers.«arxiv-2505.11284».horizMetricEval`,
   `Papers.«arxiv-2505.11284».IsMetricVerticalInvariantOn`,
   `Papers.«arxiv-2505.11284».projectedBilinField`,
   `Papers.«arxiv-2505.11284».projectedRiemannianMetric`,
   `Papers.«arxiv-2505.11284».IsProjectedRiemannianGeodesicOn`.
2. **Sub-Riemannian length, Carnot–Carathéodory distance, length-minimizers, and geodesics**:
   `Papers.«arxiv-2505.11284».horizSpeed`, `Papers.«arxiv-2505.11284».subRiemannianLengthOn`,
   `Papers.«arxiv-2505.11284».subRiemannianEDist`, `Papers.«arxiv-2505.11284».subRiemannianDist`,
   `Papers.«arxiv-2505.11284».subRiemannianEDist_self`,
   `Papers.«arxiv-2505.11284».subRiemannianEDist_symm`,
   `Papers.«arxiv-2505.11284».IsLengthMinimizerOn`,
   `Papers.«arxiv-2505.11284».IsArcLengthMultipleOn`,
   `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn`,
   `Papers.«arxiv-2505.11284».IsLocallySubRiemannianGeodesicOn`.

## Main declarations

- `Papers.«arxiv-2505.11284».IsSmoothHorizMetricOn`, `Papers.«arxiv-2505.11284».horizMetricEval`,
  `Papers.«arxiv-2505.11284».IsMetricVerticalInvariantOn`,
  `Papers.«arxiv-2505.11284».projectedBilinField`,
  `Papers.«arxiv-2505.11284».projectedRiemannianMetric`,
  `Papers.«arxiv-2505.11284».IsProjectedRiemannianGeodesicOn`.
- `Papers.«arxiv-2505.11284».horizSpeed`, `Papers.«arxiv-2505.11284».subRiemannianLengthOn`,
  `Papers.«arxiv-2505.11284».subRiemannianEDist`, `Papers.«arxiv-2505.11284».subRiemannianDist`,
  `Papers.«arxiv-2505.11284».subRiemannianEDist_self`,
  `Papers.«arxiv-2505.11284».subRiemannianEDist_symm`,
  `Papers.«arxiv-2505.11284».IsLengthMinimizerOn`,
  `Papers.«arxiv-2505.11284».IsArcLengthMultipleOn`,
  `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn`,
  `Papers.«arxiv-2505.11284».IsLocallySubRiemannianGeodesicOn`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{eq:invariance_of_metric}`, `\label{eq:def_distance}`, `main.tex:222–243,
    313–319`):
    `Papers.«arxiv-2505.11284».IsSmoothHorizMetricOn`,
    `Papers.«arxiv-2505.11284».IsMetricVerticalInvariantOn`,
    `Papers.«arxiv-2505.11284».subRiemannianLengthOn`,
    `Papers.«arxiv-2505.11284».subRiemannianEDist`,
    `Papers.«arxiv-2505.11284».IsLengthMinimizerOn`,
    `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn`,
    `Papers.«arxiv-2505.11284».projectedRiemannianMetric`.
-/

public section

noncomputable section

open Bundle Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Smooth Horizontal Metrics and Projected Planar Riemannian Geometry -/

section SubRiemannianMetric
variable (Ω : Opens (ℝ × ℝ)) (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)

/-- A field `g` of bilinear forms in the `(X₁, X₂)` frame is a smooth Riemannian metric on `𝒟`
over `cylinderOpens Ω` if `g` is `C^∞` on `cylinderOpens Ω`, symmetric, and pointwise coercive. -/
def IsSmoothHorizMetricOn : Prop :=
  ContDiffOn ℝ ∞ g (cylinderOpens Ω) ∧
    (∀ x ∈ cylinderOpens Ω, ∀ u v : ℝ × ℝ, g x u v = g x v u) ∧
    ∀ x ∈ cylinderOpens Ω, IsCoercive (g x)
theorem isSmoothHorizMetricOn_def :
    IsSmoothHorizMetricOn Ω g = (ContDiffOn ℝ ∞ g (cylinderOpens Ω) ∧
      (∀ x ∈ cylinderOpens Ω, ∀ u v : ℝ × ℝ, g x u v = g x v u) ∧
      ∀ x ∈ cylinderOpens Ω, IsCoercive (g x)) := by rfl
@[simp, grind =] theorem isSmoothHorizMetricOn_iff {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} :
    IsSmoothHorizMetricOn Ω g ↔ ContDiffOn ℝ ∞ g (cylinderOpens Ω) ∧
      (∀ x ∈ cylinderOpens Ω, ∀ u v : ℝ × ℝ, g x u v = g x v u) ∧
      ∀ x ∈ cylinderOpens Ω, IsCoercive (g x) := by rfl

section MetricProps
omit Ω g
variable {Ω' : Opens (ℝ × ℝ)} {g' : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
theorem IsSmoothHorizMetricOn.contDiffOn (hg : IsSmoothHorizMetricOn Ω' g') :
    ContDiffOn ℝ ∞ g' (cylinderOpens Ω') := hg.1
theorem IsSmoothHorizMetricOn.symm (hg : IsSmoothHorizMetricOn Ω' g') {x : ℝ × ℝ × ℝ}
    (hx : x ∈ cylinderOpens Ω') (u v : ℝ × ℝ) : g' x u v = g' x v u := hg.2.1 x hx u v
theorem IsSmoothHorizMetricOn.coercive (hg : IsSmoothHorizMetricOn Ω' g') {x : ℝ × ℝ × ℝ}
    (hx : x ∈ cylinderOpens Ω') : IsCoercive (g' x) := hg.2.2 x hx

/-- Strict diagonal positivity of a smooth horizontal metric at `x ∈ cylinderOpens Ω`. -/
theorem IsSmoothHorizMetricOn.pos (hg : IsSmoothHorizMetricOn Ω' g') {x : ℝ × ℝ × ℝ}
    (hx : x ∈ cylinderOpens Ω') {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < g' x u u :=
  (hg.coercive hx).apply_self_pos hu

/-- Diagonal nonnegativity of a smooth horizontal metric at `x ∈ cylinderOpens Ω`. -/
theorem IsSmoothHorizMetricOn.nonneg (hg : IsSmoothHorizMetricOn Ω' g') {x : ℝ × ℝ × ℝ}
    (hx : x ∈ cylinderOpens Ω') (u : ℝ × ℝ) : 0 ≤ g' x u u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · exact (hg.pos hx hu).le

/-- Musical invertibility `(g x).IsInvertible` on `cylinderOpens Ω`. -/
theorem IsSmoothHorizMetricOn.isInvertible (hg : IsSmoothHorizMetricOn Ω' g') {x : ℝ × ℝ × ℝ}
    (hx : x ∈ cylinderOpens Ω') : (g' x).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_pos fun _ hu ↦ hg.pos hx hu

end MetricProps
omit Ω in
/-- Evaluation of the horizontal frame metric `g` on ambient vectors `v, w : ℝ³` at `x : ℝ³` via
their `(X₁, X₂)` horizontal coordinates `(v₁, v₂)` and `(w₁, w₂)`. -/
def horizMetricEval (x v w : ℝ × ℝ × ℝ) : ℝ := g x (v.1, v.2.1) (w.1, w.2.1)
omit Ω g in theorem horizMetricEval_def (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    horizMetricEval g = fun x v w ↦ g x (v.1, v.2.1) (w.1, w.2.1) := by rfl
@[simp, grind =] theorem horizMetricEval_apply
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (x v w : ℝ × ℝ × ℝ) :
    horizMetricEval g x v w = g x (v.1, v.2.1) (w.1, w.2.1) := by rfl

omit Ω g in
/-- Evaluation of `horizMetricEval` on `horizFrame ψ` basis vectors recovers the matrix entries of
`g x` on `(1, 0)` and `(0, 1)`. -/
theorem horizMetricEval_horizFrame (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (ψ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (i j : Fin 2) :
    horizMetricEval g x (horizFrame ψ i x) (horizFrame ψ j x) =
      g x (if i = 0 then (1, 0) else (0, 1)) (if j = 0 then (1, 0) else (0, 1)) := by
  fin_cases i <;> fin_cases j <;> simp

/-- Vertical invariance of the horizontal metric `g` on `cylinderOpens Ω`: `∂(g(u, v))/∂x₃ = 0`
for all `x ∈ cylinderOpens Ω` and `u, v ∈ ℝ × ℝ`. -/
def IsMetricVerticalInvariantOn : Prop :=
  ∀ x ∈ cylinderOpens Ω, ∀ u v : ℝ × ℝ, partialX3 (fun y ↦ g y u v) x = 0
omit Ω g in theorem isMetricVerticalInvariantOn_def (Ω : Opens (ℝ × ℝ))
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    IsMetricVerticalInvariantOn Ω g =
      ∀ x ∈ cylinderOpens Ω, ∀ u v : ℝ × ℝ, partialX3 (fun y ↦ g y u v) x = 0 := by rfl
@[simp, grind =] theorem isMetricVerticalInvariantOn_iff {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} :
    IsMetricVerticalInvariantOn Ω g ↔
      ∀ x ∈ cylinderOpens Ω, ∀ u v : ℝ × ℝ, partialX3 (fun y ↦ g y u v) x = 0 := by rfl

omit Ω g in
/-- If `g` is smooth and vertically invariant on `cylinderOpens Ω`, then `g (q₁, q₂, z) =
g (q₁, q₂, 0)` for all `q ∈ Ω` and `z ∈ ℝ`. -/
theorem IsMetricVerticalInvariantOn.apply_vertical_eq {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hg : IsSmoothHorizMetricOn Ω g) (hinv : IsMetricVerticalInvariantOn Ω g)
    {q : ℝ × ℝ} (hq : q ∈ Ω) (z : ℝ) :
    g (q.1, q.2, z) = g (q.1, q.2, 0) := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hdiff : DifferentiableOn ℝ (fun y ↦ g y u v) (cylinderOpens Ω) :=
    ((hg.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const).differentiableOn
      (by simp)
  have hinv_uv : IsVerticalInvariantOn Ω (fun y ↦ g y u v) :=
    isVerticalInvariantOn_iff.mpr fun x hx ↦ hinv x hx u v
  have hq0 : (q.1, q.2, (0 : ℝ)) ∈ cylinderOpens Ω := mem_cylinderOpens_iff.mpr hq
  exact hinv_uv.apply_vertical_eq hdiff hq0 z

omit Ω in
/-- Projected planar bilinear form field `ḡ_q := g_{(q₁, q₂, 0)}` on `ℝ × ℝ`. -/
def projectedBilinField (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := g (q.1, q.2, 0)
omit Ω g in theorem projectedBilinField_def (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    projectedBilinField g = fun q : ℝ × ℝ ↦ g (q.1, q.2, 0) := by rfl
@[simp, grind =] theorem projectedBilinField_apply
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (q : ℝ × ℝ) :
    projectedBilinField g q = g (q.1, q.2, 0) := by rfl

omit Ω g in
/-- When `IsSmoothHorizMetricOn Ω g` holds, `projectedBilinField g` is `C^∞` on `Ω`. -/
theorem IsSmoothHorizMetricOn.contDiffOn_projectedBilinField {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g) :
    ContDiffOn ℝ ∞ (projectedBilinField g) Ω := by
  have hinc : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  exact hg.contDiffOn.comp hinc.contDiffOn fun q hq ↦ mem_cylinderOpens_iff.mpr hq

omit Ω g in
private theorem trivializationAt_symm_plane (x y v : ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : (ℝ × ℝ) → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, ℝ × ℝ)) (by simp)

omit Ω g in
/-- Canonical `TauCeti` smooth (`C^∞`) Riemannian metric `ḡ` on the open planar domain `Ω` induced
by `projectedBilinField g`. -/
def projectedRiemannianMetric {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun q : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q) where
  inner := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
    (fun y : ℝ × ℝ ↦
      let e := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) y
      e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
        (projectedBilinField g y)) Ω
  symm q v w := by
    have hq0 : (q.1.1, q.1.2, (0 : ℝ)) ∈ cylinderOpens Ω := mem_cylinderOpens_iff.mpr q.2
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply, projectedBilinField_apply]
    exact hg.symm hq0 _ _
  pos q v hv := by
    have hq0 : (q.1.1, q.1.2, (0 : ℝ)) ∈ cylinderOpens Ω := mem_cylinderOpens_iff.mpr q.2
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) q).trans
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) q.1)
    have hv' : e v ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hv
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply, projectedBilinField_apply]
    exact hg.pos hq0 hv'
  isVonNBounded q := by
    have hq0 : (q.1.1, q.1.2, (0 : ℝ)) ∈ cylinderOpens Ω := mem_cylinderOpens_iff.mpr q.2
    obtain ⟨C, hC, h⟩ := hg.coercive hq0
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) q).trans
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) q.1)
    refine ((NormedSpace.isVonNBounded_ball ℝ (ℝ × ℝ) √(1 / C)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    have hv' : g (q.1.1, q.1.2, 0) (e v) (e v) < 1 := by
      simpa only [Set.mem_ofPred_eq, TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearEquiv.refl_apply, projectedBilinField_apply,
        ContinuousLinearEquiv.trans_apply, e] using hv
    have hle : C * ‖e v‖ ^ 2 ≤ g (q.1.1, q.1.2, 0) (e v) (e v) := by
      simpa [sq, mul_assoc] using h (e v)
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
    linarith
  contMDiff q := by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_section_iff]
    have hcd : ContDiffAt ℝ ∞ (projectedBilinField g) q.1 :=
      (hg.contDiffOn_projectedBilinField q.1 q.2).contDiffAt (Ω.isOpen.mem_nhds q.2)
    refine hcd.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_plane, ContinuousLinearEquiv.arrowCongr_apply]

@[simp, grind =] theorem projectedRiemannianMetric_inner {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (q : Ω) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    (projectedRiemannianMetric hg).inner q v w = projectedBilinField g q.1
      (NormedSpace.fromTangentSpace q.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) q v))
      (NormedSpace.fromTangentSpace q.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) q w)) := by
  rw [projectedRiemannianMetric, TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]; rfl

omit Ω g in
/-- A curve `γbar : ℝ → Ω` is a Riemannian geodesic on `I ⊆ ℝ` for `projectedRiemannianMetric hg`
if its Levi-Civita covariant acceleration within `I` vanishes. -/
def IsProjectedRiemannianGeodesicOn {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (γbar : ℝ → Ω) (I : Set ℝ) : Prop :=
  let instRiem : RiemannianBundle (fun q : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    ⟨(projectedRiemannianMetric hg).toRiemannianMetric⟩
  @TauCeti.Manifold.IsGeodesicCurveOn (ℝ × ℝ) _ _ _ (ℝ × ℝ) _ 𝓘(ℝ, ℝ × ℝ) Ω _ _ _
    instRiem ⟨(projectedRiemannianMetric hg).inner, (projectedRiemannianMetric hg).contMDiff.of_le
      (by norm_num), fun _ _ _ ↦ rfl⟩ γbar I
omit Ω g in theorem isProjectedRiemannianGeodesicOn_def {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (γbar : ℝ → Ω) (I : Set ℝ) :
    IsProjectedRiemannianGeodesicOn hg γbar I =
      (let instRiem : RiemannianBundle (fun q : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
        ⟨(projectedRiemannianMetric hg).toRiemannianMetric⟩
      @TauCeti.Manifold.IsGeodesicCurveOn (ℝ × ℝ) _ _ _ (ℝ × ℝ) _ 𝓘(ℝ, ℝ × ℝ) Ω _ _ _
        instRiem ⟨(projectedRiemannianMetric hg).inner,
          (projectedRiemannianMetric hg).contMDiff.of_le (by norm_num), fun _ _ _ ↦ rfl⟩
        γbar I) := by rfl
@[simp, grind =] theorem isProjectedRiemannianGeodesicOn_iff {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {γbar : ℝ → Ω} {I : Set ℝ} :
    IsProjectedRiemannianGeodesicOn hg γbar I ↔
      (let instRiem : RiemannianBundle (fun q : Ω ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
        ⟨(projectedRiemannianMetric hg).toRiemannianMetric⟩
      @TauCeti.Manifold.IsGeodesicCurveOn (ℝ × ℝ) _ _ _ (ℝ × ℝ) _ 𝓘(ℝ, ℝ × ℝ) Ω _ _ _
        instRiem ⟨(projectedRiemannianMetric hg).inner,
          (projectedRiemannianMetric hg).contMDiff.of_le (by norm_num), fun _ _ _ ↦ rfl⟩
        γbar I) := by rfl

end SubRiemannianMetric

/-! ### Section 2: Sub-Riemannian Length, Distance, Minimizers, and Geodesics -/

section LengthDistanceGeodesics
variable (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
  (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)

omit Ω ψ in
/-- Horizontal speed `g_{η(t)}(η'(t), η'(t))^{1/2}` of a curve `η : ℝ → ℝ³` at time `t`. -/
def horizSpeed (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (horizMetricEval g (η t) (deriv η t) (deriv η t))
omit Ω ψ in theorem horizSpeed_def (η : ℝ → ℝ × ℝ × ℝ) :
    horizSpeed g η = fun t ↦ Real.sqrt (horizMetricEval g (η t) (deriv η t) (deriv η t)) := by rfl
@[simp, grind =] theorem horizSpeed_apply (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    horizSpeed g η t = Real.sqrt (horizMetricEval g (η t) (deriv η t) (deriv η t)) := by rfl
omit Ω ψ in
/-- `horizSpeed` is everywhere nonnegative. -/
theorem horizSpeed_nonneg (η : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : 0 ≤ horizSpeed g η t := Real.sqrt_nonneg _
omit Ω ψ in
/-- Sub-Riemannian length `L(η|_{[t₁, t₂]}) = ∫_{t₁}^{t₂} horizSpeed g η t dt` on `[t₁, t₂]`. -/
def subRiemannianLengthOn (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) : ℝ := ∫ t in t₁..t₂, horizSpeed g η t
omit Ω ψ in theorem subRiemannianLengthOn_def (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    subRiemannianLengthOn g η t₁ t₂ = ∫ t in t₁..t₂, horizSpeed g η t := by rfl
@[simp, grind =] theorem subRiemannianLengthOn_apply
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    subRiemannianLengthOn g η t₁ t₂ = ∫ t in t₁..t₂, horizSpeed g η t := by rfl
omit Ω ψ g in
/-- When `t₁ ≤ t₂`, `subRiemannianLengthOn g η t₁ t₂` is nonnegative. -/
theorem subRiemannianLengthOn_nonneg {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) : 0 ≤ subRiemannianLengthOn g η t₁ t₂ :=
  intervalIntegral.integral_nonneg hle fun t _ ↦ horizSpeed_nonneg g η t

/-- Extended Carnot–Carathéodory distance `d_e(x, y) ∈ ℝ≥0∞` on `cylinderOpens Ω`. -/
def subRiemannianEDist (x y : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  sInf ((fun η ↦ ENNReal.ofReal (subRiemannianLengthOn g η 0 1)) ''
    {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = x ∧ η 1 = y})
theorem subRiemannianEDist_def (x y : ℝ × ℝ × ℝ) :
    subRiemannianEDist Ω ψ g x y =
      sInf ((fun η ↦ ENNReal.ofReal (subRiemannianLengthOn g η 0 1)) ''
        {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = x ∧ η 1 = y}) := by rfl
@[simp, grind =] theorem subRiemannianEDist_apply (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ × ℝ × ℝ) :
    subRiemannianEDist Ω ψ g x y =
      sInf ((fun η ↦ ENNReal.ofReal (subRiemannianLengthOn g η 0 1)) ''
        {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = x ∧ η 1 = y}) := by rfl
/-- Indexed-infimum formulation of `subRiemannianEDist`. -/
theorem subRiemannianEDist_eq_iInf (x y : ℝ × ℝ × ℝ) :
    subRiemannianEDist Ω ψ g x y =
      ⨅ η ∈ {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = x ∧ η 1 = y},
        ENNReal.ofReal (subRiemannianLengthOn g η 0 1) := sInf_image

/-- Real-valued sub-Riemannian distance `d(x, y) = (subRiemannianEDist Ω ψ g x y).toReal`. -/
def subRiemannianDist (x y : ℝ × ℝ × ℝ) : ℝ := (subRiemannianEDist Ω ψ g x y).toReal
theorem subRiemannianDist_def (x y : ℝ × ℝ × ℝ) :
    subRiemannianDist Ω ψ g x y = (subRiemannianEDist Ω ψ g x y).toReal := by rfl
@[simp, grind =] theorem subRiemannianDist_apply (Ω : Opens (ℝ × ℝ)) (ψ : (ℝ × ℝ × ℝ) → ℝ)
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ × ℝ × ℝ) :
    subRiemannianDist Ω ψ g x y = (subRiemannianEDist Ω ψ g x y).toReal := by rfl

omit Ω ψ g in
/-- Every horizontal AC curve `η : [0, 1] → M` from `x` to `y` bounds `subRiemannianEDist` above
by its length. -/
theorem subRiemannianEDist_le_length {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ → ℝ × ℝ × ℝ} {x y : ℝ × ℝ × ℝ}
    (hη : IsHorizontalACCurveOn Ω ψ η 0 1) (h0 : η 0 = x) (h1 : η 1 = y) :
    subRiemannianEDist Ω ψ g x y ≤ ENNReal.ofReal (subRiemannianLengthOn g η 0 1) :=
  sInf_le ⟨η, ⟨hη, h0, h1⟩, rfl⟩

/-- `subRiemannianEDist Ω ψ g x x = 0` for every point `x ∈ cylinderOpens Ω`. -/
theorem subRiemannianEDist_self {x : ℝ × ℝ × ℝ} (hx : x ∈ cylinderOpens Ω) :
    subRiemannianEDist Ω ψ g x x = 0 := by
  refine le_antisymm ?_ bot_le
  have hac : IsHorizontalACCurveOn Ω ψ (fun _ ↦ x) 0 1 :=
    isHorizontalACCurveOn_iff.mpr ⟨zero_le_one, fun _ _ ↦ hx,
      (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t ↦ by rw [deriv_const]; exact Submodule.zero_mem _⟩
  have h0 : g x (0, 0) (0, 0) = 0 := by change g x (0 : ℝ × ℝ) (0 : ℝ × ℝ) = 0; simp
  have hlen : subRiemannianLengthOn g (fun _ ↦ x) 0 1 = 0 := by simp [horizSpeed_apply, h0]
  have hle := subRiemannianEDist_le_length (g := g) hac rfl rfl
  rwa [hlen, ENNReal.ofReal_zero] at hle

omit Ω ψ g in
private lemma isHorizontalACCurveOn_reverse {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {w : ℝ → ℝ × ℝ × ℝ} (hw : IsHorizontalACCurveOn Ω ψ w 0 1) :
    IsHorizontalACCurveOn Ω ψ (fun r ↦ w (1 - r)) 0 1 := by
  rcases isHorizontalACCurveOn_iff.mp hw with ⟨_, hw_mem, hw_ac, hw_deriv⟩
  have hmap : MapsTo (fun r : ℝ ↦ (-1 : ℝ) * r + 1) (uIcc (0 : ℝ) 1) (uIcc (0 : ℝ) 1) := by
    intro r hr; rw [uIcc_of_le zero_le_one] at hr ⊢; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hrev_ac : AbsolutelyContinuousOnInterval (fun r ↦ w (1 - r)) 0 1 := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hw_ac.comp_affine (-1) 1 hmap
  refine isHorizontalACCurveOn_iff.mpr ⟨zero_le_one, fun r hr ↦ hw_mem (1 - r)
    ⟨by linarith [hr.2], by linarith [hr.1]⟩, hrev_ac, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hw_deriv ⊢
  have hpull := (volume.measurePreserving_sub_left (1 : ℝ)).quasiMeasurePreserving.ae hw_deriv
  filter_upwards [hpull] with r hr hrm
  rw [deriv_comp_const_sub w (1 : ℝ) r]
  exact Submodule.neg_mem _ (hr ⟨by linarith [hrm.2], by linarith [hrm.1]⟩)

omit Ω ψ g in
private lemma subRiemannianLengthOn_reverse {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (w : ℝ → ℝ × ℝ × ℝ) :
    subRiemannianLengthOn g (fun r ↦ w (1 - r)) 0 1 = subRiemannianLengthOn g w 0 1 := by
  rw [subRiemannianLengthOn_apply, subRiemannianLengthOn_apply]
  have hspeed : ∀ r, horizSpeed g (fun u ↦ w (1 - u)) r = horizSpeed g w (1 - r) := fun r ↦ by
    rw [horizSpeed_apply, horizSpeed_apply, horizMetricEval_apply, horizMetricEval_apply,
      deriv_comp_const_sub]
    have hneg : ((-deriv w (1 - r)).1, (-deriv w (1 - r)).2.1) =
        -((deriv w (1 - r)).1, (deriv w (1 - r)).2.1) := by ext <;> simp
    rw [hneg]; simp only [map_neg, neg_apply, neg_neg]
  simp_rw [hspeed]
  simpa using intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u ↦ horizSpeed g w u) (1 : ℝ)

/-- Symmetry of the extended sub-Riemannian distance `subRiemannianEDist Ω ψ g x y`. -/
theorem subRiemannianEDist_symm (x y : ℝ × ℝ × ℝ) :
    subRiemannianEDist Ω ψ g x y = subRiemannianEDist Ω ψ g y x := by
  have hle : ∀ u v : ℝ × ℝ × ℝ,
      subRiemannianEDist Ω ψ g u v ≤ subRiemannianEDist Ω ψ g v u := by
    intro u v
    by_cases hne : {η : ℝ → ℝ × ℝ × ℝ |
        IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = v ∧ η 1 = u}.Nonempty
    · rw [subRiemannianEDist_apply, subRiemannianEDist_apply]
      refine le_csInf (let ⟨η, hη⟩ := hne; ⟨_, η, hη, rfl⟩) ?_
      rintro _ ⟨η, ⟨hη, h0, h1⟩, rfl⟩
      have hmem : ENNReal.ofReal (subRiemannianLengthOn g (fun r ↦ η (1 - r)) 0 1) ∈
          (fun w ↦ ENNReal.ofReal (subRiemannianLengthOn g w 0 1)) ''
            {w : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ w 0 1 ∧ w 0 = u ∧ w 1 = v} :=
        ⟨fun r ↦ η (1 - r),
          ⟨isHorizontalACCurveOn_reverse hη, by simpa using h1, by simpa using h0⟩, rfl⟩
      have hcs := csInf_le' hmem
      rw [subRiemannianLengthOn_reverse (g := g) η] at hcs
      exact hcs
    · have hempty : {η : ℝ → ℝ × ℝ × ℝ |
          IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = v ∧ η 1 = u} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [subRiemannianEDist_apply (x := v) (y := u), hempty, Set.image_empty, sInf_empty]
      exact le_top
  exact le_antisymm (hle x y) (hle y x)

/-- A curve `η` on `[t₁, t₂]` is a sub-Riemannian length minimizer if it is a horizontal AC curve
whose length equals the extended sub-Riemannian distance between `η(t₁)` and `η(t₂)`. -/
def IsLengthMinimizerOn (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) : Prop :=
  IsHorizontalACCurveOn Ω ψ η t₁ t₂ ∧
    ENNReal.ofReal (subRiemannianLengthOn g η t₁ t₂) = subRiemannianEDist Ω ψ g (η t₁) (η t₂)
theorem isLengthMinimizerOn_def (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    IsLengthMinimizerOn Ω ψ g η t₁ t₂ = (IsHorizontalACCurveOn Ω ψ η t₁ t₂ ∧
      ENNReal.ofReal (subRiemannianLengthOn g η t₁ t₂) =
        subRiemannianEDist Ω ψ g (η t₁) (η t₂)) := by rfl
@[simp, grind =] theorem isLengthMinimizerOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} :
    IsLengthMinimizerOn Ω ψ g η t₁ t₂ ↔ IsHorizontalACCurveOn Ω ψ η t₁ t₂ ∧
      ENNReal.ofReal (subRiemannianLengthOn g η t₁ t₂) =
        subRiemannianEDist Ω ψ g (η t₁) (η t₂) := by rfl

omit Ω ψ in
/-- `η` is parameterized by a multiple of arc-length on `[t₁, t₂]` if `horizSpeed g η = c` a.e.
on `[t₁, t₂]` for some constant `c ≥ 0`. -/
def IsArcLengthMultipleOn (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) : Prop :=
  ∃ c ≥ 0, ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = c
omit Ω ψ in theorem isArcLengthMultipleOn_def (η : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ) :
    IsArcLengthMultipleOn g η t₁ t₂ =
      ∃ c ≥ 0, ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = c := by rfl
@[simp, grind =] theorem isArcLengthMultipleOn_iff
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} :
    IsArcLengthMultipleOn g η t₁ t₂ ↔
      ∃ c ≥ 0, ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = c := by rfl

/-- A horizontal curve `η` on a nonempty interval `J ⊆ ℝ` is a sub-Riemannian geodesic on `J` if
it is an isometric embedding `d_e(η(s), η(t)) = |s - t|` of `J` into `(M, d_e)`. -/
def IsSubRiemannianGeodesicOn (η : ℝ → ℝ × ℝ × ℝ) (J : Set ℝ) : Prop :=
  IsHorizontalOnInterval Ω ψ η J ∧
    ∀ s ∈ J, ∀ t ∈ J, subRiemannianEDist Ω ψ g (η s) (η t) = ENNReal.ofReal |s - t|
theorem isSubRiemannianGeodesicOn_def (η : ℝ → ℝ × ℝ × ℝ) (J : Set ℝ) :
    IsSubRiemannianGeodesicOn Ω ψ g η J = (IsHorizontalOnInterval Ω ψ η J ∧
      ∀ s ∈ J, ∀ t ∈ J, subRiemannianEDist Ω ψ g (η s) (η t) = ENNReal.ofReal |s - t|) := by rfl
@[simp, grind =] theorem isSubRiemannianGeodesicOn_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} :
    IsSubRiemannianGeodesicOn Ω ψ g η J ↔ IsHorizontalOnInterval Ω ψ η J ∧
      ∀ s ∈ J, ∀ t ∈ J, subRiemannianEDist Ω ψ g (η s) (η t) = ENNReal.ofReal |s - t| := by rfl

/-- A horizontal curve `η` on `I ⊆ ℝ` is locally a sub-Riemannian geodesic on `I` if every `t ∈ I`
admits `δ > 0` such that `η` is a sub-Riemannian geodesic on `I ∩ [t - δ, t + δ]`. -/
def IsLocallySubRiemannianGeodesicOn (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsHorizontalOnInterval Ω ψ η I ∧
    ∀ t ∈ I, ∃ δ > 0, IsSubRiemannianGeodesicOn Ω ψ g η (I ∩ Icc (t - δ) (t + δ))
theorem isLocallySubRiemannianGeodesicOn_def (η : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsLocallySubRiemannianGeodesicOn Ω ψ g η I = (IsHorizontalOnInterval Ω ψ η I ∧
      ∀ t ∈ I, ∃ δ > 0, IsSubRiemannianGeodesicOn Ω ψ g η (I ∩ Icc (t - δ) (t + δ))) := by rfl
@[simp, grind =] theorem isLocallySubRiemannianGeodesicOn_iff {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsLocallySubRiemannianGeodesicOn Ω ψ g η I ↔ IsHorizontalOnInterval Ω ψ η I ∧
      ∀ t ∈ I, ∃ δ > 0, IsSubRiemannianGeodesicOn Ω ψ g η (I ∩ Icc (t - δ) (t + δ)) := by rfl

omit Ω ψ g in
/-- Every global sub-Riemannian geodesic on `I` is locally a sub-Riemannian geodesic on `I`. -/
theorem IsSubRiemannianGeodesicOn.isLocallySubRiemannianGeodesicOn {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsSubRiemannianGeodesicOn Ω ψ g η I) :
    IsLocallySubRiemannianGeodesicOn Ω ψ g η I := by
  have hhor := isHorizontalOnInterval_iff.mp h.1
  exact ⟨h.1, fun t ht ↦ ⟨1, zero_lt_one,
    h.1.mono ⟨t, ht, by linarith, by linarith⟩ (hhor.2.1.inter ordConnected_Icc) inter_subset_left,
    fun s hs r hr ↦ h.2 s hs.1 r hr.1⟩⟩

end LengthDistanceGeodesics

end Papers.arxiv_2505_11284
