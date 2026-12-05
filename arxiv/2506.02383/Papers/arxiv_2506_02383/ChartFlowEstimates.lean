module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2506_02383.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Chart and Flow Norm Estimates on Closed Riemannian Manifolds

Develops uniform finite-atlas chart-to-metric comparisons, local Lipschitz bounds for $C^1$ vector
fields on compact boundaryless Riemannian manifolds, and Gronwall norm distortion bounds along
flows.

## Main declarations

- `Papers.arxiv_2506_02383.exists_radius_norm_vecField_between`: Lemma `wendy` / inequality
  `metanfeta`, showing that for a $C^1$ vector field `X` on a closed Riemannian manifold `M`,
  there exists `r₀ > 0` such that `dist a b ≤ r₀ * ‖X a‖` implies
  `(1 / 2) * ‖X a‖ ≤ ‖X b‖ ∧ ‖X b‖ ≤ 2 * ‖X a‖`.
- `Papers.arxiv_2506_02383.exists_exp_norm_flowOfVecField_bounds`: inequality `cope`, bounding
  `C⁻¹ * exp (-L * |s|) * ‖X z‖ ≤ ‖X (φ_s z)‖ ≤ C * exp (L * |s|) * ‖X z‖` along all trajectories.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 2.3: Lemma `\label{wendy}` (`\eqref{metanfeta}`) and inequality
`\eqref{cope}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section ChartAndFlowNormEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [CompactSpace M]

omit [CompleteSpace E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- For a boundaryless manifold `M`, the target of `extChartAt I x` is a neighborhood of
`extChartAt I x x`. -/
lemma extChartAt_target_mem_nhds_of_boundaryless (x : M) :
    (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := by
  rw [← nhdsWithin_eq_nhds.mpr
    (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)]
  exact extChartAt_target_mem_nhdsWithin x

/-- Coordinate representation of a vector field `X` in the extended chart `extChartAt I p`. -/
noncomputable def localCoordVecField (p : M) (X : (x : M) → TangentSpace I x) (z : E) : E :=
  tangentCoordChange I ((extChartAt I p).symm z) p ((extChartAt I p).symm z)
    (X ((extChartAt I p).symm z))

omit [CompleteSpace E] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- In `extChartAt I p`, `X y` equals `localCoordVecField p X (extChartAt I p y)` via
the tangent trivialization at `p`. -/
lemma trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (p : M)
    (X : (x : M) → TangentSpace I x) {y : M} (hy : y ∈ (extChartAt I p).source) :
    (trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y (X y) =
      localCoordVecField p X (extChartAt I p y) := by
  have hsrc : y ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc,
    (hasMFDerivAt_extChartAt hsrc).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hsrc]
  dsimp only [localCoordVecField]
  rw [(extChartAt I p).left_inv hy]
  rfl

omit [CompleteSpace E] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
private lemma trivializationAt_comp_symmL_self (p : M) :
    ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ p) ∘L
      ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).symmL ℝ p) =
      ContinuousLinearMap.id ℝ E := by
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  have hp : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  ext v
  have h1 := (T.continuousLinearEquivAt ℝ p hp).apply_symm_apply v
  simp only [Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearEquivAt_symm_apply] at h1
  change (T.linearMapAt ℝ p) ((T.symmL ℝ p) v) = v
  simp only [Trivialization.linearMapAt_apply, hp, ite_true, T.symmL_apply hp, h1]

omit [CompleteSpace E] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
private lemma trivializationAt_symmL_comp_self (p y : M)
    (hy : y ∈ (trivializationAt E (fun x : M ↦ TangentSpace I x) p).baseSet) :
    ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).symmL ℝ y) ∘L
      ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) := by
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  ext w
  have h1 := (T.continuousLinearEquivAt ℝ y hy).symm_apply_apply w
  simp only [Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearEquivAt_symm_apply] at h1
  change (T.symmL ℝ y) ((T.linearMapAt ℝ y) w) = w
  simp only [Trivialization.linearMapAt_apply, hy, ite_true, T.symmL_apply hy, h1]

omit [CompleteSpace E] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- Derivative of an integral curve of `X` composed with `extChartAt I p`. -/
lemma hasDerivAt_extChartAt_of_isMIntegralCurveAt {p : M}
    {X : (x : M) → TangentSpace I x} {γ : ℝ → M} {t : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (γ t))))
    (hsrc : γ t ∈ (extChartAt I p).source) :
    HasDerivAt (fun u ↦ extChartAt I p (γ u))
      (localCoordVecField p X (extChartAt I p (γ t))) t := by
  have hsrc' : γ t ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasMFDerivAt_iff_hasFDerivAt.mp
  refine ((hasMFDerivAt_extChartAt (I := I) hsrc').comp t hγ).congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun (a : TangentSpace 𝓘(ℝ, ℝ) t) ↦ ?_
  let r : ℝ := a
  change (mfderiv% (chartAt H p) (γ t))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (γ t))) r) =
    (ContinuousLinearMap.toSpanSingleton ℝ (localCoordVecField p X (extChartAt I p (γ t)))) r
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_apply_eq_self]
  rw [map_smul, mfderiv_chartAt_eq_tangentCoordChange hsrc']
  dsimp only [localCoordVecField]
  rw [(extChartAt I p).left_inv hsrc]
  rfl

omit [CompleteSpace E] [CompactSpace M] in
/-- Local uniform chart, metric, and vector-field Lipschitz constants around any point `p : M`. -/
private lemma exists_local_chart_constants (p : M) (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (δ Mup Aup Bup L : ℝ),
      0 < δ ∧ 1 ≤ Mup ∧ 1 ≤ Aup ∧ 1 ≤ Bup ∧ 0 ≤ L ∧
      Metric.ball p (2 * δ) ⊆ (extChartAt I p).source ∧
      (∀ a ∈ Metric.ball p (2 * δ), ∀ b ∈ Metric.ball p (2 * δ),
        ‖extChartAt I p b - extChartAt I p a‖ ≤ Mup * dist a b) ∧
      (∀ a ∈ Metric.ball p (2 * δ), ∀ b ∈ Metric.ball p (2 * δ),
        dist a b ≤ Aup * ‖extChartAt I p b - extChartAt I p a‖) ∧
      (∀ y ∈ Metric.ball p (2 * δ), ∀ w : TangentSpace I y,
        ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y w‖ ≤
          Bup * ‖w‖) ∧
      (∀ y ∈ Metric.ball p (2 * δ), ∀ w : TangentSpace I y,
        ‖w‖ ≤ Bup *
          ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y w‖) ∧
      (∀ y ∈ Metric.ball p (2 * δ), ∀ w : TangentSpace I y,
        ‖((trivializationAt E (fun x : M ↦ TangentSpace I x) p).symmL ℝ p)
          ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y w)‖ ≤
          (9 / 8 : ℝ) * ‖w‖) ∧
      (∀ y ∈ Metric.ball p (2 * δ), ∀ w : TangentSpace I y,
        ‖w‖ ≤ (9 / 8 : ℝ) *
          ‖((trivializationAt E (fun x : M ↦ TangentSpace I x) p).symmL ℝ p)
            ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y w)‖) ∧
      (∀ a ∈ Metric.ball p (2 * δ), ∀ b ∈ Metric.ball p (2 * δ),
        ‖localCoordVecField p X (extChartAt I p b) - localCoordVecField p X (extChartAt I p a)‖ ≤
          L * ‖extChartAt I p b - extChartAt I p a‖) := by
  set φ := extChartAt I p
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  have h1 : ∀ᶠ y in 𝓝 p,
      ‖(T.symmL ℝ p) ∘L (T.continuousLinearMapAt ℝ y)‖ < (9 / 8 : ℝ) :=
    eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : M ↦ TangentSpace I x) p
      (by norm_num)
  have h2 : ∀ᶠ y in 𝓝 p,
      ‖(T.symmL ℝ y) ∘L (T.continuousLinearMapAt ℝ p)‖ < (9 / 8 : ℝ) :=
    eventually_norm_symmL_trivializationAt_comp_self_lt E (fun x : M ↦ TangentSpace I x) p
      (by norm_num)
  have hsrc_nhds : φ.source ∈ 𝓝 p := extChartAt_source_mem_nhds p
  have hsec_triv : ContMDiffAt I 𝓘(ℝ, E) 1 (fun y ↦ (T ⟨y, X y⟩).2) (φ.symm (φ p)) := by
    have h := (Bundle.contMDiffAt_section_iff p).mp (hv p)
    rwa [φ.left_inv (mem_extChartAt_source p)]
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I 1 φ.symm (φ p) :=
    (contMDiffOn_extChartAt_symm (I := I) p _ (mem_extChartAt_target p)).contMDiffAt
      (extChartAt_target_mem_nhds_of_boundaryless p)
  have hw_cmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (localCoordVecField p X) (φ p) := by
    refine (hsec_triv.comp (φ p) hsymm_at).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds_of_boundaryless p] with z hz
    have hmem_src : φ.symm z ∈ φ.source := φ.map_target hz
    have hmem_base : φ.symm z ∈ T.baseSet := by
      change φ.symm z ∈ (chartAt H p).source
      rwa [← extChartAt_source (I := I)]
    have htriv : (T ⟨φ.symm z, X (φ.symm z)⟩).2 =
        T.continuousLinearMapAt ℝ (φ.symm z) (X (φ.symm z)) := by
      simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hmem_base]
    dsimp only [Function.comp_def]
    rw [htriv, trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply p X hmem_src,
      φ.right_inv hz]
  have hw_cont : ContDiffAt ℝ 1 (localCoordVecField p X) (φ p) :=
    contMDiffAt_iff_contDiffAt.mp hw_cmd
  obtain ⟨K_w, U_w, hUw, hLip_w⟩ := hw_cont.exists_lipschitzOnWith
  obtain ⟨ρ_w, hρ_w, hBall_Uw⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hUw (extChartAt_target_mem_nhds_of_boundaryless p))
  obtain ⟨r_inv, hr_inv, C_inv, hLip_inv⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hsymm_at
  set ρ := min ρ_w r_inv
  have hρ : 0 < ρ := lt_min hρ_w hr_inv
  have hBall_w : Metric.ball (φ p) ρ ⊆ U_w :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hBall_Uw.trans inter_subset_left)
  have hBall_inv : Metric.ball (φ p) ρ ⊆ Metric.ball (φ p) r_inv :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hpre_ball : φ ⁻¹' Metric.ball (φ p) ρ ∈ 𝓝 p :=
    (continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)
  obtain ⟨r_good, hr_good, hGood⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hsrc_nhds hpre_ball) (Filter.inter_mem h1 h2))
  set Bup := (9 / 8 : ℝ) * (1 + ‖T.continuousLinearMapAt ℝ p‖ + ‖T.symmL ℝ p‖)
  have hBup : 1 ≤ Bup := by
    dsimp only [Bup]
    nlinarith [norm_nonneg (T.continuousLinearMapAt ℝ p), norm_nonneg (T.symmL ℝ p)]
  set Mup := 2 * Bup + 1
  have hMup : 1 ≤ Mup := by dsimp only [Mup]; linarith
  set Aup := (C_inv : ℝ) + 1
  have hAup : 1 ≤ Aup := by dsimp only [Aup]; linarith [C_inv.coe_nonneg]
  obtain ⟨δ, hδ, hδ_good⟩ : ∃ δ > 0, 7 * δ < r_good := ⟨r_good / 8, by linarith, by linarith⟩
  have h7δ_sub : Metric.ball p (7 * δ) ⊆
      (φ.source ∩ φ ⁻¹' Metric.ball (φ p) ρ) ∩
        ({y | ‖(T.symmL ℝ p) ∘L (T.continuousLinearMapAt ℝ y)‖ < (9 / 8 : ℝ)} ∩
         {y | ‖(T.symmL ℝ y) ∘L (T.continuousLinearMapAt ℝ p)‖ < (9 / 8 : ℝ)}) :=
    (Metric.ball_subset_ball hδ_good.le).trans hGood
  have h2δ_sub : Metric.ball p (2 * δ) ⊆ Metric.ball p (7 * δ) :=
    Metric.ball_subset_ball (by linarith)
  have hDist1 : ∀ y ∈ Metric.ball p (7 * δ), ∀ w : TangentSpace I y,
      ‖(T.symmL ℝ p) (T.continuousLinearMapAt ℝ y w)‖ ≤ (9 / 8 : ℝ) * ‖w‖ := fun y hy w ↦
    ((T.symmL ℝ p ∘L T.continuousLinearMapAt ℝ y).le_of_opNorm_le (h7δ_sub hy).2.1.le w)
  have hDist2 : ∀ y ∈ Metric.ball p (7 * δ), ∀ w : TangentSpace I y,
      ‖w‖ ≤ (9 / 8 : ℝ) * ‖(T.symmL ℝ p) (T.continuousLinearMapAt ℝ y w)‖ := by
    intro y hy w
    have hy_base : y ∈ T.baseSet := by
      change y ∈ (chartAt H p).source
      rw [← extChartAt_source (I := I)]
      exact (h7δ_sub hy).1.1
    have hcomp : w =
        ((T.symmL ℝ y ∘L T.continuousLinearMapAt ℝ p)
          (T.symmL ℝ p (T.continuousLinearMapAt ℝ y w))) := by
      have hid1 := DFunLike.congr_fun (trivializationAt_comp_symmL_self (I := I) p)
        (T.continuousLinearMapAt ℝ y w)
      have hid2 := DFunLike.congr_fun (trivializationAt_symmL_comp_self (I := I) p y hy_base) w
      change w = (T.symmL ℝ y) ((T.continuousLinearMapAt ℝ p ∘L T.symmL ℝ p)
        (T.continuousLinearMapAt ℝ y w))
      rw [hid1]
      exact hid2.symm
    conv_lhs => rw [hcomp]
    exact (T.symmL ℝ y ∘L T.continuousLinearMapAt ℝ p).le_of_opNorm_le (h7δ_sub hy).2.2.le _
  have hNorm1 : ∀ y ∈ Metric.ball p (7 * δ), ∀ w : TangentSpace I y,
      ‖T.continuousLinearMapAt ℝ y w‖ ≤ Bup * ‖w‖ := by
    intro y hy w
    have hcomp : T.continuousLinearMapAt ℝ y w =
        T.continuousLinearMapAt ℝ p ((T.symmL ℝ p) (T.continuousLinearMapAt ℝ y w)) :=
      (DFunLike.congr_fun (trivializationAt_comp_symmL_self (I := I) p)
        (T.continuousLinearMapAt ℝ y w)).symm
    rw [hcomp]
    calc ‖T.continuousLinearMapAt ℝ p ((T.symmL ℝ p) (T.continuousLinearMapAt ℝ y w))‖
        ≤ ‖T.continuousLinearMapAt ℝ p‖ *
            ‖(T.symmL ℝ p) (T.continuousLinearMapAt ℝ y w)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T.continuousLinearMapAt ℝ p‖ * ((9 / 8 : ℝ) * ‖w‖) := by
          gcongr; exact hDist1 y hy w
      _ ≤ Bup * ‖w‖ := by
          dsimp only [Bup]
          nlinarith [norm_nonneg (T.continuousLinearMapAt ℝ p), norm_nonneg (T.symmL ℝ p),
            norm_nonneg w]
  have hNorm2 : ∀ y ∈ Metric.ball p (7 * δ), ∀ w : TangentSpace I y,
      ‖w‖ ≤ Bup * ‖T.continuousLinearMapAt ℝ y w‖ := by
    intro y hy w
    calc ‖w‖ ≤ (9 / 8 : ℝ) * ‖(T.symmL ℝ p) (T.continuousLinearMapAt ℝ y w)‖ := hDist2 y hy w
      _ ≤ (9 / 8 : ℝ) * (‖T.symmL ℝ p‖ * ‖T.continuousLinearMapAt ℝ y w‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Bup * ‖T.continuousLinearMapAt ℝ y w‖ := by
          dsimp only [Bup]
          nlinarith [norm_nonneg (T.continuousLinearMapAt ℝ p), norm_nonneg (T.symmL ℝ p),
            norm_nonneg (T.continuousLinearMapAt ℝ y w)]
  have hChartLip : ∀ a ∈ Metric.ball p (2 * δ), ∀ b ∈ Metric.ball p (2 * δ),
      ‖φ b - φ a‖ ≤ Mup * dist a b := by
    intro a ha b hb
    rcases eq_or_ne a b with rfl | hne
    · simp
    have hdist_pos : 0 < dist a b := dist_pos.mpr hne
    have hab_lt : dist a b < 4 * δ := by
      calc dist a b ≤ dist a p + dist p b := dist_triangle a p b
        _ = dist a p + dist b p := by rw [dist_comm p b]
        _ < 2 * δ + 2 * δ := add_lt_add ha hb
        _ = 4 * δ := by ring
    set r_path := min (δ / 2) (dist a b / (2 * Bup))
    have hr_path : 0 < r_path := lt_min (by positivity) (by positivity)
    obtain ⟨γ, hγ0, hγ1, hγ_sm, hγ_len⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I
        (lt_add_of_pos_right (dist a b) hr_path)
    have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Metric.ball p (7 * δ) := by
      intro s hs
      have hlen_s : Manifold.pathELength I γ 0 s ≤ Manifold.pathELength I γ 0 1 :=
        Manifold.pathELength_mono le_rfl hs.2
      have hlen_ne : Manifold.pathELength I γ 0 s ≠ ⊤ :=
        (hlen_s.trans_lt (hγ_len.trans_le le_top)).ne
      have hd_as : dist a (γ s) ≤ (Manifold.pathELength I γ 0 s).toReal :=
        TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
          (hγ_sm.mono (Icc_subset_Icc_right hs.2)) hγ0 rfl hs.1 hlen_ne
      have hlen_real : (Manifold.pathELength I γ 0 1).toReal ≤ dist a b + r_path :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hγ_len.le
      rw [Metric.mem_ball]
      calc dist (γ s) p ≤ dist (γ s) a + dist a p := dist_triangle _ _ _
        _ = dist a (γ s) + dist a p := by rw [dist_comm]
        _ ≤ (Manifold.pathELength I γ 0 s).toReal + dist a p := by gcongr
        _ ≤ (Manifold.pathELength I γ 0 1).toReal + dist a p := by
            gcongr
            exact (hγ_len.trans_le le_top).ne
        _ ≤ (dist a b + r_path) + dist a p := by gcongr
        _ < (4 * δ + δ / 2) + 2 * δ := by
            have : r_path ≤ δ / 2 := min_le_left _ _
            have : dist a p < 2 * δ := ha
            linarith
        _ < 7 * δ := by linarith
    let : ∀ z : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) z) :=
      normedAddCommGroupTangentSpaceVectorSpace
    let Bnn : ℝ≥0 := ⟨Bup, by positivity⟩
    have hlen_bound := TauCeti.Manifold.enorm_extChartAt_sub_le_mul_pathELength p zero_le_one hγ_sm
      (fun s hs ↦ by
        rw [← extChartAt_source (I := I)]
        exact (h7δ_sub (hγ_mem s hs)).1.1)
      (C := Bnn)
      (fun s hs ↦ by
        have hsrc : γ s ∈ (chartAt H p).source := by
          rw [← extChartAt_source (I := I)]
          exact (h7δ_sub (hγ_mem s hs)).1.1
        have htriv :
            ‖(mfderiv% φ (γ s)) (mfderiv[Icc 0 1] γ s 1)‖ =
              ‖T.continuousLinearMapAt ℝ (γ s) (mfderiv[Icc 0 1] γ s 1)‖ := by
          rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
          rfl
        rw [← ofReal_norm, ← ofReal_norm, htriv, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul Bnn.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (hNorm1 (γ s) (hγ_mem s hs) _))
    rw [hγ0, hγ1, ← ofReal_norm] at hlen_bound
    have hnorm_le : ‖φ b - φ a‖ ≤ Bup * (Manifold.pathELength I γ 0 1).toReal := by
      have hfin : (Bnn : ℝ≥0∞) * Manifold.pathELength I γ 0 1 ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hγ_len.trans_le le_top).ne
      have hreal := ENNReal.toReal_mono hfin hlen_bound
      rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
    have hlen_real : (Manifold.pathELength I γ 0 1).toReal ≤ dist a b + r_path :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hγ_len.le
    have hr_le2 : r_path ≤ dist a b / (2 * Bup) := min_le_right _ _
    calc ‖φ b - φ a‖ ≤ Bup * (dist a b + r_path) := hnorm_le.trans (by gcongr)
      _ ≤ Bup * (dist a b + dist a b / (2 * Bup)) := by gcongr
      _ = (Bup + 1 / 2) * dist a b := by field_simp
      _ ≤ Mup * dist a b := by
          dsimp only [Mup]
          nlinarith [dist_nonneg (x := a) (y := b)]
  refine ⟨δ, Mup, Aup, Bup, (K_w : ℝ), hδ, hMup, hAup, hBup, K_w.coe_nonneg,
    fun y hy ↦ (h7δ_sub (h2δ_sub hy)).1.1, hChartLip, ?_,
    fun y hy w ↦ hNorm1 y (h2δ_sub hy) w,
    fun y hy w ↦ hNorm2 y (h2δ_sub hy) w,
    fun y hy w ↦ hDist1 y (h2δ_sub hy) w,
    fun y hy w ↦ hDist2 y (h2δ_sub hy) w,
    fun a ha b hb ↦ ?_⟩
  · intro a ha b hb
    have ha_phi : φ a ∈ Metric.ball (φ p) r_inv := hBall_inv (h7δ_sub (h2δ_sub ha)).1.2
    have hb_phi : φ b ∈ Metric.ball (φ p) r_inv := hBall_inv (h7δ_sub (h2δ_sub hb)).1.2
    have hlip := hLip_inv.dist_le_mul (φ a) ha_phi (φ b) hb_phi
    rw [φ.left_inv (h7δ_sub (h2δ_sub ha)).1.1, φ.left_inv (h7δ_sub (h2δ_sub hb)).1.1,
      dist_eq_norm, norm_sub_rev] at hlip
    calc dist a b ≤ (C_inv : ℝ) * ‖φ b - φ a‖ := hlip
      _ ≤ Aup * ‖φ b - φ a‖ := by
          dsimp only [Aup]; nlinarith [norm_nonneg (φ b - φ a)]
  · have ha_w : φ a ∈ U_w := hBall_w (h7δ_sub (h2δ_sub ha)).1.2
    have hb_w : φ b ∈ U_w := hBall_w (h7δ_sub (h2δ_sub hb)).1.2
    have hlip := hLip_w.dist_le_mul (φ b) hb_w (φ a) ha_w
    rwa [dist_eq_norm, dist_eq_norm] at hlip

omit [CompleteSpace E] in
/-- Finite chart cover of a compact boundaryless Riemannian manifold with uniform chart, metric,
and vector-field distortion bounds. -/
lemma exists_finite_atlas_constants (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (N : ℕ) (c : Fin N → M) (r : Fin N → ℝ) (δ Mup Aup Bup L : ℝ),
      0 < δ ∧ (∀ i : Fin N, δ ≤ r i) ∧ 1 ≤ Mup ∧ 1 ≤ Aup ∧ 1 ≤ Bup ∧ 0 ≤ L ∧
      (∀ x : M, ∃ i : Fin N, x ∈ Metric.ball (c i) (r i)) ∧
      (∀ (i : Fin N) {a : M}, a ∈ Metric.ball (c i) (2 * r i) →
        a ∈ (extChartAt I (c i)).source) ∧
      (∀ (i : Fin N) (a b : M),
        a ∈ Metric.ball (c i) (2 * r i) → b ∈ Metric.ball (c i) (2 * r i) →
        ‖extChartAt I (c i) b - extChartAt I (c i) a‖ ≤ Mup * dist a b) ∧
      (∀ (i : Fin N) (a b : M),
        a ∈ Metric.ball (c i) (2 * r i) → b ∈ Metric.ball (c i) (2 * r i) →
        dist a b ≤ Aup * ‖extChartAt I (c i) b - extChartAt I (c i) a‖) ∧
      (∀ (i : Fin N) (y : M), y ∈ Metric.ball (c i) (2 * r i) → ∀ w : TangentSpace I y,
        ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).continuousLinearMapAt ℝ y w‖ ≤
          Bup * ‖w‖) ∧
      (∀ (i : Fin N) (y : M), y ∈ Metric.ball (c i) (2 * r i) → ∀ w : TangentSpace I y,
        ‖w‖ ≤ Bup *
          ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).continuousLinearMapAt ℝ y w‖) ∧
      (∀ (i : Fin N) (y : M), y ∈ Metric.ball (c i) (2 * r i) → ∀ w : TangentSpace I y,
        ‖((trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).symmL ℝ (c i))
          ((trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).continuousLinearMapAt ℝ y w)‖ ≤
          (9 / 8 : ℝ) * ‖w‖) ∧
      (∀ (i : Fin N) (y : M), y ∈ Metric.ball (c i) (2 * r i) → ∀ w : TangentSpace I y,
        ‖w‖ ≤ (9 / 8 : ℝ) *
          ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).symmL ℝ (c i)
            ((trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).continuousLinearMapAt
              ℝ y w)‖) ∧
      (∀ (i : Fin N) (a b : M),
        a ∈ Metric.ball (c i) (2 * r i) → b ∈ Metric.ball (c i) (2 * r i) →
        ‖localCoordVecField (c i) X (extChartAt I (c i) b) -
          localCoordVecField (c i) X (extChartAt I (c i) a)‖ ≤
          L * ‖extChartAt I (c i) b - extChartAt I (c i) a‖) := by
  choose δp Mp Ap Bp Lp hδp hMp hAp hBp hLp hsrcp hLip1p hLip2p hN1p hN2p hD1p hD2p hVlp using
    fun p : M ↦ exists_local_chart_constants p X hv
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ Metric.ball p (δp p)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδp x)⟩)
  by_cases ht_empty : t.Nonempty
  · set c : Fin t.card → M := fun i ↦ (t.equivFin.symm i).1
    have hc_mem : ∀ i : Fin t.card, c i ∈ t := fun i ↦ (t.equivFin.symm i).2
    set r : Fin t.card → ℝ := fun i ↦ δp (c i)
    set δ := t.inf' ht_empty δp
    have hδ : 0 < δ := (Finset.lt_inf'_iff ht_empty).mpr fun p _ ↦ hδp p
    set Mup := t.sup' ht_empty Mp
    have hMup : 1 ≤ Mup := by
      obtain ⟨p₀, hp₀⟩ := ht_empty
      exact (hMp p₀).trans (Finset.le_sup' Mp hp₀)
    set Aup := t.sup' ht_empty Ap
    have hAup : 1 ≤ Aup := by
      obtain ⟨p₀, hp₀⟩ := ht_empty
      exact (hAp p₀).trans (Finset.le_sup' Ap hp₀)
    set Bup := t.sup' ht_empty Bp
    have hBup : 1 ≤ Bup := by
      obtain ⟨p₀, hp₀⟩ := ht_empty
      exact (hBp p₀).trans (Finset.le_sup' Bp hp₀)
    set L := t.sup' ht_empty Lp
    have hL : 0 ≤ L := by
      obtain ⟨p₀, hp₀⟩ := ht_empty
      exact (hLp p₀).trans (Finset.le_sup' Lp hp₀)
    have hδ_le : ∀ i : Fin t.card, δ ≤ r i := fun i ↦ Finset.inf'_le δp (hc_mem i)
    have hM_le : ∀ i : Fin t.card, Mp (c i) ≤ Mup := fun i ↦ Finset.le_sup' Mp (hc_mem i)
    have hA_le : ∀ i : Fin t.card, Ap (c i) ≤ Aup := fun i ↦ Finset.le_sup' Ap (hc_mem i)
    have hB_le : ∀ i : Fin t.card, Bp (c i) ≤ Bup := fun i ↦ Finset.le_sup' Bp (hc_mem i)
    have hL_le : ∀ i : Fin t.card, Lp (c i) ≤ L := fun i ↦ Finset.le_sup' Lp (hc_mem i)
    refine ⟨t.card, c, r, δ, Mup, Aup, Bup, L, hδ, hδ_le, hMup, hAup, hBup, hL, ?_,
      fun i _ ha ↦ hsrcp (c i) ha,
      fun i a b ha hb ↦ (hLip1p (c i) a ha b hb).trans
        (mul_le_mul_of_nonneg_right (hM_le i) dist_nonneg),
      fun i a b ha hb ↦ (hLip2p (c i) a ha b hb).trans
        (mul_le_mul_of_nonneg_right (hA_le i) (norm_nonneg _)),
      fun i y hy w ↦ (hN1p (c i) y hy w).trans
        (mul_le_mul_of_nonneg_right (hB_le i) (norm_nonneg _)),
      fun i y hy w ↦ (hN2p (c i) y hy w).trans
        (mul_le_mul_of_nonneg_right (hB_le i) (norm_nonneg _)),
      fun i y hy w ↦ hD1p (c i) y hy w,
      fun i y hy w ↦ hD2p (c i) y hy w,
      fun i a b ha hb ↦ (hVlp (c i) a ha b hb).trans
        (mul_le_mul_of_nonneg_right (hL_le i) (norm_nonneg _))⟩
    intro x
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    refine ⟨t.equivFin ⟨p, hp⟩, ?_⟩
    simpa [c, r] using hxp
  · rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
    subst ht_empty
    refine ⟨0, Fin.elim0, Fin.elim0, 1, 1, 1, 1, 0, zero_lt_one,
      fun i ↦ Fin.elim0 i, le_rfl, le_rfl, le_rfl, le_rfl,
      fun x ↦ by have := ht (mem_univ x); simp at this,
      fun i _ _ ↦ Fin.elim0 i, fun i _ _ _ _ ↦ Fin.elim0 i, fun i _ _ _ _ ↦ Fin.elim0 i,
      fun i _ _ _ ↦ Fin.elim0 i, fun i _ _ _ ↦ Fin.elim0 i, fun i _ _ _ ↦ Fin.elim0 i,
      fun i _ _ _ ↦ Fin.elim0 i, fun i _ _ _ _ ↦ Fin.elim0 i⟩

omit [CompleteSpace E] in
/-- **Lemma `wendy` (`\eqref{metanfeta}`)**: for any $C^1$ vector field `X` on a closed Riemannian
manifold `M`, there exists `r₀ > 0` such that `dist a b ≤ r₀ * ‖X a‖` implies
`(1 / 2) * ‖X a‖ ≤ ‖X b‖ ∧ ‖X b‖ ≤ 2 * ‖X a‖`. -/
theorem exists_radius_norm_vecField_between (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ r₀ > 0, ∀ a b : M, dist a b ≤ r₀ * ‖X a‖ →
      (1 / 2 : ℝ) * ‖X a‖ ≤ ‖X b‖ ∧ ‖X b‖ ≤ 2 * ‖X a‖ := by
  obtain ⟨N, c, r, δ, Mup, _, Bup, L, hδ, hδ_le, hMup, _, hBup, hL, hcov, hsrc, hChartLip, _, _,
    hN2, hD1, hD2, hVecLip⟩ := exists_finite_atlas_constants X hv
  set S := supNorm X + 1
  have hS : 0 < S := by
    have : 0 ≤ supNorm X := by
      rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
      · simp [supNorm_def]
      · exact (norm_nonneg (X x₀)).trans (norm_le_supNorm hv.continuous x₀)
    linarith
  set K_lip := Bup * (L * Mup) + 1
  have hK_lip : 0 < K_lip := by positivity
  set r₀ := min (δ / (2 * S)) (1 / (4 * K_lip))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  refine ⟨r₀, hr₀, fun a b hab ↦ ?_⟩
  rcases eq_or_ne (X a) 0 with ha0 | ha_ne
  · rw [ha0, norm_zero, mul_zero] at hab
    obtain rfl : a = b := dist_le_zero.mp hab
    simp [ha0]
  have hXa_pos : 0 < ‖X a‖ := norm_pos_iff.mpr ha_ne
  have hXa_le : ‖X a‖ ≤ S := (norm_le_supNorm hv.continuous a).trans (by linarith)
  have hab_lt_δ : dist a b < δ := by
    calc dist a b ≤ r₀ * ‖X a‖ := hab
      _ ≤ (δ / (2 * S)) * S :=
          mul_le_mul (min_le_left _ _) hXa_le (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  obtain ⟨i, hai⟩ := hcov a
  have hri : 0 < r i := hδ.trans_le (hδ_le i)
  have ha2δ : a ∈ Metric.ball (c i) (2 * r i) := Metric.ball_subset_ball (by linarith) hai
  have hb2δ : b ∈ Metric.ball (c i) (2 * r i) := by
    rw [Metric.mem_ball] at hai ⊢
    have hδi := hδ_le i
    calc dist b (c i) ≤ dist b a + dist a (c i) := dist_triangle _ _ _
      _ = dist a b + dist a (c i) := by rw [dist_comm]
      _ < δ + r i := add_lt_add hab_lt_δ hai
      _ ≤ 2 * r i := by linarith
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)
  let va : TangentSpace I (c i) := (T.symmL ℝ (c i)) (T.continuousLinearMapAt ℝ a (X a))
  let vb : TangentSpace I (c i) := (T.symmL ℝ (c i)) (T.continuousLinearMapAt ℝ b (X b))
  have hv_diff : ‖vb - va‖ ≤ K_lip * dist a b := by
    dsimp only [va, vb]
    rw [← map_sub, trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (c i) X
        (hsrc i ha2δ),
      trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (c i) X (hsrc i hb2δ)]
    calc ‖(T.symmL ℝ (c i))
            (localCoordVecField (c i) X (extChartAt I (c i) b) -
              localCoordVecField (c i) X (extChartAt I (c i) a))‖
        ≤ ‖T.symmL ℝ (c i)‖ *
            ‖localCoordVecField (c i) X (extChartAt I (c i) b) -
              localCoordVecField (c i) X (extChartAt I (c i) a)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Bup * (L * (Mup * dist a b)) := by
          have hnorm_symm : ‖T.symmL ℝ (c i)‖ ≤ Bup := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            have hn := hN2 i (c i) (Metric.mem_ball_self (by positivity))
              (T.symmL ℝ (c i) v)
            have hid := DFunLike.congr_fun
              (trivializationAt_comp_symmL_self (I := I) (c i)) v
            change ‖T.symmL ℝ (c i) v‖ ≤ Bup *
              ‖((trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).continuousLinearMapAt ℝ
                (c i) ∘L (trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)).symmL ℝ (c i))
                v‖ at hn
            rwa [hid] at hn
          have hvec := (hVecLip i a b ha2δ hb2δ).trans
            (mul_le_mul_of_nonneg_left (hChartLip i a b ha2δ hb2δ) hL)
          exact mul_le_mul hnorm_symm hvec (norm_nonneg _) (by positivity)
      _ ≤ K_lip * dist a b := by
          dsimp only [K_lip]
          nlinarith [dist_nonneg (x := a) (y := b)]
  have hsmall : K_lip * dist a b ≤ (1 / 4 : ℝ) * ‖X a‖ := by
    have hr₀_le : r₀ ≤ 1 / (4 * K_lip) := min_le_right _ _
    calc K_lip * dist a b ≤ K_lip * (r₀ * ‖X a‖) := by gcongr
      _ ≤ K_lip * ((1 / (4 * K_lip)) * ‖X a‖) := by gcongr
      _ = (1 / 4 : ℝ) * ‖X a‖ := by field_simp
  have hva_le : ‖va‖ ≤ (9 / 8 : ℝ) * ‖X a‖ := hD1 i a ha2δ (X a)
  have hXa_le_va : ‖X a‖ ≤ (9 / 8 : ℝ) * ‖va‖ := hD2 i a ha2δ (X a)
  have hvb_le : ‖vb‖ ≤ (9 / 8 : ℝ) * ‖X b‖ := hD1 i b hb2δ (X b)
  have hXb_le_vb : ‖X b‖ ≤ (9 / 8 : ℝ) * ‖vb‖ := hD2 i b hb2δ (X b)
  constructor
  · have htri : ‖va‖ ≤ ‖vb‖ + ‖vb - va‖ := by
      calc ‖va‖ = ‖(va - vb) + vb‖ := by simp
        _ ≤ ‖va - vb‖ + ‖vb‖ := norm_add_le _ _
        _ = ‖vb‖ + ‖vb - va‖ := by rw [norm_sub_rev, add_comm]
    linarith
  · have htri : ‖vb‖ ≤ ‖va‖ + ‖vb - va‖ := by
      calc ‖vb‖ = ‖(vb - va) + va‖ := by simp
        _ ≤ ‖vb - va‖ + ‖va‖ := norm_add_le _ _
        _ = ‖va‖ + ‖vb - va‖ := add_comm _ _
    linarith

/-- One short chart-step Gronwall bound for two integral curves of `X` and for `‖X(φ_s z)‖`. -/
lemma exists_chart_step_flowOfVecField_bounds (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (τ₀ C₁ L₀ : ℝ), 0 < τ₀ ∧ 1 ≤ C₁ ∧ 0 ≤ L₀ ∧
      (∀ (x y : M) (s : ℝ), 0 ≤ s → s ≤ τ₀ → dist x y < τ₀ →
        dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) ≤
          C₁ * Real.exp (L₀ * s) * dist x y) ∧
      (∀ (z : M) (s : ℝ), 0 ≤ s → s ≤ τ₀ →
        ‖X (flowOfVecField X hv s z)‖ ≤ C₁ * Real.exp (L₀ * s) * ‖X z‖) := by
  obtain ⟨N, c, r, δ, Mup, Aup, Bup, L, hδ, hδ_le, hMup, hAup, hBup, hL, hcov, hsrc, hChartLip,
    hInvLip, hN1, hN2, _, _, hVecLip⟩ := exists_finite_atlas_constants X hv
  let φ := flowOfVecField X hv
  have : IsManifold I (0 + 1 : ℕ) M := by simpa using ‹IsManifold I 1 M›
  set S := supNorm X + 1
  have hS : 0 < S := by
    have : 0 ≤ supNorm X := by
      rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
      · simp [supNorm_def]
      · exact (norm_nonneg (X x₀)).trans (norm_le_supNorm hv.continuous x₀)
    linarith
  have hflow_disp : ∀ (w : M) (u : ℝ), dist w (φ u w) ≤ S * |u| := by
    intro w u
    have hcurve : IsMIntegralCurve (fun t ↦ φ t w) X := isMIntegralCurve_flowOfVecField X hv w
    have hcmd : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun t ↦ φ t w) :=
      TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve 0 hcurve (hv.of_le zero_le_one)
    let Snn : ℝ≥0 := ⟨S, hS.le⟩
    have hlip : LipschitzOnWith Snn (fun t ↦ φ t w) univ :=
      TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
        ordConnected_univ
        (fun t _ ↦ hcmd t)
        (fun t _ ↦ by
          rw [← TauCeti.Manifold.curveVelocityWithin_univ,
            TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
              (hcurve t).hasMFDerivWithinAt]
          · have hle := norm_le_supNorm hv.continuous (φ t w)
            change ‖X (φ t w)‖ ≤ S
            dsimp only [S]
            linarith
          · exact uniqueDiffWithinAt_univ)
    calc dist w (φ u w) = dist (φ 0 w) (φ u w) := by rw [Flow.map_zero_apply]
      _ ≤ (Snn : ℝ) * dist (0 : ℝ) u := hlip.dist_le_mul 0 (mem_univ 0) u (mem_univ u)
      _ = S * |u| := by
          rw [Real.dist_eq, zero_sub, abs_neg]
          rfl
  set τ₀ := min (δ / (4 * S)) (δ / 4)
  have hτ₀ : 0 < τ₀ := lt_min (by positivity) (by positivity)
  set C₁ := Aup * Mup + Bup ^ 2
  have hC₁ : 1 ≤ C₁ := by
    dsimp only [C₁]
    nlinarith [mul_nonneg (zero_le_one.trans hAup) (zero_le_one.trans hMup), sq_nonneg Bup]
  have hstay : ∀ (i : Fin N) (w : M), w ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) →
      ∀ u ∈ Icc (0 : ℝ) τ₀, φ u w ∈ Metric.ball (c i) (2 * r i) := by
    intro i w hw u hu
    rw [Metric.mem_ball] at hw ⊢
    have hδi := hδ_le i
    have hdisp : dist w (φ u w) ≤ δ / 4 := by
      calc dist w (φ u w) ≤ S * |u| := hflow_disp w u
        _ = S * u := by rw [abs_of_nonneg hu.1]
        _ ≤ S * τ₀ := by gcongr; exact hu.2
        _ ≤ S * (δ / (4 * S)) := by gcongr; exact min_le_left _ _
        _ = δ / 4 := by field_simp
    calc dist (φ u w) (c i) ≤ dist (φ u w) w + dist w (c i) := dist_triangle _ _ _
      _ = dist w (φ u w) + dist w (c i) := by rw [dist_comm]
      _ < δ / 4 + (3 / 2 : ℝ) * r i := add_lt_add_of_le_of_lt hdisp hw
      _ < 2 * r i := by linarith
  have hchart_gronwall : ∀ (i : Fin N) (x y : M),
      x ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) → y ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) →
      ∀ s ∈ Icc (0 : ℝ) τ₀,
        ‖extChartAt I (c i) (φ s x) - extChartAt I (c i) (φ s y)‖ ≤
          Real.exp (L * s) * ‖extChartAt I (c i) x - extChartAt I (c i) y‖ := by
    intro i x y hx hy s hs
    set ψ := extChartAt I (c i)
    set w := localCoordVecField (c i) X
    have hcurve_x : IsMIntegralCurve (fun t ↦ φ t x) X := isMIntegralCurve_flowOfVecField X hv x
    have hcurve_y : IsMIntegralCurve (fun t ↦ φ t y) X := isMIntegralCurve_flowOfVecField X hv y
    have hode_x : ∀ t ∈ Ico (0 : ℝ) τ₀,
        HasDerivWithinAt (fun u ↦ ψ (φ u x)) (w (ψ (φ t x))) (Ici t) t := by
      intro t ht
      have ht_mem : φ t x ∈ ψ.source := hsrc i (hstay i x hx t ⟨ht.1, ht.2.le⟩)
      exact (hasDerivAt_extChartAt_of_isMIntegralCurveAt (hcurve_x t) ht_mem).hasDerivWithinAt
    have hode_y : ∀ t ∈ Ico (0 : ℝ) τ₀,
        HasDerivWithinAt (fun u ↦ ψ (φ u y)) (w (ψ (φ t y))) (Ici t) t := by
      intro t ht
      have ht_mem : φ t y ∈ ψ.source := hsrc i (hstay i y hy t ⟨ht.1, ht.2.le⟩)
      exact (hasDerivAt_extChartAt_of_isMIntegralCurveAt (hcurve_y t) ht_mem).hasDerivWithinAt
    have hcont_x : ContinuousOn (fun u ↦ ψ (φ u x)) (Icc 0 τ₀) :=
      (continuousOn_extChartAt (c i)).comp
        (φ.continuous continuous_id continuous_const).continuousOn
        (fun u hu ↦ hsrc i (hstay i x hx u hu))
    have hcont_y : ContinuousOn (fun u ↦ ψ (φ u y)) (Icc 0 τ₀) :=
      (continuousOn_extChartAt (c i)).comp
        (φ.continuous continuous_id continuous_const).continuousOn
        (fun u hu ↦ hsrc i (hstay i y hy u hu))
    have hlip_on : ∀ t ∈ Ico (0 : ℝ) τ₀,
        LipschitzOnWith ⟨L, hL⟩ w (ψ '' Metric.ball (c i) (2 * r i)) := by
      intro t _
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      let Lnn : ℝ≥0 := ⟨L, hL⟩
      have hcoe : (Lnn : ℝ≥0∞) = ENNReal.ofReal L := (ENNReal.ofReal_eq_coe_nnreal hL).symm
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hcoe, ← ENNReal.ofReal_mul hL]
      exact ENNReal.ofReal_le_ofReal (hVecLip i b a hb ha)
    have hgr := dist_le_of_trajectories_ODE_of_mem hlip_on hcont_x hode_x
      (fun t ht ↦ ⟨φ t x, hstay i x hx t ⟨ht.1, ht.2.le⟩, rfl⟩)
      hcont_y hode_y
      (fun t ht ↦ ⟨φ t y, hstay i y hy t ⟨ht.1, ht.2.le⟩, rfl⟩)
      (le_rfl : dist (ψ (φ 0 x)) (ψ (φ 0 y)) ≤ dist (ψ (φ 0 x)) (ψ (φ 0 y)))
      s hs
    calc ‖ψ (φ s x) - ψ (φ s y)‖
        = dist (ψ (φ s x)) (ψ (φ s y)) := (dist_eq_norm _ _).symm
      _ ≤ dist (ψ (φ 0 x)) (ψ (φ 0 y)) * Real.exp ((⟨L, hL⟩ : ℝ≥0) * (s - 0)) := hgr
      _ = Real.exp (L * s) * ‖ψ x - ψ y‖ := by
          simp [φ, Flow.map_zero_apply, dist_eq_norm, mul_comm]
  refine ⟨τ₀, C₁, L, hτ₀, hC₁, hL, ?_, ?_⟩
  · intro x y s hs0 hsτ hxy
    obtain ⟨i, hxi⟩ := hcov x
    have hri : 0 < r i := hδ.trans_le (hδ_le i)
    have hδi := hδ_le i
    have hx_ball : x ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) :=
      Metric.ball_subset_ball (by linarith) hxi
    have hy_ball : y ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) := by
      rw [Metric.mem_ball] at hxi ⊢
      have hxy_lt : dist x y < δ / 4 := hxy.trans_le (min_le_right _ _)
      calc dist y (c i) ≤ dist y x + dist x (c i) := dist_triangle _ _ _
        _ = dist x y + dist x (c i) := by rw [dist_comm]
        _ < δ / 4 + r i := add_lt_add hxy_lt hxi
        _ < (3 / 2 : ℝ) * r i := by linarith
    have hsx2δ : φ s x ∈ Metric.ball (c i) (2 * r i) := hstay i x hx_ball s ⟨hs0, hsτ⟩
    have hsy2δ : φ s y ∈ Metric.ball (c i) (2 * r i) := hstay i y hy_ball s ⟨hs0, hsτ⟩
    have hx2δ : x ∈ Metric.ball (c i) (2 * r i) := Metric.ball_subset_ball (by linarith) hx_ball
    have hy2δ : y ∈ Metric.ball (c i) (2 * r i) := Metric.ball_subset_ball (by linarith) hy_ball
    calc dist (φ s x) (φ s y)
        ≤ Aup * ‖extChartAt I (c i) (φ s y) - extChartAt I (c i) (φ s x)‖ :=
          hInvLip i (φ s x) (φ s y) hsx2δ hsy2δ
      _ = Aup * ‖extChartAt I (c i) (φ s x) - extChartAt I (c i) (φ s y)‖ := by
          rw [norm_sub_rev]
      _ ≤ Aup * (Real.exp (L * s) * ‖extChartAt I (c i) x - extChartAt I (c i) y‖) := by
          gcongr; exact hchart_gronwall i x y hx_ball hy_ball s ⟨hs0, hsτ⟩
      _ = Aup * (Real.exp (L * s) * ‖extChartAt I (c i) y - extChartAt I (c i) x‖) := by
          rw [norm_sub_rev]
      _ ≤ Aup * (Real.exp (L * s) * (Mup * dist x y)) := by
          gcongr; exact hChartLip i x y hx2δ hy2δ
      _ = (Aup * Mup) * Real.exp (L * s) * dist x y := by ring
      _ ≤ C₁ * Real.exp (L * s) * dist x y := by
          have : Aup * Mup ≤ C₁ := by dsimp only [C₁]; nlinarith [sq_nonneg Bup]
          gcongr
  · intro z s hs0 hsτ
    obtain ⟨i, hzi⟩ := hcov z
    have hri : 0 < r i := hδ.trans_le (hδ_le i)
    have hz_ball : z ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) :=
      Metric.ball_subset_ball (by linarith) hzi
    set ψ := extChartAt I (c i)
    set w := localCoordVecField (c i) X
    set T := trivializationAt E (fun x : M ↦ TangentSpace I x) (c i)
    have hcurve : IsMIntegralCurve (fun t ↦ φ t z) X := isMIntegralCurve_flowOfVecField X hv z
    have hderiv_s : HasDerivAt (fun u ↦ ψ (φ u z)) (w (ψ (φ s z))) s :=
      hasDerivAt_extChartAt_of_isMIntegralCurveAt (hcurve s)
        (hsrc i (hstay i z hz_ball s ⟨hs0, hsτ⟩))
    have hderiv_0 : HasDerivAt (fun u ↦ ψ (φ u z)) (w (ψ z)) 0 := by
      have hd := hasDerivAt_extChartAt_of_isMIntegralCurveAt (hcurve 0)
        (hsrc i (hstay i z hz_ball 0 ⟨le_rfl, hτ₀.le⟩))
      dsimp only [φ] at hd ⊢
      rw [Flow.map_zero_apply] at hd
      exact hd
    have hev_y : ∀ᶠ h in 𝓝[>] (0 : ℝ), φ h z ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) := by
      have hcont_at : ContinuousAt (fun h ↦ φ h z) 0 :=
        (φ.continuous continuous_id continuous_const).continuousAt
      have hz0 : φ 0 z ∈ Metric.ball (c i) ((3 / 2 : ℝ) * r i) := by simpa [φ] using hz_ball
      exact nhdsWithin_le_nhds (hcont_at.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz0))
    have hratio : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖h⁻¹ • (ψ (φ (s + h) z) - ψ (φ s z))‖ ≤
          Real.exp (L * s) * ‖h⁻¹ • (ψ (φ h z) - ψ z)‖ := by
      filter_upwards [self_mem_nhdsWithin, hev_y] with h (hh : 0 < h) hyh
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      have hflow_add : φ (s + h) z = φ s (φ h z) := Flow.map_add φ s h z
      rw [hflow_add]
      have hgr := hchart_gronwall i z (φ h z) hz_ball hyh s ⟨hs0, hsτ⟩
      rw [norm_sub_rev (ψ (φ s z)), norm_sub_rev (ψ z)] at hgr
      calc h⁻¹ * ‖ψ (φ s (φ h z)) - ψ (φ s z)‖
          ≤ h⁻¹ * (Real.exp (L * s) * ‖ψ (φ h z) - ψ z‖) :=
            mul_le_mul_of_nonneg_left hgr (inv_nonneg.mpr hh.le)
        _ = Real.exp (L * s) * (h⁻¹ * ‖ψ (φ h z) - ψ z‖) := by ring
    have htend1 : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (ψ (φ (s + h) z) - ψ (φ s z))‖)
        (𝓝[>] 0) (𝓝 ‖w (ψ (φ s z))‖) := by
      have hd := (hasDerivAt_iff_tendsto_slope.mp hderiv_s).norm
      have hshift : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[≠] s) := by
        have h0_nhds : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hadd0 : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
          simpa using tendsto_const_nhds.add h0_nhds
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd0 ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp [hh.ne']
      have hcomp := hd.comp hshift
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [slope, add_sub_cancel_left]
    have htend2 : Tendsto (fun h : ℝ ↦ Real.exp (L * s) * ‖h⁻¹ • (ψ (φ h z) - ψ z)‖)
        (𝓝[>] 0) (𝓝 (Real.exp (L * s) * ‖w (ψ z)‖)) := by
      have hd := (hasDerivAt_iff_tendsto_slope.mp hderiv_0).norm
      have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact hh.ne'
      refine Tendsto.const_mul _ ((hd.comp h0).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [slope, φ]
    have hw_bound : ‖w (ψ (φ s z))‖ ≤ Real.exp (L * s) * ‖w (ψ z)‖ :=
      le_of_tendsto_of_tendsto htend1 htend2 hratio
    have hsz2δ : φ s z ∈ Metric.ball (c i) (2 * r i) := hstay i z hz_ball s ⟨hs0, hsτ⟩
    have hz2δ : z ∈ Metric.ball (c i) (2 * r i) := Metric.ball_subset_ball (by linarith) hz_ball
    calc ‖X (φ s z)‖ ≤ Bup * ‖T.continuousLinearMapAt ℝ (φ s z) (X (φ s z))‖ :=
          hN2 i (φ s z) hsz2δ (X (φ s z))
      _ = Bup * ‖w (ψ (φ s z))‖ := by
          rw [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (c i) X
            (hsrc i hsz2δ)]
      _ ≤ Bup * (Real.exp (L * s) * ‖w (ψ z)‖) := by gcongr
      _ = Bup * (Real.exp (L * s) * ‖T.continuousLinearMapAt ℝ z (X z)‖) := by
          rw [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply (c i) X
            (hsrc i hz2δ)]
      _ ≤ Bup * (Real.exp (L * s) * (Bup * ‖X z‖)) := by
          gcongr; exact hN1 i z hz2δ (X z)
      _ = Bup ^ 2 * Real.exp (L * s) * ‖X z‖ := by ring
      _ ≤ C₁ * Real.exp (L * s) * ‖X z‖ := by
          have : Bup ^ 2 ≤ C₁ := by
            dsimp only [C₁]
            nlinarith [mul_nonneg (zero_le_one.trans hAup) (zero_le_one.trans hMup)]
          gcongr

/-- Iterating a one-step exponential bound with step size `τ₀ > 0` yields a global exponential
bound for all `s ≥ 0`. -/
private lemma exp_bound_of_step {τ₀ C₁ L₀ : ℝ} (hτ₀ : 0 < τ₀) (hC₁ : 1 ≤ C₁)
    {a : ℝ → ℝ} (ha_nonneg : ∀ s : ℝ, 0 ≤ a s)
    (hstep : ∀ t s : ℝ, 0 ≤ s → s ≤ τ₀ → a (t + s) ≤ C₁ * Real.exp (L₀ * s) * a t)
    {s : ℝ} (hs : 0 ≤ s) :
    a s ≤ C₁ * Real.exp ((L₀ + Real.log C₁ / τ₀) * s) * a 0 := by
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  set L' := L₀ + Real.log C₁ / τ₀
  have hC₁_eq : C₁ = Real.exp (Real.log C₁) := (Real.exp_log (zero_lt_one.trans_le hC₁)).symm
  have hk : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → r ≤ τ₀ →
      a ((k : ℝ) * τ₀ + r) ≤ C₁ ^ (k + 1) * Real.exp (L₀ * ((k : ℝ) * τ₀ + r)) * a 0 := by
    intro k
    induction k with
    | zero =>
      intro r hr0 hrτ
      simpa using hstep 0 r hr0 hrτ
    | succ k ih =>
      intro r hr0 hrτ
      have heq : ((k + 1 : ℕ) : ℝ) * τ₀ + r = ((k : ℝ) * τ₀ + τ₀) + r := by
        push_cast; ring
      conv_lhs => rw [heq]
      calc a (((k : ℝ) * τ₀ + τ₀) + r)
          ≤ C₁ * Real.exp (L₀ * r) * a ((k : ℝ) * τ₀ + τ₀) := hstep _ r hr0 hrτ
        _ ≤ C₁ * Real.exp (L₀ * r) *
              (C₁ ^ (k + 1) * Real.exp (L₀ * ((k : ℝ) * τ₀ + τ₀)) * a 0) := by
            gcongr
            exact ih τ₀ hτ₀.le le_rfl
        _ = (C₁ * C₁ ^ (k + 1)) * (Real.exp (L₀ * r) * Real.exp (L₀ * ((k : ℝ) * τ₀ + τ₀))) *
              a 0 := by
            ring
        _ = C₁ ^ (k + 1 + 1) * Real.exp (L₀ * (((k + 1 : ℕ) : ℝ) * τ₀ + r)) * a 0 := by
            rw [← pow_succ', ← Real.exp_add]
            have hexp : L₀ * r + L₀ * ((k : ℝ) * τ₀ + τ₀) =
                L₀ * (((k + 1 : ℕ) : ℝ) * τ₀ + r) := by
              rw [heq]; ring
            rw [hexp]
  set k := Nat.floor (s / τ₀)
  have hk_le : (k : ℝ) * τ₀ ≤ s := (le_div_iff₀ hτ₀).mp (Nat.floor_le (div_nonneg hs hτ₀.le))
  set r := s - (k : ℝ) * τ₀
  have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
  have hrτ : r ≤ τ₀ := by
    have hs_lt : s < ((k : ℝ) + 1) * τ₀ :=
      (div_lt_iff₀ hτ₀).mp (Nat.lt_floor_add_one (s / τ₀))
    dsimp only [r]; linarith
  have hs_decomp : (k : ℝ) * τ₀ + r = s := add_sub_cancel _ _
  have h1 := hk k r hr0 hrτ
  rw [hs_decomp] at h1
  have hpow : C₁ ^ (k + 1) = C₁ * Real.exp ((k : ℝ) * Real.log C₁) := by
    calc C₁ ^ (k + 1) = C₁ * C₁ ^ k := pow_succ' C₁ k
      _ = C₁ * (Real.exp (Real.log C₁)) ^ k := by conv_rhs => rw [← hC₁_eq]
      _ = C₁ * Real.exp ((k : ℝ) * Real.log C₁) := by rw [← Real.exp_nat_mul]
  have hk_bound : (k : ℝ) * Real.log C₁ ≤ (Real.log C₁ / τ₀) * s := by
    calc (k : ℝ) * Real.log C₁ = ((k : ℝ) * τ₀) * (Real.log C₁ / τ₀) := by field_simp
      _ ≤ s * (Real.log C₁ / τ₀) := by gcongr
      _ = (Real.log C₁ / τ₀) * s := by ring
  calc a s ≤ C₁ ^ (k + 1) * Real.exp (L₀ * s) * a 0 := h1
    _ = C₁ * (Real.exp ((k : ℝ) * Real.log C₁) * Real.exp (L₀ * s)) * a 0 := by
        rw [hpow]; ring
    _ = C₁ * Real.exp ((k : ℝ) * Real.log C₁ + L₀ * s) * a 0 := by
        rw [← Real.exp_add]
    _ ≤ C₁ * Real.exp ((Real.log C₁ / τ₀) * s + L₀ * s) * a 0 := by
        gcongr
        exact ha_nonneg 0
    _ = C₁ * Real.exp (L' * s) * a 0 := by
        dsimp only [L']; ring_nf

private lemma exists_forward_exp_norm_flowOfVecField_bound (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (C L : ℝ), 1 ≤ C ∧ 0 ≤ L ∧
      ∀ (z : M) (s : ℝ), 0 ≤ s →
        ‖X (flowOfVecField X hv s z)‖ ≤ C * Real.exp (L * s) * ‖X z‖ := by
  obtain ⟨τ₀, C₁, L₀, hτ₀, hC₁, hL₀, _, hnorm_step⟩ :=
    exists_chart_step_flowOfVecField_bounds X hv
  refine ⟨C₁, L₀ + Real.log C₁ / τ₀, hC₁,
    add_nonneg hL₀ (div_nonneg (Real.log_nonneg hC₁) hτ₀.le), fun z s hs ↦ ?_⟩
  have h := exp_bound_of_step hτ₀ hC₁ (a := fun u ↦ ‖X (flowOfVecField X hv u z)‖)
    (fun _ ↦ norm_nonneg _)
    (fun t u hu0 huτ ↦ by
      have hadd : flowOfVecField X hv (t + u) z =
          flowOfVecField X hv u (flowOfVecField X hv t z) := by
        rw [← Flow.map_add, add_comm, Flow.map_add]
      rw [hadd]
      exact hnorm_step (flowOfVecField X hv t z) u hu0 huτ)
    hs
  calc ‖X (flowOfVecField X hv s z)‖
      ≤ C₁ * Real.exp ((L₀ + Real.log C₁ / τ₀) * s) *
          ‖X (flowOfVecField X hv 0 z)‖ := h
    _ = C₁ * Real.exp ((L₀ + Real.log C₁ / τ₀) * s) * ‖X z‖ := by
          rw [Flow.map_zero_apply]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Reversing time in `flowOfVecField` corresponds to negating the vector field `X`. -/
lemma flowOfVecField_neg_eq (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hnegX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-X) y⟩ : TangentBundle I M)))
    (u : ℝ) (z : M) :
    flowOfVecField (-X) hnegX u z = flowOfVecField X hv (-u) z := by
  have hcurve_rev : IsMIntegralCurve (fun t ↦ flowOfVecField X hv (-t) z) (-X) := by
    intro t
    have hc := isMIntegralCurve_flowOfVecField X hv z (-t)
    have hneg_deriv :
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ -r) t
          (ContinuousLinearMap.toSpanSingleton ℝ (-1)) :=
      ((hasDerivAt_id t).neg.hasFDerivAt).hasMFDerivAt
    refine (hc.comp t (f := fun r : ℝ ↦ -r) hneg_deriv).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (a : TangentSpace 𝓘(ℝ, ℝ) t) ↦ ?_
    let r : ℝ := a
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (X ((flowOfVecField X hv).toFun (-t) z)))
        ((ContinuousLinearMap.toSpanSingleton ℝ (-1)) r) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((-X) ((flowOfVecField X hv).toFun (-t) z))) r
    simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, Pi.neg_apply, smul_eq_mul]
    rw [mul_neg, mul_one, neg_smul, smul_neg]
  rw [flowOfVecField_def]
  have heq := TauCeti.globalFlow_eq_of_isMIntegralCurve (hv := hnegX)
    (hcomplete := TauCeti.isCompleteVectorField_of_compactSpace hnegX) hcurve_rev u
  simpa using heq

/-- **Inequality `cope`**: along every trajectory `φ_s(z)` of a $C^1$ vector field `X` on a closed
Riemannian manifold `M`, `‖X(φ_s z)‖` is bounded above and below exponentially in `|s|`. -/
theorem exists_exp_norm_flowOfVecField_bounds (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (C L : ℝ), 1 ≤ C ∧ 0 ≤ L ∧
      ∀ (z : M) (s : ℝ),
        C⁻¹ * Real.exp (-L * |s|) * ‖X z‖ ≤ ‖X (flowOfVecField X hv s z)‖ ∧
          ‖X (flowOfVecField X hv s z)‖ ≤ C * Real.exp (L * |s|) * ‖X z‖ := by
  have hnegX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-X) y⟩ : TangentBundle I M)) :=
    hv.neg_section
  obtain ⟨C₁, L₁, hC₁, hL₁, hfwd⟩ := exists_forward_exp_norm_flowOfVecField_bound X hv
  obtain ⟨C₂, L₂, hC₂, hL₂, hbwd⟩ := exists_forward_exp_norm_flowOfVecField_bound (-X) hnegX
  set C := max C₁ C₂
  set L := max L₁ L₂
  have hC : 1 ≤ C := hC₁.trans (le_max_left _ _)
  have hL : 0 ≤ L := hL₁.trans (le_max_left _ _)
  have hupper : ∀ (z : M) (s : ℝ),
      ‖X (flowOfVecField X hv s z)‖ ≤ C * Real.exp (L * |s|) * ‖X z‖ := by
    intro z s
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      calc ‖X (flowOfVecField X hv s z)‖ ≤ C₁ * Real.exp (L₁ * s) * ‖X z‖ := hfwd z s hs
        _ ≤ C * Real.exp (L * s) * ‖X z‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _)
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs))
                (Real.exp_pos _).le (by positivity))
              (norm_nonneg _)
    · rw [abs_of_nonpos hs]
      have h1 := hbwd z (-s) (neg_nonneg.mpr hs)
      rw [flowOfVecField_neg_eq X hv hnegX (-s) z, neg_neg] at h1
      simp only [Pi.neg_apply, norm_neg] at h1
      calc ‖X (flowOfVecField X hv s z)‖ ≤ C₂ * Real.exp (L₂ * (-s)) * ‖X z‖ := h1
        _ ≤ C * Real.exp (L * (-s)) * ‖X z‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_right _ _)
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _)
                  (neg_nonneg.mpr hs)))
                (Real.exp_pos _).le (by positivity))
              (norm_nonneg _)
  refine ⟨C, L, hC, hL, fun z s ↦ ⟨?_, hupper z s⟩⟩
  have hback := hupper (flowOfVecField X hv s z) (-s)
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply, abs_neg] at hback
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  calc C⁻¹ * Real.exp (-L * |s|) * ‖X z‖
      ≤ C⁻¹ * Real.exp (-L * |s|) * (C * Real.exp (L * |s|) * ‖X (flowOfVecField X hv s z)‖) := by
        gcongr
    _ = (C⁻¹ * C) * (Real.exp (-L * |s|) * Real.exp (L * |s|)) * ‖X (flowOfVecField X hv s z)‖ := by
        ring
    _ = ‖X (flowOfVecField X hv s z)‖ := by
        rw [inv_mul_cancel₀ hC_pos.ne', ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          one_mul, one_mul]

end ChartAndFlowNormEstimates

end

end Papers.arxiv_2506_02383
