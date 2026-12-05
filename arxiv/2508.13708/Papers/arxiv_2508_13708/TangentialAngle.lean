module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaro Kabata, Shigeki Matsutani, Yuta
   Ogata, "Visualization of curvature on curve and surface by tangential angle parametrization",
   arXiv:2508.13708, https://arxiv.org/abs/2508.13708. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tangential Angle Parametrization of Planar and Euclidean Curves

Formalization of the planar and Euclidean curve theory from Section 2 of Yutaro Kabata, Shigeki
Matsutani, and Yuta Ogata, "Visualization of curvature on curve and surface by tangential angle
parametrization" (`arXiv:2508.13708`), proved under standard Lean axioms:

1. **Curve predicates and reparametrization invariance**: unit-speed curves (`HasUnitSpeedOn`),
   regular curves (`IsRegularCurveOn`), inflection points (`IsInflectionPoint`), vertex points
   (`IsVertexPoint`), inflection-free intervals (`HasNoInflectionsOn`), and orientation-preserving
   `C²`/`C³` reparametrization invariance (`isInflectionPoint_comp_of_pos`,
   `isVertexPoint_comp_of_pos`).
2. **Tangential angle and inverse arc-length parametrization**: `tangentialAngle`,
   `generalTangentialAngle`, signed-curvature sign constancy on inflection-free intervals
   (`planarSignedCurvature_pos_or_neg_of_hasNoInflectionsOn`), strict monotonicity/antitonicity
   (`tangentialAngle_strictMonoOn_of_pos`, `tangentialAngle_strictAntiOn_of_neg`), open-interval
   diffeomorphism onto the angle image, and the inverse `arcLengthOfAngle` with exact derivative
   and `C^{n+1}` regularity (`hasDerivAt_arcLengthOfAngle`, `contDiffOn_arcLengthOfAngle`).
3. **Geometric angle interpretation**: rotation of the unit tangent by the tangential angle
   (`deriv_eq_planarRot_tangentialAngle`, `deriv_eq_cos_sin_tangentialAngle`) and oriented angle
   identity (`oangle_deriv_eq_tangentialAngle`).
4. **Curve reconstruction from curvature**: `angleConstructedCurve`, its `C^{n+1}` regularity
   (`contDiffOn_angleConstructedCurve`), signed curvature formula
   (`planarSignedCurvature_angleConstructedCurve_eq_abs` and
   `planarSignedCurvature_angleConstructedCurve` for `0 < κ`), and planar rigid-motion
   representation (`exists_rigidMotion_angleConstructedCurve`).
5. **Main speed-variation theorem, general parameter, `ℝ^n` extension, and step spacing**:
   `norm_sq_deriv_comp_arcLengthOfAngle`, `hasDerivAt_norm_sq_deriv_comp_arcLengthOfAngle`,
   `deriv_norm_sq_deriv_comp_arcLengthOfAngle`,
   `deriv_norm_sq_deriv_comp_arcLengthOfAngle_eq_zero_iff`, arbitrary regular parameter extension
   (`generalArcParamOfAngle`, `deriv_norm_sq_deriv_generalAngleReparam`,
   `deriv_norm_sq_deriv_generalAngleReparam_eq_zero_iff`), Euclidean `n`-space extension
   (`euclidTangentialAngle`, `euclidArcLengthOfAngle`, `deriv_norm_sq_deriv_euclidAngleReparam`,
   `deriv_norm_sq_deriv_euclidAngleReparam_eq_zero_iff`), equal-angle step spacing monotonicity
   (`arcLengthStep_lt_of_deriv_curvature_pos`), and concrete circle and vertex-curve witnesses.

## Formalization Notes

In Lemma 2.4, for a general nonzero function `κ : J → ℝ`, the curve
`θ ↦ ∫ u in c..θ, (κ u)⁻¹ • (cos u, sin u)` has speed `|κ θ|⁻¹` and signed curvature `|κ θ|`
(`planarSignedCurvature_angleConstructedCurve_eq_abs`), which equals `κ θ` when `κ θ > 0`
(`planarSignedCurvature_angleConstructedCurve`) and `-κ θ` when `κ θ < 0` because orientation
reversal negates signed curvature. The main theorem holds for both signs
of `κ` because `γ(s(ϑ))` still agrees up to a direct planar rigid motion with
`angleConstructedCurve (κ ∘ s) 0 ϑ` (`exists_rigidMotion_angleConstructedCurve`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real InnerProductSpace EuclideanSpace Topology

namespace Papers.arxiv_2508_13708

/-! ### Private Smoothness and Integral-Parameter Helpers -/

section Helpers

private lemma contDiff_unitCircleVec (m : ℕ∞ω) :
    ContDiff ℝ m (fun u : ℝ ↦ (WithLp.toLp 2 ![Real.cos u, Real.sin u] :
      EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun u : ℝ ↦ (WithLp.toLp 2 ![Real.cos u, Real.sin u] :
      EuclideanSpace ℝ (Fin 2))) =
      fun u ↦ Real.cos u • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin u • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext u i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact ((Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)).of_le le_top

private lemma planarRot_apply_basisZero (φ : ℝ) :
    EuclideanGeometry.planarRot φ (WithLp.toLp 2 ![1, 0]) =
      WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := by
  ext i; fin_cases i <;> simp

private lemma norm_basisZero_fin2 :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma contDiffAt_planarSignedCurvature {n : ℕ∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0) :
    ContDiffAt ℝ n (EuclideanGeometry.planarSignedCurvature γ) t := by
  have hfun : EuclideanGeometry.planarSignedCurvature γ = fun s ↦
      EuclideanGeometry.planarCross (deriv γ s) (deriv (deriv γ) s) / ‖deriv γ s‖ ^ 3 :=
    funext fun s ↦ EuclideanGeometry.planarSignedCurvature_def γ s
  rw [hfun]
  have hd1 : ContDiffAt ℝ ((n : ℕ∞ω) + 1) (deriv γ) t :=
    hγ.derivWithin (by rw [add_assoc]; norm_num)
  have hd2 : ContDiffAt ℝ n (deriv (deriv γ)) t := hd1.derivWithin le_rfl
  have hd1_n : ContDiffAt ℝ n (deriv γ) t := hd1.of_le le_self_add
  have hnum : ContDiffAt ℝ n
      (fun s ↦ EuclideanGeometry.planarCross (deriv γ s) (deriv (deriv γ) s)) t := by
    have hcross : (fun s ↦ EuclideanGeometry.planarCross (deriv γ s) (deriv (deriv γ) s)) =
        fun s ↦ ⟪EuclideanGeometry.rot90CLM (deriv γ s), deriv (deriv γ) s⟫_ℝ := by
      ext s; rw [EuclideanGeometry.planarCross_eq_inner_rot90, EuclideanGeometry.rot90CLM_apply]
    rw [hcross]
    exact ((EuclideanGeometry.rot90CLM.contDiff.contDiffAt.of_le le_top).comp t hd1_n).inner ℝ hd2
  have hnorm_eq : (fun s ↦ ‖deriv γ s‖ ^ 3) =
      fun s ↦ (√⟪deriv γ s, deriv γ s⟫_ℝ) ^ 3 := by
    ext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hinner_ne : ⟪deriv γ t, deriv γ t⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hden : ContDiffAt ℝ n (fun s ↦ ‖deriv γ s‖ ^ 3) t := by
    rw [hnorm_eq]
    exact ((hd1_n.inner ℝ hd1_n).sqrt hinner_ne).pow 3
  exact hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))

private lemma continuousOn_planarSignedCurvature {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hJ_open : IsOpen J) (hγ : ContDiffOn ℝ 2 γ J) (hreg : ∀ t ∈ J, deriv γ t ≠ 0) :
    ContinuousOn (EuclideanGeometry.planarSignedCurvature γ) J :=
  fun t ht ↦ (contDiffAt_planarSignedCurvature (n := 0)
    (hγ.contDiffAt (hJ_open.mem_nhds ht)) (hreg t ht)).continuousAt.continuousWithinAt

private lemma contDiffAt_frenetCurvature {n : ℕ∞} {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (InnerProductGeometry.frenetCurvature γ) t := by
  have hfun : InnerProductGeometry.frenetCurvature γ = fun s ↦
      (‖deriv γ s‖ ^ 2)⁻¹ * ‖InnerProductGeometry.curveNormalAccel γ s‖ :=
    funext fun s ↦ InnerProductGeometry.frenetCurvature_def γ s
  rw [hfun]
  have hd1 : ContDiffAt ℝ ((n : ℕ∞ω) + 1) (deriv γ) t :=
    hγ.derivWithin (by rw [add_assoc]; norm_num)
  have hd2 : ContDiffAt ℝ n (deriv (deriv γ)) t := hd1.derivWithin le_rfl
  have hd1_n : ContDiffAt ℝ n (deriv γ) t := hd1.of_le le_self_add
  have hspeed_sq : ContDiffAt ℝ n (fun s ↦ ‖deriv γ s‖ ^ 2) t := by
    simpa [real_inner_self_eq_norm_sq] using hd1_n.inner ℝ hd1_n
  have hspeed_ne : ‖deriv γ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hacc_cd : ContDiffAt ℝ n (InnerProductGeometry.curveNormalAccel γ) t := by
    have hacc_eq : InnerProductGeometry.curveNormalAccel γ = fun s ↦
        deriv (deriv γ) s -
          ((‖deriv γ s‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) s, deriv γ s⟫_ℝ) • deriv γ s :=
      funext fun s ↦ by rw [InnerProductGeometry.curveNormalAccel_def, smul_smul]
    rw [hacc_eq]
    exact hd2.sub (((hspeed_sq.inv hspeed_ne).mul (hd2.inner ℝ hd1_n)).smul hd1_n)
  have hacc_inner_ne : ⟪InnerProductGeometry.curveNormalAccel γ t,
      InnerProductGeometry.curveNormalAccel γ t⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hacc)
  have hacc_norm : ContDiffAt ℝ n (fun s ↦ ‖InnerProductGeometry.curveNormalAccel γ s‖) t := by
    have heq : (fun s ↦ ‖InnerProductGeometry.curveNormalAccel γ s‖) =
        fun s ↦ √⟪InnerProductGeometry.curveNormalAccel γ s,
          InnerProductGeometry.curveNormalAccel γ s⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact (hacc_cd.inner ℝ hacc_cd).sqrt hacc_inner_ne
  exact (hspeed_sq.inv hspeed_ne).mul hacc_norm

private lemma hasStrictDerivAt_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ → E} {c s : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J) (hs : s ∈ J)
    (hρ : ContinuousOn ρ J) :
    HasStrictDerivAt (fun x ↦ ∫ u in c..x, ρ u) (ρ s) s :=
  intervalIntegral.integral_hasStrictDerivAt_right
    ((hρ.mono (hJ_conv.ordConnected.uIcc_subset hc hs)).intervalIntegrable)
    (hρ.stronglyMeasurableAtFilter hJ_open s hs)
    (hρ.continuousAt (hJ_open.mem_nhds hs))

private lemma contDiffOn_intervalIntegral_of_contDiffOn {n : ℕ∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ → E} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hρ : ContDiffOn ℝ n ρ J) :
    ContDiffOn ℝ (n + 1) (fun x ↦ ∫ u in c..x, ρ u) J := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
  refine ⟨fun s hs ↦ (hasStrictDerivAt_intervalIntegral_of_continuousOn
    hJ_open hJ_conv hc hs hρ.continuousOn).hasDerivAt.differentiableAt.differentiableWithinAt,
    fun h ↦ False.elim (WithTop.coe_ne_top h), ?_⟩
  exact hρ.congr fun s hs ↦
    (hasStrictDerivAt_intervalIntegral_of_continuousOn
      hJ_open hJ_conv hc hs hρ.continuousOn).hasDerivAt.deriv

private lemma pos_or_neg_of_continuousOn_of_ne_zero {ρ : ℝ → ℝ} {J : Set ℝ}
    (hJ_conv : Convex ℝ J) (hρ_cont : ContinuousOn ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0) :
    (∀ s ∈ J, 0 < ρ s) ∨ (∀ s ∈ J, ρ s < 0) := by
  by_contra! h
  obtain ⟨⟨a, ha, ha_le⟩, ⟨b, hb, hb_ge⟩⟩ := h
  obtain ⟨x, hx, hx0⟩ :=
    hJ_conv.isPreconnected.intermediate_value₂ ha hb hρ_cont continuousOn_const ha_le hb_ge
  exact hρ_ne x hx hx0

private lemma strictMonoOn_intervalIntegral_of_pos {ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hρ_cont : ContinuousOn ρ J) (hρ_pos : ∀ s ∈ J, 0 < ρ s) :
    StrictMonoOn (fun x ↦ ∫ u in c..x, ρ u) J := by
  refine strictMonoOn_of_deriv_pos hJ_conv (fun s hs ↦
    (hasStrictDerivAt_intervalIntegral_of_continuousOn
      hJ_open hJ_conv hc hs hρ_cont).hasDerivAt.continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [hJ_open.interior_eq] at hs
  rw [(hasStrictDerivAt_intervalIntegral_of_continuousOn
    hJ_open hJ_conv hc hs hρ_cont).hasDerivAt.deriv]
  exact hρ_pos s hs

private lemma strictAntiOn_intervalIntegral_of_neg {ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hρ_cont : ContinuousOn ρ J) (hρ_neg : ∀ s ∈ J, ρ s < 0) :
    StrictAntiOn (fun x ↦ ∫ u in c..x, ρ u) J := by
  refine strictAntiOn_of_deriv_neg hJ_conv (fun s hs ↦
    (hasStrictDerivAt_intervalIntegral_of_continuousOn
      hJ_open hJ_conv hc hs hρ_cont).hasDerivAt.continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [hJ_open.interior_eq] at hs
  rw [(hasStrictDerivAt_intervalIntegral_of_continuousOn
    hJ_open hJ_conv hc hs hρ_cont).hasDerivAt.deriv]
  exact hρ_neg s hs

private lemma injOn_intervalIntegral_of_ne_zero {ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hρ_cont : ContinuousOn ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0) :
    Set.InjOn (fun x ↦ ∫ u in c..x, ρ u) J := by
  rcases pos_or_neg_of_continuousOn_of_ne_zero hJ_conv hρ_cont hρ_ne with hpos | hneg
  · exact (strictMonoOn_intervalIntegral_of_pos hJ_open hJ_conv hc hρ_cont hpos).injOn
  · exact (strictAntiOn_intervalIntegral_of_neg hJ_open hJ_conv hc hρ_cont hneg).injOn

private lemma isOpen_image_intervalIntegral {ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hρ_cont : ContinuousOn ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0) :
    IsOpen ((fun x ↦ ∫ u in c..x, ρ u) '' J) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s, hs, rfl⟩
  have hsd := hasStrictDerivAt_intervalIntegral_of_continuousOn hJ_open hJ_conv hc hs hρ_cont
  rw [← hsd.map_nhds_eq (hρ_ne s hs)]
  exact Filter.image_mem_map (hJ_open.mem_nhds hs)

private lemma convex_image_intervalIntegral {ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hρ_cont : ContinuousOn ρ J) :
    Convex ℝ ((fun x ↦ ∫ u in c..x, ρ u) '' J) :=
  (hJ_conv.isPreconnected.image _ fun _ hs ↦
    (hasStrictDerivAt_intervalIntegral_of_continuousOn
      hJ_open hJ_conv hc hs hρ_cont).hasDerivAt.continuousAt.continuousWithinAt).convex

private lemma hasDerivAt_invFunOn_intervalIntegral {Φ ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hΦ_eq : Φ = fun x ↦ ∫ u in c..x, ρ u)
    (hρ_cont : ContinuousOn ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0)
    {ϑ : ℝ} (hϑ : ϑ ∈ Φ '' J) :
    HasDerivAt (Function.invFunOn Φ J) (ρ (Function.invFunOn Φ J ϑ))⁻¹ ϑ := by
  subst Φ
  set Φ : ℝ → ℝ := fun x ↦ ∫ u in c..x, ρ u
  set ψ : ℝ → ℝ := Function.invFunOn Φ J
  have hinj : Set.InjOn Φ J := injOn_intervalIntegral_of_ne_zero hJ_open hJ_conv hc hρ_cont hρ_ne
  have hs : ψ ϑ ∈ J := Function.invFunOn_mem hϑ
  have hΦs : Φ (ψ ϑ) = ϑ := Function.invFunOn_eq hϑ
  have hsd : HasStrictDerivAt Φ (ρ (ψ ϑ)) (ψ ϑ) :=
    hasStrictDerivAt_intervalIntegral_of_continuousOn hJ_open hJ_conv hc hs hρ_cont
  have hev : ∀ᶠ x in 𝓝 (ψ ϑ), ψ (Φ x) = x := by
    filter_upwards [hJ_open.mem_nhds hs] with x hx
    exact hinj.leftInvOn_invFunOn hx
  nth_rw 2 [← hΦs]
  exact (hsd.to_local_left_inverse (hρ_ne _ hs) hev).hasDerivAt

private lemma contDiffOn_invFunOn_intervalIntegral {n : ℕ∞} {Φ ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hΦ_eq : Φ = fun x ↦ ∫ u in c..x, ρ u)
    (hρ : ContDiffOn ℝ n ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0) :
    ContDiffOn ℝ (n + 1) (Function.invFunOn Φ J) (Φ '' J) := by
  subst Φ
  set Φ : ℝ → ℝ := fun x ↦ ∫ u in c..x, ρ u
  set ψ : ℝ → ℝ := Function.invFunOn Φ J
  have hinj : Set.InjOn Φ J :=
    injOn_intervalIntegral_of_ne_zero hJ_open hJ_conv hc hρ.continuousOn hρ_ne
  have hΦ_cd : ContDiffOn ℝ (n + 1) Φ J :=
    contDiffOn_intervalIntegral_of_contDiffOn hJ_open hJ_conv hc hρ
  intro ϑ hϑ
  have hs : ψ ϑ ∈ J := Function.invFunOn_mem hϑ
  have hΦs : Φ (ψ ϑ) = ϑ := Function.invFunOn_eq hϑ
  have hf_cd : ContDiffAt ℝ (n + 1) Φ (ψ ϑ) := hΦ_cd.contDiffAt (hJ_open.mem_nhds hs)
  have hf_d : HasDerivAt Φ (ρ (ψ ϑ)) (ψ ϑ) :=
    (hasStrictDerivAt_intervalIntegral_of_continuousOn
      hJ_open hJ_conv hc hs hρ.continuousOn).hasDerivAt
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ρ (ψ ϑ)) (hρ_ne _ hs))
  have hf_fd : HasFDerivAt Φ (f' : ℝ →L[ℝ] ℝ) (ψ ϑ) := hf_d.hasFDerivAt_equiv (hρ_ne _ hs)
  have hn : ((n : ℕ∞ω) + 1) ≠ 0 := by
    cases n with
    | top => simp
    | coe k => exact_mod_cast Nat.succ_ne_zero k
  have hloc := hf_cd.to_localInverse hf_fd hn
  have hev_left : ∀ᶠ x in 𝓝 (ψ ϑ), ψ (Φ x) = x := by
    filter_upwards [hJ_open.mem_nhds hs] with x hx
    exact hinj.leftInvOn_invFunOn hx
  have hev_eq : ψ =ᶠ[𝓝 (Φ (ψ ϑ))] hf_cd.localInverse hf_fd hn :=
    (hf_cd.hasStrictFDerivAt hf_fd hn).localInverse_unique hev_left
  rw [← hΦs]
  exact (hloc.congr_of_eventuallyEq hev_eq).contDiffWithinAt

private lemma norm_sq_deriv_comp_invFunOn_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {ψ Φ ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hΦ_eq : Φ = fun x ↦ ∫ u in c..x, ρ u) (hψ_eq : ψ = Function.invFunOn Φ J)
    (hγ_diff : ∀ s ∈ J, DifferentiableAt ℝ γ s)
    (hρ_cont : ContinuousOn ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0)
    {ϑ : ℝ} (hϑ : ϑ ∈ Φ '' J) :
    ‖deriv (γ ∘ ψ) ϑ‖ ^ 2 = (‖deriv γ (ψ ϑ)‖ / ρ (ψ ϑ)) ^ 2 := by
  subst ψ
  have hs : Function.invFunOn Φ J ϑ ∈ J := Function.invFunOn_mem hϑ
  have hψ : HasDerivAt (Function.invFunOn Φ J) (ρ (Function.invFunOn Φ J ϑ))⁻¹ ϑ :=
    hasDerivAt_invFunOn_intervalIntegral hJ_open hJ_conv hc hΦ_eq hρ_cont hρ_ne hϑ
  have hcomp : HasDerivAt (γ ∘ Function.invFunOn Φ J)
      ((ρ (Function.invFunOn Φ J ϑ))⁻¹ • deriv γ (Function.invFunOn Φ J ϑ)) ϑ :=
    (hγ_diff _ hs).hasDerivAt.scomp ϑ hψ
  rw [hcomp.deriv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma hasDerivAt_inv_sq_comp_invFunOn_integral
    {κ ψ Φ ρ : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hΦ_eq : Φ = fun x ↦ ∫ u in c..x, ρ u) (hψ_eq : ψ = Function.invFunOn Φ J)
    (hκ_diff : ∀ s ∈ J, DifferentiableAt ℝ κ s) (hκ_ne : ∀ s ∈ J, κ s ≠ 0)
    (hρ_cont : ContinuousOn ρ J) (hρ_ne : ∀ s ∈ J, ρ s ≠ 0)
    {ϑ : ℝ} (hϑ : ϑ ∈ Φ '' J) :
    HasDerivAt (fun u ↦ (κ (ψ u))⁻¹ ^ 2)
      (-2 / ((κ (ψ ϑ)) ^ 3 * ρ (ψ ϑ)) * deriv κ (ψ ϑ)) ϑ := by
  subst ψ
  set ψ : ℝ → ℝ := Function.invFunOn Φ J
  have hs : ψ ϑ ∈ J := Function.invFunOn_mem hϑ
  have hψ : HasDerivAt ψ (ρ (ψ ϑ))⁻¹ ϑ :=
    hasDerivAt_invFunOn_intervalIntegral hJ_open hJ_conv hc hΦ_eq hρ_cont hρ_ne hϑ
  have hκψ : HasDerivAt (fun u ↦ κ (ψ u)) (deriv κ (ψ ϑ) * (ρ (ψ ϑ))⁻¹) ϑ :=
    ((hκ_diff (ψ ϑ) hs).hasDerivAt.scomp ϑ hψ).congr_deriv (mul_comm _ _)
  have hinv : HasDerivAt (fun u ↦ (κ (ψ u))⁻¹)
      (-(deriv κ (ψ ϑ) * (ρ (ψ ϑ))⁻¹) / (κ (ψ ϑ)) ^ 2) ϑ :=
    hκψ.inv (hκ_ne (ψ ϑ) hs)
  convert hinv.pow 2 using 1
  have hκ0 : κ (ψ ϑ) ≠ 0 := hκ_ne (ψ ϑ) hs
  have hρ0 : ρ (ψ ϑ) ≠ 0 := hρ_ne (ψ ϑ) hs
  rw [pow_one]
  field_simp [hκ0, hρ0]
  norm_num
  ring

end Helpers

/-! ### Section 1: Curve Predicates and Reparametrization Invariance -/

section CurvePredicates

/-- A planar curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` has unit speed on `J : Set ℝ` if
`‖γ'(s)‖ = 1` for every `s ∈ J`. -/
def HasUnitSpeedOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) : Prop :=
  ∀ s ∈ J, ‖deriv γ s‖ = 1

/-- Definitional unfolding of `HasUnitSpeedOn`. -/
theorem hasUnitSpeedOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) :
    HasUnitSpeedOn γ J = ∀ s ∈ J, ‖deriv γ s‖ = 1 := rfl

/-- Membership characterization of `HasUnitSpeedOn`. -/
@[simp, grind =]
theorem hasUnitSpeedOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} :
    HasUnitSpeedOn γ J ↔ ∀ s ∈ J, ‖deriv γ s‖ = 1 := Iff.rfl

/-- At any point of a unit-speed interval, the velocity vector has unit norm. -/
theorem HasUnitSpeedOn.norm_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (h : HasUnitSpeedOn γ J) {s : ℝ} (hs : s ∈ J) : ‖deriv γ s‖ = 1 := h s hs

/-- At any point of a unit-speed interval, the velocity vector is nonzero. -/
theorem HasUnitSpeedOn.deriv_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (h : HasUnitSpeedOn γ J) {s : ℝ} (hs : s ∈ J) : deriv γ s ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h s hs]; exact one_ne_zero)

/-- A planar curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` is regular on `J : Set ℝ` if
`γ'(t) ≠ 0` for every `t ∈ J`. -/
def IsRegularCurveOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, deriv γ t ≠ 0

/-- Definitional unfolding of `IsRegularCurveOn`. -/
theorem isRegularCurveOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) :
    IsRegularCurveOn γ J = ∀ t ∈ J, deriv γ t ≠ 0 := rfl

/-- Membership characterization of `IsRegularCurveOn`. -/
@[simp, grind =]
theorem isRegularCurveOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} :
    IsRegularCurveOn γ J ↔ ∀ t ∈ J, deriv γ t ≠ 0 := Iff.rfl

/-- Every unit-speed curve on `J` is regular on `J`. -/
theorem HasUnitSpeedOn.isRegularCurveOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (h : HasUnitSpeedOn γ J) : IsRegularCurveOn γ J :=
  fun _ hs ↦ h.deriv_ne_zero hs

/-- Parameter `t₀ : ℝ` is an inflection point of a planar curve `γ` if `γ` is regular at `t₀`
and its signed curvature vanishes: `γ'(t₀) ≠ 0 ∧ κ(t₀) = 0`. -/
def IsInflectionPoint (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop :=
  deriv γ t₀ ≠ 0 ∧ EuclideanGeometry.planarSignedCurvature γ t₀ = 0

/-- Definitional unfolding of `IsInflectionPoint`. -/
theorem isInflectionPoint_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsInflectionPoint γ t₀ =
      (deriv γ t₀ ≠ 0 ∧ EuclideanGeometry.planarSignedCurvature γ t₀ = 0) := rfl

/-- Equivalence characterization of `IsInflectionPoint`. -/
@[simp, grind =]
theorem isInflectionPoint_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} :
    IsInflectionPoint γ t₀ ↔
      deriv γ t₀ ≠ 0 ∧ EuclideanGeometry.planarSignedCurvature γ t₀ = 0 := Iff.rfl

/-- Orientation-preserving `C²` reparametrization preserves inflection points. -/
theorem isInflectionPoint_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v t₀ : ℝ}
    (hφ' : HasDerivAt φ v t₀) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ t₀)
    (hγ : ContDiffAt ℝ 2 γ (φ t₀)) :
    IsInflectionPoint (γ ∘ φ) t₀ ↔ IsInflectionPoint γ (φ t₀) := by
  have hd : deriv (γ ∘ φ) t₀ = v • deriv γ (φ t₀) :=
    ((hγ.differentiableAt (by norm_num)).hasDerivAt.scomp t₀ hφ').deriv
  rw [isInflectionPoint_iff, isInflectionPoint_iff, hd, smul_ne_zero_iff_right hv.ne',
    EuclideanGeometry.planarSignedCurvature_comp_of_pos hφ' hv hφ hγ]

/-- Parameter `t₀ : ℝ` is a vertex of a planar curve `γ` if `γ` is regular at `t₀` and the
derivative of its signed curvature vanishes: `γ'(t₀) ≠ 0 ∧ κ'(t₀) = 0`. -/
def IsVertexPoint (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop :=
  deriv γ t₀ ≠ 0 ∧ deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0

/-- Definitional unfolding of `IsVertexPoint`. -/
theorem isVertexPoint_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsVertexPoint γ t₀ =
      (deriv γ t₀ ≠ 0 ∧ deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0) := rfl

/-- Equivalence characterization of `IsVertexPoint`. -/
@[simp, grind =]
theorem isVertexPoint_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} :
    IsVertexPoint γ t₀ ↔
      deriv γ t₀ ≠ 0 ∧ deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0 := Iff.rfl

/-- Orientation-preserving `C³` reparametrization preserves vertex points. -/
theorem isVertexPoint_comp_of_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v t₀ : ℝ}
    (hφ' : HasDerivAt φ v t₀) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ t₀)
    (hγ : ContDiffAt ℝ 3 γ (φ t₀)) :
    IsVertexPoint (γ ∘ φ) t₀ ↔ IsVertexPoint γ (φ t₀) := by
  have hd : deriv (γ ∘ φ) t₀ = v • deriv γ (φ t₀) :=
    ((hγ.differentiableAt (by norm_num)).hasDerivAt.scomp t₀ hφ').deriv
  by_cases hreg : deriv γ (φ t₀) = 0
  · simp [isVertexPoint_iff, hd, hreg]
  · have hφ_cont : ContinuousAt (deriv φ) t₀ :=
      (hφ.derivWithin (m := 1) le_rfl).continuousAt
    have hφ_pos_ev : ∀ᶠ s in 𝓝 t₀, 0 < deriv φ s :=
      hφ_cont.eventually (by rw [hφ'.deriv]; exact Ioi_mem_nhds hv)
    have hγ2_ev : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ 2 γ (φ s) :=
      hφ.continuousAt.tendsto.eventually ((hγ.of_le (by norm_num)).eventually (by norm_num))
    have hev : EuclideanGeometry.planarSignedCurvature (γ ∘ φ) =ᶠ[𝓝 t₀]
        (EuclideanGeometry.planarSignedCurvature γ ∘ φ) := by
      filter_upwards [hφ.eventually (by norm_num), hφ_pos_ev, hγ2_ev] with s hφs hpos hγs
      exact EuclideanGeometry.planarSignedCurvature_comp_of_pos
        ((hφs.differentiableAt (by norm_num)).hasDerivAt) hpos hφs hγs
    have hκ_diff : DifferentiableAt ℝ (EuclideanGeometry.planarSignedCurvature γ) (φ t₀) :=
      (contDiffAt_planarSignedCurvature (n := 1) hγ hreg).differentiableAt one_ne_zero
    have hcomp_d : HasDerivAt (EuclideanGeometry.planarSignedCurvature (γ ∘ φ))
        (deriv (EuclideanGeometry.planarSignedCurvature γ) (φ t₀) * v) t₀ :=
      ((hκ_diff.hasDerivAt.scomp t₀ hφ').congr_of_eventuallyEq hev).congr_deriv (mul_comm v _)
    rw [isVertexPoint_iff, isVertexPoint_iff, hd, smul_ne_zero_iff_right hv.ne',
      hcomp_d.deriv, mul_eq_zero, or_iff_left hv.ne']

/-- A planar curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` has no inflections on `J : Set ℝ` if
`κ(t) ≠ 0` for every `t ∈ J`. -/
def HasNoInflectionsOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, EuclideanGeometry.planarSignedCurvature γ t ≠ 0

/-- Definitional unfolding of `HasNoInflectionsOn`. -/
theorem hasNoInflectionsOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) :
    HasNoInflectionsOn γ J = ∀ t ∈ J, EuclideanGeometry.planarSignedCurvature γ t ≠ 0 := rfl

/-- Membership characterization of `HasNoInflectionsOn`. -/
@[simp, grind =]
theorem hasNoInflectionsOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} :
    HasNoInflectionsOn γ J ↔ ∀ t ∈ J, EuclideanGeometry.planarSignedCurvature γ t ≠ 0 := Iff.rfl

end CurvePredicates

/-! ### Section 2: Tangential Angle and General Tangential Angle -/

section TangentialAngleDefs

/-- The tangential angle `θ(s) = ∫ u in c..s, κ(u)` of a planar curve `γ` with base parameter
`c : ℝ` (Definition 2.1 of `arXiv:2508.13708`). -/
noncomputable def tangentialAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c s : ℝ) : ℝ :=
  ∫ u in c..s, EuclideanGeometry.planarSignedCurvature γ u

/-- Definitional unfolding of `tangentialAngle`. -/
theorem tangentialAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c s : ℝ) :
    tangentialAngle γ c s = ∫ u in c..s, EuclideanGeometry.planarSignedCurvature γ u := rfl

/-- At the base point `c`, the tangential angle vanishes. -/
@[simp]
theorem tangentialAngle_self (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    tangentialAngle γ c c = 0 := by
  simp [tangentialAngle_def]

/-- For a regular `C²` planar curve `γ` on an open interval `J` containing `c`, the derivative of
`tangentialAngle γ c` at `s ∈ J` equals `planarSignedCurvature γ s`. -/
theorem hasDerivAt_tangentialAngle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c s : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J) (hs : s ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J) :
    HasDerivAt (tangentialAngle γ c) (EuclideanGeometry.planarSignedCurvature γ s) s :=
  (hasStrictDerivAt_intervalIntegral_of_continuousOn hJ_open hJ_conv hc hs
    (continuousOn_planarSignedCurvature hJ_open hγ hreg)).hasDerivAt

/-- For a regular `C^{n+2}` planar curve `γ` on an open interval `J` containing `c`,
`tangentialAngle γ c` is `C^{n+1}` on `J`. -/
theorem contDiffOn_tangentialAngle {n : ℕ∞} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ (n + 2) γ J) (hreg : IsRegularCurveOn γ J) :
    ContDiffOn ℝ (n + 1) (tangentialAngle γ c) J := by
  refine contDiffOn_intervalIntegral_of_contDiffOn hJ_open hJ_conv hc fun t ht ↦ ?_
  exact (contDiffAt_planarSignedCurvature
    (hγ.contDiffAt (hJ_open.mem_nhds ht)) (hreg t ht)).contDiffWithinAt

/-- The tangential angle `∫ u in c..t, κ(u) * ‖γ'(u)‖` of a planar curve `γ` with respect to an
arbitrary regular parameter `t`. -/
noncomputable def generalTangentialAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c t : ℝ) : ℝ :=
  ∫ u in c..t, EuclideanGeometry.planarSignedCurvature γ u * ‖deriv γ u‖

/-- Definitional unfolding of `generalTangentialAngle`. -/
theorem generalTangentialAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c t : ℝ) :
    generalTangentialAngle γ c t =
      ∫ u in c..t, EuclideanGeometry.planarSignedCurvature γ u * ‖deriv γ u‖ := rfl

/-- At the base point `c`, `generalTangentialAngle` vanishes. -/
@[simp]
theorem generalTangentialAngle_self (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    generalTangentialAngle γ c c = 0 := by
  simp [generalTangentialAngle_def]

/-- When `γ` has unit speed on a convex set `J` containing `c` and `t`, `generalTangentialAngle`
coincides with `tangentialAngle`. -/
theorem generalTangentialAngle_eq_tangentialAngle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c t : ℝ}
    {J : Set ℝ} (hJ_conv : Convex ℝ J) (hc : c ∈ J) (ht : t ∈ J)
    (hunit : HasUnitSpeedOn γ J) :
    generalTangentialAngle γ c t = tangentialAngle γ c t := by
  rw [generalTangentialAngle_def, tangentialAngle_def]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [hunit u (hJ_conv.ordConnected.uIcc_subset hc ht hu), mul_one]

private lemma contDiffOn_generalAngleIntegrand {n : ℕ∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hJ_open : IsOpen J) (hγ : ContDiffOn ℝ (n + 2) γ J) (hreg : IsRegularCurveOn γ J) :
    ContDiffOn ℝ n (fun u ↦ EuclideanGeometry.planarSignedCurvature γ u * ‖deriv γ u‖) J := by
  intro t ht
  have hγt : ContDiffAt ℝ (n + 2) γ t := hγ.contDiffAt (hJ_open.mem_nhds ht)
  have hκ : ContDiffAt ℝ n (EuclideanGeometry.planarSignedCurvature γ) t :=
    contDiffAt_planarSignedCurvature hγt (hreg t ht)
  have hd1 : ContDiffAt ℝ n (deriv γ) t :=
    (hγt.derivWithin (m := (n : ℕ∞ω) + 1) (by rw [add_assoc]; norm_num)).of_le le_self_add
  have hnorm_eq : (fun s ↦ ‖deriv γ s‖) = fun s ↦ √⟪deriv γ s, deriv γ s⟫_ℝ := by
    ext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hinner_ne : ⟪deriv γ t, deriv γ t⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t ht))
  have hspeed : ContDiffAt ℝ n (fun s ↦ ‖deriv γ s‖) t := by
    rw [hnorm_eq]; exact (hd1.inner ℝ hd1).sqrt hinner_ne
  exact (hκ.mul hspeed).contDiffWithinAt

/-- Derivative of `generalTangentialAngle γ c` at `t ∈ J`: `κ(t) * ‖γ'(t)‖`. -/
theorem hasDerivAt_generalTangentialAngle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c t : ℝ}
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J) (ht : t ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J) :
    HasDerivAt (generalTangentialAngle γ c)
      (EuclideanGeometry.planarSignedCurvature γ t * ‖deriv γ t‖) t :=
  (hasStrictDerivAt_intervalIntegral_of_continuousOn hJ_open hJ_conv hc ht
    (contDiffOn_generalAngleIntegrand (n := 0) hJ_open hγ hreg).continuousOn).hasDerivAt

end TangentialAngleDefs

/-! ### Section 3: Monotonicity and Inverse Arc-Length Parameter -/

section InverseArcLength

/-- The arc-length parameter `s(ϑ)` recovered as the inverse of `tangentialAngle γ c` on an
inflection-free open interval `J`. -/
noncomputable def arcLengthOfAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (J : Set ℝ) :
    ℝ → ℝ :=
  Function.invFunOn (tangentialAngle γ c) J

/-- Definitional unfolding of `arcLengthOfAngle`. -/
theorem arcLengthOfAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (J : Set ℝ) :
    arcLengthOfAngle γ c J = Function.invFunOn (tangentialAngle γ c) J := rfl

/-- On an inflection-free open interval `J`, the signed curvature of a regular `C²` planar curve
is either everywhere strictly positive on `J` or everywhere strictly negative on `J`. -/
theorem planarSignedCurvature_pos_or_neg_of_hasNoInflectionsOn
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) :
    (∀ s ∈ J, 0 < EuclideanGeometry.planarSignedCurvature γ s) ∨
      (∀ s ∈ J, EuclideanGeometry.planarSignedCurvature γ s < 0) :=
  pos_or_neg_of_continuousOn_of_ne_zero hJ_conv
    (continuousOn_planarSignedCurvature hJ_open hγ hreg) hno

/-- When `κ > 0` on `J`, `tangentialAngle γ c` is strictly increasing on `J`. -/
theorem tangentialAngle_strictMonoOn_of_pos
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hpos : ∀ s ∈ J, 0 < EuclideanGeometry.planarSignedCurvature γ s) :
    StrictMonoOn (tangentialAngle γ c) J :=
  strictMonoOn_intervalIntegral_of_pos hJ_open hJ_conv hc
    (continuousOn_planarSignedCurvature hJ_open hγ hreg) hpos

/-- When `κ < 0` on `J`, `tangentialAngle γ c` is strictly decreasing on `J`. -/
theorem tangentialAngle_strictAntiOn_of_neg
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hneg : ∀ s ∈ J, EuclideanGeometry.planarSignedCurvature γ s < 0) :
    StrictAntiOn (tangentialAngle γ c) J :=
  strictAntiOn_intervalIntegral_of_neg hJ_open hJ_conv hc
    (continuousOn_planarSignedCurvature hJ_open hγ hreg) hneg

/-- On an inflection-free open interval `J`, `tangentialAngle γ c` is injective on `J`. -/
theorem injOn_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) :
    Set.InjOn (tangentialAngle γ c) J :=
  injOn_intervalIntegral_of_ne_zero hJ_open hJ_conv hc
    (continuousOn_planarSignedCurvature hJ_open hγ hreg) hno

/-- The tangential-angle image `tangentialAngle γ c '' J` of an inflection-free open interval `J`
is open in `ℝ`. -/
theorem isOpen_image_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) :
    IsOpen (tangentialAngle γ c '' J) :=
  isOpen_image_intervalIntegral hJ_open hJ_conv hc
    (continuousOn_planarSignedCurvature hJ_open hγ hreg) hno

/-- The tangential-angle image `tangentialAngle γ c '' J` of an open interval `J` is convex. -/
theorem convex_image_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J) :
    Convex ℝ (tangentialAngle γ c '' J) :=
  convex_image_intervalIntegral hJ_open hJ_conv hc
    (continuousOn_planarSignedCurvature hJ_open hγ hreg)

/-- Left inverse identity `arcLengthOfAngle γ c J (tangentialAngle γ c s) = s` for `s ∈ J`. -/
theorem arcLengthOfAngle_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) {s : ℝ} (hs : s ∈ J) :
    arcLengthOfAngle γ c J (tangentialAngle γ c s) = s :=
  (injOn_tangentialAngle hJ_open hJ_conv hc hγ hreg hno).leftInvOn_invFunOn hs

/-- Right inverse identity `tangentialAngle γ c (arcLengthOfAngle γ c J ϑ) = ϑ` on the image. -/
@[simp]
theorem tangentialAngle_arcLengthOfAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) :
    tangentialAngle γ c (arcLengthOfAngle γ c J ϑ) = ϑ :=
  Function.invFunOn_eq hϑ

/-- For `ϑ ∈ tangentialAngle γ c '' J`, `arcLengthOfAngle γ c J ϑ` lies in `J`. -/
theorem arcLengthOfAngle_mem_of_mem_image
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) :
    arcLengthOfAngle γ c J ϑ ∈ J :=
  Function.invFunOn_mem hϑ

/-- Derivative of the inverse arc-length map: `(ds/dϑ)(ϑ) = κ(s(ϑ))⁻¹`. -/
theorem hasDerivAt_arcLengthOfAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) :
    HasDerivAt (arcLengthOfAngle γ c J)
      (EuclideanGeometry.planarSignedCurvature γ (arcLengthOfAngle γ c J ϑ))⁻¹ ϑ :=
  hasDerivAt_invFunOn_intervalIntegral hJ_open hJ_conv hc (funext (tangentialAngle_def γ c))
    (continuousOn_planarSignedCurvature hJ_open hγ hreg) hno hϑ

/-- Smoothness of `arcLengthOfAngle γ c J` on `tangentialAngle γ c '' J`: if `γ` is `C^{n+2}` on
`J`, then `arcLengthOfAngle γ c J` is `C^{n+1}` on `tangentialAngle γ c '' J`. -/
theorem contDiffOn_arcLengthOfAngle {n : ℕ∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ (n + 2) γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) :
    ContDiffOn ℝ (n + 1) (arcLengthOfAngle γ c J) (tangentialAngle γ c '' J) :=
  contDiffOn_invFunOn_intervalIntegral hJ_open hJ_conv hc (funext (tangentialAngle_def γ c))
    (fun t ht ↦ (contDiffAt_planarSignedCurvature
      (hγ.contDiffAt (hJ_open.mem_nhds ht)) (hreg t ht)).contDiffWithinAt) hno

end InverseArcLength

/-! ### Section 4: Geometric Interpretation of the Tangential Angle (Fact 2.2) -/

section AngleInterpretation

/-- For a regular `C²` planar curve `γ` on an open interval `J` containing `c`, the unit tangent at
`s ∈ J` is obtained by rotating the unit tangent at `c` by `generalTangentialAngle γ c s`. -/
theorem planarUnitTangent_eq_planarRot_generalTangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J) {s : ℝ} (hs : s ∈ J) :
    EuclideanGeometry.planarUnitTangent γ s =
      EuclideanGeometry.planarRot (generalTangentialAngle γ c s)
        (EuclideanGeometry.planarUnitTangent γ c) := by
  set T : ℝ → EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarUnitTangent γ
  set ϑ : ℝ → ℝ := generalTangentialAngle γ c
  set W : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ (EuclideanGeometry.planarRot (ϑ u)).symm (T u)
  have hW_deriv : ∀ u ∈ J, HasDerivAt W 0 u := fun u hu ↦ by
    have hT : HasDerivAt T
        ((‖deriv γ u‖ * EuclideanGeometry.planarSignedCurvature γ u) •
          EuclideanGeometry.planarUnitNormal γ u) u :=
      EuclideanGeometry.hasDerivAt_planarUnitTangent (hγ.contDiffAt (hJ_open.mem_nhds hu))
        (hreg u hu)
    have hϑu : HasDerivAt ϑ (EuclideanGeometry.planarSignedCurvature γ u * ‖deriv γ u‖) u :=
      hasDerivAt_generalTangentialAngle hJ_open hJ_conv hc hu hγ hreg
    have hrot : HasDerivAt (fun x ↦ (EuclideanGeometry.planarRot (ϑ x)).symm.toContinuousLinearMap)
        ((EuclideanGeometry.planarSignedCurvature γ u * ‖deriv γ u‖) •
          -(EuclideanGeometry.rot90CLM.comp
            (EuclideanGeometry.planarRot (ϑ u)).symm.toContinuousLinearMap)) u :=
      (EuclideanGeometry.hasDerivAt_planarRot_symm_clm (ϑ u)).scomp u hϑu
    refine (hrot.clm_apply hT).congr_deriv ?_
    have h1 : ∀ x, (EuclideanGeometry.planarRot (ϑ u)).symm.toContinuousLinearMap x =
        EuclideanGeometry.planarRot (-ϑ u) x := fun x ↦ by
      rw [EuclideanGeometry.planarRot_symm]; rfl
    simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      EuclideanGeometry.rot90CLM_apply, EuclideanGeometry.planarUnitNormal_def, h1, map_smul,
      EuclideanGeometry.planarRot_rot90, smul_neg, mul_comm ‖deriv γ u‖, T, neg_add_cancel]
  have hW_eq : W s = W c := by
    refine hJ_conv.is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hW_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ ?_) hs hc
    rw [fderivWithin_of_isOpen hJ_open hu]
    ext; simp [(hW_deriv u hu).deriv]
  have hWc : W c = T c := by simp [W, ϑ]
  rw [hWc] at hW_eq
  exact (LinearIsometryEquiv.symm_apply_eq (EuclideanGeometry.planarRot (ϑ s))).mp hW_eq

/-- For a unit-speed `C²` planar curve `γ` on an open interval `J` containing `c`, the velocity
vector at `s ∈ J` equals `planarRot (tangentialAngle γ c s) (deriv γ c)` (Fact 2.2). -/
theorem deriv_eq_planarRot_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J) {s : ℝ} (hs : s ∈ J) :
    deriv γ s = EuclideanGeometry.planarRot (tangentialAngle γ c s) (deriv γ c) := by
  have h1 := planarUnitTangent_eq_planarRot_generalTangentialAngle
    hJ_open hJ_conv hc hγ hunit.isRegularCurveOn hs
  rwa [EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one (hunit s hs),
    EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one (hunit c hc),
    generalTangentialAngle_eq_tangentialAngle hJ_conv hc hs hunit] at h1

/-- When the unit tangent at `c` points along `(1, 0)`, `deriv γ s` equals
`(cos (tangentialAngle γ c s), sin (tangentialAngle γ c s))`. -/
theorem deriv_eq_cos_sin_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J)
    (hc_tan : deriv γ c = WithLp.toLp 2 ![1, 0]) {s : ℝ} (hs : s ∈ J) :
    deriv γ s =
      WithLp.toLp 2 ![Real.cos (tangentialAngle γ c s), Real.sin (tangentialAngle γ c s)] := by
  rw [deriv_eq_planarRot_tangentialAngle hJ_open hJ_conv hc hγ hunit hs, hc_tan,
    planarRot_apply_basisZero]

/-- The oriented angle between `deriv γ c` and `deriv γ s` equals `(tangentialAngle γ c s :
Real.Angle)` (Fact 2.2). -/
theorem oangle_deriv_eq_tangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J) {s : ℝ} (hs : s ∈ J) :
    EuclideanGeometry.stdPlanarOrientation.oangle (deriv γ c) (deriv γ s) =
      (tangentialAngle γ c s : Real.Angle) := by
  rw [deriv_eq_planarRot_tangentialAngle hJ_open hJ_conv hc hγ hunit hs,
    EuclideanGeometry.planarRot_def]
  exact EuclideanGeometry.stdPlanarOrientation.oangle_rotation_self_right
    (hunit.deriv_ne_zero hc) (tangentialAngle γ c s)

end AngleInterpretation

/-! ### Section 5: Curve Reconstruction from Curvature (Lemma `\label{lem:thetaconst}`) -/

section CurveReconstruction

/-- Plane curve reconstructed from a curvature function `κ` of the tangential angle `θ`:
`θ ↦ ∫ u in c..θ, (κ u)⁻¹ • (cos u, sin u)`. -/
noncomputable def angleConstructedCurve (κ : ℝ → ℝ) (c θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ u in c..θ, (κ u)⁻¹ • WithLp.toLp 2 ![Real.cos u, Real.sin u]

/-- Definitional unfolding of `angleConstructedCurve`. -/
theorem angleConstructedCurve_def (κ : ℝ → ℝ) (c θ : ℝ) :
    angleConstructedCurve κ c θ =
      ∫ u in c..θ, (κ u)⁻¹ • WithLp.toLp 2 ![Real.cos u, Real.sin u] := rfl

/-- At `θ = c`, `angleConstructedCurve κ c c` equals `0`. -/
@[simp]
theorem angleConstructedCurve_self (κ : ℝ → ℝ) (c : ℝ) :
    angleConstructedCurve κ c c = 0 := by
  simp [angleConstructedCurve_def]

/-- Derivative of `angleConstructedCurve κ c` on an open interval `K` where `κ` is continuous and
nowhere zero: `dγ/dθ = (κ θ)⁻¹ • (cos θ, sin θ)`. -/
theorem hasDerivAt_angleConstructedCurve {κ : ℝ → ℝ} {c θ : ℝ} {K : Set ℝ}
    (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hc : c ∈ K) (hθ : θ ∈ K)
    (hκ_cont : ContinuousOn κ K) (hκ_ne : ∀ u ∈ K, κ u ≠ 0) :
    HasDerivAt (angleConstructedCurve κ c)
      ((κ θ)⁻¹ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) θ := by
  refine hasStrictDerivAt_intervalIntegral_of_continuousOn hK_open hK_conv hc hθ ?_ |>.hasDerivAt
  exact (hκ_cont.inv₀ hκ_ne).smul (contDiff_unitCircleVec 0).continuous.continuousOn

/-- Derivative formula `deriv (angleConstructedCurve κ c) θ = (κ θ)⁻¹ • (cos θ, sin θ)`. -/
theorem deriv_angleConstructedCurve {κ : ℝ → ℝ} {c θ : ℝ} {K : Set ℝ}
    (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hc : c ∈ K) (hθ : θ ∈ K)
    (hκ_cont : ContinuousOn κ K) (hκ_ne : ∀ u ∈ K, κ u ≠ 0) :
    deriv (angleConstructedCurve κ c) θ =
      (κ θ)⁻¹ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
  (hasDerivAt_angleConstructedCurve hK_open hK_conv hc hθ hκ_cont hκ_ne).deriv

/-- Smoothness of `angleConstructedCurve κ c`: if `κ` is `C^n` and nonzero on `K`, then
`angleConstructedCurve κ c` is `C^{n+1}` on `K`. -/
theorem contDiffOn_angleConstructedCurve {n : ℕ∞} {κ : ℝ → ℝ} {c : ℝ} {K : Set ℝ}
    (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hc : c ∈ K)
    (hκ : ContDiffOn ℝ n κ K) (hκ_ne : ∀ u ∈ K, κ u ≠ 0) :
    ContDiffOn ℝ (n + 1) (angleConstructedCurve κ c) K :=
  contDiffOn_intervalIntegral_of_contDiffOn hK_open hK_conv hc
    ((hκ.inv hκ_ne).smul (contDiff_unitCircleVec n).contDiffOn)

/-- Signed curvature of `angleConstructedCurve κ c` equals `|κ θ|` for any nonzero `C¹` function
`κ` on an open interval `K` (repaired Lemma `\label{lem:thetaconst}`). -/
theorem planarSignedCurvature_angleConstructedCurve_eq_abs
    {κ : ℝ → ℝ} {c θ : ℝ} {K : Set ℝ}
    (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hc : c ∈ K) (hθ : θ ∈ K)
    (hκ : ContDiffOn ℝ 1 κ K) (hκ_ne : ∀ u ∈ K, κ u ≠ 0) :
    EuclideanGeometry.planarSignedCurvature (angleConstructedCurve κ c) θ = |κ θ| := by
  set u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) = 0 := by
      simpa [u₀] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    exact one_ne_zero h0
  have hu₀_norm : ‖u₀‖ = 1 := norm_basisZero_fin2
  have hκ_diff : DifferentiableAt ℝ κ θ :=
    (hκ.contDiffAt (hK_open.mem_nhds hθ)).differentiableAt one_ne_zero
  rcases lt_or_gt_of_ne (hκ_ne θ hθ) with hneg | hpos
  · have hvel : deriv (angleConstructedCurve κ c) =ᶠ[𝓝 θ]
        fun s ↦ (-(κ s)⁻¹) • EuclideanGeometry.planarRot (s + π) u₀ := by
      filter_upwards [hK_open.mem_nhds hθ] with s hs
      rw [deriv_angleConstructedCurve hK_open hK_conv hc hs hκ.continuousOn hκ_ne,
        EuclideanGeometry.planarRot_add, EuclideanGeometry.planarRot_pi]
      have hneg_u₀ : (LinearIsometryEquiv.neg ℝ) u₀ = -u₀ := rfl
      rw [hneg_u₀, map_neg, smul_neg, neg_smul, neg_neg, planarRot_apply_basisZero]
    have hcurv := EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm hvel
      (hκ_diff.inv (hκ_ne θ hθ)).neg (differentiableAt_id.add_const π)
      (neg_pos.mpr (inv_lt_zero.mpr hneg)) hu₀_ne
    have hd_id : deriv (fun s : ℝ ↦ s + π) θ = 1 := by simp
    rw [hcurv, hd_id, hvel.self_of_nhds, norm_smul, LinearIsometryEquiv.norm_map, hu₀_norm,
      mul_one, Real.norm_of_nonneg (neg_pos.mpr (inv_lt_zero.mpr hneg)).le,
      one_div, inv_neg, inv_inv, abs_of_neg hneg]
  · have hvel : deriv (angleConstructedCurve κ c) =ᶠ[𝓝 θ]
        fun s ↦ (κ s)⁻¹ • EuclideanGeometry.planarRot s u₀ := by
      filter_upwards [hK_open.mem_nhds hθ] with s hs
      rw [deriv_angleConstructedCurve hK_open hK_conv hc hs hκ.continuousOn hκ_ne,
        planarRot_apply_basisZero]
    have hcurv := EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm hvel
      (hκ_diff.inv (hκ_ne θ hθ)) differentiableAt_id (inv_pos.mpr hpos) hu₀_ne
    rw [hcurv, deriv_id'', hvel.self_of_nhds, norm_smul, LinearIsometryEquiv.norm_map, hu₀_norm,
      mul_one, Real.norm_of_nonneg (inv_pos.mpr hpos).le]
    dsimp only
    rw [one_div, inv_inv, abs_of_pos hpos]

/-- When `κ > 0` on `K`, the signed curvature of `angleConstructedCurve κ c` equals `κ θ`. -/
theorem planarSignedCurvature_angleConstructedCurve
    {κ : ℝ → ℝ} {c θ : ℝ} {K : Set ℝ}
    (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hc : c ∈ K) (hθ : θ ∈ K)
    (hκ : ContDiffOn ℝ 1 κ K) (hκ_pos : ∀ u ∈ K, 0 < κ u) :
    EuclideanGeometry.planarSignedCurvature (angleConstructedCurve κ c) θ = κ θ := by
  rw [planarSignedCurvature_angleConstructedCurve_eq_abs hK_open hK_conv hc hθ hκ
    (fun u hu ↦ (hκ_pos u hu).ne'), abs_of_pos (hκ_pos θ hθ)]

/-- Every inflection-free unit-speed `C²` planar curve `γ` on an open interval `J` agrees on
`tangentialAngle γ c '' J` (up to a direct planar rigid motion `x ↦ p₀ + planarRot φ₀ x`) with
`angleConstructedCurve (κ ∘ arcLengthOfAngle γ c J) 0`. -/
theorem exists_rigidMotion_angleConstructedCurve
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (φ₀ : ℝ),
      ∀ ϑ ∈ tangentialAngle γ c '' J,
        (γ ∘ arcLengthOfAngle γ c J) ϑ =
          p₀ + EuclideanGeometry.planarRot φ₀
            (angleConstructedCurve
              (EuclideanGeometry.planarSignedCurvature γ ∘ arcLengthOfAngle γ c J) 0 ϑ) := by
  set θ : ℝ → ℝ := tangentialAngle γ c
  set ψ : ℝ → ℝ := arcLengthOfAngle γ c J
  set K : Set ℝ := θ '' J
  set κ_tilde : ℝ → ℝ := EuclideanGeometry.planarSignedCurvature γ ∘ ψ
  set Γ : ℝ → EuclideanSpace ℝ (Fin 2) := angleConstructedCurve κ_tilde 0
  have hK_open : IsOpen K :=
    isOpen_image_tangentialAngle hJ_open hJ_conv hc hγ hunit.isRegularCurveOn hno
  have hK_conv : Convex ℝ K :=
    convex_image_tangentialAngle hJ_open hJ_conv hc hγ hunit.isRegularCurveOn
  have h0K : (0 : ℝ) ∈ K := ⟨c, hc, tangentialAngle_self γ c⟩
  have hψ_cd : ContDiffOn ℝ 1 ψ K :=
    contDiffOn_arcLengthOfAngle (n := 0) hJ_open hJ_conv hc hγ hunit.isRegularCurveOn hno
  have hκ_cont : ContinuousOn κ_tilde K := by
    refine ContinuousOn.comp (continuousOn_planarSignedCurvature hJ_open hγ hunit.isRegularCurveOn)
      hψ_cd.continuousOn fun ϑ hϑ ↦ arcLengthOfAngle_mem_of_mem_image hϑ
  have hκ_ne : ∀ ϑ ∈ K, κ_tilde ϑ ≠ 0 :=
    fun ϑ hϑ ↦ hno (ψ ϑ) (arcLengthOfAngle_mem_of_mem_image hϑ)
  set u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu₀_norm : ‖u₀‖ = 1 := norm_basisZero_fin2
  set φ₀ : ℝ := (EuclideanGeometry.stdPlanarOrientation.oangle u₀ (deriv γ c)).toReal
  have hrot_u₀ : EuclideanGeometry.planarRot φ₀ u₀ = deriv γ c := by
    rw [EuclideanGeometry.planarRot_def, Real.Angle.coe_toReal,
      Orientation.rotation_oangle_eq_iff_norm_eq, hu₀_norm, hunit c hc]
  have hcomp_deriv : ∀ s ∈ J,
      HasDerivAt (fun u ↦ γ c + EuclideanGeometry.planarRot φ₀ (Γ (θ u))) (deriv γ s) s := by
    intro s hs
    have hθs : θ s ∈ K := ⟨s, hs, rfl⟩
    have hΓd : HasDerivAt Γ
        ((κ_tilde (θ s))⁻¹ • WithLp.toLp 2 ![Real.cos (θ s), Real.sin (θ s)]) (θ s) :=
      hasDerivAt_angleConstructedCurve hK_open hK_conv h0K hθs hκ_cont hκ_ne
    have hθd : HasDerivAt θ (EuclideanGeometry.planarSignedCurvature γ s) s :=
      hasDerivAt_tangentialAngle hJ_open hJ_conv hc hs hγ hunit.isRegularCurveOn
    have hΓθ : HasDerivAt (fun u ↦ Γ (θ u))
        (WithLp.toLp 2 ![Real.cos (θ s), Real.sin (θ s)]) s := by
      refine (hΓd.scomp s hθd).congr_deriv ?_
      have hκs : κ_tilde (θ s) = EuclideanGeometry.planarSignedCurvature γ s :=
        congrArg (EuclideanGeometry.planarSignedCurvature γ)
          (arcLengthOfAngle_tangentialAngle hJ_open hJ_conv hc hγ hunit.isRegularCurveOn hno hs)
      rw [hκs, smul_smul, mul_inv_cancel₀ (hno s hs), one_smul]
    have hrot_d :=
      ((EuclideanGeometry.planarRot φ₀).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        hΓθ).const_add (γ c)
    refine hrot_d.congr_deriv ?_
    change EuclideanGeometry.planarRot φ₀ (WithLp.toLp 2 ![Real.cos (θ s), Real.sin (θ s)]) =
      deriv γ s
    rw [← planarRot_apply_basisZero, EuclideanGeometry.planarRot_comm, hrot_u₀,
      ← deriv_eq_planarRot_tangentialAngle hJ_open hJ_conv hc hγ hunit hs]
  let D : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ γ u - (γ c + EuclideanGeometry.planarRot φ₀ (Γ (θ u)))
  have hD_deriv : ∀ u ∈ J, HasDerivAt D 0 u := fun u hu ↦ by
    have hγu : HasDerivAt γ (deriv γ u) u :=
      ((hγ.contDiffAt (hJ_open.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
    exact (hγu.sub (hcomp_deriv u hu)).congr_deriv (sub_self _)
  have h_eq_on : ∀ s ∈ J, γ s = γ c + EuclideanGeometry.planarRot φ₀ (Γ (θ s)) := fun s hs ↦ by
    have hDs : D s = D c := by
      refine hJ_conv.is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hD_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ ?_) hs hc
      rw [fderivWithin_of_isOpen hJ_open hu]
      ext; simp [(hD_deriv u hu).deriv]
    have hDc : D c = 0 := by simp [D, Γ, θ]
    exact sub_eq_zero.mp (hDs.trans hDc)
  refine ⟨γ c, φ₀, fun ϑ hϑ ↦ ?_⟩
  rw [Function.comp_apply, h_eq_on (ψ ϑ) (arcLengthOfAngle_mem_of_mem_image hϑ)]
  exact congrArg (fun x ↦ γ c + EuclideanGeometry.planarRot φ₀ (Γ x))
    (tangentialAngle_arcLengthOfAngle hϑ)

end CurveReconstruction

/-! ### Section 6: Main Theorem (`\label{thm:curvthm}` / `\label{curveparametrizationthm}`) -/

section MainTheorem

/-- For an inflection-free unit-speed `C²` planar curve `γ`, the squared speed of the
tangential-angle reparametrization `γ ∘ arcLengthOfAngle γ c J` at `ϑ` equals `κ(s(ϑ))⁻¹ ^ 2`. -/
theorem norm_sq_deriv_comp_arcLengthOfAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) :
    ‖deriv (γ ∘ arcLengthOfAngle γ c J) ϑ‖ ^ 2 =
      (EuclideanGeometry.planarSignedCurvature γ (arcLengthOfAngle γ c J ϑ))⁻¹ ^ 2 := by
  have hsq := norm_sq_deriv_comp_invFunOn_integral hJ_open hJ_conv hc
    (funext (tangentialAngle_def γ c)) (arcLengthOfAngle_def γ c J)
    (fun s hs ↦ (hγ.contDiffAt (hJ_open.mem_nhds hs)).differentiableAt (by norm_num))
    (continuousOn_planarSignedCurvature hJ_open hγ hunit.isRegularCurveOn) hno hϑ
  rw [hsq, hunit _ (arcLengthOfAngle_mem_of_mem_image hϑ), one_div]

/-- `HasDerivAt` version of the main theorem:
`(d/dϑ) ‖(γ ∘ arcLengthOfAngle γ c J)'(ϑ)‖² = -2 / κ(s(ϑ))⁴ * κ'(s(ϑ))`. -/
theorem hasDerivAt_norm_sq_deriv_comp_arcLengthOfAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) :
    HasDerivAt (fun u ↦ ‖deriv (γ ∘ arcLengthOfAngle γ c J) u‖ ^ 2)
      (-2 / (EuclideanGeometry.planarSignedCurvature γ (arcLengthOfAngle γ c J ϑ)) ^ 4 *
        deriv (EuclideanGeometry.planarSignedCurvature γ) (arcLengthOfAngle γ c J ϑ)) ϑ := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  have hK_open : IsOpen (tangentialAngle γ c '' J) :=
    isOpen_image_tangentialAngle hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn hno
  have hev : (fun u ↦ ‖deriv (γ ∘ arcLengthOfAngle γ c J) u‖ ^ 2) =ᶠ[𝓝 ϑ]
      fun u ↦ (EuclideanGeometry.planarSignedCurvature γ (arcLengthOfAngle γ c J u))⁻¹ ^ 2 := by
    filter_upwards [hK_open.mem_nhds hϑ] with u hu
    exact norm_sq_deriv_comp_arcLengthOfAngle hJ_open hJ_conv hc hγ2 hunit hno hu
  have hder := hasDerivAt_inv_sq_comp_invFunOn_integral hJ_open hJ_conv hc
    (funext (tangentialAngle_def γ c)) (arcLengthOfAngle_def γ c J)
    (fun s hs ↦ (contDiffAt_planarSignedCurvature (n := 1)
      (hγ.contDiffAt (hJ_open.mem_nhds hs)) (hunit.deriv_ne_zero hs)).differentiableAt one_ne_zero)
    hno (continuousOn_planarSignedCurvature hJ_open hγ2 hunit.isRegularCurveOn) hno hϑ
  refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Derivative identity of the main theorem:
`deriv (fun u ↦ ‖deriv (γ ∘ arcLengthOfAngle γ c J) u‖ ^ 2) ϑ = -2 / κ(s(ϑ))⁴ * κ'(s(ϑ))`. -/
theorem deriv_norm_sq_deriv_comp_arcLengthOfAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) :
    deriv (fun u ↦ ‖deriv (γ ∘ arcLengthOfAngle γ c J) u‖ ^ 2) ϑ =
      -2 / (EuclideanGeometry.planarSignedCurvature γ (arcLengthOfAngle γ c J ϑ)) ^ 4 *
        deriv (EuclideanGeometry.planarSignedCurvature γ) (arcLengthOfAngle γ c J ϑ) :=
  (hasDerivAt_norm_sq_deriv_comp_arcLengthOfAngle hJ_open hJ_conv hc hγ hunit hno hϑ).deriv

/-- Vertex characterization: the derivative of `‖dγ/dϑ‖²` vanishes at
`tangentialAngle γ c s₀` if and only if `s₀` is a vertex of `γ`. -/
theorem deriv_norm_sq_deriv_comp_arcLengthOfAngle_eq_zero_iff
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {s₀ : ℝ} (hs₀ : s₀ ∈ J) :
    deriv (fun u ↦ ‖deriv (γ ∘ arcLengthOfAngle γ c J) u‖ ^ 2) (tangentialAngle γ c s₀) = 0 ↔
      IsVertexPoint γ s₀ := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  have hϑ₀ : tangentialAngle γ c s₀ ∈ tangentialAngle γ c '' J := ⟨s₀, hs₀, rfl⟩
  rw [deriv_norm_sq_deriv_comp_arcLengthOfAngle hJ_open hJ_conv hc hγ hunit hno hϑ₀,
    arcLengthOfAngle_tangentialAngle hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn hno hs₀,
    isVertexPoint_iff]
  have hpref : -2 / (EuclideanGeometry.planarSignedCurvature γ s₀) ^ 4 ≠ 0 :=
    div_ne_zero (by norm_num) (pow_ne_zero 4 (hno s₀ hs₀))
  rw [mul_eq_zero, or_iff_right hpref, and_iff_right (hunit.deriv_ne_zero hs₀)]

end MainTheorem

/-! ### Section 7: General Regular Parameter Reparametrization -/

section GeneralParameter

/-- Inverse parameter map `t(ϑ)` for an arbitrary regular planar curve `γ` on an inflection-free
open interval `J`, inverting `generalTangentialAngle γ c`. -/
noncomputable def generalArcParamOfAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (J : Set ℝ) :
    ℝ → ℝ :=
  Function.invFunOn (generalTangentialAngle γ c) J

/-- Definitional unfolding of `generalArcParamOfAngle`. -/
theorem generalArcParamOfAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (J : Set ℝ) :
    generalArcParamOfAngle γ c J = Function.invFunOn (generalTangentialAngle γ c) J := rfl

private lemma generalAngleIntegrand_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hreg : IsRegularCurveOn γ J) (hno : HasNoInflectionsOn γ J) :
    ∀ t ∈ J, EuclideanGeometry.planarSignedCurvature γ t * ‖deriv γ t‖ ≠ 0 :=
  fun t ht ↦ mul_ne_zero (hno t ht) (norm_ne_zero_iff.mpr (hreg t ht))

/-- Left inverse identity `generalArcParamOfAngle γ c J (generalTangentialAngle γ c t) = t`. -/
theorem generalArcParamOfAngle_generalTangentialAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) {t : ℝ} (ht : t ∈ J) :
    generalArcParamOfAngle γ c J (generalTangentialAngle γ c t) = t :=
  (injOn_intervalIntegral_of_ne_zero hJ_open hJ_conv hc
    (contDiffOn_generalAngleIntegrand (n := 0) hJ_open hγ hreg).continuousOn
    (generalAngleIntegrand_ne_zero hreg hno)).leftInvOn_invFunOn ht

/-- Right inverse identity `generalTangentialAngle γ c (generalArcParamOfAngle γ c J ϑ) = ϑ`. -/
@[simp]
theorem generalTangentialAngle_generalArcParamOfAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    {ϑ : ℝ} (hϑ : ϑ ∈ generalTangentialAngle γ c '' J) :
    generalTangentialAngle γ c (generalArcParamOfAngle γ c J ϑ) = ϑ :=
  Function.invFunOn_eq hϑ

/-- Membership of `generalArcParamOfAngle γ c J ϑ` in `J` on the image. -/
theorem generalArcParamOfAngle_mem_of_mem_image
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    {ϑ : ℝ} (hϑ : ϑ ∈ generalTangentialAngle γ c '' J) :
    generalArcParamOfAngle γ c J ϑ ∈ J :=
  Function.invFunOn_mem hϑ

/-- Squared speed under the general tangential-angle reparametrization equals `κ(t(ϑ))⁻¹ ^ 2`. -/
theorem norm_sq_deriv_generalAngleReparam
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ generalTangentialAngle γ c '' J) :
    ‖deriv (γ ∘ generalArcParamOfAngle γ c J) ϑ‖ ^ 2 =
      (EuclideanGeometry.planarSignedCurvature γ (generalArcParamOfAngle γ c J ϑ))⁻¹ ^ 2 := by
  have hsq := norm_sq_deriv_comp_invFunOn_integral hJ_open hJ_conv hc
    (funext (generalTangentialAngle_def γ c)) (generalArcParamOfAngle_def γ c J)
    (fun t ht ↦ (hγ.contDiffAt (hJ_open.mem_nhds ht)).differentiableAt (by norm_num))
    (contDiffOn_generalAngleIntegrand (n := 0) hJ_open hγ hreg).continuousOn
    (generalAngleIntegrand_ne_zero hreg hno) hϑ
  rw [hsq]
  have hn0 : ‖deriv γ (generalArcParamOfAngle γ c J ϑ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hreg _ (generalArcParamOfAngle_mem_of_mem_image hϑ))
  field_simp [hn0]

/-- Derivative of `‖dγ/dϑ‖²` for an arbitrary regular `C³` planar curve:
`(d/dϑ) ‖(γ ∘ generalArcParamOfAngle γ c J)'(ϑ)‖² = -2 / (κ(t(ϑ))⁴ * ‖γ'(t(ϑ))‖) * κ'(t(ϑ))`. -/
theorem deriv_norm_sq_deriv_generalAngleReparam
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ generalTangentialAngle γ c '' J) :
    deriv (fun u ↦ ‖deriv (γ ∘ generalArcParamOfAngle γ c J) u‖ ^ 2) ϑ =
      -2 / ((EuclideanGeometry.planarSignedCurvature γ (generalArcParamOfAngle γ c J ϑ)) ^ 4 *
          ‖deriv γ (generalArcParamOfAngle γ c J ϑ)‖) *
        deriv (EuclideanGeometry.planarSignedCurvature γ) (generalArcParamOfAngle γ c J ϑ) := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  have hρ_cont : ContinuousOn
      (fun u ↦ EuclideanGeometry.planarSignedCurvature γ u * ‖deriv γ u‖) J :=
    (contDiffOn_generalAngleIntegrand (n := 0) hJ_open hγ2 hreg).continuousOn
  have hρ_ne := generalAngleIntegrand_ne_zero hreg hno
  have hK_open : IsOpen (generalTangentialAngle γ c '' J) :=
    isOpen_image_intervalIntegral hJ_open hJ_conv hc hρ_cont hρ_ne
  have hev : (fun u ↦ ‖deriv (γ ∘ generalArcParamOfAngle γ c J) u‖ ^ 2) =ᶠ[𝓝 ϑ] fun u ↦
      (EuclideanGeometry.planarSignedCurvature γ (generalArcParamOfAngle γ c J u))⁻¹ ^ 2 := by
    filter_upwards [hK_open.mem_nhds hϑ] with u hu
    exact norm_sq_deriv_generalAngleReparam hJ_open hJ_conv hc hγ2 hreg hno hu
  have hder := hasDerivAt_inv_sq_comp_invFunOn_integral hJ_open hJ_conv hc
    (funext (generalTangentialAngle_def γ c)) (generalArcParamOfAngle_def γ c J)
    (fun t ht ↦ (contDiffAt_planarSignedCurvature (n := 1)
      (hγ.contDiffAt (hJ_open.mem_nhds ht)) (hreg t ht)).differentiableAt one_ne_zero)
    hno hρ_cont hρ_ne hϑ
  rw [(hder.congr_of_eventuallyEq hev).deriv]
  ring

/-- Vertex characterization for an arbitrary regular `C³` planar curve: the derivative of
`‖dγ/dϑ‖²` vanishes at `generalTangentialAngle γ c t₀` if and only if `t₀` is a vertex of `γ`. -/
theorem deriv_norm_sq_deriv_generalAngleReparam_eq_zero_iff
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hreg : IsRegularCurveOn γ J)
    (hno : HasNoInflectionsOn γ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    deriv (fun u ↦ ‖deriv (γ ∘ generalArcParamOfAngle γ c J) u‖ ^ 2)
        (generalTangentialAngle γ c t₀) = 0 ↔
      IsVertexPoint γ t₀ := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  have hϑ₀ : generalTangentialAngle γ c t₀ ∈ generalTangentialAngle γ c '' J := ⟨t₀, ht₀, rfl⟩
  rw [deriv_norm_sq_deriv_generalAngleReparam hJ_open hJ_conv hc hγ hreg hno hϑ₀,
    generalArcParamOfAngle_generalTangentialAngle hJ_open hJ_conv hc hγ2 hreg hno ht₀,
    isVertexPoint_iff]
  have hpref :
      -2 / ((EuclideanGeometry.planarSignedCurvature γ t₀) ^ 4 * ‖deriv γ t₀‖) ≠ 0 :=
    div_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero 4 (hno t₀ ht₀)) (norm_ne_zero_iff.mpr (hreg t₀ ht₀)))
  rw [mul_eq_zero, or_iff_right hpref, and_iff_right (hreg t₀ ht₀)]

end GeneralParameter

/-! ### Section 8: Euclidean `n`-Space Extension (Remark 2.6) -/

section EuclideanNSpace

/-- The Frenet tangential angle `∫ u in c..s, frenetCurvature γ u` of a unit-speed curve `γ` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidTangentialAngle {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (c s : ℝ) : ℝ :=
  ∫ u in c..s, InnerProductGeometry.frenetCurvature γ u

/-- Definitional unfolding of `euclidTangentialAngle`. -/
theorem euclidTangentialAngle_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (c s : ℝ) :
    euclidTangentialAngle γ c s = ∫ u in c..s, InnerProductGeometry.frenetCurvature γ u := rfl

/-- At `s = c`, `euclidTangentialAngle` vanishes. -/
@[simp]
theorem euclidTangentialAngle_self {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    euclidTangentialAngle γ c c = 0 := by
  simp [euclidTangentialAngle_def]

/-- Inverse arc-length parameter `s(ϑ)` for a curve in `EuclideanSpace ℝ (Fin n)` with nonvanishing
Frenet curvature on `J`. -/
noncomputable def euclidArcLengthOfAngle {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (J : Set ℝ) : ℝ → ℝ :=
  Function.invFunOn (euclidTangentialAngle γ c) J

/-- Definitional unfolding of `euclidArcLengthOfAngle`. -/
theorem euclidArcLengthOfAngle_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (J : Set ℝ) :
    euclidArcLengthOfAngle γ c J = Function.invFunOn (euclidTangentialAngle γ c) J := rfl

private lemma euclid_reg_and_acc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {J : Set ℝ}
    (hκ_ne : ∀ s ∈ J, InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    (∀ s ∈ J, deriv γ s ≠ 0) ∧ (∀ s ∈ J, InnerProductGeometry.curveNormalAccel γ s ≠ 0) := by
  have hpos : ∀ s ∈ J, 0 < InnerProductGeometry.frenetCurvature γ s := fun s hs ↦
    lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg γ s) (Ne.symm (hκ_ne s hs))
  exact ⟨fun s hs ↦ (InnerProductGeometry.frenetCurvature_pos_iff.mp (hpos s hs)).1,
    fun s hs ↦ (InnerProductGeometry.frenetCurvature_pos_iff.mp (hpos s hs)).2⟩

private lemma continuousOn_frenetCurvature {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {J : Set ℝ} (hJ_open : IsOpen J) (hγ : ContDiffOn ℝ 2 γ J)
    (hκ_ne : ∀ s ∈ J, InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    ContinuousOn (InnerProductGeometry.frenetCurvature γ) J := by
  obtain ⟨hreg, hacc⟩ := euclid_reg_and_acc hκ_ne
  exact fun s hs ↦ (contDiffAt_frenetCurvature (n := 0)
    (hγ.contDiffAt (hJ_open.mem_nhds hs)) (hreg s hs) (hacc s hs)).continuousAt.continuousWithinAt

/-- Left inverse identity `euclidArcLengthOfAngle γ c J (euclidTangentialAngle γ c s) = s`. -/
@[simp]
theorem euclidArcLengthOfAngle_euclidTangentialAngle {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J)
    (hκ_ne : ∀ s ∈ J, InnerProductGeometry.frenetCurvature γ s ≠ 0)
    {s : ℝ} (hs : s ∈ J) :
    euclidArcLengthOfAngle γ c J (euclidTangentialAngle γ c s) = s :=
  (injOn_intervalIntegral_of_ne_zero hJ_open hJ_conv hc
    (continuousOn_frenetCurvature hJ_open hγ hκ_ne) hκ_ne).leftInvOn_invFunOn hs

/-- Right inverse identity `euclidTangentialAngle γ c (euclidArcLengthOfAngle γ c J ϑ) = ϑ`. -/
@[simp]
theorem euclidTangentialAngle_euclidArcLengthOfAngle {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ} {J : Set ℝ}
    {ϑ : ℝ} (hϑ : ϑ ∈ euclidTangentialAngle γ c '' J) :
    euclidTangentialAngle γ c (euclidArcLengthOfAngle γ c J ϑ) = ϑ :=
  Function.invFunOn_eq hϑ

/-- Membership of `euclidArcLengthOfAngle γ c J ϑ` in `J` on the image. -/
theorem euclidArcLengthOfAngle_mem_of_mem_image {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ} {J : Set ℝ}
    {ϑ : ℝ} (hϑ : ϑ ∈ euclidTangentialAngle γ c '' J) :
    euclidArcLengthOfAngle γ c J ϑ ∈ J :=
  Function.invFunOn_mem hϑ

/-- Derivative of `‖dγ/dϑ‖²` for a unit-speed `C³` curve in `EuclideanSpace ℝ (Fin n)` with
nonvanishing Frenet curvature:
`(d/dϑ) ‖(γ ∘ euclidArcLengthOfAngle γ c J)'(ϑ)‖² = -2 / κ_F(s(ϑ))⁴ * κ_F'(s(ϑ))`. -/
theorem deriv_norm_sq_deriv_euclidAngleReparam {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : ∀ s ∈ J, ‖deriv γ s‖ = 1)
    (hκ_ne : ∀ s ∈ J, InnerProductGeometry.frenetCurvature γ s ≠ 0)
    {ϑ : ℝ} (hϑ : ϑ ∈ euclidTangentialAngle γ c '' J) :
    deriv (fun u ↦ ‖deriv (γ ∘ euclidArcLengthOfAngle γ c J) u‖ ^ 2) ϑ =
      -2 / (InnerProductGeometry.frenetCurvature γ (euclidArcLengthOfAngle γ c J ϑ)) ^ 4 *
        deriv (InnerProductGeometry.frenetCurvature γ) (euclidArcLengthOfAngle γ c J ϑ) := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  obtain ⟨hreg, hacc⟩ := euclid_reg_and_acc hκ_ne
  have hκ_cont : ContinuousOn (InnerProductGeometry.frenetCurvature γ) J :=
    continuousOn_frenetCurvature hJ_open hγ2 hκ_ne
  have hK_open : IsOpen (euclidTangentialAngle γ c '' J) :=
    isOpen_image_intervalIntegral hJ_open hJ_conv hc hκ_cont hκ_ne
  have hev : (fun u ↦ ‖deriv (γ ∘ euclidArcLengthOfAngle γ c J) u‖ ^ 2) =ᶠ[𝓝 ϑ]
      fun u ↦
        (InnerProductGeometry.frenetCurvature γ (euclidArcLengthOfAngle γ c J u))⁻¹ ^ 2 := by
    filter_upwards [hK_open.mem_nhds hϑ] with u hu
    have hsq := norm_sq_deriv_comp_invFunOn_integral hJ_open hJ_conv hc
      (funext (euclidTangentialAngle_def γ c)) (euclidArcLengthOfAngle_def γ c J)
      (fun s hs ↦ (hγ2.contDiffAt (hJ_open.mem_nhds hs)).differentiableAt (by norm_num))
      hκ_cont hκ_ne hu
    rw [hsq, hunit _ (euclidArcLengthOfAngle_mem_of_mem_image hu), one_div]
  have hder := hasDerivAt_inv_sq_comp_invFunOn_integral hJ_open hJ_conv hc
    (funext (euclidTangentialAngle_def γ c)) (euclidArcLengthOfAngle_def γ c J)
    (fun s hs ↦ (contDiffAt_frenetCurvature (n := 1)
      (hγ.contDiffAt (hJ_open.mem_nhds hs)) (hreg s hs) (hacc s hs)).differentiableAt one_ne_zero)
    hκ_ne hκ_cont hκ_ne hϑ
  refine (hder.congr_of_eventuallyEq hev).deriv.trans ?_
  ring

/-- Vertex characterization in `EuclideanSpace ℝ (Fin n)`: the derivative of `‖dγ/dϑ‖²` vanishes
at `euclidTangentialAngle γ c s₀` if and only if `deriv (InnerProductGeometry.frenetCurvature γ)
s₀ = 0`. -/
theorem deriv_norm_sq_deriv_euclidAngleReparam_eq_zero_iff {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : ∀ s ∈ J, ‖deriv γ s‖ = 1)
    (hκ_ne : ∀ s ∈ J, InnerProductGeometry.frenetCurvature γ s ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ J) :
    deriv (fun u ↦ ‖deriv (γ ∘ euclidArcLengthOfAngle γ c J) u‖ ^ 2)
        (euclidTangentialAngle γ c s₀) = 0 ↔
      deriv (InnerProductGeometry.frenetCurvature γ) s₀ = 0 := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  have hϑ₀ : euclidTangentialAngle γ c s₀ ∈ euclidTangentialAngle γ c '' J := ⟨s₀, hs₀, rfl⟩
  rw [deriv_norm_sq_deriv_euclidAngleReparam hJ_open hJ_conv hc hγ hunit hκ_ne hϑ₀,
    euclidArcLengthOfAngle_euclidTangentialAngle hJ_open hJ_conv hc hγ2 hκ_ne hs₀]
  have hpref : -2 / (InnerProductGeometry.frenetCurvature γ s₀) ^ 4 ≠ 0 :=
    div_ne_zero (by norm_num) (pow_ne_zero 4 (hκ_ne s₀ hs₀))
  rw [mul_eq_zero, or_iff_right hpref]

end EuclideanNSpace

/-! ### Section 9: Equal-Angle Step Spacing Monotonicity and Benchmarks -/

section StepSpacingAndBenchmarks

private lemma step_lt_of_deriv_strictAntiOn {f f' : ℝ → ℝ} {K : Set ℝ}
    (hK_conv : Convex ℝ K) {ϑ₁ ϑ₂ Δ : ℝ} (hΔ : 0 < Δ) (hϑ : ϑ₁ < ϑ₂)
    (h₁ : ϑ₁ ∈ K) (h₁Δ : ϑ₁ + Δ ∈ K) (h₂ : ϑ₂ ∈ K) (h₂Δ : ϑ₂ + Δ ∈ K)
    (hf_deriv : ∀ ϑ ∈ K, HasDerivAt f (f' ϑ) ϑ) (hf'_anti : StrictAntiOn f' K) :
    f (ϑ₂ + Δ) - f ϑ₂ < f (ϑ₁ + Δ) - f ϑ₁ := by
  have hmem₁ : ∀ u ∈ Icc 0 Δ, ϑ₁ + u ∈ K := fun u hu ↦
    hK_conv.ordConnected.uIcc_subset h₁ h₁Δ
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmem₂ : ∀ u ∈ Icc 0 Δ, ϑ₂ + u ∈ K := fun u hu ↦
    hK_conv.ordConnected.uIcc_subset h₂ h₂Δ
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  let g : ℝ → ℝ := fun u ↦ f (ϑ₂ + u) - f (ϑ₁ + u)
  have hg_deriv : ∀ u ∈ Icc 0 Δ, HasDerivAt g (f' (ϑ₂ + u) - f' (ϑ₁ + u)) u := fun u hu ↦ by
    have hd := ((hf_deriv (ϑ₂ + u) (hmem₂ u hu)).comp u ((hasDerivAt_id u).const_add ϑ₂)).sub
      ((hf_deriv (ϑ₁ + u) (hmem₁ u hu)).comp u ((hasDerivAt_id u).const_add ϑ₁))
    exact hd.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun u ↦ f' (ϑ₂ + u) - f' (ϑ₁ + u)) hΔ
    (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hg_deriv u (Ioo_subset_Icc_self hu))
  have hξ_icc : ξ ∈ Icc 0 Δ := Ioo_subset_Icc_self hξ
  have hf'_lt : f' (ϑ₂ + ξ) < f' (ϑ₁ + ξ) :=
    hf'_anti (hmem₁ ξ hξ_icc) (hmem₂ ξ hξ_icc) (by linarith)
  rw [sub_zero, eq_div_iff hΔ.ne'] at hslope
  have hg_lt : g Δ < g 0 := by nlinarith
  dsimp only [g] at hg_lt
  rw [add_zero, add_zero] at hg_lt
  linarith

/-- Equal-angle step spacing monotonicity: if `γ` is a unit-speed `C³` planar curve on an
inflection-free open interval `J` with strictly increasing signed curvature (`0 < κ'(s)` on `J`),
then equal tangential-angle increments `Δ > 0` at larger angles `ϑ₂ > ϑ₁` yield strictly smaller
arc-length steps `|s(ϑ₂ + Δ) - s(ϑ₂)| < |s(ϑ₁ + Δ) - s(ϑ₁)|`. -/
theorem arcLengthStep_lt_of_deriv_curvature_pos
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J)
    (hκ' : ∀ s ∈ J, 0 < deriv (EuclideanGeometry.planarSignedCurvature γ) s)
    {ϑ₁ ϑ₂ Δ : ℝ} (hΔ : 0 < Δ) (hϑ : ϑ₁ < ϑ₂)
    (h₁ : ϑ₁ ∈ tangentialAngle γ c '' J) (h₁Δ : ϑ₁ + Δ ∈ tangentialAngle γ c '' J)
    (h₂ : ϑ₂ ∈ tangentialAngle γ c '' J) (h₂Δ : ϑ₂ + Δ ∈ tangentialAngle γ c '' J) :
    |arcLengthOfAngle γ c J (ϑ₂ + Δ) - arcLengthOfAngle γ c J ϑ₂| <
      |arcLengthOfAngle γ c J (ϑ₁ + Δ) - arcLengthOfAngle γ c J ϑ₁| := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  set ψ : ℝ → ℝ := arcLengthOfAngle γ c J
  set K : Set ℝ := tangentialAngle γ c '' J
  have hK_conv : Convex ℝ K :=
    convex_image_tangentialAngle hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn
  have hκ_cont : ContinuousOn (EuclideanGeometry.planarSignedCurvature γ) J :=
    continuousOn_planarSignedCurvature hJ_open hγ2 hunit.isRegularCurveOn
  have hκ_mono : StrictMonoOn (EuclideanGeometry.planarSignedCurvature γ) J := by
    refine strictMonoOn_of_deriv_pos hJ_conv hκ_cont fun s hs ↦ ?_
    rw [hJ_open.interior_eq] at hs
    exact hκ' s hs
  have hψ_deriv : ∀ ϑ ∈ K, HasDerivAt ψ
      (EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹ ϑ := fun ϑ hϑK ↦
    hasDerivAt_arcLengthOfAngle hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn hno hϑK
  rcases planarSignedCurvature_pos_or_neg_of_hasNoInflectionsOn
      hJ_open hJ_conv hγ2 hunit.isRegularCurveOn hno with hpos | hneg
  · have hθ_mono : StrictMonoOn (tangentialAngle γ c) J :=
      tangentialAngle_strictMonoOn_of_pos hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn hpos
    have hψ_mono : StrictMonoOn ψ K := by
      rintro x hx y hy hxy
      by_contra! hle
      have h1 := hθ_mono.monotoneOn (arcLengthOfAngle_mem_of_mem_image hy)
        (arcLengthOfAngle_mem_of_mem_image hx) hle
      rw [tangentialAngle_arcLengthOfAngle hy, tangentialAngle_arcLengthOfAngle hx] at h1
      exact not_lt_of_ge h1 hxy
    rw [abs_of_pos (sub_pos.mpr (hψ_mono h₁ h₁Δ (by linarith))),
      abs_of_pos (sub_pos.mpr (hψ_mono h₂ h₂Δ (by linarith)))]
    refine step_lt_of_deriv_strictAntiOn hK_conv hΔ hϑ h₁ h₁Δ h₂ h₂Δ hψ_deriv ?_
    rintro x hx y hy hxy
    exact inv_strictAnti₀ (hpos _ (arcLengthOfAngle_mem_of_mem_image hx))
      (hκ_mono (arcLengthOfAngle_mem_of_mem_image hx)
        (arcLengthOfAngle_mem_of_mem_image hy) (hψ_mono hx hy hxy))
  · have hθ_anti : StrictAntiOn (tangentialAngle γ c) J :=
      tangentialAngle_strictAntiOn_of_neg hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn hneg
    have hψ_anti : StrictAntiOn ψ K := by
      rintro x hx y hy hxy
      by_contra! hle
      have h1 := hθ_anti.antitoneOn (arcLengthOfAngle_mem_of_mem_image hx)
        (arcLengthOfAngle_mem_of_mem_image hy) hle
      rw [tangentialAngle_arcLengthOfAngle hy, tangentialAngle_arcLengthOfAngle hx] at h1
      exact not_lt_of_ge h1 hxy
    rw [abs_of_neg (sub_neg.mpr (hψ_anti h₁ h₁Δ (by linarith))),
      abs_of_neg (sub_neg.mpr (hψ_anti h₂ h₂Δ (by linarith)))]
    have hneg_lt := step_lt_of_deriv_strictAntiOn (f := -ψ)
      (f' := fun ϑ ↦ -(EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹)
      hK_conv hΔ hϑ h₁ h₁Δ h₂ h₂Δ (fun ϑ hϑK ↦ (hψ_deriv ϑ hϑK).neg) ?_
    · dsimp only [Pi.neg_apply] at hneg_lt
      linarith
    · rintro x hx y hy hxy
      rw [neg_lt_neg_iff, inv_lt_inv_of_neg
        (hneg _ (arcLengthOfAngle_mem_of_mem_image hx))
        (hneg _ (arcLengthOfAngle_mem_of_mem_image hy))]
      exact hκ_mono (arcLengthOfAngle_mem_of_mem_image hy)
        (arcLengthOfAngle_mem_of_mem_image hx) (hψ_anti hx hy hxy)

/-- Benchmark witness (Example 2.9, of `arXiv:2508.13708`): the
curve reconstructed from `κ(s) = 1 + s²` on `ℝ` is `C^∞`, has signed curvature `1 + θ²` at angle
`θ`, and has a unique vertex at `θ = 0`. -/
theorem angleConstructedCurve_one_add_sq_vertex (θ : ℝ) :
    ContDiff ℝ ∞ (angleConstructedCurve (fun u ↦ 1 + u ^ 2) 0) ∧
      EuclideanGeometry.planarSignedCurvature
        (angleConstructedCurve (fun u ↦ 1 + u ^ 2) 0) θ = 1 + θ ^ 2 ∧
      (IsVertexPoint (angleConstructedCurve (fun u ↦ 1 + u ^ 2) 0) θ ↔ θ = 0) := by
  set κ : ℝ → ℝ := fun u ↦ 1 + u ^ 2
  set γ := angleConstructedCurve κ 0
  have hκ_pos : ∀ u ∈ (univ : Set ℝ), 0 < κ u := fun u _ ↦ by positivity
  have hκ_cd : ContDiff ℝ ⊤ κ := by fun_prop
  have hγ_cd : ContDiff ℝ ∞ γ := by
    rw [← contDiffOn_univ]
    exact contDiffOn_angleConstructedCurve (n := ⊤) isOpen_univ convex_univ (mem_univ 0)
      (hκ_cd.of_le le_top).contDiffOn (fun u _ ↦ by positivity)
  have hcurv : ∀ u : ℝ, EuclideanGeometry.planarSignedCurvature γ u = 1 + u ^ 2 := fun u ↦
    planarSignedCurvature_angleConstructedCurve isOpen_univ convex_univ (mem_univ 0) (mem_univ u)
      (hκ_cd.of_le le_top).contDiffOn hκ_pos
  refine ⟨hγ_cd, hcurv θ, ?_⟩
  have hderiv_γ : deriv γ θ = (1 + θ ^ 2)⁻¹ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
    deriv_angleConstructedCurve isOpen_univ convex_univ (mem_univ 0) (mem_univ θ)
      hκ_cd.continuous.continuousOn (fun u _ ↦ by positivity)
  have hreg : deriv γ θ ≠ 0 := by
    rw [hderiv_γ]
    refine smul_ne_zero (inv_ne_zero (by positivity)) ?_
    intro h0
    have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 := by
      have h00 : Real.cos θ = 0 := by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      have h01 : Real.sin θ = 0 := by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      rw [h00, h01]; ring
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcurv_fn : EuclideanGeometry.planarSignedCurvature γ = fun u ↦ 1 + u ^ 2 :=
    funext hcurv
  have hd_curv : deriv (EuclideanGeometry.planarSignedCurvature γ) θ = 2 * θ := by
    rw [hcurv_fn]
    simp
  rw [isVertexPoint_iff, hd_curv, and_iff_right hreg]
  simp

end StepSpacingAndBenchmarks

end Papers.arxiv_2508_13708
