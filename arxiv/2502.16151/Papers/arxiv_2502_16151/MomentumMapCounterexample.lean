module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.MomentumMapVariation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward

/-!
# Momentum-Map Sign Counterexample

Formalization of the `U(1)` symplectic variation sign counterexample in Section 4.1
(`arXiv:2502.16151v4`, `SciPostversion2__1_.tex:425-468`): `u1_mommap_sign_counterexample`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

section SymplecticVariationCounterexample

/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3Counter : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨finrank_euclideanSpace_fin⟩
/-- Local smooth manifold instance on the boundary `S² = ∂D³`. -/
local instance instIsManifoldBoundaryCompactSpace3 :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω ((𝓡∂ (2 + 1)).boundary CompactSpace3) :=
  TauCeti.isManifold_boundary (n := 2) CompactSpace3
/-- Local `C^1` manifold instance on the boundary `S² = ∂D³`. -/
local instance instIsManifoldBoundaryCompactSpace3One :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 ((𝓡∂ (2 + 1)).boundary CompactSpace3) :=
  TauCeti.isManifold_boundary (n := 2) CompactSpace3

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

theorem radialVolumeForm_pos_of_boundaryBasis (u : (𝓡∂ (2 + 1)).boundary CompactSpace3)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u))
    (hb : b.orientation = (TauCeti.boundaryOrientation compactSpace3Orientation).orientationAt u) :
    0 < stdSpace3Orientation.volumeForm
      (Fin.cons (u.1 : Space3) (fun i ↦ mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val u.1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Subtype.val u (b i)))) := by
  have : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hv := TauCeti.isOutwardPointing_closedBall_radial (E := Space3) (n := 2) u.1 u.2
  set v_out := (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) u.1).symm (u.1 : Space3)
  let w (i : Fin 2) : TangentSpace (𝓡∂ 3) u.1 :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Subtype.val u (b i)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3)
      (Subtype.val : (𝓡∂ 3).boundary CompactSpace3 → CompactSpace3) u) := by
    rw [TauCeti.mfderiv_subtypeVal_boundary]
    exact TauCeti.euclideanHalfSpaceBoundaryParam_injective 2
  let proj0 : TangentSpace (𝓡∂ 3) u.1 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3)
  have hv_neg : proj0 v_out < 0 := by
    have h := hv.coordinate_deriv_neg; rw [mfderiv_extChartAt_self] at h; exact h
  have hnotspan (c : ℝ) (y : TangentSpace (𝓡∂ 3) u.1) (hy : y ∈ Submodule.span ℝ (Set.range w))
      (hsum : c • v_out + y = 0) : c = 0 := by
    have hy0 : proj0 y = 0 := Submodule.span_induction (fun z hz ↦ by
        rcases hz with ⟨i, rfl⟩
        change (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Subtype.val u (b i)) = 0
        rw [TauCeti.mfderiv_subtypeVal_boundary]
        exact TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero (b i)) (map_zero proj0)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
    have h0 := congrArg proj0 hsum
    rw [map_add, map_smul, map_zero, hy0, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hv_neg.ne
  have h_indep : LinearIndependent ℝ (Fin.cons v_out w) := LinearIndependent.finCons' v_out w
    (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)) hnotspan
  let b' : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) u.1) :=
    basisOfLinearIndependentOfCardEqFinrank h_indep (by simp)
  have hb'_coe : ⇑b' = Fin.cons v_out w := coe_basisOfLinearIndependentOfCardEqFinrank h_indep _
  have hmap : (b'.map (TauCeti.subtypeValClosedBallTangentEquiv
      (n := 3) u.1).toLinearEquiv).orientation = stdSpace3Orientation := by
    rw [Module.Basis.orientation_map,
      (TauCeti.boundaryOrientation_spec compactSpace3Orientation u hv b b' hb'_coe).mp hb,
      compactSpace3Orientation_def]
    exact TauCeti.Manifold.Orientation.map_orientationAt_closedBall stdSpace3Orientation u.1
  have hpos := Orientation.volumeForm_apply_pos_iff.mpr hmap
  have hvec : (Fin.cons (u.1 : Space3) (fun i ↦ (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val u.1
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Subtype.val u (b i)) : Space3))) =
      ⇑(b'.map (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) u.1).toLinearEquiv) := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (u.1 : Space3) = (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) u.1) (b' 0)
      rw [hb'_coe, Fin.cons_zero]
      exact ((TauCeti.subtypeValClosedBallTangentEquiv (n := 3) u.1).apply_symm_apply _).symm
    · change (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val u.1 (w j) : Space3) =
        (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) u.1) (b' j.succ)
      rw [hb'_coe, Fin.cons_succ]
      exact (ContinuousLinearMap.ext_iff.1
        (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 3) u.1) (w j)).symm
  rwa [hvec]

private theorem radial_wedge_integral_pos :
    let f_amb : C^∞⟮𝓘(ℝ, Space3), Space3; 𝓘(ℝ), ℝ⟯ :=
      ⟨fun x ↦ 1 - ⟪x, x⟫, (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).contMDiff⟩
    let α_amb : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 ℝ 1 :=
      TauCeti.mextDerivₗ 𝓘(ℝ, Space3) 0 (TauCeti.SmoothForm.ofFunction f_amb)
    let φ_amb : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 ℝ 3 :=
      TauCeti.SmoothForm.wedge α_amb (-radialTwoForm)
    0 < TauCeti.integralTopForm compactSpace3Orientation
      (TauCeti.mpullback (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val φ_amb.1) := by
  intro f_amb α_amb φ_amb
  have hα_apply (x : Space3) (v : TangentSpace 𝓘(ℝ, Space3) x) :
      α_amb.1 x ![v] = -2 * ⟪x, (v : Space3)⟫ := by
    have hd : HasFDerivAt (fun y : Space3 ↦ 1 - ⟪y, y⟫) ((-2 : ℝ) • innerSL ℝ x) x :=
      (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_sub (1 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [real_inner_comm]; ring)
    rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction,
      TauCeti.mextDeriv_ofFunction_apply]
    change mvfderiv 𝓘(ℝ, Space3) (fun y : Space3 ↦ 1 - ⟪y, y⟫) x v = -2 * ⟪x, (v : Space3)⟫
    rw [mvfderiv_eq_fderiv, hd.fderiv]; simp; rfl
  have hφ_eval (x : Space3) (b : Module.Basis (Fin 3) ℝ Space3) :
      φ_amb.1 x (fun i ↦ (b i : TangentSpace 𝓘(ℝ, Space3) x)) =
        2 * TauCeti.alternatingFormInner Space3 1
          (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ 0 (innerSL ℝ x))
          (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ 0 (innerSL ℝ x)) *
          stdSpace3Orientation.volumeForm b := by
    let γ := ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1) (innerSL ℝ x)
    let αx : Space3 [⋀^Fin 1]→L[ℝ] ℝ := α_amb.1 x
    let radx : Space3 [⋀^Fin 2]→L[ℝ] ℝ := (-radialTwoForm).1 x
    have hαx : αx = (-2 : ℝ) • γ := by
      ext (w : Fin 1 → Space3); rw [(FinVec.etaExpand_eq w).symm]
      change α_amb.1 x ![w 0] = (-2 : ℝ) * γ ![w 0]; rw [hα_apply x (w 0)]; simp [γ]
    have hradx : radx = stdSpace3Orientation.formHodgeStar
        (by simp : 1 + 2 = Module.finrank ℝ Space3) (-γ) := by
      ext (w : Fin 2 → Space3); rw [(FinVec.etaExpand_eq w).symm]
      change -(radialTwoForm.1 x) ![w 0, w 1] = _; rw [radialTwoForm_apply]
      have hγ : (-γ : Space3 [⋀^Fin 1]→L[ℝ] ℝ) =
          TauCeti.alternatingFormEquiv Space3 1 (exteriorPower.ιMulti ℝ 1 ![-x]) := by
        ext u; rw [TauCeti.alternatingFormEquiv_ιMulti_apply]
        simp only [ContinuousAlternatingMap.neg_apply, Matrix.det_unique, Matrix.of_apply,
          Matrix.cons_val_fin_one]
        change -⟪x, u 0⟫ = ⟪-x, u 0⟫; rw [inner_neg_left]
      have hvol_neg : -stdSpace3Orientation.volumeForm ![x, w 0, w 1] =
          stdSpace3Orientation.volumeForm ![-x, w 0, w 1] := by
        have hsm := stdSpace3Orientation.volumeForm.map_update_smul ![x, w 0, w 1] 0 (-1 : ℝ) x
        rw [show Function.update ![x, w 0, w 1] 0 ((-1 : ℝ) • x) = ![-x, w 0, w 1] from
            funext fun i ↦ by fin_cases i <;> simp,
          show Function.update ![x, w 0, w 1] 0 x = ![x, w 0, w 1] from
            funext fun i ↦ by fin_cases i <;> simp, smul_eq_mul, neg_one_mul] at hsm
        exact hsm.symm
      rw [hγ, Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, hvol_neg]
      exact congrArg stdSpace3Orientation.volumeForm (funext fun i ↦ by fin_cases i <;> rfl)
    have hwedge_pt : φ_amb.1 x (fun i ↦ (b i : TangentSpace 𝓘(ℝ, Space3) x)) =
        αx.wedge radx (fun i ↦ b i) :=
      (TauCeti.SmoothForm.wedge_apply α_amb (-radialTwoForm) x
        (fun i ↦ (b i : TangentSpace 𝓘(ℝ, Space3) x))).trans (by
          rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]; rfl)
    rw [hwedge_pt, hαx, hradx, map_neg, show -(stdSpace3Orientation.formHodgeStar
        (by simp : 1 + 2 = Module.finrank ℝ Space3) γ) = (-1 : ℝ) •
        stdSpace3Orientation.formHodgeStar (by simp : 1 + 2 = Module.finrank ℝ Space3) γ from
          (neg_one_smul ℝ _).symm, ContinuousAlternatingMap.wedge_smul_left,
      ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, stdSpace3Orientation.wedge_formHodgeStar_apply
        (by simp : 1 + 2 = Module.finrank ℝ Space3) γ γ]
    simp only [smul_eq_mul, show ((fun i ↦ b i) ∘ finCongr (by simp)) = ⇑b from
      funext fun i ↦ congrArg b (Fin.ext rfl)]; ring
  have horient_cb (y : CompactSpace3) (c : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) y))
      (hc : c.orientation = compactSpace3Orientation.orientationAt y) :
      (c.map (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y).toLinearEquiv).orientation =
        stdSpace3Orientation := by
    rw [Module.Basis.orientation_map, hc, compactSpace3Orientation_def]
    exact TauCeti.Manifold.Orientation.map_orientationAt_closedBall stdSpace3Orientation y
  have hφ_smooth := ((TauCeti.SmoothForm.isSmoothForm φ_amb).of_le zero_le).mpullback
    (TauCeti.contMDiff_subtypeVal_closedBall (n := 3))
  refine TauCeti.integralTopForm_pos compactSpace3Orientation hφ_smooth
    (isClosed_tsupport _).isCompact (fun y c hc ↦ ?_) ?_
  · rw [mpullback_closedBall_apply]
    convert mul_nonneg (mul_nonneg two_pos.le (TauCeti.alternatingFormInner_self_nonneg _))
      (Orientation.volumeForm_apply_pos_iff.mpr (horient_cb y c hc)).le using 1
    exact hφ_eval (y : Space3)
      (c.map (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y).toLinearEquiv)
  · let y₀ : CompactSpace3 := ⟨(1 / 2 : ℝ) • (northPole3 : Space3), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        northPole3_norm, mul_one]; norm_num⟩
    have hy₀_ne : (y₀ : Space3) ≠ 0 := fun h0 ↦ by
      have hn := congrArg norm h0; simp [y₀, norm_smul, northPole3_norm] at hn
    let c₀_b := (compactSpace3Orientation.orientationAt y₀).someBasis (by simp)
    have hc₀_b : c₀_b.orientation = _ := Orientation.someBasis_orientation _ (by simp)
    let φ₀ : Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ 0 (innerSL ℝ (y₀ : Space3))
    have hinner_pos : 0 < TauCeti.alternatingFormInner Space3 1 φ₀ φ₀ := by
      refine lt_of_le_of_ne (TauCeti.alternatingFormInner_self_nonneg _) fun h0 ↦ ?_
      have hval := DFunLike.congr_fun (TauCeti.alternatingFormInner_self_eq_zero.mp h0.symm) ![y₀.1]
      simp only [φ₀, ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hval; exact hy₀_ne hval
    refine ⟨y₀, c₀_b, hc₀_b, ?_⟩; rw [mpullback_closedBall_apply]
    convert mul_pos (mul_pos two_pos hinner_pos)
      (Orientation.volumeForm_apply_pos_iff.mpr (horient_cb y₀ c₀_b hc₀_b)) using 1
    exact hφ_eval (y₀ : Space3)
      (c₀_b.map (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y₀).toLinearEquiv)

/-- **Abelian sign counterexample**: for `G = Circle` on `CompactSpace3`, there exist an interior
gauge parameter `ξ ∈ boundaryZeroLieIdeal (𝓡 1) Circle` (so `∫_{∂D³} κ(δE ∧ ξ) = 0`) and variation
`(0, δE)` such that `d⟨μ, ξ⟩_{(0,0)}(0, δE) < 0 < ω_{(0,0)}(X_ξ, (0, δE))`, refuting the positive
sign `d⟨μ, ξ⟩ = +ι_{X_ξ} ω`. -/
theorem u1_mommap_sign_counterexample :
    ∃ (κ : AdjointLieFiber (𝓡 1) Circle →L[ℝ] AdjointLieFiber (𝓡 1) Circle →L[ℝ] ℝ),
      IsSymmPosDefPairing (𝓡 1) Circle κ ∧ IsAdInvariantPairing (𝓡 1) Circle κ ∧
      ∃ (ξ : CompactLieGaugeAlg (𝓡 1) Circle) (δE : Space3LieForm (𝓡 1) Circle 2),
        ξ ∈ boundaryZeroLieIdeal (𝓡 1) Circle ∧
        boundaryWedgePairing compactSpace3Orientation κ δE ξ = 0 ∧
        momentumPairingVariation compactSpace3Orientation κ 0 0 0 δE ξ < 0 ∧
        0 < ymSymplecticForm compactSpace3Orientation κ (infGaugeGen 0 0 ξ) (0, δE) ∧
        momentumPairingVariation compactSpace3Orientation κ 0 0 0 δE ξ ≠
          ymSymplecticForm compactSpace3Orientation κ (infGaugeGen 0 0 ξ) (0, δE) := by
  obtain ⟨κ, hsym, hκ⟩ := exists_adjointInvariantPairing (𝓡 1) Circle
  let c₀ : AdjointLieFiber (𝓡 1) Circle := ⟨circleUnitGenerator⟩
  have hk_pos : 0 < κ c₀ c₀ :=
    ((isSymmPosDefPairing_def _ _ _).mp hsym).2 c₀ fun h0 ↦
      circleUnitGenerator_ne_zero (congrArg AdjointLieFiber.val h0)
  let hf_amb : ContDiff ℝ ∞ (fun x : Space3 ↦ 1 - ⟪x, x⟫) :=
    contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  let f_ball : C^∞⟮𝓡∂ 3, CompactSpace3; 𝓘(ℝ), ℝ⟯ :=
    ⟨(fun x : Space3 ↦ 1 - ⟪x, x⟫) ∘ Subtype.val,
      hf_amb.contMDiff.comp TauCeti.contMDiff_subtypeVal_closedBall⟩
  let ξ : CompactLieGaugeAlg (𝓡 1) Circle := ⟨⟨fun x ↦ f_ball x • c₀,
    f_ball.contMDiff.smul (contMDiff_const : ContMDiff (𝓡∂ 3) _ ∞ (fun _ ↦ c₀))⟩⟩
  have hξ_mem : ξ ∈ boundaryZeroLieIdeal (𝓡 1) Circle := by
    rw [mem_boundaryZeroLieIdeal_iff]; intro x hx
    change (1 - ⟪(x : Space3), (x : Space3)⟫) • c₀ = 0
    rw [real_inner_self_eq_norm_sq, hx, one_pow, sub_self, zero_smul]
  let δE : Space3LieForm (𝓡 1) Circle 2 := tensorLieForm (TauCeti.SmoothForm.mpullback
    Subtype.val TauCeti.contMDiff_subtypeVal_closedBall (-radialTwoForm)) c₀
  have hbdry := boundaryWedgePairing_eq_zero_of_mem_ideal compactSpace3Orientation κ δE hξ_mem
  have hξ_form : gaugeAlgToZeroForm (𝓡 1) Circle ξ =
      tensorLieForm (TauCeti.SmoothForm.ofFunction f_ball) c₀ := by
    apply TauCeti.SmoothBundleForm.ext; intro x v; obtain rfl := Subsingleton.elim v 0
    rw [gaugeAlgToZeroForm_apply_zero, tensorLieForm_apply,
      TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]; rfl
  have hcov : covDerivZero (0 : Space3LieForm (𝓡 1) Circle 1) ξ =
      tensorLieForm (TauCeti.mextDerivₗ (𝓡∂ 3) 0 (TauCeti.SmoothForm.ofFunction f_ball)) c₀ := by
    rw [covDerivZero_def, show TauCeti.SmoothForm.wedgeWith
      (AdjointLieFiber.lieBracketCLM (𝓡 1) Circle) (0 : Space3LieForm (𝓡 1) Circle 1)
      (gaugeAlgToZeroForm (𝓡 1) Circle ξ) = 0 from Subtype.ext (by ext x v; simp),
      add_zero, hξ_form, mextDeriv_tensorLieForm_zero]
  have hym_pos : 0 < ymSymplecticForm compactSpace3Orientation κ (infGaugeGen 0 0 ξ) (0, δE) := by
    rw [ymSymplecticForm_infGaugeGen, show TauCeti.SmoothForm.wedgeWith
        (AdjointLieFiber.lieBracketCLM (𝓡 1) Circle) (0 : Space3LieForm (𝓡 1) Circle 2)
        (gaugeAlgToZeroForm (𝓡 1) Circle ξ) = 0 from Subtype.ext (by ext x v; simp),
      show bulkWedgePairing compactSpace3Orientation κ rfl (0 : Space3LieForm (𝓡 1) Circle 2)
        (0 : Space3LieForm (𝓡 1) Circle 1) = 0 by
          rw [bulkWedgePairing_def, smoothForm_cast_refl, show TauCeti.SmoothForm.wedgeWith κ
            (0 : Space3LieForm (𝓡 1) Circle 2) (0 : Space3LieForm (𝓡 1) Circle 1) = 0 from
              Subtype.ext (by ext x v; simp)]; exact TauCeti.integralTopForm_zero _, sub_zero]
    dsimp only [δE]; rw [hcov, bulkWedgePairing_def, smoothForm_cast_refl,
      wedgeWith_tensorLieForm_tensorLieForm, TauCeti.integralTopForm_smul]
    refine mul_pos hk_pos ?_
    let f_map : C^∞⟮𝓘(ℝ, Space3), Space3; 𝓘(ℝ), ℝ⟯ := ⟨fun x ↦ 1 - ⟪x, x⟫, hf_amb.contMDiff⟩
    let α_amb := TauCeti.mextDerivₗ 𝓘(ℝ, Space3) 0 (TauCeti.SmoothForm.ofFunction f_map)
    have hα : (TauCeti.mextDerivₗ (𝓡∂ 3) 0 (TauCeti.SmoothForm.ofFunction f_ball)).1 =
        TauCeti.mpullback (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val α_amb.1 := by
      simp only [α_amb, TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction]
      exact (TauCeti.mpullback_mextDeriv_ofFunction
        ((TauCeti.contMDiff_subtypeVal_closedBall (E := Space3) (n := 3)).mdifferentiable
          one_ne_zero) (f_map.contMDiff.mdifferentiable (by simp))).symm
    rw [TauCeti.SmoothForm.coe_wedge, hα, TauCeti.SmoothForm.coe_mpullback,
      ← TauCeti.mpullback_wedge (I' := 𝓡∂ 3) (I := 𝓘(ℝ, Space3))
        (Subtype.val : CompactSpace3 → Space3) α_amb.1 (-radialTwoForm).1,
      ← TauCeti.SmoothForm.coe_wedge]
    exact radial_wedge_integral_pos
  have hvar := momentumPairingVariation_eq compactSpace3Orientation
    ((isSymmPosDefPairing_def _ _ _).mp hsym).1 hκ 0 0 0 δE ξ
  rw [hbdry, add_zero] at hvar
  refine ⟨κ, hsym, hκ, ξ, δE, hξ_mem, hbdry, ?_, hym_pos, ?_⟩ <;> linarith

end SymplecticVariationCounterexample

end Papers.arxiv_2502_16151
