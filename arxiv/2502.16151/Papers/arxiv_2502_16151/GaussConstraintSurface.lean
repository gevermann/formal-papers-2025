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
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Gauss-Law Constraint Surface

Formalization of the Gauss-law constraint surface characterization in Section 4.2 of Borsboom and
Posthuma (`arXiv:2502.16151v4`, `SciPostversion2__1_.tex:473-479`):

* `constraintSurface`, `mem_constraintSurface_iff`,
  `mem_constraintSurface_iff_forall_momentumPairing_eq_zero`: `C = μ⁻¹(0)`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Constraint Surface `C = μ⁻¹(0)` (`SciPostversion2__1_.tex:473-479`) -/

section ConstraintSurface
open scoped Topology
/-- Local `Fact` recording `finrank ℝ Space3 = 3` for constraint-surface proofs. -/
local instance instFactFinrankSpace3Constraint : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨by simp⟩
variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [FiniteDimensional ℝ EG]

/-- The Gauss-law constraint surface `C = μ⁻¹(0) = {(A, E) | D_A E = 0}`
(`SciPostversion2__1_.tex:473-479`). -/
def constraintSurface (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) : Prop :=
  covDerivTwo A E = 0

@[simp]
theorem mem_constraintSurface_iff (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) :
    constraintSurface A E ↔ covDerivTwo A E = 0 := Iff.rfl

private theorem dense_interior_compactSpace3 :
    Dense {x : CompactSpace3 | ‖(x : Space3)‖ < 1} := by
  rw [Metric.dense_iff]; intro x r hr
  let s := min (1 / 2) (r / 2); have hsp : 0 < s := lt_min (by norm_num) (half_pos hr)
  have hx1 : ‖(x : Space3)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have hs1 : 0 ≤ 1 - s := by linarith [min_le_left (1 / 2) (r / 2)]
  have hy_lt : ‖(1 - s) • (x : Space3)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs1]
    exact (mul_le_mul_of_nonneg_left hx1 hs1).trans_lt (by linarith)
  refine ⟨⟨(1 - s) • (x : Space3), mem_closedBall_zero_iff.mpr hy_lt.le⟩, ?_, hy_lt⟩
  change dist ((1 - s) • (x : Space3)) (x : Space3) < r
  rw [dist_eq_norm, show (1 - s) • (x : Space3) - (x : Space3) = (-s) • (x : Space3) by module,
    norm_smul, norm_neg, Real.norm_of_nonneg hsp.le]
  exact (mul_le_mul_of_nonneg_left hx1 hsp.le).trans_lt (by linarith [min_le_right (1/2) (r/2)])

/-- **Constraint-surface characterization**: for symmetric positive-definite `κ`,
`(A, E) ∈ C` iff `⟨μ(A, E), ξ⟩ = 0` for all `ξ ∈ boundaryZeroLieIdeal IG G`
(`SciPostversion2__1_.tex:473-479`). -/
theorem mem_constraintSurface_iff_forall_momentumPairing_eq_zero
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hsym : IsSymmPosDefPairing IG G κ) (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) :
    constraintSurface A E ↔
      ∀ ξ ∈ boundaryZeroLieIdeal IG G, momentumPairing compactSpace3Orientation κ A E ξ = 0 := by
  refine ⟨fun h ξ _ ↦ ?_, fun h_all ↦ ?_⟩
  · rw [momentumPairing_def, h, bulkWedgePairing_def, smoothForm_cast_refl,
      show TauCeti.SmoothForm.wedgeWith κ (0 : Space3LieForm IG G 3) (gaugeAlgToZeroForm IG G ξ) =
        0 from Subtype.ext (by ext x v; simp)]; exact TauCeti.integralTopForm_zero _
  · by_contra hne
    obtain ⟨x₀, hx₀_lt, hx₀_ne⟩ : ∃ x₀ : CompactSpace3, ‖(x₀ : Space3)‖ < 1 ∧
        (covDerivTwo A E).1 x₀ ≠ 0 := by
      by_contra! hall; exact hne <|
        TauCeti.SmoothBundleForm.eq_of_forall_mem_dense dense_interior_compactSpace3 hall
    let e := trivializationAt Space3 (TangentSpace (𝓡∂ 3)) x₀
    have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let b₀ := (compactSpace3Orientation.orientationAt x₀).someBasis (by simp)
    have hb₀ : b₀.orientation = _ := Orientation.someBasis_orientation _ (by simp)
    let v₀ : Fin 3 → Space3 := fun i ↦ e.continuousLinearMapAt ℝ x₀ (b₀ i)
    have he_x₀ (i) : e.symmL ℝ x₀ (v₀ i) = b₀ i := e.symmL_continuousLinearMapAt hx₀_base (b₀ i)
    let c₀ := (covDerivTwo A E).1 x₀ b₀
    have hc₀_pos : 0 < κ c₀ c₀ :=
      ((isSymmPosDefPairing_def _ _ _).mp hsym).2 c₀ fun hc0 ↦ hx₀_ne (ContinuousAlternatingMap.ext
        fun v ↦ by_contra fun hv ↦ (((isSymmPosDefPairing_def _ _ _).mp hsym).2 _ hv).ne'
          (DFunLike.congr_fun ((ContinuousAlternatingMap.map_basis_eq_zero_iff
            ((κ ((covDerivTwo A E).1 x₀ v)).compContinuousAlternatingMap
              ((covDerivTwo A E).1 x₀)) b₀).mp (by change κ _ c₀ = 0; simp [hc0])) v))
    let frame (y : CompactSpace3) (i : Fin 3) : TangentSpace (𝓡∂ 3) y := e.symmL ℝ y (v₀ i)
    have htan_eq (y : CompactSpace3) (w : TangentSpace (𝓡∂ 3) y) :
        mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y w =
          TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y w :=
      (ContinuousLinearMap.ext_iff.1
        (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 3) y) w).symm
    have hframe_cont (i : Fin 3) : ContinuousAt
        (fun y : CompactSpace3 ↦ (⟨y, frame y i⟩ : TangentBundle (𝓡∂ 3) CompactSpace3)) x₀ :=
      ((e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
        ⟨hx₀_base, mem_univ _⟩)).comp (continuous_id.prodMk
          (continuous_const : Continuous fun _ : CompactSpace3 ↦ v₀ i)).continuousAt).congr
        (by filter_upwards [e.open_baseSet.mem_nhds hx₀_base] with y hy
            simp [frame, e.symmL_apply hy, e.mk_symm hy])
    have htan_cont (i : Fin 3) : ContinuousAt (fun y : CompactSpace3 ↦
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (frame y i) : Space3)) x₀ :=
      (((contMDiff_snd_tangentBundle_modelSpace (E := Space3) (I := 𝓘(ℝ, Space3))
        (n := 0)).continuous.comp ((TauCeti.contMDiff_subtypeVal_closedBall (n := 3)
        (k := 1)).contMDiff_tangentMap (m := 0) (by simp)).continuous).continuousAt.comp
        (hframe_cont i)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hvol_cont : ContinuousAt (fun y : CompactSpace3 ↦ stdSpace3Orientation.volumeForm
        (fun i ↦ mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (frame y i))) x₀ :=
      ((stdSpace3Orientation.volumeFormL.contMDiff (n := 1)).continuous.continuousAt.comp
        (continuousAt_pi.mpr htan_cont)).congr
        (Filter.Eventually.of_forall fun y ↦ Orientation.volumeFormL_apply stdSpace3Orientation _)
    have hvol_pos : 0 < stdSpace3Orientation.volumeForm
        (fun i ↦ mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val x₀ (frame x₀ i)) := by
      have hframe_x₀ :
          (fun i ↦ mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val x₀ (frame x₀ i)) =
            ⇑(b₀.map (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x₀).toLinearEquiv) :=
        funext fun i ↦ by
          rw [show frame x₀ i = b₀ i from he_x₀ i, Module.Basis.map_apply, htan_eq]; rfl
      rw [hframe_x₀, Orientation.volumeForm_apply_pos_iff, Module.Basis.orientation_map, hb₀,
        compactSpace3Orientation_def]
      exact TauCeti.Manifold.Orientation.map_orientationAt_closedBall stdSpace3Orientation x₀
    have hκ_cont : ContinuousAt (fun y ↦ κ c₀ ((covDerivTwo A E).1 y (frame y))) x₀ :=
      (κ c₀).continuous.continuousAt.comp
        ((TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
          ((covDerivTwo A E).isSmoothForm)) x₀ v₀).continuousAt
    have hκ_pos : 0 < κ c₀ ((covDerivTwo A E).1 x₀ (frame x₀)) := by
      rw [show frame x₀ = ⇑b₀ from funext he_x₀]; exact hc₀_pos
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp
      ((hvol_cont.eventually (lt_mem_nhds hvol_pos)).and (hκ_cont.eventually (lt_mem_nhds hκ_pos)))
    let r := min r₀ (1 - ‖(x₀ : Space3)‖)
    have hr_pos : 0 < r := lt_min hr₀_pos (sub_pos.mpr hx₀_lt)
    let χ : ContDiffBump (x₀ : Space3) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let ξ : CompactLieGaugeAlg IG G := ⟨⟨fun y ↦ χ (y : Space3) • c₀,
      (χ.contDiff.contMDiff.comp TauCeti.contMDiff_subtypeVal_closedBall).smul contMDiff_const⟩⟩
    have hξ_mem : ξ ∈ boundaryZeroLieIdeal IG G := by
      rw [mem_boundaryZeroLieIdeal_iff]; intro y hy; change χ (y : Space3) • c₀ = 0
      rw [χ.zero_of_le_dist (by linarith [min_le_right r₀ (1 - ‖(x₀ : Space3)‖),
        (dist_eq_norm (y : Space3) x₀).symm ▸ norm_sub_norm_le (y : Space3) x₀]), zero_smul]
    let φ := (TauCeti.SmoothForm.wedgeWith κ (covDerivTwo A E) (gaugeAlgToZeroForm IG G ξ)).1
    have hφ_eval (y : CompactSpace3) (c : Fin 3 → TangentSpace (𝓡∂ 3) y) :
        φ y c = χ (y : Space3) * κ c₀ ((covDerivTwo A E).1 y c) := by
      dsimp [φ]; rw [TauCeti.SmoothForm.wedgeWith_apply_zero_right, gaugeAlgToZeroForm_apply_zero]
      change κ ((covDerivTwo A E).1 y c) (χ (y : Space3) • c₀) = _
      rw [map_smul, smul_eq_mul, ((isSymmPosDefPairing_def _ _ _).mp hsym).1]
    refine (TauCeti.integralTopForm_pos compactSpace3Orientation
      ((TauCeti.SmoothForm.isSmoothForm _).of_le zero_le) (isClosed_tsupport _).isCompact
      (fun y c hc ↦ ?_) ⟨x₀, b₀, hb₀, by
        rw [hφ_eval, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le),
          one_mul]; exact hc₀_pos⟩).ne'
      (by simpa only [momentumPairing_def, bulkWedgePairing_def, smoothForm_cast_refl] using
        h_all ξ hξ_mem)
    by_cases hd : dist (y : Space3) (x₀ : Space3) < r
    · have hy := hr₀_ball (show y ∈ Metric.ball x₀ r₀ from lt_of_lt_of_le hd (min_le_left _ _))
      have hli : LinearIndependent ℝ (frame y) := (Orientation.volumeForm_apply_ne_zero_iff.mp
        hy.1.ne').of_comp (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y).toLinearMap
      let byb := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      have hby : ⇑byb = frame y := coe_basisOfLinearIndependentOfCardEqFinrank hli _
      have hby_ori : byb.orientation = compactSpace3Orientation.orientationAt y := by
        rw [compactSpace3Orientation_def]
        exact (Orientation.map (Fin 3)
          (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y).toLinearEquiv).injective <|
          ((Module.Basis.orientation_map _ _).symm.trans <|
            Orientation.volumeForm_apply_pos_iff.mp (by
              convert hy.1 using 2; congr 1; funext i
              rw [Module.Basis.map_apply, hby, htan_eq]; rfl)).trans
            (TauCeti.Manifold.Orientation.map_orientationAt_closedBall
              stdSpace3Orientation y).symm
      rw [hφ_eval]
      change 0 ≤ χ (y : Space3) *
        ((κ c₀).compContinuousAlternatingMap ((covDerivTwo A E).1 y)) c
      rw [ContinuousAlternatingMap.apply_eq_det_mul _ byb c, hby]
      exact mul_nonneg χ.nonneg
        (mul_pos ((byb.orientation_eq_iff_det_pos c).mp (hby_ori.trans hc.symm)) hy.2).le
    · rw [not_lt] at hd; rw [hφ_eval, χ.zero_of_le_dist hd, zero_mul]
end ConstraintSurface

end Papers.arxiv_2502_16151
