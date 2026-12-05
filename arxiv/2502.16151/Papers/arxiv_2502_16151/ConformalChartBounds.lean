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

public import Papers.arxiv_2502_16151.BoundaryConformal
public import Papers.arxiv_2502_16151.BoundaryDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

/-!
# Radial Compactification Chart Bounds and Pullback Estimates

Auxiliary spherical-coordinate derivative formulas, uniform chart/inversion bounds on
`CompactSpace3 = D³`, and pointwise pullback norm bounds for Sections 3.2 and 3.3
(`SciPostversion2__1_.tex:325-350`) of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* `radialCompactify_sphPoint`, `fderiv_radialCompactify_sph`, `radialCompactify_sph_norms`:
  spherical-coordinate image and derivative bounds for `radialCompactify`.
* `compactSpace3_chart_form_bounds`, `one_sub_two_arctan_div_pi_le`,
  `pullback_inChart_apply`, `radialCompactify_pullback_norm_le`: uniform chart bounds and
  coordinate pullback bounds for smooth forms on `CompactSpace3`.
-/

public section

noncomputable section

open Bundle ExteriorCalculus Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2502_16151

private lemma hasDerivAt_vec3 {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a s, b s, c s])
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![a', b', c']) t := by
  have hsum (x y z : ℝ) : (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z] =
      x • EuclideanSpace.single (0 : Fin 3) 1 + y • EuclideanSpace.single (1 : Fin 3) 1 +
      z • EuclideanSpace.single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
  simp_rw [hsum]; exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

/-- Scaling homogeneity of a `1`-form evaluated on a single vector. -/
theorem alt1_smul
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] (α : Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G) (c : ℝ) (v : Space3) :
    α ![c • v] = c • α ![v] := by
  have h1 : (![c • v] : Fin 1 → Space3) = Function.update ![v] 0 (c • v) := by
    ext i; fin_cases i; rfl
  have h0 : Function.update ![v] 0 v = ![v] := by ext i; fin_cases i; rfl
  rw [h1, α.map_update_smul, h0]

private lemma rpow_neg_two_eq (a : ℝ) : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl

/-! ### Spherical Derivatives and Uniform Chart Pullback Bounds
(`SciPostversion2__1_.tex:325-350`) -/

section ConformalAnalysis

private lemma norm_sphPoint_eq {r : ℝ} (hr : 0 < r) (θ φ : ℝ) : ‖sphPoint r θ φ‖ = r := by
  have h1 : sphPoint r θ φ = r • sphRadialVec θ φ := by
    ext i; fin_cases i <;> simp [sphPoint_def, sphRadialVec_def, mul_assoc]
  rw [h1, norm_smul, Real.norm_of_nonneg hr.le,
    show ‖sphRadialVec θ φ‖ = 1 from (orthonormal_sphFrame θ φ).1 0, mul_one]

/-- Image of a spherical-coordinate point `sphPoint r θ φ` (`0 < r`) under
`radialCompactify`. -/
theorem radialCompactify_sphPoint {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    (radialCompactify (sphPoint r θ φ) : Space3) =
      (2 * Real.arctan r / Real.pi) • sphRadialVec θ φ := by
  have hne : sphPoint r θ φ ≠ 0 := by
    intro h; have := norm_sphPoint_eq hr θ φ; simp [h] at this; linarith
  have h1 : sphPoint r θ φ = r • sphRadialVec θ φ := by
    ext i; fin_cases i <;> simp [sphPoint_def, sphRadialVec_def, mul_assoc]
  rw [radialCompactify_coe, radialCompactifyScale_eq_arctan hne, norm_sphPoint_eq hr θ φ, h1,
    smul_smul]
  congr 1; field_simp [Real.pi_ne_zero, hr.ne']

open scoped Topology in
/-- Directional derivatives of `radialCompactify` along the spherical coordinate curves
`(r, θ, φ)` (`SciPostversion2__1_.tex:322-342`). -/
theorem fderiv_radialCompactify_sph {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    let F : Space3 → Space3 := fun x ↦ (radialCompactify x : Space3)
    fderiv ℝ F (sphPoint r θ φ) (deriv (fun t ↦ sphPoint t θ φ) r) =
      (2 / (Real.pi * (1 + r ^ 2))) • sphRadialVec θ φ ∧
    fderiv ℝ F (sphPoint r θ φ) (deriv (fun t ↦ sphPoint r t φ) θ) =
      (2 * Real.arctan r / Real.pi) • sphThetaVec θ φ ∧
    fderiv ℝ F (sphPoint r θ φ) (deriv (fun t ↦ sphPoint r θ t) φ) =
      ((2 * Real.arctan r / Real.pi) * Real.sin θ) • sphPhiVec φ := by
  intro F
  have hF : ContDiff ℝ ∞ F := contDiff_radialCompactify_coe
  have hFd : HasFDerivAt F (fderiv ℝ F (sphPoint r θ φ)) (sphPoint r θ φ) :=
    (hF.differentiable (by simp) _).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_sphPoint_r r θ φ).deriv]
    have hcomp := hFd.comp_hasDerivAt r (hasDerivAt_sphPoint_r r θ φ)
    have hev : (F ∘ fun t ↦ sphPoint t θ φ) =ᶠ[𝓝 r]
        fun t ↦ (2 * Real.arctan t / Real.pi) • sphRadialVec θ φ := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact radialCompactify_sphPoint ht θ φ
    have hsc : HasDerivAt (fun t ↦ (2 * Real.arctan t / Real.pi) • sphRadialVec θ φ)
        ((2 / (Real.pi * (1 + r ^ 2))) • sphRadialVec θ φ) r := by
      refine (((Real.hasDerivAt_arctan r).const_mul 2).div_const Real.pi |>.smul_const
        _).congr_deriv ?_
      congr 1; field_simp [Real.pi_ne_zero]
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hsc
  · rw [(hasDerivAt_sphPoint_theta r θ φ).deriv]
    have hcomp := hFd.comp_hasDerivAt θ (hasDerivAt_sphPoint_theta r θ φ)
    have heq : (F ∘ fun t ↦ sphPoint r t φ) =
        fun t ↦ (2 * Real.arctan r / Real.pi) • sphRadialVec t φ :=
      funext fun t ↦ radialCompactify_sphPoint hr t φ
    have hrad : HasDerivAt (fun t ↦ sphRadialVec t φ) (sphThetaVec θ φ) θ := by
      simp_rw [sphRadialVec_def]
      refine (hasDerivAt_vec3 ((Real.hasDerivAt_sin θ).mul_const _)
        ((Real.hasDerivAt_sin θ).mul_const _) (Real.hasDerivAt_cos θ)).congr_deriv ?_
      ext i; fin_cases i <;> simp [sphThetaVec_def]
    rw [heq] at hcomp; exact hcomp.unique (hrad.const_smul (2 * Real.arctan r / Real.pi))
  · rw [(hasDerivAt_sphPoint_phi r θ φ).deriv]
    have hcomp := hFd.comp_hasDerivAt φ (hasDerivAt_sphPoint_phi r θ φ)
    have heq : (F ∘ fun t ↦ sphPoint r θ t) =
        fun t ↦ (2 * Real.arctan r / Real.pi) • sphRadialVec θ t :=
      funext fun t ↦ radialCompactify_sphPoint hr θ t
    have hrad : HasDerivAt (fun t ↦ sphRadialVec θ t) (Real.sin θ • sphPhiVec φ) φ := by
      simp_rw [sphRadialVec_def]
      refine (hasDerivAt_vec3 ((Real.hasDerivAt_cos φ).const_mul _)
        ((Real.hasDerivAt_sin φ).const_mul _) (hasDerivAt_const φ _)).congr_deriv ?_
      ext i; fin_cases i <;> simp [sphPhiVec_def]
    rw [heq] at hcomp
    exact hcomp.unique ((hrad.const_smul (2 * Real.arctan r / Real.pi)).congr_deriv
      (by rw [smul_smul]))

/-- Uniform chart-domain, `C^0`/`C^1` form, and inversion-chart derivative bounds over the
compact ball `CompactSpace3 = D³` (`SciPostversion2__1_.tex:325-350`). -/
theorem compactSpace3_chart_form_bounds
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {k : ℕ} (η : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) k) :
    ∃ M ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (c : CompactSpace3),
      ∃ (e : CompactSpace3),
        (∀ y : CompactSpace3, ‖(y : Space3) - (c : Space3)‖ ≤ δ →
          y ∈ (extChartAt (𝓡∂ 3) e).source ∧
          ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y)‖ ≤ M) ∧
        (∀ (y₁ y₂ : CompactSpace3),
          ‖(y₁ : Space3) - (c : Space3)‖ ≤ δ →
          ‖(y₂ : Space3) - (c : Space3)‖ ≤ δ →
          ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₁) -
            RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₂)‖ ≤
            M * ‖(y₁ : Space3) - (y₂ : Space3)‖) ∧
        (∃ (φ : Space3 ≃ₗᵢ[ℝ] Space3),
          (∀ y : CompactSpace3, ‖(y : Space3) - (c : Space3)‖ ≤ δ →
            φ y ≠ -EuclideanSpace.single 0 1 ∧
            extChartAt (𝓡∂ 3) e y =
              EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ y) ∧
            ‖fderiv ℝ (fun z : Space3 ↦
              EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y‖ ≤ M) ∧
          (∀ (y₁ y₂ : CompactSpace3),
            ‖(y₁ : Space3) - (c : Space3)‖ ≤ δ →
            ‖(y₂ : Space3) - (c : Space3)‖ ≤ δ →
            ‖fderiv ℝ (fun z : Space3 ↦
                EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y₁ -
              fderiv ℝ (fun z : Space3 ↦
                EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y₂‖ ≤
              M * ‖(y₁ : Space3) - (y₂ : Space3)‖)) := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  have hchart_loc : ∀ e : CompactSpace3, ∃ (ε : ℝ) (Me : ℝ) (φ : Space3 ≃ₗᵢ[ℝ] Space3),
      0 < ε ∧ 0 ≤ Me ∧
      (∀ y : CompactSpace3, ‖(y : Space3) - (e : Space3)‖ ≤ 2 * ε →
        y ∈ (extChartAt (𝓡∂ 3) e).source ∧
        φ y ≠ -EuclideanSpace.single 0 1 ∧
        extChartAt (𝓡∂ 3) e y =
          EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ y) ∧
        ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y)‖ ≤ Me ∧
        ‖fderiv ℝ (fun z : Space3 ↦
          EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y‖ ≤ Me) ∧
      (∀ (y₁ y₂ : CompactSpace3),
        ‖(y₁ : Space3) - (e : Space3)‖ ≤ 2 * ε →
        ‖(y₂ : Space3) - (e : Space3)‖ ≤ 2 * ε →
        ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₁) -
          RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₂)‖ ≤
          Me * ‖(y₁ : Space3) - (y₂ : Space3)‖ ∧
        ‖fderiv ℝ (fun z : Space3 ↦
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y₁ -
          fderiv ℝ (fun z : Space3 ↦
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y₂‖ ≤
          Me * ‖(y₁ : Space3) - (y₂ : Space3)‖) := by
    intro e
    obtain ⟨φ, hφe, hch⟩ := TauCeti.exists_chartAt_closedBall_eq (n := 3) e
    let pole : Space3 := -EuclideanSpace.single 0 (1 : ℝ)
    let invφ : Space3 → Space3 := fun z ↦ EuclideanGeometry.inversion pole √2 (φ z)
    let ε : ℝ := dist (φ e) pole / 4
    have hε : 0 < ε := by simp only [ε]; exact div_pos (dist_pos.mpr hφe) (by norm_num)
    let B : Set Space3 := Metric.closedBall (e : Space3) (2 * ε)
    have hB_avoid : ∀ z ∈ B, φ z ≠ pole := by
      intro z hz hEq
      have h1 : dist (φ z) (φ e) ≤ 2 * ε := by
        simpa [B, φ.dist_map, Metric.mem_closedBall] using hz
      rw [hEq, dist_comm] at h1
      have hpos : 0 < dist (φ e) pole := dist_pos.mpr hφe
      have h4 : dist (φ e) pole ≤ 2 * (dist (φ e) pole / 4) := h1
      linarith
    have hinv_c2 : ContDiffOn ℝ 2 invφ {z : Space3 | φ z ≠ pole} := fun z hz ↦
      ((EuclideanGeometry.contDiffAt_inversion hz).comp z
        φ.toContinuousLinearEquiv.contDiff.contDiffAt).contDiffWithinAt
    have hopen : IsOpen {z : Space3 | φ z ≠ pole} :=
      isOpen_compl_singleton.preimage φ.continuous
    have hinv_c2_B : ContDiffOn ℝ 2 invφ B := hinv_c2.mono hB_avoid
    have hinv_d_cont : ContinuousOn (fderiv ℝ invφ) B :=
      (hinv_c2.continuousOn_fderiv_of_isOpen hopen (by norm_num)).mono hB_avoid
    let hinv_c1 : ContDiffOn ℝ 1 (fderiv ℝ invφ) {z : Space3 | φ z ≠ pole} :=
      hinv_c2.fderiv_of_isOpen hopen (by norm_num)
    let _ : SeminormedAddGroup (Space3 →L[ℝ] Space3 →L[ℝ] Space3) := inferInstance
    have hinv_d2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ invφ)) B :=
      (hinv_c1.continuousOn_fderiv_of_isOpen hopen le_rfl).mono hB_avoid
    have hB_comp : IsCompact B := isCompact_closedBall _ _
    obtain ⟨M1, hM1⟩ := hB_comp.exists_bound_of_continuousOn hinv_d_cont
    obtain ⟨M2, hM2⟩ := hB_comp.exists_bound_of_continuousOn hinv_d2_cont
    obtain ⟨R, hR⟩ := (hB_comp.image_of_continuousOn
      hinv_c2_B.continuousOn).isBounded.subset_closedBall (0 : Space3)
    let K : Set Space3 := Metric.closedBall (0 : Space3) (max R 1) ∩ range (𝓡∂ 3)
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 (max R 1)).inter_right (𝓡∂ 3).isClosed_range
    have hK_conv : Convex ℝ K :=
      (convex_closedBall 0 (max R 1)).inter (𝓡∂ 3).convex_range
    have hη_cd : ContDiffOn ℝ 1 (RoughForm.inChartAt η.1 e) (range (𝓡∂ 3)) := fun z hz ↦
      (η.isSmoothForm.of_le (by simp)).contDiffWithinAt_inChartAt e
        (by rw [extChartAt_target, hch, TauCeti.closedBallChart_target]; exact ⟨trivial, hz⟩)
    have hη_cd_K : ContDiffOn ℝ 1 (RoughForm.inChartAt η.1 e) K :=
      hη_cd.mono inter_subset_right
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hη_cd_K.continuousOn
    obtain ⟨Mη1, hMη1⟩ := hK_comp.exists_bound_of_continuousOn
      ((hη_cd.continuousOn_fderivWithin (𝓡∂ 3).uniqueDiffOn le_rfl).mono inter_subset_right)
    have hsrc (y : CompactSpace3) (hy : ‖(y : Space3) - (e : Space3)‖ ≤ 2 * ε) :
        y ∈ (extChartAt (𝓡∂ 3) e).source ∧ extChartAt (𝓡∂ 3) e y = invφ y := by
      have hyB : (y : Space3) ∈ B := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
      have hne : φ y ≠ pole := hB_avoid y hyB
      refine ⟨by rw [extChartAt_source, hch, TauCeti.closedBallChart_source]; exact hne, ?_⟩
      rw [extChartAt_coe, Function.comp_apply, hch]
      exact TauCeti.closedBallChart_apply_val φ hne
    have hmemK (y : CompactSpace3) (hy : ‖(y : Space3) - (e : Space3)‖ ≤ 2 * ε) :
        extChartAt (𝓡∂ 3) e y ∈ K := by
      have hyB : (y : Space3) ∈ B := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
      refine ⟨?_, ⟨chartAt (EuclideanHalfSpace 3) e y, rfl⟩⟩
      rw [(hsrc y hy).2]
      exact Metric.closedBall_subset_closedBall (le_max_left R 1) (hR ⟨y, hyB, rfl⟩)
    let Me : ℝ :=
      max (max (max M0 0) (max M1 0)) (max (max M2 0) (max Mη1 0 * max M1 0))
    have hMe0 : 0 ≤ Me :=
      le_trans (le_max_right M0 0) (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨ε, Me, φ, hε, hMe0, fun y hy ↦ ?_, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    · have hyB : (y : Space3) ∈ B := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
      exact ⟨(hsrc y hy).1, hB_avoid y hyB, (hsrc y hy).2,
        (hM0 _ (hmemK y hy)).trans
          (le_trans (le_max_left M0 0) (le_trans (le_max_left _ _) (le_max_left _ _))),
        (hM1 y hyB).trans
          (le_trans (le_max_left M1 0) (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
    · have hy₁B : (y₁ : Space3) ∈ B := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy₁
      have hy₂B : (y₂ : Space3) ∈ B := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy₂
      have hB_ud : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall (e : Space3) (2 * ε))
        ⟨e, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by positivity))⟩
      have hlip_inv : ‖invφ y₁ - invφ y₂‖ ≤ max M1 0 * ‖(y₁ : Space3) - (y₂ : Space3)‖ := by
        simpa [dist_eq_norm] using
          (convex_closedBall (e : Space3) (2 * ε)).norm_image_sub_le_of_norm_fderivWithin_le
            (hinv_c2_B.differentiableOn (by norm_num)) (fun z hz ↦ by
              have hdf := (hinv_c2.differentiableOn (by norm_num) z
                (hB_avoid z hz)).differentiableAt (hopen.mem_nhds (hB_avoid z hz))
              rw [hdf.fderivWithin (hB_ud z hz)]
              exact (hM1 z hz).trans (le_max_left _ _)) hy₂B hy₁B
      have hlip_dinv : ‖fderiv ℝ invφ y₁ - fderiv ℝ invφ y₂‖ ≤
          max M2 0 * ‖(y₁ : Space3) - (y₂ : Space3)‖ := by
        refine (convex_closedBall (e : Space3) (2 * ε)).norm_image_sub_le_of_norm_fderivWithin_le
          ((hinv_c1.differentiableOn one_ne_zero).mono hB_avoid) (fun z hz ↦ ?_) hy₂B hy₁B
        have hdf := (hinv_c1.differentiableOn one_ne_zero z (hB_avoid z hz)).differentiableAt
          (hopen.mem_nhds (hB_avoid z hz))
        rw [hdf.fderivWithin (hB_ud z hz)]
        exact (hM2 z hz).trans (le_max_left _ _)
      have hlip_η : ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₁) -
          RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₂)‖ ≤
          max Mη1 0 * ‖invφ y₁ - invφ y₂‖ := by
        have huniqK : UniqueDiffOn ℝ K := by
          refine uniqueDiffOn_convex hK_conv ⟨EuclideanSpace.single 0 (max R 1 / 2), ?_⟩
          rw [interior_inter]
          have hnorm : ‖(EuclideanSpace.single 0 (max R 1 / 2) : Space3)‖ = max R 1 / 2 := by
            simp [PiLp.norm_single]
          refine ⟨Metric.ball_subset_interior_closedBall
              (by rw [mem_ball_zero_iff, hnorm]; linarith [le_max_right R 1]),
            mem_interior.mpr ⟨{z : Space3 | 0 < z 0}, fun z hz ↦ ⟨⟨z, le_of_lt hz⟩, rfl⟩,
              isOpen_lt continuous_const
                (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).continuous,
              by simp only [mem_ofPred_eq, PiLp.single_apply, ite_true]
                 linarith [le_max_right R 1]⟩⟩
        simpa only [(hsrc y₁ hy₁).2, (hsrc y₂ hy₂).2] using
          hK_conv.norm_image_sub_le_of_norm_fderivWithin_le
            (hη_cd_K.differentiableOn one_ne_zero) (fun z hz ↦ by
              rw [fderivWithin_subset inter_subset_right (huniqK z hz)
                (hη_cd.differentiableOn one_ne_zero z hz.2)]
              exact (hMη1 z hz).trans (le_max_left _ _)) (hmemK y₂ hy₂) (hmemK y₁ hy₁)
      refine ⟨?_, hlip_dinv.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _))⟩
      calc _ ≤ max Mη1 0 * ‖invφ y₁ - invφ y₂‖ := hlip_η
        _ ≤ max Mη1 0 * (max M1 0 * ‖(y₁ : Space3) - (y₂ : Space3)‖) :=
            mul_le_mul_of_nonneg_left hlip_inv (le_max_right _ _)
        _ = (max Mη1 0 * max M1 0) * ‖(y₁ : Space3) - (y₂ : Space3)‖ := by ring
        _ ≤ Me * ‖(y₁ : Space3) - (y₂ : Space3)‖ := mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_right _ _)) (norm_nonneg _)
  choose ε Me φ hε hMe hpt hlip using hchart_loc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun e : CompactSpace3 ↦ Metric.ball e (ε e))
    fun e ↦ Metric.ball_mem_nhds e (hε e)
  have ht_ne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : northPole3 ∈ ⋃ e ∈ t, Metric.ball e (ε e) := by rw [ht]; trivial
    simp [h] at this
  refine ⟨t.sup' ht_ne Me, le_trans (hMe _) (Finset.le_sup' Me ht_ne.choose_spec),
    t.inf' ht_ne ε, (Finset.lt_inf'_iff ht_ne).mpr fun e _ ↦ hε e, fun c ↦ ?_⟩
  rcases mem_iUnion₂.mp (show c ∈ ⋃ e ∈ t, Metric.ball e (ε e) by rw [ht]; trivial) with
    ⟨e, het, hce⟩
  have hce_norm : ‖(c : Space3) - (e : Space3)‖ < ε e := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hce
  have hδ_le : t.inf' ht_ne ε ≤ ε e := Finset.inf'_le ε het
  have hMe_le : Me e ≤ t.sup' ht_ne Me := Finset.le_sup' Me het
  have h2ε (y : CompactSpace3) (hy : ‖(y : Space3) - (c : Space3)‖ ≤ t.inf' ht_ne ε) :
      ‖(y : Space3) - (e : Space3)‖ ≤ 2 * ε e := by
    calc ‖(y : Space3) - (e : Space3)‖ = ‖((y : Space3) - c) + ((c : Space3) - e)‖ := by abel_nf
      _ ≤ ‖(y : Space3) - c‖ + ‖(c : Space3) - e‖ := norm_add_le _ _
      _ ≤ 2 * ε e := by linarith
  refine ⟨e, fun y hy ↦ ⟨(hpt e y (h2ε y hy)).1, (hpt e y (h2ε y hy)).2.2.2.1.trans hMe_le⟩,
    fun y₁ y₂ h₁ h₂ ↦ (hlip e y₁ y₂ (h2ε y₁ h₁) (h2ε y₂ h₂)).1.trans
      (mul_le_mul_of_nonneg_right hMe_le (norm_nonneg _)),
    ⟨φ e, fun y hy ↦ ⟨(hpt e y (h2ε y hy)).2.1, (hpt e y (h2ε y hy)).2.2.1,
        (hpt e y (h2ε y hy)).2.2.2.2.trans hMe_le⟩,
      fun y₁ y₂ h₁ h₂ ↦ (hlip e y₁ y₂ (h2ε y₁ h₁) (h2ε y₂ h₂)).2.trans
        (mul_le_mul_of_nonneg_right hMe_le (norm_nonneg _))⟩⟩

/-- Boundary-distance bound `0 ≤ 1 - 2 arctan r / π ≤ 2 / (π r)` for `0 < r`
(`SciPostversion2__1_.tex:340`). -/
theorem one_sub_two_arctan_div_pi_le {r : ℝ} (hr : 0 < r) :
    0 ≤ 1 - 2 * Real.arctan r / Real.pi ∧
      1 - 2 * Real.arctan r / Real.pi ≤ 2 / (Real.pi * r) := by
  have h1 : 0 ≤ 1 - 2 * Real.arctan r / Real.pi := by
    rw [sub_nonneg, div_le_one Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two r]
  have h2 : 1 - 2 * Real.arctan r / Real.pi = 2 * Real.arctan r⁻¹ / Real.pi := by
    rw [Real.arctan_inv_of_pos hr]; field_simp [Real.pi_ne_zero]
  refine ⟨h1, ?_⟩
  rw [h2, div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos hr)]
  have harctan : Real.arctan r⁻¹ * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (Real.arctan_le_self (inv_pos.mpr hr).le) hr.le
    rwa [inv_mul_cancel₀ hr.ne'] at this
  nlinarith [Real.pi_pos]

/-- Coordinate expression of `SmoothForm.mpullback radialCompactify` in an inversion chart
covering `radialCompactify x` (`SciPostversion2__1_.tex:325-342`). -/
theorem pullback_inChart_apply
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {k : ℕ} (η : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) k)
    (e : CompactSpace3) (φ : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3)
    (hsrc : radialCompactify x ∈ (extChartAt (𝓡∂ 3) e).source)
    (heq : ∀ᶠ z in nhds x, extChartAt (𝓡∂ 3) e (radialCompactify z) =
      EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ (radialCompactify z)))
    (hne : φ (radialCompactify x) ≠ -EuclideanSpace.single 0 1)
    (v : Fin k → TangentSpace 𝓘(ℝ, Space3) x) :
    (SmoothForm.mpullback radialCompactify contMDiff_radialCompactify η).1 x v =
      (RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
        (fun i ↦ fderiv ℝ (fun z : Space3 ↦
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z))
          (radialCompactify x)
          (fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x (v i : Space3))) := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  rw [SmoothForm.coe_mpullback, ← TauCeti.mpullbackWithin_univ,
    TauCeti.RoughForm.mpullbackWithin_eq_compContinuousLinearMap η.1 e hsrc
      (contMDiff_radialCompactify.mdifferentiable (by simp) x).mdifferentiableWithinAt
      uniqueDiffWithinAt_univ,
    fderivWithin_univ]
  change (RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x)))
    (fun i ↦ fderiv ℝ (extChartAt (𝓡∂ 3) e ∘ radialCompactify) x (v i : Space3)) = _
  let invφ : Space3 → Space3 := fun z ↦
    EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)
  have hinv_diff : DifferentiableAt ℝ invφ (radialCompactify x) :=
    ((EuclideanGeometry.contDiffAt_inversion (n := 1) hne).differentiableAt one_ne_zero).comp _
      φ.toContinuousLinearEquiv.differentiableAt
  have hF_diff : DifferentiableAt ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x :=
    contDiff_radialCompactify_coe.differentiable (by simp) x
  have heq' : (extChartAt (𝓡∂ 3) e ∘ radialCompactify) =ᶠ[nhds x]
      invφ ∘ (fun z : Space3 ↦ (radialCompactify z : Space3)) := heq
  have hfd_eq : fderiv ℝ (extChartAt (𝓡∂ 3) e ∘ radialCompactify) x =
      (fderiv ℝ invφ (radialCompactify x)).comp
        (fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x) := by
    rw [heq'.fderiv_eq]; exact fderiv_comp x hinv_diff hF_diff
  simp only [hfd_eq]; rfl

/-- Pointwise operator-norm bound on `SmoothForm.mpullback radialCompactify` in terms of the
uniform chart bound `M` (`SciPostversion2__1_.tex:325-350`). -/
theorem radialCompactify_pullback_norm_le
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {k : ℕ} (η : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) k)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (he_cov : ∀ c : CompactSpace3, ∃ e,
      (∀ y : CompactSpace3, ‖(y : Space3) - (c : Space3)‖ ≤ δ →
        y ∈ (extChartAt (𝓡∂ 3) e).source ∧
        ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y)‖ ≤ M) ∧
      (∀ (y₁ y₂ : CompactSpace3),
        ‖(y₁ : Space3) - (c : Space3)‖ ≤ δ → ‖(y₂ : Space3) - (c : Space3)‖ ≤ δ →
        ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₁) -
          RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e y₂)‖ ≤
          M * ‖(y₁ : Space3) - (y₂ : Space3)‖) ∧
      (∃ (φ : Space3 ≃ₗᵢ[ℝ] Space3),
        (∀ y : CompactSpace3, ‖(y : Space3) - (c : Space3)‖ ≤ δ →
          φ y ≠ -EuclideanSpace.single 0 1 ∧
          extChartAt (𝓡∂ 3) e y =
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ y) ∧
          ‖fderiv ℝ (fun z : Space3 ↦
            EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y‖ ≤ M) ∧
        (∀ (y₁ y₂ : CompactSpace3),
          ‖(y₁ : Space3) - (c : Space3)‖ ≤ δ → ‖(y₂ : Space3) - (c : Space3)‖ ≤ δ →
          ‖fderiv ℝ (fun z : Space3 ↦
              EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y₁ -
            fderiv ℝ (fun z : Space3 ↦
              EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φ z)) y₂‖ ≤
            M * ‖(y₁ : Space3) - (y₂ : Space3)‖)))
    (x : Space3) (v : Fin k → Space3) :
    ‖(SmoothForm.mpullback radialCompactify contMDiff_radialCompactify η).1 x v‖ ≤
      M ^ (k + 1) * ∏ i : Fin k,
        ‖fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x (v i)‖ := by
  obtain ⟨e, hbd, _, φe, hinv, _⟩ := he_cov (radialCompactify x)
  have h0 : ‖(radialCompactify x : Space3) - (radialCompactify x : Space3)‖ ≤ δ := by
    simp [hδ.le]
  have hev : ∀ᶠ z in nhds x, extChartAt (𝓡∂ 3) e (radialCompactify z) =
      EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φe (radialCompactify z)) := by
    have hcont : Continuous
        (fun z : Space3 ↦ ‖(radialCompactify z : Space3) - radialCompactify x‖) :=
      (contDiff_radialCompactify_coe.continuous.sub continuous_const).norm
    filter_upwards [IsOpen.mem_nhds (isOpen_lt hcont continuous_const) (by simpa using hδ)]
      with z hz
    exact (hinv (radialCompactify z) (le_of_lt hz)).2.1
  rw [pullback_inChart_apply η e φe x (hbd _ h0).1 hev (hinv _ h0).1 (fun i ↦ v i)]
  let D := fderiv ℝ (fun z : Space3 ↦
    EuclideanGeometry.inversion (-EuclideanSpace.single 0 1) √2 (φe z)) (radialCompactify x)
  let dF := fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) x
  have h1 := (RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x))).le_opNorm
    (fun i : Fin k ↦ D (dF (v i)))
  have hprod : ∏ i : Fin k, ‖D (dF (v i))‖ ≤ M ^ k * ∏ i : Fin k, ‖dF (v i)‖ := by
    calc ∏ i : Fin k, ‖D (dF (v i))‖
        ≤ ∏ i : Fin k, (M * ‖dF (v i)‖) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun i _ ↦ (D.le_opNorm (dF (v i))).trans
              (mul_le_mul_of_nonneg_right (hinv _ h0).2.2 (norm_nonneg _)))
      _ = (∏ _i : Fin k, M) * ∏ i : Fin k, ‖dF (v i)‖ := Finset.prod_mul_distrib
      _ = M ^ k * ∏ i : Fin k, ‖dF (v i)‖ := by simp [Finset.prod_const, Fintype.card_fin]
  calc _ ≤ ‖RoughForm.inChartAt η.1 e (extChartAt (𝓡∂ 3) e (radialCompactify x))‖ *
            ∏ i : Fin k, ‖D (dF (v i))‖ := h1
    _ ≤ M * (M ^ k * ∏ i : Fin k, ‖dF (v i)‖) :=
        mul_le_mul (hbd _ h0).2 hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM
    _ = M ^ (k + 1) * ∏ i : Fin k, ‖dF (v i)‖ := by ring

/-- Spherical-coordinate norm bounds for the differential of `radialCompactify`
(`SciPostversion2__1_.tex:325-350`). -/
theorem radialCompactify_sph_norms {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    let dF := fderiv ℝ (fun z : Space3 ↦ (radialCompactify z : Space3)) (sphPoint r θ φ)
    ‖dF (deriv (fun t ↦ sphPoint t θ φ) r)‖ ≤ (2 / Real.pi) * r ^ (-2 : ℝ) ∧
    ‖dF (deriv (fun t ↦ sphPoint r t φ) θ)‖ ≤ 1 ∧
    ‖dF (deriv (fun t ↦ sphPoint r θ t) φ)‖ ≤ |Real.sin θ| := by
  obtain ⟨hdr, hdθ, hdφ⟩ := fderiv_radialCompactify_sph hr θ φ
  have hfac : 0 ≤ 2 * Real.arctan r / Real.pi ∧ 2 * Real.arctan r / Real.pi ≤ 1 :=
    ⟨by positivity, (div_le_one Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two r])⟩
  have hn_r : ‖sphRadialVec θ φ‖ = 1 := (orthonormal_sphFrame θ φ).1 0
  have hn_θ : ‖sphThetaVec θ φ‖ = 1 := (orthonormal_sphFrame θ φ).1 1
  have hn_φ : ‖sphPhiVec φ‖ = 1 := (orthonormal_sphFrame θ φ).1 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hdr, norm_smul, Real.norm_of_nonneg (by positivity), hn_r, mul_one, rpow_neg_two_eq,
      show 2 / (Real.pi * (1 + r ^ 2)) = (2 / Real.pi) * (1 + r ^ 2)⁻¹ by
        field_simp [Real.pi_ne_zero]]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hr) (by linarith)) (by positivity)
  · rw [hdθ, norm_smul, Real.norm_of_nonneg hfac.1, hn_θ, mul_one]; exact hfac.2
  · rw [hdφ, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac.1, hn_φ, mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) hfac.2

end ConformalAnalysis

end Papers.arxiv_2502_16151
