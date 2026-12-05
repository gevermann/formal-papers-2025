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

public import Papers.arxiv_2502_16151.Space3Orientation
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.UnitSphere
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic

/-!
# Total Area of the Unit 2-Sphere

Formalization of `sphereAreaForm_eq_sphereVolumeForm` and `integralTopForm_sphereAreaForm`
(`∫_{S²} ω_{S²} = 4π`) via stereographic parametrization for Section 4.2
(`SciPostversion2__1_.tex:483-490`).
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

section SphereArea
open scoped Matrix
/-- Local `Fact` recording `finrank ℝ Space3 = 2 + 1`. -/
local instance instFactFinrankSpace3AreaTwoAddOne : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3Area : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Identification of `TauCeti.sphereAreaForm` with `stdSpace3Orientation.sphereVolumeForm`. -/
theorem sphereAreaForm_eq_sphereVolumeForm :
    TauCeti.sphereAreaForm = stdSpace3Orientation.sphereVolumeForm := by
  apply TauCeti.SmoothBundleForm.ext; intro x v; rw [(FinVec.etaExpand_eq v).symm]
  change TauCeti.sphereAreaForm.1 x ![v 0, v 1] = _
  rw [← TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.eval₂_sphereAreaForm,
    ← EuclideanSpace.volumeForm_basisFun_orientation_three, Orientation.sphereVolumeForm_apply,
    ← stdSpace3Orientation_def]
  exact congrArg stdSpace3Orientation.volumeForm (funext fun i ↦ by fin_cases i <;> rfl)

private theorem integral_stereographic_density :
    ∫ x : EuclideanSpace ℝ (Fin 2), (Real.pi * (1 + ‖x‖ ^ 2) ^ 2)⁻¹ = 1 := by
  have hint_Ioi : ∫ r in Set.Ioi (0 : ℝ), r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ = (2 * Real.pi)⁻¹ := by
    have hderiv (r : ℝ) : HasDerivAt (fun r : ℝ ↦ -(2 * Real.pi * (1 + r ^ 2))⁻¹)
        (r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹) r := by
      convert (((hasDerivAt_pow 2 r).const_add (1 : ℝ)).const_mul (2 * Real.pi)).inv
        (by positivity) |>.neg using 1; field_simp; ring
    have hlim : Filter.Tendsto (fun r : ℝ ↦ -(2 * Real.pi * (1 + r ^ 2))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)
        (Filter.tendsto_atTop_add_const_left _ (1 : ℝ)
          (Filter.tendsto_pow_atTop two_ne_zero))).inv_tendsto_atTop.neg
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hderiv r)
      (fun r hr ↦ by have : 0 < r := hr; positivity) hlim]; simp
  have h := MeasureTheory.integral_fun_norm_addHaar
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
    (fun r : ℝ ↦ (Real.pi * (1 + r ^ 2) ^ 2)⁻¹)
  simp only [finrank_euclideanSpace_fin, MeasureTheory.Measure.real,
    EuclideanSpace.volume_ball, Fintype.card_fin] at h
  rw [h]; simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, hint_Ioi,
    ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  rw [show Real.Gamma ((2 : ℝ) / 2 + 1) = 1 by norm_num, Real.sq_sqrt Real.pi_pos.le,
    div_one, ENNReal.toReal_ofReal Real.pi_pos.le]; field_simp [Real.pi_ne_zero]; norm_num

private noncomputable def mkSphereParamEquiv
    (P : EuclideanSpace ℝ (Fin 2) → CompactBoundary3)
    (hP_inner : ∀ y a b, inner ℝ (mfderiv (𝓡 2) (𝓡 2) P y a) (mfderiv (𝓡 2) (𝓡 2) P y b) =
      (4 / (‖y‖ ^ 2 + 4)) ^ 2 * inner ℝ a b)
    (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace (𝓡 2) (P y) :=
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] TangentSpace (𝓡 2) (P y) :=
    (mfderiv (𝓡 2) (𝓡 2) P y).toLinearMap
  have hinj : Function.Injective L := fun a b hab ↦ by
    have hsub : mfderiv (𝓡 2) (𝓡 2) P y (a - b) = 0 := by
      change L (a - b) = 0; rw [map_sub, sub_eq_zero.mpr hab]
    have hsq : ‖mfderiv (𝓡 2) (𝓡 2) P y (a - b)‖ ^ 2 =
        (4 / (‖y‖ ^ 2 + 4)) ^ 2 * ‖a - b‖ ^ 2 := by
      nth_rw 1 [← real_inner_self_eq_norm_sq]; nth_rw 2 [← real_inner_self_eq_norm_sq]
      exact hP_inner y _ _
    rw [hsub, norm_zero, zero_pow two_ne_zero] at hsq
    have hfac : (4 / (‖y‖ ^ 2 + 4)) ^ 2 ≠ 0 := by positivity
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hsq.symm).resolve_left hfac)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (P y)) := by simp
  let eL := LinearEquiv.ofBijective L
    ⟨hinj, (L.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  { toLinearEquiv := eL
    continuous_toFun := (mfderiv (𝓡 2) (𝓡 2) P y).continuous
    continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Total area of the unit 2-sphere: `∫_{S²} ω_{S²} = 4π`. -/
theorem integralTopForm_sphereAreaForm :
    TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation TauCeti.sphereAreaForm.1 =
      4 * Real.pi := by
  let oS := stdSpace3Orientation.sphereOrientation
  obtain ⟨l, hl⟩ := oS.exists_lift
  let v₀ : CompactBoundary3 := ⟨(northPole3 : Space3), mem_sphere_zero_iff_norm.mpr northPole3_norm⟩
  let S : EuclideanSpace ℝ (Fin 2) → CompactBoundary3 := (stereographic' 2 v₀).symm
  let B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hS_cont : ContMDiff (𝓡 2) (𝓡 2) ∞ S := by
    have hch : chartAt (EuclideanSpace ℝ (Fin 2)) (-v₀) = stereographic' 2 v₀ := by
      change stereographic' 2 (-(-v₀)) = _; rw [neg_neg]
    rw [← contMDiffOn_univ, ← stereographic'_target (n := 2) v₀]
    have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt (EuclideanSpace ℝ (Fin 2)) (-v₀)).symm
        (chartAt (EuclideanSpace ℝ (Fin 2)) (-v₀)).target :=
      (contMDiffOn_chart_symm (I := 𝓡 2) (H := EuclideanSpace ℝ (Fin 2)) (x := -v₀)).of_le le_top
    rwa [hch] at hc
  have hS_inner (y a b : EuclideanSpace ℝ (Fin 2)) :
      inner ℝ (mfderiv (𝓡 2) (𝓡 2) S y a) (mfderiv (𝓡 2) (𝓡 2) S y b) =
        (4 / (‖y‖ ^ 2 + 4)) ^ 2 * inner ℝ a b :=
    TauCeti.inner_mfderiv_stereographic'_symm v₀ y a b
  let eS := mkSphereParamEquiv S hS_inner
  let pb : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2 :=
    TauCeti.SmoothForm.mpullback S hS_cont TauCeti.sphereAreaForm
  let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ pb.1 y ![B 0, B 1]
  have hδ_cont : Continuous δ :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℝ ![B 0, B 1]).continuous.comp
      (TauCeti.isSmoothForm_modelSpace_iff.mp pb.isSmoothForm).continuous
  have hδ_apply (y : EuclideanSpace ℝ (Fin 2)) :
      δ y = TauCeti.sphereAreaForm.1 (S y) (fun i ↦ eS y (B i)) := by
    rw [show δ y = pb.1 y ![B 0, B 1] from rfl, TauCeti.SmoothForm.mpullback_apply]
    congr 1; funext i; fin_cases i <;> rfl
  have hδ_abs (y : EuclideanSpace ℝ (Fin 2)) : |δ y| = (4 / (‖y‖ ^ 2 + 4)) ^ 2 := by
    rw [hδ_apply, sphereAreaForm_eq_sphereVolumeForm, Orientation.sphereVolumeForm_apply]
    set u₀ : Space3 := (S y : Space3)
    set u₁ : Space3 := mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y) (eS y (B 0))
    set u₂ : Space3 := mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y) (eS y (B 1))
    have hcons : (Fin.cons u₀ fun i ↦
        mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y) (eS y (B i))) =
        ![u₀, u₁, u₂] := by funext i; fin_cases i <;> rfl
    have horth : Pairwise fun i j : Fin 3 ↦ ⟪![u₀, u₁, u₂] i, ![u₀, u₁, u₂] j⟫ = 0 := by
      have h01 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (S y) (eS y (B 0))
      have h02 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (S y) (eS y (B 1))
      have h12 : ⟪u₁, u₂⟫ = 0 := by
        change ⟪mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y)
            (mfderiv (𝓡 2) (𝓡 2) S y (B 0)),
          mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y)
            (mfderiv (𝓡 2) (𝓡 2) S y (B 1))⟫ = 0
        rw [← TauCeti.inner_tangentSpace_sphere (S y), hS_inner]
        have ho := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
        change _ * ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫ = 0
        rw [ho, mul_zero]
      intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h02
      · rw [real_inner_comm]; exact h01
      · exact absurd rfl hij
      · exact h12
      · rw [real_inner_comm]; exact h02
      · rw [real_inner_comm]; exact h12
      · exact absurd rfl hij
    have hb0 : ‖B 0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    have hb1 : ‖B 1‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
    have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp (S y).2
    have hu₁ : ‖u₁‖ = 4 / (‖y‖ ^ 2 + 4) := by
      change ‖mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y)
        (mfderiv (𝓡 2) (𝓡 2) S y (B 0))‖ = _
      rw [← TauCeti.norm_tangentSpace_sphere (S y), ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        ← real_inner_self_eq_norm_sq, hS_inner]
      have hii : inner ℝ (B 0) (B 0) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hb0, one_pow]
      rw [hii, mul_one]
    have hu₂ : ‖u₂‖ = 4 / (‖y‖ ^ 2 + 4) := by
      change ‖mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (S y)
        (mfderiv (𝓡 2) (𝓡 2) S y (B 1))‖ = _
      rw [← TauCeti.norm_tangentSpace_sphere (S y), ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        ← real_inner_self_eq_norm_sq, hS_inner]
      have hii : inner ℝ (B 1) (B 1) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hb1, one_pow]
      rw [hii, mul_one]
    rw [hcons, stdSpace3Orientation.abs_volumeForm_apply_of_pairwise_orthogonal horth,
      Fin.prod_univ_three]
    change ‖u₀‖ * ‖u₁‖ * ‖u₂‖ = _
    rw [hu₀, hu₁, hu₂, one_mul]; ring
  have hδ_ne (y : EuclideanSpace ℝ (Fin 2)) : δ y ≠ 0 := by
    intro h0; have h := hδ_abs y; rw [h0, abs_zero] at h
    have hp : (0 : ℝ) < (4 / (‖y‖ ^ 2 + 4)) ^ 2 := by positivity
    linarith
  have hδ_sign : (∀ y, 0 < δ y) ∨ (∀ y, δ y < 0) := by
    have hdisj : Disjoint {y : EuclideanSpace ℝ (Fin 2) | 0 < δ y}
        {y : EuclideanSpace ℝ (Fin 2) | δ y < 0} :=
      Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦
        lt_asymm (show 0 < δ x from h1) (show δ x < 0 from h2)
    rcases isPreconnected_univ.subset_or_subset (isOpen_lt continuous_const hδ_cont)
        (isOpen_lt hδ_cont continuous_const) hdisj
        (fun y _ ↦ lt_or_gt_of_ne (hδ_ne y).symm) with hpos | hneg
    · exact Or.inl fun y ↦ hpos (mem_univ y)
    · exact Or.inr fun y ↦ hneg (mem_univ y)
  have hint_of_param (P : EuclideanSpace ℝ (Fin 2) → CompactBoundary3)
      (hP_cont : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
      (hP_img : P '' Set.univ = ({v₀} : Set CompactBoundary3)ᶜ)
      (hP_inj : Set.InjOn P Set.univ)
      (hP_inner : ∀ y a b, inner ℝ (mfderiv (𝓡 2) (𝓡 2) P y a) (mfderiv (𝓡 2) (𝓡 2) P y b) =
        (4 / (‖y‖ ^ 2 + 4)) ^ 2 * inner ℝ a b)
      (hP_pos : ∀ y, TauCeti.sphereAreaForm.1 (P y)
          (fun i ↦ mfderiv (𝓡 2) (𝓡 2) P y (B i)) = (4 / (‖y‖ ^ 2 + 4)) ^ 2) :
      TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation TauCeti.sphereAreaForm.1 =
        ∫ y : EuclideanSpace ℝ (Fin 2), (4 / (‖y‖ ^ 2 + 4)) ^ 2 := by
    let eP := mkSphereParamEquiv P hP_inner
    have hi : TauCeti.IntegrableTopForm TauCeti.sphereAreaForm.1 :=
      (TauCeti.sphereAreaForm.isSmoothForm.of_le (m := 0) (by simp)).integrableTopForm
        (isClosed_tsupport _).isCompact B
    have hparam := TauCeti.integralTopForm_eq_oriented_parametrization l B
      TauCeti.sphereAreaForm.1 hi MeasurableSet.univ (Set.countable_singleton v₀).isNullSet
      hP_img hP_inj eP
      (fun y _ ↦ ((hP_cont y).mdifferentiableAt (by simp)).hasMFDerivAt)
      (fun y _ ↦ by
        have hlo : l.orientationAt (P y) =
            stdSpace3Orientation.sphereOrientation.orientationAt (P y) := by
          rw [← TauCeti.Manifold.Orientation.orientationAt_mk l (P y), hl]
        rw [hlo, ← B.orientation_map (eP y).toLinearEquiv,
          stdSpace3Orientation.orientation_eq_orientationAt_sphereOrientation_iff]
        have hvol := hP_pos y
        rw [sphereAreaForm_eq_sphereVolumeForm, Orientation.sphereVolumeForm_apply] at hvol
        change 0 < stdSpace3Orientation.volumeForm (Fin.cons (P y : Space3) fun i ↦
          mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) (P y) (mfderiv (𝓡 2) (𝓡 2) P y (B i)))
        rw [hvol]; positivity)
    rw [hl, (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume,
      MeasureTheory.Measure.restrict_univ] at hparam
    exact hparam.2.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      hP_pos y))
  have hint_eq : TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation
      TauCeti.sphereAreaForm.1 = ∫ y : EuclideanSpace ℝ (Fin 2), (4 / (‖y‖ ^ 2 + 4)) ^ 2 := by
    rcases hδ_sign with hpos | hneg
    · exact hint_of_param S hS_cont
        (by
          change (stereographic' 2 v₀).symm '' Set.univ = ({v₀} : Set CompactBoundary3)ᶜ
          rw [← stereographic'_target v₀]
          exact (stereographic' 2 v₀).toPartialEquiv.symm_image_target_eq_source.trans
            (stereographic'_source v₀))
        ((stereographic' 2 v₀).symm.injOn.mono
          (by rw [OpenPartialHomeomorph.symm_source, stereographic'_target v₀])) hS_inner
        fun y ↦ by
          have hp := hδ_abs y
          rw [abs_of_pos (hpos y)] at hp
          exact (hδ_apply y).symm.trans hp
    · let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun y ↦ WithLp.toLp 2 ![y 1, y 0]
          invFun := fun y ↦ WithLp.toLp 2 ![y 1, y 0]
          left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun y ↦ by ext i; fin_cases i <;> rfl
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun c y ↦ by ext i; fin_cases i <;> rfl
          norm_map' := fun y ↦ by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs]
            change (y 1) ^ 2 + (y 0) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2; ring }
      have hR_norm (y : EuclideanSpace ℝ (Fin 2)) : ‖R y‖ = ‖y‖ := R.norm_map y
      have hR_B0 : R (B 0) = B 1 := by
        ext i; fin_cases i <;> simp [R, B, EuclideanSpace.basisFun_apply]
      have hR_B1 : R (B 1) = B 0 := by
        ext i; fin_cases i <;> simp [R, B, EuclideanSpace.basisFun_apply]
      have hR_cont : ContMDiff (𝓡 2) (𝓡 2) ∞ R := R.toContinuousLinearEquiv.contDiff.contMDiff
      have hSR_deriv (y a : EuclideanSpace ℝ (Fin 2)) :
          mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y a = mfderiv (𝓡 2) (𝓡 2) S (R y) (R a) := by
        have hRd : mfderiv (𝓡 2) (𝓡 2) (⇑R) y = R.toContinuousLinearMap := by
          change mfderiv (𝓡 2) (𝓡 2) (⇑R.toContinuousLinearMap) y = R.toContinuousLinearMap
          exact R.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
        rw [mfderiv_comp_apply y ((hS_cont (R y)).mdifferentiableAt (by simp))
          ((hR_cont y).mdifferentiableAt (by simp)) a, hRd]; rfl
      refine hint_of_param (S ∘ R) (hS_cont.comp hR_cont)
        (by
          rw [Set.image_comp, Set.image_univ, R.surjective.range_eq]
          change (stereographic' 2 v₀).symm '' Set.univ = ({v₀} : Set CompactBoundary3)ᶜ
          rw [← stereographic'_target v₀]
          exact (stereographic' 2 v₀).toPartialEquiv.symm_image_target_eq_source.trans
            (stereographic'_source v₀))
        (((stereographic' 2 v₀).symm.injOn.mono
          (by rw [OpenPartialHomeomorph.symm_source, stereographic'_target v₀])).comp
            R.injective.injOn (Set.mapsTo_univ _ _))
        (fun y (a b : TangentSpace (𝓡 2) y) ↦ by
          let a' : EuclideanSpace ℝ (Fin 2) := a
          let b' : EuclideanSpace ℝ (Fin 2) := b
          change ⟪mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y a', mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y b'⟫ =
            (4 / (‖y‖ ^ 2 + 4)) ^ 2 * ⟪a', b'⟫
          rw [hSR_deriv y a', hSR_deriv y b', hS_inner, hR_norm, R.inner_map_map])
        fun y ↦ ?_
      have hsw : TauCeti.sphereAreaForm.1 (S (R y))
          (fun i ↦ mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y (B i)) = -δ (R y) := by
        rw [hδ_apply]
        have hf1 : (fun i ↦ mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y (B i)) =
            (fun i ↦ eS (R y) (B i)) ∘ Equiv.swap (0 : Fin 2) 1 := by
          ext i; fin_cases i
          · change mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y (B 0) = eS (R y) (B 1)
            rw [hSR_deriv y (B 0), hR_B0]; rfl
          · change mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y (B 1) = eS (R y) (B 0)
            rw [hSR_deriv y (B 1), hR_B1]; rfl
        rw [hf1]
        exact (TauCeti.sphereAreaForm.1 (S (R y))).map_swap (fun i ↦ eS (R y) (B i))
          (by decide : (0 : Fin 2) ≠ 1)
      have ha := hδ_abs (R y)
      rw [abs_of_neg (hneg (R y))] at ha
      change TauCeti.sphereAreaForm.1 (S (R y))
        (fun i ↦ mfderiv (𝓡 2) (𝓡 2) (S ∘ R) y (B i)) = _
      rw [hsw, ha, hR_norm]
  rw [hint_eq]
  have hcomp : ∫ y : EuclideanSpace ℝ (Fin 2), (4 / (‖y‖ ^ 2 + 4)) ^ 2 =
      4 * ∫ x : EuclideanSpace ℝ (Fin 2), (4 / (‖(2 : ℝ) • x‖ ^ 2 + 4)) ^ 2 := by
    have hsm := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ (4 / (‖y‖ ^ 2 + 4)) ^ 2) (2 : ℝ) (hR := by norm_num)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hsm
    rw [hsm]; field_simp; ring
  rw [hcomp]
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 / (‖(2 : ℝ) • x‖ ^ 2 + 4)) ^ 2) =
      fun x ↦ Real.pi * (Real.pi * (1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    ext x
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    have hpos : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpos, hpi]; ring
  rw [hrew, MeasureTheory.integral_const_mul, integral_stereographic_density, mul_one]

end SphereArea

end Papers.arxiv_2502_16151
