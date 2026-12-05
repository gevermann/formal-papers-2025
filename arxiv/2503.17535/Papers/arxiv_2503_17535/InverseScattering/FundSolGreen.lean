module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.InverseScattering.GreenReciprocity
public import Papers.arxiv_2503_17535.InverseScattering.FundSolSommerfeld
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.WeberMeanValue
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exterior Bounds, Centered Outer Limit, and Green Representation for 2D Helmholtz Fields

Helper submodule for `Papers.arxiv_2503_17535.InverseScattering` providing:
1. Uniform exterior pointwise and Fréchet derivative bounds
   (`bounded_and_bounded_fderiv_of_exterior_helmholtz`) for `C^2` outgoing exterior Helmholtz fields
   via Weber disk mean values and Stokes' theorem;
2. Vanishing of the centered outer-circle Green pairing as `R → ∞`
   (`centered_boundary_green_fundSol_tendsto_zero`) for arbitrary center `z₀ ∈ ℝ^2`;
3. Green's representation formula (`closedBall_fundSol_green_pairing`) at any point `z₀` strictly
   outside the support disk `Metric.closedBall 0 R₀` of the source.
-/

public section

namespace Papers.arxiv_2503_17535

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Real RealInnerProductSpace Topology

/-! ### Exterior Bounds, Centered Outer Limit, and Green Representation -/

section CenteredExteriorGreen

private noncomputable def toComplexCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  invFun z := Elasticity.planarRealVecMk z.re z.im
  left_inv x := Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
  right_inv z := Complex.ext (by simp) (by simp)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring
  continuous_toFun := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous
    fun_prop
  continuous_invFun := by
    rw [show (fun z : ℂ ↦ Elasticity.planarRealVecMk z.re z.im) =
        fun z : ℂ ↦ z.re • Elasticity.planarBasis 0 + z.im • Elasticity.planarBasis 1 from
        funext fun z ↦ by ext i; fin_cases i <;> simp]
    fun_prop

private lemma norm_toComplexCLE (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplexCLE x‖ = ‖x‖ := by
  have hsq : ‖toComplexCLE x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ ^ 2 = ‖x‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma volume_preserving_toComplexCLE_symm :
    MeasurePreserving toComplexCLE.symm volume volume := by
  have hcomp := (PiLp.volume_preserving_toLp (Fin 2)).comp Complex.volume_preserving_equiv_pi
  convert hcomp using 1
  ext z i; fin_cases i <;> rfl

private lemma toComplexCLE_symm_polarCoord (p : ℝ × ℝ) :
    toComplexCLE.symm (Complex.polarCoord.symm p) = Elasticity.polarPt p.1 p.2 := by
  rw [show toComplexCLE.symm (Complex.polarCoord.symm p) =
      Elasticity.planarRealVecMk (Complex.polarCoord.symm p : ℂ).re
        (Complex.polarCoord.symm p : ℂ).im from rfl,
    Complex.polarCoord_symm_apply p]
  ext i
  fin_cases i
  · change ((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)).re =
      p.1 * Real.cos p.2
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · change ((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)).im =
      p.1 * Real.sin p.2
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private noncomputable def dxFormC : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (Complex.ofRealCLM.comp Complex.reCLM)

private noncomputable def dyFormC : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (Complex.ofRealCLM.comp Complex.imCLM)

private lemma bddAbove_circle_norm_sq {k R₀ : ℝ} {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hw : ContDiff ℝ 2 w)
    (hhelm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * w x = 0)
    (hrad : IsOutgoingSommerfeld k w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R₀ + 1 ≤ R →
      ∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2 ≤ C := by
  let R₁ : ℝ := R₀ + 1
  have hR₁_pos : 0 < R₁ := by linarith
  have hstar_cd : ContDiff ℝ 2 (fun x ↦ star (w x)) := Complex.conjCLE.contDiff.comp hw
  have hflux_eq : ∀ ρ : ℝ, 0 < ρ →
      Complex.imCLM (∫ θ in -π..π, (ρ : ℂ) * (star (w (Elasticity.polarPt ρ θ)) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt ρ θ) -
        w (Elasticity.polarPt ρ θ) *
          Elasticity.radialDerivScalar (fun y ↦ star (w y)) (Elasticity.polarPt ρ θ))) =
        2 * ∫ θ in -π..π, ρ * (star (w (Elasticity.polarPt ρ θ)) *
          Elasticity.radialDerivScalar w (Elasticity.polarPt ρ θ)).im := by
    intro ρ hρ
    have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt ρ θ) :=
      Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ (ρ : ℂ) * (star (w (Elasticity.polarPt ρ θ)) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt ρ θ) -
        w (Elasticity.polarPt ρ θ) *
          Elasticity.radialDerivScalar (fun y ↦ star (w y)) (Elasticity.polarPt ρ θ)))
        volume (-π) π :=
      (continuous_const.mul (((Complex.continuous_conj.comp (hw.continuous.comp hc_pol)).mul
        (continuous_radialDerivScalar_polarPt hw hρ)).sub ((hw.continuous.comp hc_pol).mul
        (continuous_radialDerivScalar_polarPt hstar_cd hρ)))).intervalIntegrable _ _
    rw [← Complex.imCLM.intervalIntegral_comp_comm hint]
    have hpt : ∀ θ : ℝ, Complex.imCLM ((ρ : ℂ) * (star (w (Elasticity.polarPt ρ θ)) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt ρ θ) -
        w (Elasticity.polarPt ρ θ) *
          Elasticity.radialDerivScalar (fun y ↦ star (w y)) (Elasticity.polarPt ρ θ))) =
        2 * (ρ * (star (w (Elasticity.polarPt ρ θ)) *
          Elasticity.radialDerivScalar w (Elasticity.polarPt ρ θ)).im) := fun θ ↦ by
      rw [radialDerivScalar_star]
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_const_mul]
  have hflux_const : ∀ R : ℝ, R₁ ≤ R →
      (∫ θ in -π..π, R * (star (w (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)).im) =
      (∫ θ in -π..π, R₁ * (star (w (Elasticity.polarPt R₁ θ)) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt R₁ θ)).im) := by
    intro R hR
    have hgreen := planarGreenSecondIdentityAnnulus (f := w) (g := fun x ↦ star (w x))
      hR₁_pos.le hR hw hstar_cd
    have hvol0 : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R},
        (star (w x) * Elasticity.planarScalarLaplacian w x -
          w x * Elasticity.planarScalarLaplacian (fun y ↦ star (w y)) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have h1 := hhelm x (by linarith [hx.1])
      have h2 := congrArg star h1
      rw [planarScalarLaplacian_star]
      simp only [Complex.star_def, map_add, map_mul, map_zero, map_pow, Complex.conj_ofReal]
        at h2 ⊢
      linear_combination starRingEnd ℂ (w x) * h1 - w x * h2
    rw [hvol0, eq_comm, sub_eq_zero] at hgreen
    have him := congrArg Complex.imCLM hgreen
    rw [hflux_eq R (lt_of_lt_of_le hR₁_pos hR), hflux_eq R₁ hR₁_pos] at him
    linarith
  have hrad_int : Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, R *
      ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp
      (hrad (Metric.ball_mem_nhds (0 : ℝ)
        (Real.sqrt_pos.mpr (div_pos hε (show (0 : ℝ) < 2 * (2 * π) by positivity)))))
    obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    refine ⟨max M₀ 0 + 1, fun R hR ↦ ?_⟩
    have hR_pos : 0 < R := by linarith [le_max_right M₀ 0]
    have hM_lt : M₀ < R := by linarith [le_max_left M₀ 0]
    have hpt : ∀ θ : ℝ, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 ≤ ε / (2 * (2 * π)) := fun θ ↦ by
      have hnotK : Elasticity.polarPt R θ ∉ K := fun hmem ↦ by
        have hm := hM₀ hmem
        rw [Metric.mem_closedBall, dist_zero_right, Elasticity.norm_polarPt hR_pos.le] at hm
        linarith
      have hball := hsub hnotK
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, Elasticity.norm_polarPt hR_pos.le,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg _))] at hball
      have hsq : (Real.sqrt R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖) ^ 2 ≤
          (Real.sqrt (ε / (2 * (2 * π)))) ^ 2 := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg
          (Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
            Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)))]
      rwa [mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt (by positivity)] at hsq
    have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
      Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ R * ‖Elasticity.radialDerivScalar w
        (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2)
        volume (-π) π :=
      (continuous_const.mul (((continuous_radialDerivScalar_polarPt hw hR_pos).sub
        (continuous_const.mul (hw.continuous.comp hc_pol))).norm.pow 2)).intervalIntegrable _ _
    have hnn : 0 ≤ ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
        mul_nonneg hR_pos.le (sq_nonneg _)
    have hle := (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
      intervalIntegrable_const fun θ _ ↦ hpt θ).trans_eq (by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [Real.pi_ne_zero]; ring :
        (∫ _ in -π..π, ε / (2 * (2 * π))) = ε / 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  let F₁ : ℝ := ∫ θ in -π..π, R₁ * (star (w (Elasticity.polarPt R₁ θ)) *
    Elasticity.radialDerivScalar w (Elasticity.polarPt R₁ θ)).im
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hrad_int) 1 zero_lt_one
  let S_img := (fun p : ℝ × ℝ ↦ ‖w (Elasticity.polarPt p.1 p.2)‖ ^ 2) ''
    (Icc R₁ (max R₁ M) ×ˢ Icc (-π) π)
  let B₀ : ℝ := (2 * π) * (max R₁ M * (sSup S_img + 1))
  refine ⟨max (max B₀ 0) ((1 + 2 * k * |F₁|) / k ^ 2), by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR
  have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
    Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  by_cases hRM : M ≤ R
  · have hrad_le : ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 ≤ 1 := by
      have hd := hM R hRM; rw [Real.dist_eq, sub_zero] at hd; exact (abs_lt.mp hd).2.le
    have hcr := continuous_radialDerivScalar_polarPt hw hR_pos
    have hI1 : IntervalIntegrable (fun θ : ℝ ↦ R * ‖Elasticity.radialDerivScalar w
        (Elasticity.polarPt R θ)‖ ^ 2) volume (-π) π :=
      (continuous_const.mul (hcr.norm.pow 2)).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun θ : ℝ ↦ k ^ 2 * R * ‖w (Elasticity.polarPt R θ)‖ ^ 2)
        volume (-π) π :=
      (continuous_const.mul ((hw.continuous.comp hc_pol).norm.pow 2)).intervalIntegrable _ _
    have hI3 : IntervalIntegrable (fun θ : ℝ ↦ 2 * k * (R * (star (w (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)).im)) volume (-π) π :=
      (continuous_const.mul (continuous_const.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp (hw.continuous.comp hc_pol)).mul hcr)))).intervalIntegrable
        _ _
    have hsplit : ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 =
        (∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)‖ ^ 2) +
        k ^ 2 * (∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2) - 2 * k * F₁ := by
      have hpt : ∀ θ : ℝ, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 =
          R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)‖ ^ 2 +
            k ^ 2 * R * ‖w (Elasticity.polarPt R θ)‖ ^ 2 -
            2 * k * (R * (star (w (Elasticity.polarPt R θ)) *
              Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)).im) := fun θ ↦ by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have h2_eq : ∫ θ in -π..π, k ^ 2 * R * ‖w (Elasticity.polarPt R θ)‖ ^ 2 =
          k ^ 2 * ∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by ring
      have h3_eq : ∫ θ in -π..π, 2 * k * (R * (star (w (Elasticity.polarPt R θ)) *
          Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)).im) =
          2 * k * ∫ θ in -π..π, R * (star (w (Elasticity.polarPt R θ)) *
            Elasticity.radialDerivScalar w (Elasticity.polarPt R θ)).im :=
        intervalIntegral.integral_const_mul _ _
      rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
        intervalIntegral.integral_sub (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2,
        h2_eq, h3_eq, hflux_const R hR]
    have hnn1 : 0 ≤ ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w
        (Elasticity.polarPt R θ)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
        mul_nonneg hR_pos.le (sq_nonneg _)
    have hbound : k ^ 2 * (∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2) ≤
        1 + 2 * k * |F₁| := by nlinarith [hk.le, le_abs_self F₁]
    rw [← le_div_iff₀' (sq_pos_of_pos hk)] at hbound
    exact le_trans hbound (le_max_right _ _)
  · have hle_M : R ≤ max R₁ M := le_trans (le_of_not_ge hRM) (le_max_right _ _)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ R * ‖w (Elasticity.polarPt R θ)‖ ^ 2)
        volume (-π) π :=
      (continuous_const.mul ((hw.continuous.comp hc_pol).norm.pow 2)).intervalIntegrable _ _
    have hS_bdd : BddAbove S_img :=
      ((isCompact_Icc.prod isCompact_Icc).image
        ((hw.continuous.comp Elasticity.continuous_polarPt).norm.pow 2)).bddAbove
    have hpt_le : ∀ θ ∈ Icc (-π) π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2 ≤
        max R₁ M * (sSup S_img + 1) := fun θ hθ ↦
      mul_le_mul hle_M (le_trans (le_csSup hS_bdd ⟨(R, θ), ⟨⟨hR, hle_M⟩, hθ⟩, rfl⟩) (by linarith))
        (sq_nonneg _) (by positivity)
    have hint_le : ∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2 ≤ B₀ := by
      calc ∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2
          ≤ ∫ _ in -π..π, max R₁ M * (sSup S_img + 1) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
              intervalIntegrable_const hpt_le
        _ = B₀ := by
          simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, B₀]; ring
    exact le_trans hint_le (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma norm_setIntegral_ball_sq_le {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Continuous f) :
    ‖∫ y in Metric.ball x r, f y‖ ^ 2 ≤
      (volume (Metric.ball x r)).toReal * ∫ y in Metric.ball x r, ‖f y‖ ^ 2 := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x r
  let a : ℝ := (volume s).toReal
  let I : ℝ := ∫ y in s, ‖f y‖
  have ha_pos : 0 < a := ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hf_int1 : IntegrableOn (fun y ↦ ‖f y‖) s :=
    (hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall
  have hf_int2 : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) s :=
    ((hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall
  have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ I ^ 2) s :=
    integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
  have hnn : 0 ≤ ∫ y in s, (a * ‖f y‖ - I) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hexp_pt (y : EuclideanSpace ℝ (Fin 2)) :
      (a * ‖f y‖ - I) ^ 2 = (a ^ 2 * ‖f y‖ ^ 2 - 2 * a * I * ‖f y‖) + I ^ 2 := by ring
  have hg12 : IntegrableOn (fun y ↦ a ^ 2 * ‖f y‖ ^ 2 - 2 * a * I * ‖f y‖) s :=
    (hf_int2.const_mul (a ^ 2)).sub (hf_int1.const_mul (2 * a * I))
  have hexp : ∫ y in s, (a * ‖f y‖ - I) ^ 2 =
      a ^ 2 * (∫ y in s, ‖f y‖ ^ 2) - 2 * a * I * I + a * I ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_ball fun y _ ↦ hexp_pt y,
      integral_add hg12 hc_int,
      integral_sub (hf_int2.const_mul (a ^ 2)) (hf_int1.const_mul (2 * a * I)),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
  rw [hexp] at hnn
  have hfac : a * (a * (∫ y in s, ‖f y‖ ^ 2) - I ^ 2) =
      a ^ 2 * (∫ y in s, ‖f y‖ ^ 2) - 2 * a * I * I + a * I ^ 2 := by ring
  rw [← hfac] at hnn
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2)
    (by linarith [nonneg_of_mul_nonneg_right hnn ha_pos])

private lemma setIntegral_ball_norm_sq_le_polar {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : Continuous w) {x : EuclideanSpace ℝ (Fin 2)} {r C₀ : ℝ}
    (hr : 0 < r) (hrx : 0 ≤ ‖x‖ - r)
    (hC₀ : ∀ ρ : ℝ, ‖x‖ - r ≤ ρ → ρ ≤ ‖x‖ + r →
      ∫ θ in -π..π, ρ * ‖w (Elasticity.polarPt ρ θ)‖ ^ 2 ≤ C₀) :
    ∫ y in Metric.ball x r, ‖w y‖ ^ 2 ≤ (2 * r) * C₀ := by
  let a : ℝ := ‖x‖ - r
  let b : ℝ := ‖x‖ + r
  let ann : Set (EuclideanSpace ℝ (Fin 2)) := {y | a ≤ ‖y‖ ∧ ‖y‖ ≤ b}
  have hab : a ≤ b := by linarith
  have hsub : Metric.ball x r ⊆ ann := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by simpa [norm_sub_rev] using norm_add_le y (x - y)
    have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    exact ⟨by linarith, by linarith⟩
  have hann_bdd : ann ⊆ Metric.closedBall 0 b := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
  have hann_int : IntegrableOn (fun y ↦ ‖w y‖ ^ 2) ann :=
    ((hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 b)).mono_set
      hann_bdd
  have hmono : ∫ y in Metric.ball x r, ‖w y‖ ^ 2 ≤ ∫ y in ann, ‖w y‖ ^ 2 :=
    setIntegral_mono_set hann_int (ae_of_all _ fun y ↦ sq_nonneg _) (Eventually.of_forall hsub)
  have hpre : toComplexCLE.symm ⁻¹' ann = {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, ann]
    rw [← norm_toComplexCLE (toComplexCLE.symm z), toComplexCLE.apply_symm_apply]
  have hann_eq : ∫ y in ann, ‖w y‖ ^ 2 =
      ∫ z in {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}, ‖w (toComplexCLE.symm z)‖ ^ 2 := by
    rw [← volume_preserving_toComplexCLE_symm.setIntegral_preimage_emb
      toComplexCLE.symm.toHomeomorph.measurableEmbedding _ _, hpre]
    simp only [sub_zero]
  have hpol := Complex.integral_comp_polarCoord_symm_Icc
    (fun z : ℂ ↦ ‖w (toComplexCLE.symm z)‖ ^ 2) 0 hrx (a := a) (b := b)
  simp only [zero_add, smul_eq_mul, toComplexCLE_symm_polarCoord] at hpol
  have hc_prod : Continuous (fun p : ℝ × ℝ ↦ p.1 * ‖w (Elasticity.polarPt p.1 p.2)‖ ^ 2) :=
    continuous_fst.mul (Continuous.pow (Continuous.norm (hw.comp Elasticity.continuous_polarPt)) 2)
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ‖w (Elasticity.polarPt p.1 p.2)‖ ^ 2)
      (Icc a b ×ˢ Icc (-π) π) (volume.prod volume) :=
    hc_prod.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Set.Icc_prod_eq, Measure.volume_eq_prod (α := ℝ) (β := ℝ)] at hpol
  rw [MeasureTheory.setIntegral_prod _ hint_prod] at hpol
  have hρ_eq : ∫ ρ in Icc a b, ∫ θ in Icc (-π) π, ρ * ‖w (Elasticity.polarPt ρ θ)‖ ^ 2 =
      ∫ ρ in a..b, ∫ θ in -π..π, ρ * ‖w (Elasticity.polarPt ρ θ)‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hint_ρ : IntervalIntegrable
      (fun ρ ↦ ∫ θ in -π..π, ρ * ‖w (Elasticity.polarPt ρ θ)‖ ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc_prod (-π) π).continuousOn
  have hbd_ρ : ∫ ρ in a..b, ∫ θ in -π..π, ρ * ‖w (Elasticity.polarPt ρ θ)‖ ^ 2 ≤
      ∫ _ in a..b, C₀ :=
    intervalIntegral.integral_mono_on hab hint_ρ intervalIntegrable_const fun ρ hρ ↦ hC₀ ρ hρ.1 hρ.2
  have hc_val : (∫ _ in a..b, C₀) = (2 * r) * C₀ := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, a, b]; ring
  dsimp only at hpol
  linarith [hmono, hann_eq, hpol, hρ_eq, hbd_ρ, hc_val]

private lemma norm_integral_closedBall_planarPartial_le {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r Cw : ℝ} (hw : ContDiff ℝ 2 w) (hr : 0 < r)
    (hCw : 0 ≤ Cw) (hbd : ∀ θ : ℝ, ‖w (x₀ + toComplexCLE.symm (circleMap 0 r θ))‖ ≤ Cw)
    (j : Fin 2) :
    ‖∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      Elasticity.planarPartial j w (x₀ + z)‖ ≤ 2 * π * r * Cw := by
  have hpre : toComplexCLE.symm ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r =
      Metric.closedBall (0 : ℂ) r := by
    ext z; simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rw [← norm_toComplexCLE (toComplexCLE.symm z), toComplexCLE.apply_symm_apply]
  let h : ℂ → ℂ := fun z ↦ w (x₀ + toComplexCLE.symm z)
  have hh_cd : ContDiff ℝ 2 h := hw.comp (contDiff_const.add toComplexCLE.symm.contDiff)
  have hvol_j : ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      Elasticity.planarPartial j w (x₀ + z) =
      ∫ z in Metric.closedBall (0 : ℂ) r,
        Elasticity.planarPartial j w (x₀ + toComplexCLE.symm z) := by
    rw [← volume_preserving_toComplexCLE_symm.setIntegral_preimage_emb
      toComplexCLE.symm.toHomeomorph.measurableEmbedding _ _, hpre]
  rw [hvol_j]
  have hpartial_eq : ∀ (e z : ℂ), toComplexCLE.symm e = Elasticity.planarBasis j →
      Elasticity.planarPartial j w (x₀ + toComplexCLE.symm z) = fderiv ℝ h z e := fun e z he_eq ↦ by
    have hfd_h : HasFDerivAt h ((fderiv ℝ w (x₀ + toComplexCLE.symm z)).comp
        toComplexCLE.symm.toContinuousLinearMap) z :=
      ((hw.differentiable (by norm_num) (x₀ + toComplexCLE.symm z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x₀ z).add toComplexCLE.symm.hasFDerivAt)).congr_fderiv
        (by rw [zero_add])
    rw [hfd_h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      he_eq, Elasticity.planarPartial_def]
  have hlen : |π - -π| = 2 * π := by
    rw [sub_neg_eq_add, show π + π = 2 * π by ring, abs_of_pos Real.two_pi_pos]
  have hh1 : ∀ z : ℂ, ContDiffAt ℝ 1 h z := fun z ↦ (hh_cd.contDiffAt (x := z)).of_le (by norm_num)
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · let form₀ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ := fun z ↦ h z • dyFormC
    have hstokes := @TauCeti.integral_extDeriv_closedBall ℂ _ _ form₀ 0 r hr.le
      fun z _ ↦ (hh1 z).smul contDiffAt_const
    have hext_eq : ∀ z : ℂ,
        extDeriv form₀ z ![1, Complex.I] =
          Elasticity.planarPartial 0 w (x₀ + toComplexCLE.symm z) := fun z ↦ by
      rw [TauCeti.extDeriv_apply_pair_of_differentiableAt
          ((hh_cd.differentiable (by norm_num) z).smul_const dyFormC),
        hpartial_eq 1 z (by
          change Elasticity.planarRealVecMk (1 : ℂ).re (1 : ℂ).im = Elasticity.planarBasis 0
          ext i; fin_cases i <;> simp)]
      have h1 : (fun u ↦ form₀ u (fun _ ↦ (1 : ℂ))) = fun _ ↦ 0 := by ext u; simp [form₀, dyFormC]
      have hI : (fun u ↦ form₀ u (fun _ ↦ Complex.I)) = h := by ext u; simp [form₀, dyFormC]
      rw [h1, hI]; simp
    rw [setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ (hext_eq z).symm, hstokes]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := r * Cw)
      (f := fun θ ↦ form₀ (circleMap 0 r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) fun θ _ ↦ by
      simp only [form₀, ContinuousAlternatingMap.smul_apply, dyFormC,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
        Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.mul_I_im, circleMap_zero_re,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h]
      calc ‖w (x₀ + toComplexCLE.symm (circleMap 0 r θ))‖ * (|r| * |Real.cos θ|)
          ≤ Cw * r := mul_le_mul (hbd θ) (by
            rw [abs_of_pos hr]; exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one θ))
            (by positivity) hCw
        _ = r * Cw := mul_comm _ _
    rw [hlen] at hint; linarith
  · let nh : ℂ → ℂ := fun z ↦ -h z
    have hnh_cd : ContDiff ℝ 2 nh := hh_cd.neg
    let form₁ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ := fun z ↦ nh z • dxFormC
    have hstokes := @TauCeti.integral_extDeriv_closedBall ℂ _ _ form₁ 0 r hr.le
      fun z _ ↦ (hh1 z).neg.smul contDiffAt_const
    have hext_eq : ∀ z : ℂ,
        extDeriv form₁ z ![1, Complex.I] =
          Elasticity.planarPartial 1 w (x₀ + toComplexCLE.symm z) := fun z ↦ by
      rw [TauCeti.extDeriv_apply_pair_of_differentiableAt
          ((hnh_cd.differentiable (by norm_num) z).smul_const dxFormC),
        hpartial_eq Complex.I z (by
          change Elasticity.planarRealVecMk Complex.I.re Complex.I.im = Elasticity.planarBasis 1
          ext i; fin_cases i <;> simp)]
      have h1 : (fun u ↦ form₁ u (fun _ ↦ (1 : ℂ))) = nh := by ext u; simp [form₁, dxFormC]
      have hI : (fun u ↦ form₁ u (fun _ ↦ Complex.I)) = fun _ ↦ 0 := by ext u; simp [form₁, dxFormC]
      have hnh_fd : fderiv ℝ nh z Complex.I = -(fderiv ℝ h z Complex.I) := by
        change fderiv ℝ (-h) z Complex.I = _; rw [fderiv_neg]; rfl
      rw [h1, hI, hnh_fd]; simp
    rw [setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ (hext_eq z).symm, hstokes]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := r * Cw)
      (f := fun θ ↦ form₁ (circleMap 0 r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) fun θ _ ↦ by
      simp only [form₁, ContinuousAlternatingMap.smul_apply, dxFormC,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.mul_I_re, circleMap_zero_im,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, nh, norm_neg, h]
      calc ‖w (x₀ + toComplexCLE.symm (circleMap 0 r θ))‖ * (|r| * |Real.sin θ|)
          ≤ Cw * r := mul_le_mul (hbd θ) (by
            rw [abs_of_pos hr]
            exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)) (by positivity) hCw
        _ = r * Cw := mul_comm _ _
    rw [hlen] at hint; linarith

/-- Uniform exterior pointwise and gradient bounds: if `k > 0`, `R₀ ≥ 0`, `w` is globally `C^2`,
solves `Δw + k^2 w = 0` on `{x | R₀ < ‖x‖}`, and satisfies `IsOutgoingSommerfeld k w`, then
both `w` and `fderiv ℝ w` are uniformly bounded on `{x | R₀ + 2 ≤ ‖x‖}`. -/
theorem bounded_and_bounded_fderiv_of_exterior_helmholtz {k R₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin 2) → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hw : ContDiff ℝ 2 w)
    (hhelm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * w x = 0)
    (hrad : IsOutgoingSommerfeld k w) :
    ∃ Cw Cgrad : ℝ, 0 ≤ Cw ∧ 0 ≤ Cgrad ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), R₀ + 2 ≤ ‖x‖ → ‖w x‖ ≤ Cw ∧ ‖fderiv ℝ w x‖ ≤ Cgrad := by
  obtain ⟨C₀, hC₀nn, hC₀⟩ := bddAbove_circle_norm_sq hk hR₀ hw hhelm hrad
  let r : ℝ := min (1 / (2 * (k + 1))) (1 / 4)
  have hr_pos : 0 < r := by positivity
  have hr_le_quarter : r ≤ 1 / 4 := min_le_right _ _
  have hkr_le : k * r ≤ 1 / 2 := calc
    k * r ≤ (k + 1) * (1 / (2 * (k + 1))) :=
      mul_le_mul (by linarith) (min_le_left _ _) hr_pos.le (by positivity)
    _ = 1 / 2 := by field_simp [show k + 1 ≠ 0 by positivity]
  have hcr : |k ^ 2| * r ^ 2 ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg k)]
    have hsq : (k * r) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [mul_nonneg hk.le hr_pos.le]
    linarith [show k ^ 2 * r ^ 2 = (k * r) ^ 2 by ring]
  have hweb_ge : (1 / 2 : ℝ) ≤ Elasticity.weberDiskCoeff (k ^ 2) r := by
    have hbd := (abs_le.mp (Elasticity.weberDiskCoeff_sub_quad_bound hcr)).1
    have hcr_nn : 0 ≤ |k ^ 2| * r ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have h144 : (|k ^ 2| * r ^ 2) ^ 2 / 144 ≤ 1 / 144 :=
      div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
    have h2 : k ^ 2 * r ^ 2 ≤ 1 := by simpa [abs_of_nonneg (sq_nonneg k)] using hcr
    linarith
  let v₀ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr_pos).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hvol_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      (volume (Metric.ball x r)).toReal = v₀ := fun x ↦ by
    dsimp only [v₀]; rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  have havg_eq : ∀ x : EuclideanSpace ℝ (Fin 2), R₀ + 3 / 2 ≤ ‖x‖ →
      ⨍ y in Metric.ball x r, w y = Elasticity.weberDiskCoeff (k ^ 2) r • w x := fun x hx ↦ by
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | R₀ + 1 < ‖y‖}
    have hsub : Metric.closedBall x r ⊆ U := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by simpa [norm_sub_rev] using norm_add_le y (x - y)
      change R₀ + 1 < ‖y‖; linarith
    have hlap : ∀ y ∈ U, Laplacian.laplacian w y + (k ^ 2) • w y = 0 := fun y hy ↦ by
      rw [Elasticity.laplacian_eq_planarScalarLaplacian (hw.contDiffAt.of_le le_rfl),
        Complex.real_smul]; push_cast
      exact hhelm y (by change R₀ + 1 < ‖y‖ at hy; linarith)
    exact Elasticity.setAverage_ball_eq_weberDiskCoeff_smul hsub hr_pos hw.contDiffOn hlap hcr
  let Cw : ℝ := 2 * Real.sqrt ((2 * r * C₀) / v₀)
  have hCw_nn : 0 ≤ Cw := by positivity
  have hw_bd : ∀ x : EuclideanSpace ℝ (Fin 2), R₀ + 3 / 2 ≤ ‖x‖ → ‖w x‖ ≤ Cw := fun x hx ↦ by
    have hcs := norm_setIntegral_ball_sq_le hr_pos hw.continuous (x := x)
    have hpol := setIntegral_ball_norm_sq_le_polar hw.continuous hr_pos (by linarith)
      fun ρ _ _ ↦ hC₀ ρ (by linarith)
    rw [hvol_eq x] at hcs
    have havg : Elasticity.weberDiskCoeff (k ^ 2) r • w x = v₀⁻¹ • ∫ y in Metric.ball x r, w y := by
      rw [← havg_eq x hx, MeasureTheory.setAverage_eq, Measure.real_def, hvol_eq x]
    have hnorm_sq : ‖Elasticity.weberDiskCoeff (k ^ 2) r • w x‖ ^ 2 ≤ (2 * r * C₀) / v₀ := by
      rw [havg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), mul_pow]
      calc v₀⁻¹ ^ 2 * ‖∫ y in Metric.ball x r, w y‖ ^ 2
          ≤ v₀⁻¹ ^ 2 * (v₀ * (2 * r * C₀)) := by
            gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hpol hv₀_pos.le)
        _ = (2 * r * C₀) / v₀ := by field_simp [hv₀_pos.ne']
    have hnorm_le := Real.le_sqrt_of_sq_le hnorm_sq
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hnorm_le
    calc ‖w x‖ ≤ 2 * (Elasticity.weberDiskCoeff (k ^ 2) r * ‖w x‖) := by
          nlinarith [norm_nonneg (w x)]
      _ ≤ Cw := by linarith
  let c_w : ℝ := v₀ * Elasticity.weberDiskCoeff (k ^ 2) r
  have hc_w_pos : 0 < c_w := mul_pos hv₀_pos (by linarith)
  let Cpart : ℝ := (2 * π * r * Cw) / c_w
  refine ⟨Cw, 2 * Cpart, hCw_nn, by positivity, fun x₀ hx₀ ↦ ⟨hw_bd x₀ (by linarith), ?_⟩⟩
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, w (x + z)
  have hG_ev : G =ᶠ[𝓝 x₀] fun x ↦ c_w • w x := by
    filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have htri : ‖x₀‖ ≤ ‖x‖ + ‖x - x₀‖ := by simpa [norm_sub_rev] using norm_add_le x (x₀ - x)
    have hball_ae : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r : Set _) =ᵐ[volume]
        Metric.closedBall 0 r := by
      rw [MeasureTheory.ae_eq_set]
      exact ⟨by simp [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall],
        by rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 r⟩
    have hpre_ball : (fun z : EuclideanSpace ℝ (Fin 2) ↦ x + z) ⁻¹' Metric.ball x r =
        Metric.ball 0 r := by ext z; simp [Metric.mem_ball, dist_eq_norm]
    have hG1 : G x = ∫ y in Metric.ball x r, w y := by
      dsimp only [G]
      rw [← setIntegral_congr_set hball_ae, ← hpre_ball,
        (measurePreserving_add_left volume x).setIntegral_preimage_emb
          (measurableEmbedding_addLeft x) w (Metric.ball x r)]
    rw [hG1]
    have havg := havg_eq x (by linarith)
    rw [MeasureTheory.setAverage_eq, Measure.real_def, hvol_eq x] at havg
    have h1 := congrArg (fun u : ℂ ↦ v₀ • u) havg
    simp only [smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul] at h1
    rw [h1]
  have hG_fd1 : HasFDerivAt G (c_w • fderiv ℝ w x₀) x₀ :=
    ((hw.differentiable (by norm_num) x₀).hasFDerivAt.const_smul c_w).congr_of_eventuallyEq hG_ev
  have hfd_cont : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (1 + r)).bddAbove_image hfd_cont.norm.continuousOn
  have hG_fd2 : HasFDerivAt G
      (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, fderiv ℝ w (x₀ + z)) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Metric.closedBall 0 r))
      (F := fun x z ↦ w (x + z)) (F' := fun x z ↦ fderiv ℝ w (x + z))
      (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x ↦
        (hw.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      ((hw.continuous.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r))
      ((hfd_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        have hmem : x + z ∈ Metric.closedBall x₀ (1 + r) := by
          rw [Metric.mem_closedBall, dist_eq_norm, show x + z - x₀ = (x - x₀) + z by abel]
          exact (norm_add_le _ _).trans (add_le_add hx.le hz)
        exact hB ⟨x + z, hmem, rfl⟩)
      (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne)
      (ae_of_all _ fun z x _ ↦
        ((hw.differentiable (by norm_num) (x + z)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).add_const z)).congr_fderiv (ContinuousLinearMap.comp_id _))
  have hfd_eq := hG_fd1.unique hG_fd2
  have hpart_bd : ∀ j : Fin 2, ‖Elasticity.planarPartial j w x₀‖ ≤ Cpart := fun j ↦ by
    have hint_fd : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ w (x₀ + z))
        (volume.restrict (Metric.closedBall 0 r)) :=
      (hfd_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)
    have hj_eq := DFunLike.congr_fun hfd_eq (Elasticity.planarBasis j)
    rw [ContinuousLinearMap.integral_apply hint_fd (Elasticity.planarBasis j)] at hj_eq
    simp only [FunLike.coe_smul, Pi.smul_apply, ← Elasticity.planarPartial_def] at hj_eq
    have hcirc : ∀ θ : ℝ, ‖w (x₀ + toComplexCLE.symm (circleMap 0 r θ))‖ ≤ Cw := fun θ ↦ by
      refine hw_bd _ ?_
      have hn : ‖toComplexCLE.symm (circleMap 0 r θ)‖ = r := by
        rw [← norm_toComplexCLE, toComplexCLE.apply_symm_apply, norm_circleMap_zero,
          abs_of_pos hr_pos]
      have htri : ‖x₀‖ ≤ ‖x₀ + toComplexCLE.symm (circleMap 0 r θ)‖ +
          ‖-(toComplexCLE.symm (circleMap 0 r θ))‖ := by
        simpa using norm_add_le (x₀ + toComplexCLE.symm (circleMap 0 r θ))
          (-toComplexCLE.symm (circleMap 0 r θ))
      rw [norm_neg, hn] at htri; linarith
    have hc_eq : c_w * ‖Elasticity.planarPartial j w x₀‖ =
        ‖∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          Elasticity.planarPartial j w (x₀ + z)‖ := by
      rw [← Real.norm_of_nonneg hc_w_pos.le, ← norm_smul, hj_eq]
    rw [le_div_iff₀' hc_w_pos, hc_eq]
    exact norm_integral_closedBall_planarPartial_le hw hr_pos hCw_nn hcirc j
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_eq : v = v 0 • Elasticity.planarBasis 0 + v 1 • Elasticity.planarBasis 1 :=
    Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
  conv_lhs => rw [hv_eq, map_add, map_smul, map_smul]
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  calc ‖v 0 • (fderiv ℝ w x₀) (Elasticity.planarBasis 0) +
        v 1 • (fderiv ℝ w x₀) (Elasticity.planarBasis 1)‖
      ≤ ‖v 0 • (fderiv ℝ w x₀) (Elasticity.planarBasis 0)‖ +
          ‖v 1 • (fderiv ℝ w x₀) (Elasticity.planarBasis 1)‖ := norm_add_le _ _
    _ = |v 0| * ‖Elasticity.planarPartial 0 w x₀‖ + |v 1| * ‖Elasticity.planarPartial 1 w x₀‖ := by
        simp [Real.norm_eq_abs, Elasticity.planarPartial_def]
    _ ≤ ‖v‖ * Cpart + ‖v‖ * Cpart := by
        gcongr
        · exact hpart_bd 0
        · exact hpart_bd 1
    _ = (2 * Cpart) * ‖v‖ := by ring

/-- Centered outer-circle Green pairing vanishing as `R → ∞` for any exterior outgoing Helmholtz
solution `w` and any center `z₀ ∈ ℝ^2`. -/
theorem centered_boundary_green_fundSol_tendsto_zero {k R₀ : ℝ}
    (z₀ : EuclideanSpace ℝ (Fin 2)) {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hw : ContDiff ℝ 2 w)
    (hhelm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * w x = 0)
    (hrad : IsOutgoingSommerfeld k w) :
    Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, (R : ℂ) *
      (Elasticity.helmholtzFundSol k (centeredPolarPt z₀ R θ) z₀ *
        radialDerivCentered z₀ w (centeredPolarPt z₀ R θ) -
      w (centeredPolarPt z₀ R θ) *
        radialDerivCentered z₀ (fun z ↦ Elasticity.helmholtzFundSol k z z₀)
          (centeredPolarPt z₀ R θ)))
      atTop (𝓝 0) := by
  obtain ⟨Cw, Cgrad, hCw, hCg, hbd⟩ :=
    bounded_and_bounded_fderiv_of_exterior_helmholtz hk hR₀ hw hhelm hrad
  obtain ⟨C_H, hCH, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  obtain ⟨C_rad, hCrad, hRad⟩ := exists_sqrt_mul_deriv_hankelH1Int_zero_sub_I_mul_le
  let C_H' : ℝ := (1 / 4) * C_H * k ^ (-(1 / 2 : ℝ))
  let C_rad' : ℝ := (1 / 4) * C_rad * k ^ (-(1 / 2 : ℝ))
  let A : ℝ := 4 * C_H' * Cgrad * ‖z₀‖ + Cw * C_rad'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp
    (hrad (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (12 * π * (C_H' + 1)) by positivity)))
  obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let Rcut : ℝ := max (2 * ‖z₀‖ + 1) (max (R₀ + ‖z₀‖ + 2)
    (max (1 / k + 1) (max (2 * M₀ + 2) ((8 * π * (A + 1) / ε) ^ 2 + 1))))
  refine ⟨Rcut, fun R hR ↦ ?_⟩
  simp only [Rcut, max_le_iff] at hR
  rcases hR with ⟨hR_2z, hR_R₀, hR_k, hR_M₀, hR_eps⟩
  have hR_pos : 0 < R := by linarith [norm_nonneg z₀]
  have hkR : 1 ≤ k * R := by
    calc 1 = k * (1 / k) := by field_simp [hk.ne']
      _ ≤ k * R := mul_le_mul_of_nonneg_left (by linarith) hk.le
  have hΦ_bd : ‖(Complex.I / 4) * Complex.hankelH1Int 0 (k * R)‖ ≤ C_H' * R ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, show ‖Complex.I / 4‖ = (1 / 4 : ℝ) by norm_num]
    calc (1 / 4 : ℝ) * ‖Complex.hankelH1Int 0 (k * R)‖
        ≤ (1 / 4 : ℝ) * (C_H * (k * R) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hH (k * R) hkR) (by positivity)
      _ = C_H' * R ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hk.le hR_pos.le]; dsimp only [C_H']; ring
  have hdΦ_bd : ‖(Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * R) -
      Complex.I * (k : ℂ) * ((Complex.I / 4) * Complex.hankelH1Int 0 (k * R))‖ ≤
      C_rad' * R ^ (-(3 / 2 : ℝ)) := by
    let rd : ℂ := deriv (Complex.hankelH1Int 0) (k * R) - Complex.I * Complex.hankelH1Int 0 (k * R)
    rw [show (Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * R) -
        Complex.I * (k : ℂ) * ((Complex.I / 4) * Complex.hankelH1Int 0 (k * R)) =
        (Complex.I / 4) * (k : ℂ) * rd by dsimp only [rd]; ring,
      norm_mul, norm_mul, show ‖Complex.I / 4‖ = (1 / 4 : ℝ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg hk.le]
    have hsqrt_R_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    have hkr_bd : Real.sqrt (k * R) * ‖rd‖ ≤ C_rad * (k * R)⁻¹ := hRad (k * R) hkR
    rw [Real.sqrt_mul hk.le R, mul_inv] at hkr_bd
    have hksq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
    have hinv_bd : Real.sqrt R * (k * ‖rd‖) ≤ C_rad * k ^ (-(1 / 2 : ℝ)) * R⁻¹ := by
      calc Real.sqrt R * (k * ‖rd‖)
          = Real.sqrt R * (Real.sqrt k * Real.sqrt k * ‖rd‖) := by rw [hksq]
        _ = Real.sqrt k * (Real.sqrt k * Real.sqrt R * ‖rd‖) := by ring
        _ ≤ Real.sqrt k * (C_rad * (k⁻¹ * R⁻¹)) :=
            mul_le_mul_of_nonneg_left hkr_bd (Real.sqrt_nonneg k)
        _ = C_rad * (Real.sqrt k * k⁻¹) * R⁻¹ := by ring
        _ = C_rad * k ^ (-(1 / 2 : ℝ)) * R⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one k, ← Real.rpow_add hk]; norm_num
    calc (1 / 4 : ℝ) * k * ‖rd‖
        = (1 / 4 : ℝ) * (Real.sqrt R)⁻¹ * (Real.sqrt R * (k * ‖rd‖)) := by
          field_simp [hsqrt_R_pos.ne']
      _ ≤ (1 / 4 : ℝ) * (Real.sqrt R)⁻¹ * (C_rad * k ^ (-(1 / 2 : ℝ)) * R⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_bd (by positivity)
      _ = C_rad' * (R ^ (-(1 / 2 : ℝ)) * R ^ (-1 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hR_pos.le, Real.rpow_neg_one]
          dsimp only [C_rad']; ring
      _ = C_rad' * R ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hR_pos]; norm_num
  have hpt_bd : ∀ θ : ℝ, ‖(R : ℂ) *
      (Elasticity.helmholtzFundSol k (centeredPolarPt z₀ R θ) z₀ *
        radialDerivCentered z₀ w (centeredPolarPt z₀ R θ) -
      w (centeredPolarPt z₀ R θ) *
        radialDerivCentered z₀ (fun z ↦ Elasticity.helmholtzFundSol k z z₀)
          (centeredPolarPt z₀ R θ))‖ ≤ ε / (4 * π) + A * R ^ (-(1 / 2 : ℝ)) := fun θ ↦ by
    let x := centeredPolarPt z₀ R θ
    have hx_sub : ‖x - z₀‖ = R := norm_centeredPolarPt_sub z₀ hR_pos.le θ
    have htri : ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := by simpa using norm_sub_le x z₀
    have hx_ge_R₀ : R₀ + 2 ≤ ‖x‖ := by linarith
    have hx_ge_half : R / 2 ≤ ‖x‖ := by linarith
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hxz_ne : x - z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
    have ⟨hx_w, hx_grad⟩ := hbd x hx_ge_R₀
    have hnotK : x ∉ K := fun hmem ↦ by
      have hm := hM₀ hmem; rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
    have hrad_x : Real.sqrt ‖x‖ *
        ‖Elasticity.radialDerivScalar w x - Complex.I * (k : ℂ) * w x‖ <
        ε / (12 * π * (C_H' + 1)) := by
      have hb := hsub hnotK
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hb
      exact hb
    have hvec_diff : ‖‖x - z₀‖⁻¹ • (x - z₀) - ‖x‖⁻¹ • x‖ ≤ 4 * ‖z₀‖ * R⁻¹ := by
      have hvec_eq : ‖x - z₀‖⁻¹ • (x - z₀) - ‖x‖⁻¹ • x =
          (‖x - z₀‖⁻¹ - ‖x‖⁻¹) • (x - z₀) - ‖x‖⁻¹ • z₀ := by rw [sub_smul, smul_sub]; module
      have h1 : ‖(‖x - z₀‖⁻¹ - ‖x‖⁻¹) • (x - z₀)‖ ≤ ‖z₀‖ * ‖x‖⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs,
          show ‖x - z₀‖⁻¹ - ‖x‖⁻¹ = (‖x‖ - ‖x - z₀‖) / (‖x‖ * ‖x - z₀‖) by
            field_simp [hx_pos.ne', hx_sub, hR_pos.ne'],
          abs_div, abs_of_pos (mul_pos hx_pos (by linarith)), div_mul_eq_mul_div,
          mul_div_mul_right _ _ (by linarith)]
        exact div_le_div_of_nonneg_right (by simpa using abs_norm_sub_norm_le x (x - z₀))
          hx_pos.le |>.trans_eq (div_eq_mul_inv _ _)
      have h2 : ‖‖x‖⁻¹ • z₀‖ = ‖z₀‖ * ‖x‖⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), mul_comm]
      have hinv_x : ‖x‖⁻¹ ≤ 2 * R⁻¹ := by
        calc ‖x‖⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (by linarith) hx_ge_half
          _ = 2 * R⁻¹ := by ring
      calc ‖‖x - z₀‖⁻¹ • (x - z₀) - ‖x‖⁻¹ • x‖
          ≤ ‖(‖x - z₀‖⁻¹ - ‖x‖⁻¹) • (x - z₀)‖ + ‖‖x‖⁻¹ • z₀‖ := by
            rw [hvec_eq]; exact norm_sub_le _ _
        _ ≤ 2 * ‖z₀‖ * ‖x‖⁻¹ := by linarith
        _ ≤ 2 * ‖z₀‖ * (2 * R⁻¹) := mul_le_mul_of_nonneg_left hinv_x (by positivity)
        _ = 4 * ‖z₀‖ * R⁻¹ := by ring
    have hrad_diff : ‖radialDerivCentered z₀ w x - Elasticity.radialDerivScalar w x‖ ≤
        4 * Cgrad * ‖z₀‖ * R⁻¹ := by
      rw [radialDerivCentered_def, Elasticity.radialDerivScalar_of_ne_zero _ hxz_ne,
        Elasticity.radialDerivScalar_of_ne_zero _ hx_ne]
      have hfd_shift : fderiv ℝ (fun y ↦ w (z₀ + y)) (x - z₀) = fderiv ℝ w x := by
        simpa [add_sub_cancel] using fderiv_comp_add_left (f := w) (x := x - z₀) z₀
      rw [hfd_shift, ← map_sub]
      calc ‖(fderiv ℝ w x) (‖x - z₀‖⁻¹ • (x - z₀) - ‖x‖⁻¹ • x)‖
          ≤ ‖fderiv ℝ w x‖ * ‖‖x - z₀‖⁻¹ • (x - z₀) - ‖x‖⁻¹ • x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cgrad * (4 * ‖z₀‖ * R⁻¹) := mul_le_mul hx_grad hvec_diff (norm_nonneg _) hCg
        _ = 4 * Cgrad * ‖z₀‖ * R⁻¹ := by ring
    have hΦ_eq : Elasticity.helmholtzFundSol k x z₀ =
        (Complex.I / 4) * Complex.hankelH1Int 0 (k * R) := by
      rw [Elasticity.helmholtzFundSol_def, hx_sub]
    have hdΦ_eq := radialDerivCentered_helmholtzFundSol_eq hk z₀ hR_pos θ
    have hsplit : (R : ℂ) * (Elasticity.helmholtzFundSol k x z₀ * radialDerivCentered z₀ w x -
        w x * radialDerivCentered z₀ (fun z ↦ Elasticity.helmholtzFundSol k z z₀) x) =
        (R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
            (Elasticity.radialDerivScalar w x - Complex.I * (k : ℂ) * w x) +
          (R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
            (radialDerivCentered z₀ w x - Elasticity.radialDerivScalar w x) -
          (R : ℂ) * w x * (radialDerivCentered z₀
            (fun z ↦ Elasticity.helmholtzFundSol k z z₀) x -
            Complex.I * (k : ℂ) * Elasticity.helmholtzFundSol k x z₀) := by ring
    have ht1 : ‖(R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
        (Elasticity.radialDerivScalar w x - Complex.I * (k : ℂ) * w x)‖ ≤ ε / (4 * π) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hΦ_eq]
      have hsqrt_R : R * R ^ (-(1 / 2 : ℝ)) = Real.sqrt R := by
        rw [Real.sqrt_eq_rpow]
        calc R * R ^ (-(1 / 2 : ℝ)) = R ^ (1 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by simp
          _ = R ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hR_pos 1 (-(1 / 2 : ℝ))).symm
          _ = R ^ (1 / 2 : ℝ) := by norm_num
      have hsqrt_le : Real.sqrt R ≤ 2 * Real.sqrt ‖x‖ := by
        calc Real.sqrt R ≤ Real.sqrt (2 * ‖x‖) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 2 * Real.sqrt ‖x‖ := Real.sqrt_mul (by norm_num) ‖x‖
          _ ≤ 2 * Real.sqrt ‖x‖ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
              (Real.sqrt_nonneg _)
      let rdiff : ℂ := Elasticity.radialDerivScalar w x - Complex.I * (k : ℂ) * w x
      calc R * ‖(Complex.I / 4) * Complex.hankelH1Int 0 (k * R)‖ * ‖rdiff‖
          ≤ R * (C_H' * R ^ (-(1 / 2 : ℝ))) * ‖rdiff‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦ_bd hR_pos.le) (norm_nonneg _)
        _ = C_H' * Real.sqrt R * ‖rdiff‖ := by rw [← hsqrt_R]; ring
        _ ≤ C_H' * (2 * Real.sqrt ‖x‖) * ‖rdiff‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
              (norm_nonneg _)
        _ = 2 * C_H' * (Real.sqrt ‖x‖ * ‖rdiff‖) := by ring
        _ ≤ 2 * C_H' * (ε / (12 * π * (C_H' + 1))) :=
            mul_le_mul_of_nonneg_left hrad_x.le (by positivity)
        _ = (ε / (6 * π)) * (C_H' / (C_H' + 1)) := by field_simp [Real.pi_ne_zero]; ring
        _ ≤ (ε / (6 * π)) * 1 :=
            mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ ≤ ε / (4 * π) := by
            rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
    have ht2 : ‖(R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
        (radialDerivCentered z₀ w x - Elasticity.radialDerivScalar w x)‖ ≤
        (4 * C_H' * Cgrad * ‖z₀‖) * R ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hΦ_eq]
      calc R * ‖(Complex.I / 4) * Complex.hankelH1Int 0 (k * R)‖ *
            ‖radialDerivCentered z₀ w x - Elasticity.radialDerivScalar w x‖
          ≤ R * (C_H' * R ^ (-(1 / 2 : ℝ))) * (4 * Cgrad * ‖z₀‖ * R⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΦ_bd hR_pos.le) hrad_diff (norm_nonneg _)
              (by positivity)
        _ = (4 * C_H' * Cgrad * ‖z₀‖) * ((R * R⁻¹) * R ^ (-(1 / 2 : ℝ))) := by ring
        _ = (4 * C_H' * Cgrad * ‖z₀‖) * R ^ (-(1 / 2 : ℝ)) := by
            rw [mul_inv_cancel₀ hR_pos.ne', one_mul]
    have ht3 : ‖(R : ℂ) * w x * (radialDerivCentered z₀
        (fun z ↦ Elasticity.helmholtzFundSol k z z₀) x -
        Complex.I * (k : ℂ) * Elasticity.helmholtzFundSol k x z₀)‖ ≤
        (Cw * C_rad') * R ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hΦ_eq, hdΦ_eq]
      let df : ℂ := (Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * R) -
        Complex.I * (k : ℂ) * ((Complex.I / 4) * Complex.hankelH1Int 0 (k * R))
      calc R * ‖w x‖ * ‖df‖
          ≤ R * Cw * (C_rad' * R ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_w hR_pos.le) hdΦ_bd (norm_nonneg _)
              (by positivity)
        _ = (Cw * C_rad') * (R ^ (1 : ℝ) * R ^ (-(3 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = (Cw * C_rad') * R ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hR_pos]; norm_num
    rw [hsplit]
    have hs1 := norm_sub_le ((R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
      (Elasticity.radialDerivScalar w x - Complex.I * (k : ℂ) * w x) +
      (R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
      (radialDerivCentered z₀ w x - Elasticity.radialDerivScalar w x))
      ((R : ℂ) * w x * (radialDerivCentered z₀
        (fun z ↦ Elasticity.helmholtzFundSol k z z₀) x -
        Complex.I * (k : ℂ) * Elasticity.helmholtzFundSol k x z₀))
    have hs2 := norm_add_le ((R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
      (Elasticity.radialDerivScalar w x - Complex.I * (k : ℂ) * w x))
      ((R : ℂ) * Elasticity.helmholtzFundSol k x z₀ *
      (radialDerivCentered z₀ w x - Elasticity.radialDerivScalar w x))
    dsimp only [A]; linarith
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := ε / (4 * π) + A * R ^ (-(1 / 2 : ℝ))) fun θ _ ↦ hpt_bd θ
  have hlen : |π - -π| = 2 * π := by
    rw [sub_neg_eq_add, show π + π = 2 * π by ring, abs_of_pos Real.two_pi_pos]
  rw [hlen] at hnorm_int
  have hA_nn : 0 ≤ A := by positivity
  have hR_inv_half : R ^ (-(1 / 2 : ℝ)) ≤ ε / (8 * π * (A + 1)) := by
    rw [Real.rpow_neg hR_pos.le, ← Real.sqrt_eq_rpow]
    calc (Real.sqrt R)⁻¹ ≤ (8 * π * (A + 1) / ε)⁻¹ :=
          inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le (by linarith))
      _ = ε / (8 * π * (A + 1)) := by field_simp
  have htail : (2 * π) * (A * R ^ (-(1 / 2 : ℝ))) < ε / 2 := by
    calc (2 * π) * (A * R ^ (-(1 / 2 : ℝ)))
        ≤ (2 * π) * (A * (ε / (8 * π * (A + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_inv_half hA_nn)
            Real.two_pi_pos.le
      _ = (ε / 4) * (A / (A + 1)) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (ε / 4) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ < ε / 2 := by linarith
  rw [dist_zero_right]
  calc ‖∫ θ in -π..π, (R : ℂ) * (Elasticity.helmholtzFundSol k (centeredPolarPt z₀ R θ) z₀ *
          radialDerivCentered z₀ w (centeredPolarPt z₀ R θ) - w (centeredPolarPt z₀ R θ) *
          radialDerivCentered z₀ (fun z ↦ Elasticity.helmholtzFundSol k z z₀)
            (centeredPolarPt z₀ R θ))‖
      ≤ (ε / (4 * π) + A * R ^ (-(1 / 2 : ℝ))) * (2 * π) := hnorm_int
    _ = ε / 2 + (2 * π) * (A * R ^ (-(1 / 2 : ℝ))) := by field_simp [Real.pi_ne_zero]; ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Green representation formula on exterior points `R₀ < ‖z₀‖`: if `w` is globally `C^2`, solves
`Δw + k^2 w = -F` with `supp F ⊆ Metric.closedBall 0 R₀` (`k > 0`, `R₀ ≥ 0`), and satisfies
`IsOutgoingSommerfeld k w`, then `w z₀ = ∫ x, F x * Elasticity.helmholtzFundSol k x z₀`. -/
theorem closedBall_fundSol_green_pairing {k R₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin 2)}
    {F w : EuclideanSpace ℝ (Fin 2) → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hz₀ : R₀ < ‖z₀‖)
    (hsupp : Function.support F ⊆ Metric.closedBall 0 R₀) (hw : ContDiff ℝ 2 w)
    (hpde : ∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * w x = -F x)
    (hrad : IsOutgoingSommerfeld k w) :
    w z₀ = ∫ x : EuclideanSpace ℝ (Fin 2), F x * Elasticity.helmholtzFundSol k x z₀ := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Elasticity.helmholtzFundSol k x z₀
  have hhelm_ext : ∀ x, R₀ < ‖x‖ →
      Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * w x = 0 := fun x hx ↦ by
    have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.not_ge
    have hF0 : F x = 0 := by_contra fun h ↦ hnot (hsupp (Function.mem_support.mpr h))
    simpa [hF0] using hpde x
  have hFg_zero : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀, F x * g x = 0 :=
    fun x hx ↦ by
      have hF0 : F x = 0 := by_contra fun h ↦ hx (hsupp (Function.mem_support.mpr h))
      simp [hF0]
  have hvol_eq : ∀ {ε R : ℝ}, 0 < ε → ε < ‖z₀‖ - R₀ → max ε (R₀ + ‖z₀‖) < R →
      ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ R},
        (g x * Elasticity.planarScalarLaplacian w x -
          w x * Elasticity.planarScalarLaplacian g x) =
      -(∫ x : EuclideanSpace ℝ (Fin 2), F x * g x) := by
    intro ε R hε_pos hε_lt hR_gt
    let ann : Set (EuclideanSpace ℝ (Fin 2)) := {x | ε ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ R}
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ ⊆ ann := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 : ‖z₀‖ ≤ ‖x - z₀‖ + ‖x‖ := by simpa [norm_sub_rev] using norm_add_le (z₀ - x) x
      have h2 : ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le x z₀
      exact ⟨by linarith, by linarith [le_max_right ε (R₀ + ‖z₀‖)]⟩
    have hint_ann : ∀ x ∈ ann, g x * Elasticity.planarScalarLaplacian w x -
        w x * Elasticity.planarScalarLaplacian g x = -(F x * g x) := fun x hx ↦ by
      simp only [mem_ofPred_eq, ann] at hx
      have hne : x ≠ z₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith [hx.1]
      linear_combination g x * hpde x -
        w x * Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hne
    have hann_meas : MeasurableSet ann :=
      (measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub_const z₀))).inter
        (measurableSet_le (measurable_norm.comp (measurable_id.sub_const z₀)) measurable_const)
    rw [setIntegral_congr_fun hann_meas hint_ann,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        simp [hFg_zero x fun hmem ↦ hx (hsub hmem)]),
      integral_neg]
  have houter := centered_boundary_green_fundSol_tendsto_zero z₀ hk hR₀ hw hhelm_ext hrad
  have hinner_const : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ θ in -π..π, (ε : ℂ) *
        (g (centeredPolarPt z₀ ε θ) * radialDerivCentered z₀ w (centeredPolarPt z₀ ε θ) -
        w (centeredPolarPt z₀ ε θ) * radialDerivCentered z₀ g (centeredPolarPt z₀ ε θ))) =
      ∫ x : EuclideanSpace ℝ (Fin 2), F x * g x := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz₀)] with ε hε
    have hdiff_tend := houter.sub (tendsto_const_nhds (x := ∫ θ in -π..π, (ε : ℂ) *
      (g (centeredPolarPt z₀ ε θ) * radialDerivCentered z₀ w (centeredPolarPt z₀ ε θ) -
      w (centeredPolarPt z₀ ε θ) * radialDerivCentered z₀ g (centeredPolarPt z₀ ε θ))))
    have hev_eq : (fun R : ℝ ↦
        (∫ θ in -π..π, (R : ℂ) *
          (g (centeredPolarPt z₀ R θ) * radialDerivCentered z₀ w (centeredPolarPt z₀ R θ) -
          w (centeredPolarPt z₀ R θ) * radialDerivCentered z₀ g (centeredPolarPt z₀ R θ))) -
        (∫ θ in -π..π, (ε : ℂ) *
          (g (centeredPolarPt z₀ ε θ) * radialDerivCentered z₀ w (centeredPolarPt z₀ ε θ) -
          w (centeredPolarPt z₀ ε θ) *
            radialDerivCentered z₀ g (centeredPolarPt z₀ ε θ)))) =ᶠ[atTop]
        fun _ : ℝ ↦ -(∫ x : EuclideanSpace ℝ (Fin 2), F x * g x) := by
      filter_upwards [eventually_gt_atTop (max ε (R₀ + ‖z₀‖))] with R hR
      have hg_cd : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | ε ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ R},
          ContDiffAt ℝ 2 g x := fun x hx ↦ by
        simp only [mem_ofPred_eq] at hx
        have hne : x ≠ z₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith [hε.1, hx.1]
        exact (Elasticity.contDiffAt_helmholtzFundSol_left hk hne).of_le (by simp)
      rw [← planarGreenSecondIdentityCenteredAnnulus z₀ hε.1.le (le_trans (le_max_left _ _) hR.le)
        (fun _ _ ↦ hw.contDiffAt) hg_cd, hvol_eq hε.1 hε.2 hR]
    have heq_neg := tendsto_nhds_unique (hdiff_tend.congr' hev_eq) tendsto_const_nhds
    rw [zero_sub] at heq_neg
    exact neg_inj.mp heq_neg
  have hsmall := small_circle_green_fundSol_tendsto hk z₀ (hw.contDiffAt (x := z₀))
  exact tendsto_nhds_unique hsmall
    (tendsto_const_nhds.congr' (hinner_const.mono fun _ h ↦ h.symm))

end CenteredExteriorGreen

end Papers.arxiv_2503_17535
