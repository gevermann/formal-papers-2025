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

public import Papers.arxiv_2503_17535.InverseScattering

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Concrete Non-Vacuity Witnesses for Inverse Scattering Derivatives, Adjoints, and Descent

Concrete `k = 1 > 0` non-vacuity and joint-satisfiability witnesses for the two-dimensional
inverse scattering formalization in `Papers.arxiv_2503_17535.InverseScattering`:

1. `exists_nonzero_repairedDerivPDE_witness`: explicit `C^2` outgoing field `w₀` and compactly
   supported source `v₀` at `k = 1` satisfying `HasRepairedDerivPDE 1 0 v₀ 0 (planeWave 1 sHat) w₀`
   with nonzero sensor evaluation `w₀ (sensorRingPt 0) ≠ 0`, jointly triggering exterior sensor
   uniqueness and literal `+k^2` refutations.
2. `exists_differentiable_forward_family_witness`: explicit `t`-differentiable forward scattering
   family `uFamily t` solving `(Δ + k^2(1 + q₀ + t v₀)) uFamily t = -k^2 (q₀ + t v₀) u_inc` near
   `t = 0` at `k = 1`, verifying every hypothesis of
   `hasRepairedDerivPDE_of_differentiable_family` and `frechet_sensor_eval_eq_repairedDeriv` with
   nonzero sensor derivative `(J_ℱ[q₀] v₀)_0 ≠ 0`.
3. `exists_lippmannSchwinger_repairedDeriv_witness`: explicit compactly supported source submodule
   `S` and bounded operator `𝒢` on `ℝ^2 →ᵇ ℂ` verifying `hasRepairedForwardDerivPDE` at
   `k = 1 > 0` (`q₀ = 0`, `uInc = 1`) with nonzero solution `wBump`.
4. `exists_joint_inverse_scattering_gauss_newton_witness`: end-to-end joint witness at `γ = 5`
   connecting `discreteSineTransformBCF 5`, `hasFDerivAt_forwardComposeSineTransform`,
   `sensorRingEvalCLM`, `IsGaussNewtonStep`, strict descent of `inverseScatteringObjective`, and
   nonzero point-source sensor adjoint reciprocity `HasRepairedSensorAdjointPDE`.
5. `exists_nonzero_repairedAdjoint_reciprocity_witness`: explicit `k = 1 > 0`, `R₀ = 1`
   non-vacuity witness with nonzero compactly supported continuous potential `q₀`, source `v₀`,
   adjoint source `f₀`, forward field `w_fwd`, and incoming adjoint field `w_adj` jointly
   satisfying `HasRepairedDerivPDE`, `HasRepairedAdjointPDE`, and
   `repairedAdjoint_reciprocity_pairing`, while refuting `HasLiteralDerivPDE` and
   `HasLiteralAdjointPDE`.

## Source correspondence

- Section 5.3 (`experiments_2D.tex`) and Appendix D (`appendix_inverse_scattering_details.tex`):
  non-vacuity witnesses for `thm:derivative`, `thm:adjoint`, `hasRepairedForwardDerivPDE`,
  `hasFDerivAt_forwardComposeSineTransform`, `repairedAdjoint_reciprocity_pairing`, and
  `strict_descent_of_isGaussNewtonStep`.
-/

public section

namespace Papers.arxiv_2503_17535

open Filter InnerProductSpace MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Real RealInnerProductSpace Topology

private lemma planarScalarLaplacian_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : f =ᶠ[𝓝 x] g) :
    Elasticity.planarScalarLaplacian f x = Elasticity.planarScalarLaplacian g x := by
  have hp (j : Fin 2) : Elasticity.planarPartial j f =ᶠ[𝓝 x] Elasticity.planarPartial j g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y (hy : f =ᶠ[𝓝 y] g)
    rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, hy.fderiv_eq]
  rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarPartial_congr_nhds 0 (hp 0),
    Elasticity.planarPartial_congr_nhds 1 (hp 1), Elasticity.planarScalarLaplacian_def]

private lemma planarScalarLaplacian_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun _ ↦ c) x = 0 := by
  have hp (j : Fin 2) : Elasticity.planarPartial j (fun _ ↦ c) = fun _ ↦ 0 := by
    ext y; simp [Elasticity.planarPartial_def]
  rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1]
  simp [Elasticity.planarPartial_def]

private lemma isOutgoingSommerfeld_of_support_subset_closedBall_one
    {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin 2), 1 < ‖x‖ → f x = 0) :
    IsOutgoingSommerfeld 1 f := by
  rw [isOutgoingSommerfeld_def]
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
  refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
    Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Subset.rfl⟩,
    fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hf y hy
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdr : Elasticity.radialDerivScalar f x = 0 := by
    rw [Elasticity.radialDerivScalar_of_ne_zero _ hx_ne, hev.fderiv_eq]; simp
  simp [hdr, hf x hx]

private noncomputable def bumpCutoff : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma bumpCutoff_eq_zero_of_one_le {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    bumpCutoff x = 0 :=
  bumpCutoff.zero_of_le_dist (by change (1 : ℝ) ≤ dist x 0; rw [dist_zero_right]; exact hx)

private noncomputable def witnessOutgoingField (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (1 - (bumpCutoff x : ℂ)) * Elasticity.helmholtzFundSol 1 x 0

private lemma witnessOutgoingField_zero_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    witnessOutgoingField x = 0 := by
  have h1 : bumpCutoff x = 1 := bumpCutoff.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall]; exact (Metric.mem_ball.mp hx).le)
  simp [witnessOutgoingField, h1]

private lemma witnessOutgoingField_eq_ext {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    witnessOutgoingField x = Elasticity.helmholtzFundSol 1 x 0 := by
  simp [witnessOutgoingField, bumpCutoff_eq_zero_of_one_le hx]

private lemma contDiff_witnessOutgoingField : ContDiff ℝ 2 witnessOutgoingField := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx0 : ‖x‖ < 1 / 2
  · have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hx0
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun _ hy ↦
        witnessOutgoingField_zero_ball hy)
  · have hx_ne : x ≠ 0 := fun h ↦ hx0 (by simp [h])
    have hb_cd : ContDiffAt ℝ 2 (fun y ↦ (1 : ℂ) - (bumpCutoff y : ℂ)) x :=
      (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (bumpCutoff.contDiff (n := (2 : ℕ))).contDiffAt)).of_le (by simp)
    exact hb_cd.mul ((Elasticity.contDiffAt_helmholtzFundSol_left one_pos hx_ne).of_le (by simp))

private lemma hev_witnessOutgoingField_ext {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 < ‖x‖) :
    witnessOutgoingField =ᶠ[𝓝 x] fun y ↦ Elasticity.helmholtzFundSol 1 y 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact witnessOutgoingField_eq_ext hy.le

private lemma isOutgoingSommerfeld_witnessOutgoingField :
    IsOutgoingSommerfeld 1 witnessOutgoingField := by
  rw [isOutgoingSommerfeld_def]
  refine (isOutgoingSommerfeld_helmholtzFundSol one_pos 0).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
  refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
    Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Subset.rfl⟩,
    fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : Elasticity.radialDerivScalar witnessOutgoingField x =
      Elasticity.radialDerivScalar (fun y ↦ Elasticity.helmholtzFundSol 1 y 0) x := by
    rw [Elasticity.radialDerivScalar_of_ne_zero _ hx_ne,
      Elasticity.radialDerivScalar_of_ne_zero _ hx_ne, (hev_witnessOutgoingField_ext hx).fderiv_eq]
  rw [hr, witnessOutgoingField_eq_ext hx.le]

private noncomputable def witnessPerturb (sHat x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(Elasticity.planarScalarLaplacian witnessOutgoingField x + witnessOutgoingField x) *
    Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ))

private lemma support_witnessPerturb_subset (sHat : EuclideanSpace ℝ (Fin 2)) :
    Function.support (witnessPerturb sHat) ⊆ Metric.closedBall 0 1 := by
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hx_not
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
  have hlap := planarScalarLaplacian_congr_nhds (hev_witnessOutgoingField_ext hx_not)
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have h0 := Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero one_pos hx_ne
  simp only [Complex.ofReal_one, one_pow, one_mul] at h0
  dsimp only [witnessPerturb] at hx
  rw [hlap, witnessOutgoingField_eq_ext hx_not.le, h0, neg_zero, zero_mul] at hx
  exact hx rfl

private lemma continuous_witnessPerturb (sHat : EuclideanSpace ℝ (Fin 2)) :
    Continuous (witnessPerturb sHat) := by
  have hlin : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      -Complex.I * (⟪sHat, x⟫_ℝ : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))
  exact (((continuous_planarScalarLaplacian contDiff_witnessOutgoingField).add
    contDiff_witnessOutgoingField.continuous).neg).mul (Complex.continuous_exp.comp hlin)

private lemma witnessPerturb_eq_nonzero_at_some (sHat : EuclideanSpace ℝ (Fin 2)) :
    ∃ x : EuclideanSpace ℝ (Fin 2), witnessPerturb sHat x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hpde : ∀ x, Elasticity.planarScalarLaplacian witnessOutgoingField x +
      (1 : ℝ) ^ 2 * witnessOutgoingField x = 0 := fun x ↦ by
    have hx := hall x
    dsimp only [witnessPerturb] at hx
    have hneg := (mul_eq_zero.mp hx).resolve_right (Complex.exp_ne_zero _)
    simpa using neg_eq_zero.mp hneg
  have hzero := (entire_helmholtz_radiation_to_decay one_pos
    contDiff_witnessOutgoingField hpde
    isOutgoingSommerfeld_witnessOutgoingField).2 (sensorRingPt 0)
  rw [witnessOutgoingField_eq_ext (by rw [norm_sensorRingPt 0]; norm_num)] at hzero
  exact Elasticity.helmholtzFundSol_ne_zero one_pos (fun h0 ↦ by
    have hn := norm_sensorRingPt 0; rw [h0, norm_zero] at hn; norm_num at hn) hzero

private lemma witnessOutgoingField_pde (sHat x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian witnessOutgoingField x +
      (1 ^ 2 : ℂ) * (1 + (0 : ℂ)) * witnessOutgoingField x =
    -(1 ^ 2 : ℂ) * witnessPerturb sHat x * (0 + planeWave 1 sHat x) := by
  dsimp only [witnessPerturb]
  rw [zero_add, planeWave_apply]
  have hexp : Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (⟪sHat, x⟫_ℝ : ℂ) +
      Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ) = 0 by simp, Complex.exp_zero]
  calc Elasticity.planarScalarLaplacian witnessOutgoingField x +
        (1 ^ 2 : ℂ) * (1 + (0 : ℂ)) * witnessOutgoingField x
      = -(-(Elasticity.planarScalarLaplacian witnessOutgoingField x + witnessOutgoingField x)) *
          (Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ))) := by
        rw [hexp]; ring
    _ = _ := by ring

/-- **Concrete `k = 1 > 0` Non-Vacuity Witness for `HasRepairedDerivPDE`**:
exhibits an explicit `C^2` outgoing field `w₀`, unit direction `ŝ = (1, 0)`, and compactly
supported continuous perturbation `v₀` in `Metric.closedBall 0 1` solving
`HasRepairedDerivPDE 1 0 v₀ 0 (planeWave 1 ŝ) w₀` with nonzero sensor evaluation
`w₀ (sensorRingPt 0) ≠ 0`, jointly triggering `repairedForwardDerivPDE_unique_at_sensors`,
`not_hasLiteralDerivPDE_of_hasRepairedDerivPDE`, and
`literalDerivPDE_eq_neg_repairedDerivPDE_at_sensors`. -/
theorem exists_nonzero_repairedDerivPDE_witness :
    ∃ (sHat : EuclideanSpace ℝ (Fin 2)) (v₀ w₀ : EuclideanSpace ℝ (Fin 2) → ℂ),
      Function.support v₀ ⊆ Metric.closedBall 0 1 ∧
      Continuous v₀ ∧
      HasRepairedDerivPDE 1 0 v₀ 0 (planeWave 1 sHat) w₀ ∧
      w₀ (sensorRingPt 0) ≠ 0 ∧
      (∃ x, v₀ x * (0 + planeWave 1 sHat x) ≠ 0) ∧
      ¬ HasLiteralDerivPDE 1 0 v₀ 0 (planeWave 1 sHat) w₀ := by
  let sHat : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk 1 0
  let v₀ : EuclideanSpace ℝ (Fin 2) → ℂ := witnessPerturb sHat
  have hrep : HasRepairedDerivPDE 1 0 v₀ 0 (planeWave 1 sHat) witnessOutgoingField :=
    ⟨contDiff_witnessOutgoingField,
      fun x ↦ by simpa using witnessOutgoingField_pde sHat x,
      isOutgoingSommerfeld_witnessOutgoingField⟩
  have hsens : witnessOutgoingField (sensorRingPt 0) ≠ 0 := by
    rw [witnessOutgoingField_eq_ext (by rw [norm_sensorRingPt 0]; norm_num)]
    exact Elasticity.helmholtzFundSol_ne_zero one_pos fun h0 ↦ by
      have hn := norm_sensorRingPt 0; rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨x₀, hx₀⟩ := witnessPerturb_eq_nonzero_at_some sHat
  have hsrc : ∃ x, v₀ x * (0 + planeWave 1 sHat x) ≠ 0 :=
    ⟨x₀, mul_ne_zero hx₀ (by rw [zero_add, planeWave_apply]; exact Complex.exp_ne_zero _)⟩
  exact ⟨sHat, v₀, witnessOutgoingField, support_witnessPerturb_subset sHat,
    continuous_witnessPerturb sHat, hrep, hsens, hsrc,
    not_hasLiteralDerivPDE_of_hasRepairedDerivPDE one_ne_zero hrep hsrc⟩

private noncomputable def coordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) j)

private noncomputable def gaussHolCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  coordCLM 0 + Complex.I • coordCLM 1

private noncomputable def gaussEnv (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.exp (-(‖x‖ ^ 2)) : ℂ)

private noncomputable def gaussExpFamily (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  gaussEnv x * Complex.exp ((t : ℂ) * gaussHolCLM x)

private noncomputable def gaussFamilyU (sHat : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  gaussExpFamily t x - planeWave 1 sHat x

private noncomputable def gaussFamilyW (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  gaussEnv x * gaussHolCLM x

private lemma planarPartial_gaussEnv (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j gaussEnv x = -(2 : ℂ) * (x j : ℂ) * gaussEnv x := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).norm_sq).neg.exp
  change HasFDerivAt gaussEnv _ x at hc
  rw [hc.planarPartial j]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, neg_apply,
    two_smul, add_apply, innerSL_apply_apply, smul_eq_mul, id_eq, ContinuousLinearMap.id_apply,
    Pi.neg_apply, Elasticity.planarBasis_def]
  have hinn : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hinn]
  dsimp only [gaussEnv]
  push_cast
  ring

private lemma diff_gaussEnv (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ gaussEnv x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).norm_sq).neg.exp).differentiableAt

private lemma planarPartial_gaussHol (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j gaussHolCLM x = if j = 0 then 1 else Complex.I := by
  rw [gaussHolCLM.hasFDerivAt.planarPartial j]
  fin_cases j <;> simp [gaussHolCLM, coordCLM, Elasticity.planarBasis_apply]

private lemma contDiff_gaussEnv : ContDiff ℝ ∞ gaussEnv := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
  have hfn : gaussEnv = fun x ↦ (Real.exp (-((x 0) ^ 2 + (x 1) ^ 2)) : ℂ) := by
    ext x; simp [gaussEnv, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hfn]
  exact Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).neg))

private lemma contDiff_gaussExpFamily (t : ℝ) : ContDiff ℝ ∞ (gaussExpFamily t) :=
  contDiff_gaussEnv.mul (Complex.contDiff_exp.comp (contDiff_const.mul gaussHolCLM.contDiff))

private lemma planarPartial_gaussExpFamily (t : ℝ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (gaussExpFamily t) x =
      (-(2 : ℂ) * (x j : ℂ) + (t : ℂ) * (if j = 0 then 1 else Complex.I)) *
        gaussExpFamily t x := by
  have hd_exp : DifferentiableAt ℝ (fun y ↦ Complex.exp ((t : ℂ) * gaussHolCLM y)) x :=
    ((gaussHolCLM.hasFDerivAt (x := x)).const_mul (t : ℂ)).cexp.differentiableAt
  have he_part : Elasticity.planarPartial j (fun y ↦ Complex.exp ((t : ℂ) * gaussHolCLM y)) x =
      (t : ℂ) * (if j = 0 then 1 else Complex.I) * Complex.exp ((t : ℂ) * gaussHolCLM x) := by
    have hcexp := ((gaussHolCLM.hasFDerivAt (x := x)).const_mul (t : ℂ)).cexp
    rw [hcexp.planarPartial j]
    simp only [smul_apply, smul_eq_mul]
    have hbas : gaussHolCLM (Elasticity.planarBasis j) = if j = 0 then 1 else Complex.I := by
      fin_cases j <;> simp [gaussHolCLM, coordCLM, Elasticity.planarBasis_apply]
    rw [hbas]
    ring
  rw [show gaussExpFamily t = fun y ↦ gaussEnv y * Complex.exp ((t : ℂ) * gaussHolCLM y) from rfl,
    Elasticity.planarPartial_mul j (diff_gaussEnv x) hd_exp, planarPartial_gaussEnv, he_part]
  dsimp only [gaussExpFamily]
  ring

private lemma planarScalarLaplacian_gaussExpFamily (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (gaussExpFamily t) x =
      ((4 : ℂ) * (‖x‖ : ℂ) ^ 2 - 4 - 4 * (t : ℂ) * gaussHolCLM x) * gaussExpFamily t x := by
  have hpart (j : Fin 2) : Elasticity.planarPartial j (gaussExpFamily t) =
      fun y ↦ (-(2 : ℂ) * (y j : ℂ) + (t : ℂ) * (if j = 0 then 1 else Complex.I)) *
        gaussExpFamily t y :=
    funext (planarPartial_gaussExpFamily t j)
  have hd_u : DifferentiableAt ℝ (gaussExpFamily t) x :=
    (diff_gaussEnv x).mul
      ((gaussHolCLM.hasFDerivAt (x := x)).const_mul (t : ℂ)).cexp.differentiableAt
  have hsec (j : Fin 2) :
      Elasticity.planarPartial j (Elasticity.planarPartial j (gaussExpFamily t)) x =
      (-(2 : ℂ) + (-(2 : ℂ) * (x j : ℂ) + (t : ℂ) * (if j = 0 then 1 else Complex.I)) ^ 2) *
        gaussExpFamily t x := by
    have hfd := (((coordCLM j).hasFDerivAt (x := x)).const_mul (-(2 : ℂ))).add_const
      ((t : ℂ) * (if j = 0 then 1 else Complex.I))
    have hp_coord : Elasticity.planarPartial j (fun y ↦ -(2 : ℂ) * coordCLM j y +
        (t : ℂ) * (if j = 0 then 1 else Complex.I)) x = -(2 : ℂ) := by
      rw [hfd.planarPartial j]; simp [coordCLM, Elasticity.planarBasis_apply]
    change Elasticity.planarPartial j (Elasticity.planarPartial j (gaussExpFamily t)) x = _
    rw [hpart j, show (fun y ↦ (-(2 : ℂ) * (y j : ℂ) +
        (t : ℂ) * (if j = 0 then 1 else Complex.I)) * gaussExpFamily t y) =
        fun y ↦ (-(2 : ℂ) * coordCLM j y + (t : ℂ) * (if j = 0 then 1 else Complex.I)) *
          gaussExpFamily t y from rfl,
      Elasticity.planarPartial_mul j hfd.differentiableAt hd_u,
      planarPartial_gaussExpFamily, hp_coord]
    simp only [coordCLM, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      Complex.ofRealCLM_apply]
    ring
  rw [Elasticity.planarScalarLaplacian_def, hsec 0, hsec 1]
  have hnorm : (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
    have hr : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact_mod_cast hr
  rw [hnorm]
  simp only [gaussHolCLM, coordCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
    one_ne_zero, mul_one]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma planarScalarLaplacian_planeWave_eq (k : ℝ) (sHat : EuclideanSpace ℝ (Fin 2))
    (hs : ‖sHat‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (planeWave k sHat) x +
      ((k : ℂ) ^ 2) * planeWave k sHat x = 0 := by
  have hpart (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
      Elasticity.planarPartial j (planeWave k sHat) y =
        Complex.I * (k : ℂ) * (sHat j : ℂ) * planeWave k sHat y := by
    have hcexp := ((Complex.ofRealCLM.hasFDerivAt.comp y
      (innerSL ℝ sHat).hasFDerivAt).const_mul (Complex.I * (k : ℂ))).cexp
    change HasFDerivAt (planeWave k sHat) _ y at hcexp
    rw [hcexp.planarPartial j]
    simp only [smul_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, Elasticity.planarBasis_def]
    have hinn : ⟪sHat, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = sHat j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hinn, planeWave_apply]; ring
  have hsec (j : Fin 2) :
      Elasticity.planarPartial j (Elasticity.planarPartial j (planeWave k sHat)) x =
        -((k : ℂ) ^ 2 * (sHat j : ℂ) ^ 2) * planeWave k sHat x := by
    rw [show Elasticity.planarPartial j (planeWave k sHat) =
        fun y ↦ Complex.I * (k : ℂ) * (sHat j : ℂ) * planeWave k sHat y from funext (hpart j),
      Elasticity.planarPartial_const_mul, hpart j]
    ring_nf; rw [Complex.I_sq]; ring
  rw [Elasticity.planarScalarLaplacian_def, hsec 0, hsec 1]
  have hnorm : (sHat 0 : ℂ) ^ 2 + (sHat 1 : ℂ) ^ 2 = 1 := by
    have hr : sHat 0 ^ 2 + sHat 1 ^ 2 = 1 := by
      have h0 := EuclideanSpace.real_norm_sq_eq sHat
      rw [hs, one_pow, Fin.sum_univ_two] at h0; exact h0.symm
    exact_mod_cast hr
  calc -((k : ℂ) ^ 2 * (sHat 0 : ℂ) ^ 2) * planeWave k sHat x +
        -((k : ℂ) ^ 2 * (sHat 1 : ℂ) ^ 2) * planeWave k sHat x +
        (k : ℂ) ^ 2 * planeWave k sHat x
      = (k : ℂ) ^ 2 * (1 - ((sHat 0 : ℂ) ^ 2 + (sHat 1 : ℂ) ^ 2)) * planeWave k sHat x := by ring
    _ = 0 := by rw [hnorm, sub_self, mul_zero, zero_mul]

private lemma isOutgoingSommerfeld_gaussFamilyW : IsOutgoingSommerfeld 1 gaussFamilyW := by
  rw [isOutgoingSommerfeld_def]
  have hdecay : Tendsto (fun r : ℝ ↦ (Real.sqrt r * (1 + 2 * r ^ 2 + r)) * Real.exp (-(r ^ 2)))
      atTop (𝓝 0) := by
    have hpoly : ∀ᶠ r : ℝ in atTop,
        Real.sqrt r * (1 + 2 * r ^ 2 + r) * Real.exp (-(r ^ 2)) ≤ 4 * r ^ 3 * Real.exp (-r) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hsq : Real.sqrt r ≤ r := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hpoly_le : Real.sqrt r * (1 + 2 * r ^ 2 + r) ≤ 4 * r ^ 3 := by
        calc Real.sqrt r * (1 + 2 * r ^ 2 + r)
            ≤ r * (r ^ 2 + 2 * r ^ 2 + r ^ 2) := by gcongr <;> nlinarith
          _ = 4 * r ^ 3 := by ring
      exact mul_le_mul hpoly_le (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (by positivity)
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 4
    rw [mul_zero] at ht
    have hnn : ∀ᶠ r : ℝ in atTop,
        0 ≤ Real.sqrt r * (1 + 2 * r ^ 2 + r) * Real.exp (-(r ^ 2)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _; positivity
    exact squeeze_zero' hnn hpoly (by simpa [mul_assoc] using ht)
  have hcomp : Tendsto
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt ‖x‖ * (1 + 2 * ‖x‖ ^ 2 + ‖x‖) * Real.exp (-(‖x‖ ^ 2)))
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
    hdecay.comp tendsto_norm_cocompact_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hcomp
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).norm_sq).neg.exp
  have hw_fd := hc.mul gaussHolCLM.hasFDerivAt
  have hdr : Elasticity.radialDerivScalar gaussFamilyW x =
      ((1 - 2 * ‖x‖ ^ 2 : ℝ) : ℂ) * Real.exp (-(‖x‖ ^ 2)) * (gaussHolCLM x / (‖x‖ : ℂ)) := by
    rw [Elasticity.radialDerivScalar_of_ne_zero _ hx_ne]
    change (fderiv ℝ (fun y ↦ gaussEnv y * gaussHolCLM y) x) (‖x‖⁻¹ • x) = _
    change HasFDerivAt (fun y ↦ gaussEnv y * gaussHolCLM y) _ x at hw_fd
    rw [hw_fd.fderiv]
    simp only [add_apply, smul_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, neg_apply, two_smul, innerSL_apply_apply, smul_eq_mul, id_eq,
      ContinuousLinearMap.id_apply, Pi.neg_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hLx : gaussHolCLM (‖x‖⁻¹ • x) = gaussHolCLM x / (‖x‖ : ℂ) := by
      simp [gaussHolCLM, coordCLM, div_eq_inv_mul]; ring
    rw [hLx]
    have hxn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    push_cast
    field_simp [hxn]
    ring
  have hhol_norm : ‖gaussHolCLM x‖ = ‖x‖ := by
    have hcx : gaussHolCLM x = ⟨x 0, x 1⟩ := by
      apply Complex.ext <;> simp [gaussHolCLM, coordCLM]
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hcx, Complex.norm_eq_sqrt_sq_add_sq]; simp only
    rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
  have hnorm_dr : ‖Elasticity.radialDerivScalar gaussFamilyW x‖ ≤
      (1 + 2 * ‖x‖ ^ 2) * Real.exp (-(‖x‖ ^ 2)) := by
    rw [hdr, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_div, hhol_norm, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      div_self hx_pos.ne', mul_one]
    have habs : |1 - 2 * ‖x‖ ^ 2| ≤ 1 + 2 * ‖x‖ ^ 2 := by
      calc |1 - 2 * ‖x‖ ^ 2| ≤ |1| + |2 * ‖x‖ ^ 2| := abs_sub _ _
        _ = 1 + 2 * ‖x‖ ^ 2 := by rw [abs_one, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
  have hnorm_w : ‖gaussFamilyW x‖ = ‖x‖ * Real.exp (-(‖x‖ ^ 2)) := by
    dsimp only [gaussFamilyW, gaussEnv]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hhol_norm, mul_comm]
  have htri : ‖Elasticity.radialDerivScalar gaussFamilyW x -
      Complex.I * ((1 : ℝ) : ℂ) * gaussFamilyW x‖ ≤
      (1 + 2 * ‖x‖ ^ 2 + ‖x‖) * Real.exp (-(‖x‖ ^ 2)) := by
    calc ‖Elasticity.radialDerivScalar gaussFamilyW x - Complex.I * ((1 : ℝ) : ℂ) * gaussFamilyW x‖
        ≤ ‖Elasticity.radialDerivScalar gaussFamilyW x‖ +
            ‖Complex.I * ((1 : ℝ) : ℂ) * gaussFamilyW x‖ := norm_sub_le _ _
      _ = ‖Elasticity.radialDerivScalar gaussFamilyW x‖ + ‖gaussFamilyW x‖ := by
            simp [Complex.norm_I]
      _ ≤ (1 + 2 * ‖x‖ ^ 2) * Real.exp (-(‖x‖ ^ 2)) + ‖x‖ * Real.exp (-(‖x‖ ^ 2)) := by
            linarith [hnorm_dr, hnorm_w]
      _ = (1 + 2 * ‖x‖ ^ 2 + ‖x‖) * Real.exp (-(‖x‖ ^ 2)) := by ring
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg ‖x‖)

/-- **Concrete `t`-Differentiable Forward Family Witness (`thm:derivative`)**:
exhibits an explicit `t`-parameterized family `uFamily t x`, background potential `q₀`, and
direction `v₀` solving `(Δ + k^2(1 + q₀ + t v₀)) uFamily t = -k^2 (q₀ + t v₀) u_inc` near `t = 0`
at `k = 1`, verifying every hypothesis of `hasRepairedDerivPDE_of_differentiable_family` and
`frechet_sensor_eval_eq_repairedDeriv` with nonzero sensor derivative
`(J_ℱ[q₀] v₀)_0 = dF 0 = w₀ (sensorRingPt 0) ≠ 0`. -/
theorem exists_differentiable_forward_family_witness :
    ∃ (sHat : EuclideanSpace ℝ (Fin 2))
      (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (v₀ w₀ : EuclideanSpace ℝ (Fin 2) → ℂ)
      (uFamily : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
      (F : ℝ → EuclideanSpace ℂ (Fin 100))
      (dF : EuclideanSpace ℂ (Fin 100)),
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
        Elasticity.planarScalarLaplacian (uFamily t) x +
          ((1 : ℝ) ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (t : ℂ) * v₀ x)) * uFamily t x =
        -((1 : ℝ) ^ 2 : ℂ) * ((q₀ x : ℂ) + (t : ℂ) * v₀ x) * planeWave 1 sHat x) ∧
      ContDiff ℝ 2 w₀ ∧
      IsOutgoingSommerfeld 1 w₀ ∧
      (∀ x, HasDerivAt (fun t : ℝ ↦ uFamily t x) (w₀ x) 0) ∧
      (∀ x, HasDerivAt (fun t : ℝ ↦ Elasticity.planarScalarLaplacian (uFamily t) x)
        (Elasticity.planarScalarLaplacian w₀ x) 0) ∧
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : Fin 100, F t j = uFamily t (sensorRingPt j)) ∧
      HasDerivAt F dF 0 ∧
      HasRepairedDerivPDE 1 q₀ v₀ (uFamily 0) (planeWave 1 sHat) w₀ ∧
      (∀ j : Fin 100, dF j = w₀ (sensorRingPt j)) ∧
      dF 0 ≠ 0 := by
  let sHat : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk 1 0
  have hs_norm : ‖sHat‖ = 1 := by
    have hsq : ‖sHat‖ ^ 2 = 1 ^ 2 := by
      dsimp only [sHat]; rw [Elasticity.norm_sq_planarRealVecMk]; norm_num
    nlinarith [norm_nonneg sHat]
  let uFamily := gaussFamilyU sHat
  let w₀ := gaussFamilyW
  let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 3 - 4 * ‖x‖ ^ 2
  let v₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ 4 * gaussHolCLM x
  have hpw_cd : ContDiff ℝ 2 (planeWave 1 sHat) := by
    have hlin : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.I * (1 : ℂ) * (⟪sHat, y⟫_ℝ : ℂ) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ sHat).contDiff)
    exact (Complex.contDiff_exp.comp hlin).of_le (by norm_num)
  have hpde : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarScalarLaplacian (uFamily t) x +
        ((1 : ℝ) ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (t : ℂ) * v₀ x)) * uFamily t x =
      -((1 : ℝ) ^ 2 : ℂ) * ((q₀ x : ℂ) + (t : ℂ) * v₀ x) * planeWave 1 sHat x := by
    refine Eventually.of_forall fun t x ↦ ?_
    have hsub :=
      planarScalarLaplacian_sub ((contDiff_gaussExpFamily t).of_le (by norm_num)) hpw_cd x
    have hE := planarScalarLaplacian_gaussExpFamily t x
    have hP := planarScalarLaplacian_planeWave_eq 1 sHat hs_norm x
    change Elasticity.planarScalarLaplacian (uFamily t) x = _ at hsub
    rw [hsub, hE]
    dsimp only [uFamily, gaussFamilyU, q₀, v₀]
    simp only [Complex.ofReal_one, one_pow, one_mul] at hP ⊢
    push_cast
    linear_combination -hP
  have hw_cd : ContDiff ℝ 2 w₀ := (contDiff_gaussEnv.mul gaussHolCLM.contDiff).of_le (by norm_num)
  have hw_rad : IsOutgoingSommerfeld 1 w₀ := isOutgoingSommerfeld_gaussFamilyW
  have hu_deriv : ∀ x, HasDerivAt (fun t : ℝ ↦ uFamily t x) (w₀ x) 0 := fun x ↦ by
    have hc := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (gaussHolCLM x)).cexp
    simpa [uFamily, gaussFamilyU, gaussExpFamily, w₀, gaussFamilyW] using
      ((hc.const_mul (gaussEnv x)).sub_const (planeWave 1 sHat x))
  have hlap_deriv : ∀ x, HasDerivAt (fun t : ℝ ↦ Elasticity.planarScalarLaplacian (uFamily t) x)
      (Elasticity.planarScalarLaplacian w₀ x) 0 := by
    intro x
    have hlap_u : ∀ t : ℝ, Elasticity.planarScalarLaplacian (uFamily t) x =
        ((4 : ℂ) * (‖x‖ : ℂ) ^ 2 - 4 - 4 * (t : ℂ) * gaussHolCLM x) * gaussExpFamily t x -
          Elasticity.planarScalarLaplacian (planeWave 1 sHat) x := fun t ↦ by
      rw [show uFamily t = fun y ↦ gaussExpFamily t y - planeWave 1 sHat y from rfl,
        planarScalarLaplacian_sub ((contDiff_gaussExpFamily t).of_le (by norm_num)) hpw_cd x,
        planarScalarLaplacian_gaussExpFamily t x]
    have hlap_w : Elasticity.planarScalarLaplacian w₀ x =
        ((4 : ℂ) * (‖x‖ : ℂ) ^ 2 - 8) * w₀ x := by
      have hd_env (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
          Elasticity.planarPartial j w₀ y =
            (-(2 : ℂ) * (y j : ℂ) * gaussHolCLM y + (if j = 0 then 1 else Complex.I)) *
              gaussEnv y := by
        rw [show w₀ = fun z ↦ gaussEnv z * gaussHolCLM z from rfl,
          Elasticity.planarPartial_mul j (diff_gaussEnv y) gaussHolCLM.differentiableAt,
          planarPartial_gaussEnv, planarPartial_gaussHol]
        ring
      have hsec (j : Fin 2) :
          Elasticity.planarPartial j (Elasticity.planarPartial j w₀) x =
            ((-(2 : ℂ) * (x j : ℂ) * gaussHolCLM x + (if j = 0 then 1 else Complex.I)) *
              (-(2 : ℂ) * (x j : ℂ)) +
              (-(2 : ℂ) * gaussHolCLM x +
                -(2 : ℂ) * (x j : ℂ) * (if j = 0 then 1 else Complex.I))) * gaussEnv x := by
        have hfd := (((coordCLM j).hasFDerivAt (x := x)).const_mul (-(2 : ℂ))).mul
          gaussHolCLM.hasFDerivAt |>.add_const (if j = 0 then (1 : ℂ) else Complex.I)
        change HasFDerivAt (fun y ↦ -(2 : ℂ) * coordCLM j y * gaussHolCLM y +
          (if j = 0 then (1 : ℂ) else Complex.I)) _ x at hfd
        have hp1 : Elasticity.planarPartial j
            (fun y ↦ -(2 : ℂ) * coordCLM j y * gaussHolCLM y +
              (if j = 0 then 1 else Complex.I)) x =
            -(2 : ℂ) * gaussHolCLM x +
              -(2 : ℂ) * (x j : ℂ) * (if j = 0 then 1 else Complex.I) := by
          rw [hfd.planarPartial j]
          fin_cases j <;> simp [coordCLM, gaussHolCLM, Elasticity.planarBasis_apply] <;> ring
        rw [show Elasticity.planarPartial j w₀ = fun y ↦
            (-(2 : ℂ) * coordCLM j y * gaussHolCLM y + (if j = 0 then 1 else Complex.I)) *
              gaussEnv y from funext (hd_env j),
          Elasticity.planarPartial_mul j hfd.differentiableAt (diff_gaussEnv x),
          planarPartial_gaussEnv, hp1]
        simp only [coordCLM, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          Complex.ofRealCLM_apply]
        ring
      rw [Elasticity.planarScalarLaplacian_def, hsec 0, hsec 1]
      have hnorm : (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
        have hr : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact_mod_cast hr
      rw [hnorm]
      simp only [w₀, gaussFamilyW, gaussHolCLM, coordCLM, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    have hcoeff : HasDerivAt
        (fun t : ℝ ↦ (4 : ℂ) * (‖x‖ : ℂ) ^ 2 - 4 - 4 * (t : ℂ) * gaussHolCLM x)
        (-4 * gaussHolCLM x) 0 := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (4 : ℂ)).mul_const
        (gaussHolCLM x)).const_sub ((4 : ℂ) * (‖x‖ : ℂ) ^ 2 - 4)
    have hE : HasDerivAt (fun t : ℝ ↦ gaussExpFamily t x) (w₀ x) 0 := by
      simpa [uFamily, gaussFamilyU] using (hu_deriv x).add_const (planeWave 1 sHat x)
    have hprod := (hcoeff.mul hE).sub_const (Elasticity.planarScalarLaplacian (planeWave 1 sHat) x)
    change HasDerivAt (fun t : ℝ ↦
      ((4 : ℂ) * (‖x‖ : ℂ) ^ 2 - 4 - 4 * (t : ℂ) * gaussHolCLM x) * gaussExpFamily t x -
        Elasticity.planarScalarLaplacian (planeWave 1 sHat) x) _ 0 at hprod
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall hlap_u)).congr_deriv ?_
    rw [hlap_w]
    dsimp only [gaussExpFamily, w₀, gaussFamilyW]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  let F : ℝ → EuclideanSpace ℂ (Fin 100) := fun t ↦
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 100 ↦ ℂ)).symm fun j ↦ uFamily t (sensorRingPt j)
  let dF : EuclideanSpace ℂ (Fin 100) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 100 ↦ ℂ)).symm fun j ↦ w₀ (sensorRingPt j)
  have hF_eval : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : Fin 100, F t j = uFamily t (sensorRingPt j) :=
    Eventually.of_forall fun _ _ ↦ rfl
  have hF_deriv : HasDerivAt F dF 0 := by
    let e : (Fin 100 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 100) :=
      ((PiLp.continuousLinearEquiv 2 ℂ
        (fun _ : Fin 100 ↦ ℂ)).symm.toContinuousLinearMap).restrictScalars ℝ
    exact e.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun j ↦ hu_deriv (sensorRingPt j))
  have hrep := hasRepairedDerivPDE_of_differentiable_family uFamily w₀ hpde hw_cd hw_rad
    hu_deriv hlap_deriv
  have hsens := frechet_sensor_eval_eq_repairedDeriv uFamily w₀ F dF hF_eval hF_deriv hu_deriv
  have hdF0 : dF 0 ≠ 0 := by
    rw [hsens 0]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') fun h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp [gaussHolCLM, coordCLM] at him
  exact ⟨sHat, q₀, v₀, w₀, uFamily, F, dF, hpde, hw_cd, hw_rad, hu_deriv, hlap_deriv,
    hF_eval, hF_deriv, hrep, hsens, hdF0⟩

private noncomputable def witnessBumpC (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (bumpCutoff x : ℂ)

private lemma contDiff_witnessBumpC : ContDiff ℝ 2 witnessBumpC :=
  (Complex.ofRealCLM.contDiff.comp (bumpCutoff.contDiff (n := (2 : ℕ)))).of_le (by simp)

private noncomputable def witnessBumpBCF : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup witnessBumpC contDiff_witnessBumpC.continuous 1
    (fun x ↦ by
      rw [witnessBumpC, Complex.norm_real, Real.norm_of_nonneg (bumpCutoff.nonneg' x)]
      exact bumpCutoff.le_one)

private noncomputable def witnessSourceBumpFn (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(Elasticity.planarScalarLaplacian witnessBumpC x + witnessBumpC x)

private lemma witnessSourceBumpFn_eq_zero_of_one_lt {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 < ‖x‖) :
    witnessSourceBumpFn x = 0 := by
  have hev : witnessBumpC =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    simp [witnessBumpC, bumpCutoff_eq_zero_of_one_le hy.le]
  have hlap : Elasticity.planarScalarLaplacian witnessBumpC x = 0 := by
    rw [planarScalarLaplacian_congr_nhds hev, planarScalarLaplacian_const]
  simp [witnessSourceBumpFn, hlap, witnessBumpC, bumpCutoff_eq_zero_of_one_le hx.le]

private lemma continuous_witnessSourceBumpFn : Continuous witnessSourceBumpFn :=
  ((continuous_planarScalarLaplacian contDiff_witnessBumpC).add
    contDiff_witnessBumpC.continuous).neg

private lemma norm_witnessSourceBumpFn_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ‖witnessSourceBumpFn x‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).bddAbove_image
    continuous_witnessSourceBumpFn.norm.continuousOn
  refine ⟨max 0 M, le_max_left 0 M, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact le_trans (hM ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩)
      (le_max_right 0 M)
  · push Not at hx
    rw [witnessSourceBumpFn_eq_zero_of_one_lt hx, norm_zero]
    exact le_max_left 0 M

private noncomputable def witnessSourceBumpBCF : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup witnessSourceBumpFn continuous_witnessSourceBumpFn
    norm_witnessSourceBumpFn_bdd.choose norm_witnessSourceBumpFn_bdd.choose_spec.2

private lemma witnessSourceBumpBCF_at_zero : witnessSourceBumpBCF 0 = -1 := by
  change witnessSourceBumpFn 0 = -1
  have hev : witnessBumpC =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    filter_upwards [bumpCutoff.eventuallyEq_one_of_mem_ball
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    simp [witnessBumpC, hz]
  have hlap : Elasticity.planarScalarLaplacian witnessBumpC 0 = 0 := by
    rw [planarScalarLaplacian_congr_nhds hev, planarScalarLaplacian_const]
  have h01 : bumpCutoff 0 = 1 := bumpCutoff.one_of_mem_closedBall (by simp [bumpCutoff])
  simp [witnessSourceBumpFn, hlap, witnessBumpC, h01]

/-- **Concrete `k = 1 > 0` Lippmann–Schwinger `hasRepairedForwardDerivPDE` Witness**:
exhibits an explicit compactly supported source submodule `S` on `ℝ^2 →ᵇ ℂ` and bounded operator
`𝒢` satisfying every hypothesis of `hasRepairedForwardDerivPDE` at `k = 1 > 0`, `q₀ = 0`,
`uInc = 1`, `v = witnessSourceBumpBCF`, producing a nonzero outgoing `C^2` solution
`wBump = witnessBumpBCF` (`wBump 0 = 1`) solving `HasRepairedDerivPDE 1 0 witnessSourceBumpBCF 0 1
witnessBumpBCF`. -/
theorem exists_lippmannSchwinger_repairedDeriv_witness :
    ∃ (S : Submodule ℂ (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))
      (𝒢 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))
      (uInc v : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ),
      (∀ f ∈ S, ContDiff ℝ 2 (𝒢 f)) ∧
      (∀ f ∈ S, IsOutgoingSommerfeld 1 (𝒢 f)) ∧
      (∀ f ∈ S, ∀ x, Elasticity.planarScalarLaplacian (𝒢 f) x + ((1 : ℝ) ^ 2 : ℂ) * (𝒢 f) x =
        -((1 : ℝ) ^ 2 : ℂ) * f x) ∧
      IsUnit (1 - 𝒢.comp (bcfMulPotentialCLM (0 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))) ∧
      (bcfMulPotentialCLM (0 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)
          (lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc 0 v) +
        bcfMulPotentialCLM v
          (lippmannSchwingerField 𝒢 bcfMulPotentialCLM uInc 0 + uInc) ∈ S) ∧
      HasRepairedDerivPDE 1 (0 : EuclideanSpace ℝ (Fin 2) → ℝ) v
        ⇑(lippmannSchwingerField 𝒢 bcfMulPotentialCLM uInc 0)
        uInc
        ⇑(lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc 0 v) ∧
      lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc 0 v 0 = 1 := by
  let S : Submodule ℂ (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
    Submodule.span ℂ ({witnessSourceBumpBCF} : Set (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))
  let 𝒢 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
    (-BoundedContinuousFunction.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin 2))).smulRight
      witnessBumpBCF
  have h𝒢_apply (f : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
      𝒢 f x = (-f 0) * witnessBumpBCF x := by simp [𝒢, smul_eq_mul]
  have h𝒢_smul (c : ℂ) : 𝒢 (c • witnessSourceBumpBCF) = c • witnessBumpBCF := by
    ext x
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h𝒢_apply,
      witnessSourceBumpBCF_at_zero]
    simp [smul_eq_mul]
  have hcd : ∀ f ∈ S, ContDiff ℝ 2 (𝒢 f) := fun f hf ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [h𝒢_smul]; exact contDiff_const.mul contDiff_witnessBumpC
  have hrad : ∀ f ∈ S, IsOutgoingSommerfeld 1 (𝒢 f) := fun f hf ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [h𝒢_smul]
    exact isOutgoingSommerfeld_of_support_subset_closedBall_one fun x hx ↦ by
      simp [witnessBumpBCF, witnessBumpC, bumpCutoff_eq_zero_of_one_le hx.le]
  have hpde : ∀ f ∈ S, ∀ x, Elasticity.planarScalarLaplacian (𝒢 f) x +
      ((1 : ℝ) ^ 2 : ℂ) * (𝒢 f) x = -((1 : ℝ) ^ 2 : ℂ) * f x := fun f hf x ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [h𝒢_smul]
    have hlap : Elasticity.planarScalarLaplacian (fun y ↦ (c • witnessBumpBCF) y) x =
        c * Elasticity.planarScalarLaplacian witnessBumpC x := by
      have hp (j : Fin 2) : Elasticity.planarPartial j (fun y ↦ (c • witnessBumpBCF) y) =
          fun y ↦ c * Elasticity.planarPartial j witnessBumpC y :=
        funext fun y ↦ Elasticity.planarPartial_const_mul j c _ y
      rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1, Elasticity.planarPartial_const_mul,
        Elasticity.planarPartial_const_mul, Elasticity.planarScalarLaplacian_def]
      ring
    change Elasticity.planarScalarLaplacian (fun y ↦ (c • witnessBumpBCF) y) x +
        ((1 : ℝ) ^ 2 : ℂ) * (c * witnessBumpC x) = -((1 : ℝ) ^ 2 : ℂ) * (c * witnessSourceBumpFn x)
    rw [hlap]; dsimp only [witnessSourceBumpFn]; norm_num; ring
  have hunit : IsUnit (1 - 𝒢.comp (bcfMulPotentialCLM (0 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))) := by
    rw [map_zero, ContinuousLinearMap.comp_zero, sub_zero]; exact isUnit_one
  have hu0 : lippmannSchwingerField 𝒢 bcfMulPotentialCLM (1 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) 0 =
      0 := by
    rw [lippmannSchwingerField_apply, map_zero, zero_apply, map_zero,
      ContinuousLinearMap.comp_zero, sub_zero, Ring.inverse_one, one_apply_eq_self]
  have hmul1 : bcfMulPotentialCLM witnessSourceBumpBCF (1 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) =
      witnessSourceBumpBCF := by ext x; simp
  have hmem : bcfMulPotentialCLM (0 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)
        (lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM 1 0 witnessSourceBumpBCF) +
      bcfMulPotentialCLM witnessSourceBumpBCF
        (lippmannSchwingerField 𝒢 bcfMulPotentialCLM 1 0 + 1) ∈ S := by
    rw [map_zero, zero_apply, zero_add, hu0, zero_add, hmul1]
    exact Submodule.subset_span (Set.mem_singleton witnessSourceBumpBCF)
  have hrep := hasRepairedForwardDerivPDE S 𝒢 hcd hrad hpde 1
    (fun _ ↦ Complex.ofReal_zero.symm) hunit witnessSourceBumpBCF hmem
  have h01 : lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM
      (1 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) 0 witnessSourceBumpBCF 0 = 1 := by
    rw [lippmannSchwingerDerivCLM_apply, hu0, zero_add, hmul1]
    have hinv1 :
        Ring.inverse (1 - 𝒢.comp (bcfMulPotentialCLM (0 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))) =
        (1 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)) := by
      rw [map_zero, ContinuousLinearMap.comp_zero, sub_zero, Ring.inverse_one]
    rw [hinv1, one_apply_eq_self, h𝒢_apply, witnessSourceBumpBCF_at_zero]
    have hw0 : bumpCutoff 0 = 1 := bumpCutoff.one_of_mem_closedBall (by simp [bumpCutoff])
    change (- -1) * witnessBumpC 0 = 1
    simp [witnessBumpC, hw0]
  exact ⟨S, 𝒢, 1, witnessSourceBumpBCF, hcd, hrad, hpde, hunit, hmem, hrep, h01⟩

private lemma norm_hankelH1Int_witnessOutgoingField_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ‖witnessOutgoingField x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).bddAbove_image
    contDiff_witnessOutgoingField.continuous.norm.continuousOn
  refine ⟨max (max 0 M) (C₀ / 4), le_trans (le_max_left 0 M) (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact le_trans (hM ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩)
      (le_trans (le_max_right 0 M) (le_max_left _ _))
  · push Not at hx
    rw [witnessOutgoingField_eq_ext hx.le, Elasticity.helmholtzFundSol_def]
    simp only [sub_zero, one_mul, norm_mul]
    have hi : ‖Complex.I / 4‖ = 1 / 4 := by norm_num
    have hrpow : ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_zero ‖x‖]; exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    rw [hi]
    calc (1 / 4 : ℝ) * ‖Complex.hankelH1Int 0 ‖x‖‖
        ≤ (1 / 4 : ℝ) * (C₀ * ‖x‖ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hH ‖x‖ hx.le) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (C₀ * 1) := by gcongr
      _ = C₀ / 4 := by ring
      _ ≤ max (max 0 M) (C₀ / 4) := le_max_right _ _

private noncomputable def witnessOutgoingFieldBCF : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup witnessOutgoingField
    contDiff_witnessOutgoingField.continuous norm_hankelH1Int_witnessOutgoingField_bdd.choose
    norm_hankelH1Int_witnessOutgoingField_bdd.choose_spec.2

/-- **End-to-End Inverse Scattering Composition, Sensor-Adjoint Reciprocity, and Gauss–Newton
Strict Descent Witness (`γ = 5`, `k = 1 > 0`)**:
combines `discreteSineTransformBCF 5`, `hasFDerivAt_forwardComposeSineTransform`,
`sensorRingEvalCLM`, `IsGaussNewtonStep`, strict descent of `inverseScatteringObjective`, and
point-source sensor adjoint Green reciprocity
`repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE`
with nonzero pairing `∑ j, w₀ (sensorRingPt j) * star (fUnit j) ≠ 0`. -/
theorem exists_joint_inverse_scattering_gauss_newton_witness :
    ∃ (𝒢 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))
      (F : (sineModeSet 5 → ℝ) → EuclideanSpace ℂ (Fin 100))
      (J : (sineModeSet 5 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100))
      (yStar : EuclideanSpace ℂ (Fin 100))
      (θ₀ δ : sineModeSet 5 → ℝ)
      (sHat : EuclideanSpace ℝ (Fin 2))
      (v₀ w₀ wAdj : EuclideanSpace ℝ (Fin 2) → ℂ)
      (fUnit : Fin 100 → ℂ),
      IsUnit (1 - 𝒢.comp (bcfMulPotentialCLM (discreteSineTransformBCF 5 θ₀))) ∧
      F = (fun θ ↦ sensorRingEvalCLM
        (lippmannSchwingerField 𝒢 bcfMulPotentialCLM 1 (discreteSineTransformBCF 5 θ))) ∧
      HasFDerivAt F J θ₀ ∧
      IsGaussNewtonStep J (F θ₀ - yStar) δ ∧
      J δ ≠ 0 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        inverseScatteringObjective F yStar (θ₀ + t • δ) <
          inverseScatteringObjective F yStar θ₀) ∧
      HasRepairedDerivPDE 1 0 v₀ 0 (planeWave 1 sHat) w₀ ∧
      HasRepairedSensorAdjointPDE 1 0 fUnit wAdj ∧
      ∑ j : Fin 100, w₀ (sensorRingPt j) * star (fUnit j) ≠ 0 ∧
      ∑ j : Fin 100, w₀ (sensorRingPt j) * star (fUnit j) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          v₀ x * star (wAdj x * star (0 + planeWave 1 sHat x)) := by
  let mode₁₁ : sineModeSet 5 := ⟨(1, 1), by simp [mem_sineModeSet_iff]; norm_num⟩
  let 𝒢 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
    (BoundedContinuousFunction.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin 2))).smulRight
      witnessOutgoingFieldBCF
  let F : (sineModeSet 5 → ℝ) → EuclideanSpace ℂ (Fin 100) := fun θ ↦
    sensorRingEvalCLM
      (lippmannSchwingerField 𝒢 bcfMulPotentialCLM 1 (discreteSineTransformBCF 5 θ))
  let θ₀ : sineModeSet 5 → ℝ := 0
  let δ : sineModeSet 5 → ℝ := Pi.single mode₁₁ 1
  have hunit : IsUnit (1 - 𝒢.comp (bcfMulPotentialCLM (discreteSineTransformBCF 5 θ₀))) := by
    simp only [θ₀, map_zero, ContinuousLinearMap.comp_zero, sub_zero]; exact isUnit_one
  let J : (sineModeSet 5 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100) :=
    (sensorRingEvalCLM.restrictScalars ℝ).comp
      (((lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM 1
        (discreteSineTransformBCF 5 θ₀)).restrictScalars ℝ).comp (discreteSineTransformBCF 5))
  have hF : HasFDerivAt F J θ₀ :=
    hasFDerivAt_forwardComposeSineTransform 𝒢 bcfMulPotentialCLM 1 sensorRingEvalCLM 5
      (discreteSineTransformBCF 5) hunit
  have hBδ : discreteSineTransformBCF 5 δ 0 = 1 := by
    rw [discreteSineTransformBCF_apply, discreteSineTransform_def]
    have hsum : ∑ p : sineModeSet 5, δ p * sineBasisFn p.1.1 p.1.2 0 =
        δ mode₁₁ * sineBasisFn mode₁₁.1.1 mode₁₁.1.2 0 :=
      Finset.sum_eq_single mode₁₁ (fun p _ hp ↦ by simp [δ, Pi.single_eq_of_ne hp])
        (fun h ↦ absurd (Finset.mem_univ mode₁₁) h)
    rw [hsum]
    have hδ1 : δ mode₁₁ = 1 := by simp [δ]
    have hsin : sineBasisFn 1 1 0 = 1 := by simp [Real.sin_neg]
    rw [hδ1, one_mul]
    change ((sineBasisFn 1 1 0 : ℝ) : ℂ) = 1
    rw [hsin, Complex.ofReal_one]
  have hJδ : J δ ≠ 0 := by
    intro h0
    have h0j := congrArg (fun v : EuclideanSpace ℂ (Fin 100) ↦ v 0) h0
    have hu0 : lippmannSchwingerField 𝒢 bcfMulPotentialCLM
        (1 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) (discreteSineTransformBCF 5 θ₀) = 0 := by
      simp only [θ₀, map_zero, lippmannSchwingerField_apply, zero_apply,
        ContinuousLinearMap.comp_zero, sub_zero, Ring.inverse_one]
    have hinv1 : Ring.inverse (1 - 𝒢.comp (bcfMulPotentialCLM (discreteSineTransformBCF 5 θ₀))) =
        (1 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)) := by
      simp only [θ₀, map_zero, ContinuousLinearMap.comp_zero, sub_zero, Ring.inverse_one]
    have hJ0 : J δ 0 = witnessOutgoingField (sensorRingPt 0) := by
      dsimp only [J]
      change sensorRingEvalCLM (lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM 1
        (discreteSineTransformBCF 5 θ₀) (discreteSineTransformBCF 5 δ)) 0 =
        witnessOutgoingField (sensorRingPt 0)
      rw [sensorRingEvalCLM_apply, lippmannSchwingerDerivCLM_apply, hinv1, one_apply_eq_self, hu0,
        zero_add]
      have hmul1 : bcfMulPotentialCLM (discreteSineTransformBCF 5 δ)
          (1 : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) = discreteSineTransformBCF 5 δ := by ext x; simp
      rw [hmul1]
      simp [𝒢, hBδ, witnessOutgoingFieldBCF]
    rw [hJ0, PiLp.zero_apply] at h0j
    rw [witnessOutgoingField_eq_ext (by rw [norm_sensorRingPt 0]; norm_num)] at h0j
    exact Elasticity.helmholtzFundSol_ne_zero one_pos (fun hpt ↦ by
      have hn := norm_sensorRingPt 0; rw [hpt, norm_zero] at hn; norm_num at hn) h0j
  let yStar : EuclideanSpace ℂ (Fin 100) := J δ
  have hF0 : F θ₀ = 0 := by dsimp only [F, θ₀]; simp [lippmannSchwingerField_apply]
  have hgn : IsGaussNewtonStep J (F θ₀ - yStar) δ := fun η ↦ by
    rw [hF0, zero_sub]; dsimp only [yStar]; rw [inner_neg_left, Complex.neg_re, neg_neg]
  have hdesc := strict_descent_of_isGaussNewtonStep hF hgn hJδ
  let sHat : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk 1 0
  let v₀ : EuclideanSpace ℝ (Fin 2) → ℂ := witnessPerturb sHat
  let fUnit : Fin 100 → ℂ := fun j ↦ if j = 0 then 1 else 0
  let wAdj : EuclideanSpace ℝ (Fin 2) → ℂ := sensorAdjointField 1 fUnit
  have hrep : HasRepairedDerivPDE 1 0 v₀ 0 (planeWave 1 sHat) witnessOutgoingField :=
    ⟨contDiff_witnessOutgoingField, fun x ↦ by simpa using witnessOutgoingField_pde sHat x,
      isOutgoingSommerfeld_witnessOutgoingField⟩
  have hadj : HasRepairedSensorAdjointPDE 1 0 fUnit wAdj := hasRepairedSensorAdjointPDE_zero 1 fUnit
  have hsum_eq : ∑ j : Fin 100, witnessOutgoingField (sensorRingPt j) * star (fUnit j) =
      witnessOutgoingField (sensorRingPt 0) := by
    have hf_eq : ∀ j : Fin 100, witnessOutgoingField (sensorRingPt j) * star (fUnit j) =
        if j = 0 then witnessOutgoingField (sensorRingPt 0) else 0 := fun j ↦ by
      by_cases hj : j = 0 <;> simp [fUnit, hj]
    simp_rw [hf_eq]; simp
  have hsum_ne : ∑ j : Fin 100, witnessOutgoingField (sensorRingPt j) * star (fUnit j) ≠ 0 := by
    rw [hsum_eq, witnessOutgoingField_eq_ext (by rw [norm_sensorRingPt 0]; norm_num)]
    exact Elasticity.helmholtzFundSol_ne_zero one_pos fun hpt ↦ by
      have hn := norm_sensorRingPt 0; rw [hpt, norm_zero] at hn; norm_num at hn
  have hcont_pw : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ) + planeWave 1 sHat x :=
    continuous_const.add (Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  have hpair := repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE
    one_pos (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by simp)
    (support_witnessPerturb_subset sHat) integrableOn_zero
    (((continuous_witnessPerturb sHat).mul hcont_pw).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1))
    hrep hadj
  exact ⟨𝒢, F, J, yStar, θ₀, δ, sHat, v₀, witnessOutgoingField, wAdj, fUnit,
    hunit, rfl, hF, hgn, hJδ, hdesc, hrep, hadj, hsum_ne, hpair⟩

/-- **Concrete `k = 1 > 0` Non-Vacuity Witness for `HasRepairedAdjointPDE` and
`repairedAdjoint_reciprocity_pairing`**: exhibits an explicit nonzero compactly supported
continuous potential `q₀` (`q₀ 0 = 1`), direction `ŝ = (1, 0)`, forward/adjoint sources `v₀, f₀`
supported in `Metric.closedBall 0 1`, outgoing `C^2` forward field `w_fwd`, and incoming `C^2`
adjoint field `w_adj` jointly satisfying `HasRepairedDerivPDE`, `HasRepairedAdjointPDE`, and
`repairedAdjoint_reciprocity_pairing`, while refuting `HasLiteralDerivPDE` and
`HasLiteralAdjointPDE`. -/
theorem exists_nonzero_repairedAdjoint_reciprocity_witness :
    ∃ (sHat : EuclideanSpace ℝ (Fin 2))
      (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (v₀ f₀ w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ),
      Function.support q₀ ⊆ Metric.closedBall 0 1 ∧
      Function.support v₀ ⊆ Metric.closedBall 0 1 ∧
      Function.support f₀ ⊆ Metric.closedBall 0 1 ∧
      Continuous q₀ ∧ q₀ 0 = 1 ∧
      HasRepairedDerivPDE 1 q₀ v₀ 0 (planeWave 1 sHat) w_fwd ∧
      HasRepairedAdjointPDE 1 q₀ f₀ w_adj ∧
      (∃ x, v₀ x * (0 + planeWave 1 sHat x) ≠ 0) ∧
      (∃ x, f₀ x ≠ 0) ∧
      ¬ HasLiteralDerivPDE 1 q₀ v₀ 0 (planeWave 1 sHat) w_fwd ∧
      ¬ HasLiteralAdjointPDE 1 q₀ f₀ w_adj ∧
      Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, (R : ℂ) *
        (star (w_adj (Elasticity.polarPt R θ)) *
          Elasticity.radialDerivScalar w_fwd (Elasticity.polarPt R θ) -
        w_fwd (Elasticity.polarPt R θ) *
          Elasticity.radialDerivScalar (fun y ↦ star (w_adj y)) (Elasticity.polarPt R θ)))
        atTop (𝓝 0) ∧
      (∀ R : ℝ, 1 ≤ R →
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, w_fwd x * star (f₀ x) =
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          v₀ x * star (w_adj x * star (0 + planeWave 1 sHat x))) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), w_fwd x * star (f₀ x) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          v₀ x * star (w_adj x * star (0 + planeWave 1 sHat x))) := by
  let sHat : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk 1 0
  let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ bumpCutoff x
  let w_fwd : EuclideanSpace ℝ (Fin 2) → ℂ := witnessOutgoingField
  let w_adj : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ star (witnessOutgoingField x)
  let v₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    -(Elasticity.planarScalarLaplacian w_fwd x + (1 + (q₀ x : ℂ)) * w_fwd x) *
      Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ))
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    -(Elasticity.planarScalarLaplacian w_adj x + (1 + (q₀ x : ℂ)) * w_adj x)
  have hsupp_q : Function.support q₀ ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    exact hx (bumpCutoff_eq_zero_of_one_le hx_not.le)
  have hq_cont : Continuous q₀ := (bumpCutoff.contDiff (n := (2 : ℕ))).continuous
  have hq0 : q₀ 0 = 1 := bumpCutoff.one_of_mem_closedBall (by simp [bumpCutoff])
  have hfwd_ext : ∀ x : EuclideanSpace ℝ (Fin 2), 1 < ‖x‖ →
      Elasticity.planarScalarLaplacian w_fwd x + (1 + (q₀ x : ℂ)) * w_fwd x = 0 := by
    intro x hx
    have hq_zero : q₀ x = 0 := bumpCutoff_eq_zero_of_one_le hx.le
    have hlap := planarScalarLaplacian_congr_nhds (hev_witnessOutgoingField_ext hx)
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have h0 := Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero one_pos hx_ne
    simp only [Complex.ofReal_one, one_pow, one_mul] at h0
    rw [hq_zero, Complex.ofReal_zero, add_zero, one_mul, show w_fwd x =
      witnessOutgoingField x from rfl,
      hlap, witnessOutgoingField_eq_ext hx.le, h0]
  have hsupp_v : Function.support v₀ ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    simp only [v₀, hfwd_ext x hx_not, neg_zero, zero_mul] at hx
    exact hx rfl
  have hf_eq : ∀ x, f₀ x =
      -star (Elasticity.planarScalarLaplacian w_fwd x + (1 + (q₀ x : ℂ)) * w_fwd x) := by
    intro x
    dsimp only [f₀, w_adj, w_fwd]
    rw [planarScalarLaplacian_star]
    simp [star_add, star_mul, mul_comm]
  have hsupp_f : Function.support f₀ ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    rw [hf_eq x, hfwd_ext x hx_not, star_zero, neg_zero] at hx
    exact hx rfl
  have hfwd : HasRepairedDerivPDE 1 q₀ v₀ 0 (planeWave 1 sHat) w_fwd := by
    refine ⟨contDiff_witnessOutgoingField, fun x ↦ ?_, isOutgoingSommerfeld_witnessOutgoingField⟩
    have hexp : Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (⟪sHat, x⟫_ℝ : ℂ) +
        Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ) = 0 by simp, Complex.exp_zero]
    dsimp only [v₀]
    rw [Pi.zero_apply, zero_add, planeWave_apply]
    calc Elasticity.planarScalarLaplacian w_fwd x +
          ((1 : ℝ) ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_fwd x
        = -(-(Elasticity.planarScalarLaplacian w_fwd x + (1 + (q₀ x : ℂ)) * w_fwd x)) *
            (Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ)) *
              Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ))) := by
          rw [hexp]; simp
      _ = -((1 : ℝ) ^ 2 : ℂ) *
            (-(Elasticity.planarScalarLaplacian w_fwd x + (1 + (q₀ x : ℂ)) * w_fwd x) *
              Complex.exp (-Complex.I * (⟪sHat, x⟫_ℝ : ℂ))) *
            Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x⟫_ℝ : ℂ)) := by
          simp; ring
  have hadj : HasRepairedAdjointPDE 1 q₀ f₀ w_adj := by
    refine ⟨Complex.conjCLE.contDiff.comp contDiff_witnessOutgoingField, fun x ↦ ?_, ?_⟩
    · dsimp only [f₀]; simp
    · refine (conj_isIncomingSommerfeld_iff 1 w_adj).mp ?_
      rw [show (fun x ↦ star (w_adj x)) = witnessOutgoingField from
        funext fun x ↦ star_star _]
      exact isOutgoingSommerfeld_witnessOutgoingField
  have hfwd_ne : ∃ x, Elasticity.planarScalarLaplacian w_fwd x +
      (1 + (q₀ x : ℂ)) * w_fwd x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpde : ∀ x, Elasticity.planarScalarLaplacian w_fwd x +
        ((1 : ℝ) ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_fwd x = 0 := fun x ↦ by
      simpa using hall x
    have hzero := (exterior_homogeneous_helmholtz_eq_zero one_pos (by norm_num : (0 : ℝ) ≤ 1)
      (fun x hx ↦ by
        have := hsupp_q hx
        simpa [Metric.mem_closedBall, dist_zero_right] using this)
      contDiff_witnessOutgoingField hpde isOutgoingSommerfeld_witnessOutgoingField).2
      (sensorRingPt 0) (by rw [norm_sensorRingPt 0]; norm_num)
    rw [witnessOutgoingField_eq_ext (by rw [norm_sensorRingPt 0]; norm_num)] at hzero
    exact Elasticity.helmholtzFundSol_ne_zero one_pos (fun h0 ↦ by
      have hn := norm_sensorRingPt 0; rw [h0, norm_zero] at hn; norm_num at hn) hzero
  obtain ⟨x₀, hx₀⟩ := hfwd_ne
  have hv_ne : ∃ x, v₀ x * (0 + planeWave 1 sHat x) ≠ 0 := by
    refine ⟨x₀, ?_⟩
    have hexp : Complex.exp (-Complex.I * (⟪sHat, x₀⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x₀⟫_ℝ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (⟪sHat, x₀⟫_ℝ : ℂ) +
        Complex.I * ((1 : ℝ) : ℂ) * (⟪sHat, x₀⟫_ℝ : ℂ) = 0 by simp, Complex.exp_zero]
    dsimp only [v₀]
    rw [zero_add, planeWave_apply, mul_assoc, hexp, mul_one]
    exact neg_ne_zero.mpr hx₀
  have hf_ne : ∃ x, f₀ x ≠ 0 :=
    ⟨x₀, by rw [hf_eq x₀]; exact neg_ne_zero.mpr (star_ne_zero.mpr hx₀)⟩
  have hpair := repairedAdjoint_reciprocity_pairing_of_continuous
    one_pos (by norm_num : (0 : ℝ) ≤ 1) hsupp_q hsupp_v hsupp_f hq_cont hfwd hadj
  exact ⟨sHat, q₀, v₀, f₀, w_fwd, w_adj, hsupp_q, hsupp_v, hsupp_f, hq_cont, hq0, hfwd, hadj,
    hv_ne, hf_ne, not_hasLiteralDerivPDE_of_hasRepairedDerivPDE one_ne_zero hfwd hv_ne,
    not_hasLiteralAdjointPDE_of_hasRepairedAdjointPDE one_ne_zero hadj hf_ne,
    hpair.1, hpair.2.1, hpair.2.2⟩

end Papers.arxiv_2503_17535
