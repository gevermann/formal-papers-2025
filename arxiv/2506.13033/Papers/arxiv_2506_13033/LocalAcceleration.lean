module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.LocalAccelerationThm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Local Acceleration of NAG-Free on General Smooth Strongly Convex Objectives

Formalization of the locally Lipschitz Hessian (`\alpha_H = 1` case) of `\label{thm:la}`
(`sec_convergence_guarantees.tex`, lines 121–136; `app_local_acceleration.tex`, lines 2880–3001)
of *Adaptive Acceleration Without Strong Convexity Priors Or Restarts* (`arXiv:2506.13033v3`)
under standard Lean axioms, re-exporting `LocalAccelerationLyap` and `LocalAccelerationThm` and
providing the concrete non-quadratic joint non-vacuity witness:

- `nonQuadExample` and `nonQuadExample_local_acceleration_witness`: concrete non-quadratic
  smooth strongly convex objective in `\mathcal{S}(6, 1)` on `\mathbb{R}^2` jointly witnessing
  all hypotheses of `nagFreeGeom_local_acceleration`.
-/

namespace Papers.arxiv_2506_13033

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

public section

noncomputable section

/-! ### Non-Quadratic Joint Non-Vacuity Witness for Local Acceleration -/

/-- Non-quadratic smooth strongly convex objective
`f(x) = (1 / 2) x_0^2 + (5 / 2) x_1^2 + (1 - \cos x_1) / 2` in `\mathcal{S}(6, 1)` on
`\mathbb{R}^2`. -/
def nonQuadExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (x 0) ^ 2 + 5 / 2 * (x 1) ^ 2 + (1 - Real.cos (x 1)) / 2

theorem nonQuadExample_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonQuadExample x = 1 / 2 * (x 0) ^ 2 + 5 / 2 * (x 1) ^ 2 + (1 - Real.cos (x 1)) / 2 := by
  rfl

@[simp, grind =]
theorem nonQuadExample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonQuadExample x = 1 / 2 * (x 0) ^ 2 + 5 / 2 * (x 1) ^ 2 + (1 - Real.cos (x 1)) / 2 := by
  rfl

private def nonQuadGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (5 * x 1 + Real.sin (x 1) / 2)

private def nonQuadHessLin (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    ((5 + Real.cos (z 1) / 2) • EuclideanSpace.proj (1 : Fin 2)).smulRight
      (EuclideanSpace.single 1 1)

private lemma nonQuadHessLin_apply (z v : EuclideanSpace ℝ (Fin 2)) :
    nonQuadHessLin z v =
      EuclideanSpace.single 0 (v 0) +
        EuclideanSpace.single 1 ((5 + Real.cos (z 1) / 2) * v 1) := by
  ext i; fin_cases i <;> simp [nonQuadHessLin]

private lemma hasGradientAt_nonQuadExample (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nonQuadExample (nonQuadGrad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) p0 x := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) p1 x := by
    simpa [p1] using p1.hasFDerivAt
  have hsq0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (w 0) ^ 2)
      ((x 0) • p0) x := by
    have hmul := ((h0.mul h0).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by change 1 / 2 * (w 0) ^ 2 = 1 / 2 * (w 0 * w 0); ring)
    refine hmul.congr_fderiv ?_
    ext v; simp [p0]; ring
  have hsq1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 5 / 2 * (w 1) ^ 2)
      ((5 * x 1) • p1) x := by
    have hmul := ((h1.mul h1).const_mul (5 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by change 5 / 2 * (w 1) ^ 2 = 5 / 2 * (w 1 * w 1); ring)
    refine hmul.congr_fderiv ?_
    ext v; simp [p1]; ring
  have hcos : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 - Real.cos (w 1)) / 2)
      ((Real.sin (x 1) / 2) • p1) x := by
    have hd : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos u) / 2) (Real.sin (x 1) / 2) (x 1) := by
      have := ((hasDerivAt_const (x 1) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 1))).div_const 2
      exact this.congr_deriv (by ring)
    exact hd.comp_hasFDerivAt x h1
  have htot : HasFDerivAt nonQuadExample
      ((x 0) • p0 + (5 * x 1) • p1 + (Real.sin (x 1) / 2) • p1) x :=
    (hsq0.add hsq1).add hcos
  refine htot.congr_fderiv ?_
  ext v
  simp [p0, p1, InnerProductSpace.toDual_apply_apply, nonQuadGrad,
    EuclideanSpace.inner_single_left, conj_trivial]
  ring

private lemma grad_nonQuadExample_eq : ∇ nonQuadExample = nonQuadGrad := by
  ext x i; rw [(hasGradientAt_nonQuadExample x).gradient]

private lemma hasFDerivAt_nonQuadGrad (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonQuadGrad (nonQuadHessLin z) z := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single (0 : Fin 2) (w 0))
      (p0.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) z := by
    have hlin : (fun w : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single (0 : Fin 2) (w 0)) =
        (p0.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
      ext w i; fin_cases i <;> simp [p0]
    rw [hlin]; exact ContinuousLinearMap.hasFDerivAt _
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.single (1 : Fin 2) (5 * w 1 + Real.sin (w 1) / 2))
      (((5 + Real.cos (z 1) / 2) • p1).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) z := by
    have hd : HasDerivAt (fun u : ℝ ↦ 5 * u + Real.sin u / 2) (5 + Real.cos (z 1) / 2) (z 1) := by
      have := ((hasDerivAt_id (z 1)).const_mul 5).add ((Real.hasDerivAt_sin (z 1)).div_const 2)
      exact this.congr_deriv (by ring)
    have hf1 := hd.comp_hasFDerivAt z p1.hasFDerivAt
    have hsm := hf1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    convert hsm using 1
    ext w i; fin_cases i <;> simp [p1]
  exact h0.add h1

private lemma hessianOp_nonQuadExample (z : EuclideanSpace ℝ (Fin 2)) :
    hessianOp nonQuadExample z = nonQuadHessLin z := by
  rw [hessianOp_def, grad_nonQuadExample_eq]
  exact (hasFDerivAt_nonQuadGrad z).fderiv

private lemma half_sub_cos_taylor_abs (u v : ℝ) :
    |(1 - Real.cos v) / 2 - (1 - Real.cos u) / 2 - Real.sin u / 2 * (v - u)| ≤
      1 / 2 * (v - u) ^ 2 := by
  set φ : ℝ → ℝ := fun t ↦ (1 - Real.cos t) / 2 - Real.sin u / 2 * t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((Real.sin t - Real.sin u) / 2) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div_const 2
    have h2 := (hasDerivAt_id t).const_mul (Real.sin u / 2)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    ring
  have hbound : ∀ t ∈ uIcc u v, ‖(Real.sin t - Real.sin u) / 2‖ ≤ 1 / 2 * |v - u| := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_two]
    have hsin : |Real.sin t - Real.sin u| ≤ |t - u| := Real.abs_sin_sub_sin_le t u
    have htu : |t - u| ≤ |v - u| := by
      rcases le_total u v with huv | hvu
      · rw [uIcc_of_le huv] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr huv)]
        linarith [ht.2]
      · rw [uIcc_of_ge hvu] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hvu)]
        linarith [ht.1]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) hbound (convex_uIcc u v)
    left_mem_uIcc right_mem_uIcc
  have hdiff : φ v - φ u =
      (1 - Real.cos v) / 2 - (1 - Real.cos u) / 2 - Real.sin u / 2 * (v - u) := by
    dsimp [φ]; ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc
    |(1 - Real.cos v) / 2 - (1 - Real.cos u) / 2 - Real.sin u / 2 * (v - u)| ≤
        1 / 2 * |v - u| * |v - u| := hmvt
    _ = 1 / 2 * (v - u) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `nonQuadExample` belongs to `\mathcal{S}(6, 1)` on `\mathbb{R}^2`. -/
theorem isSmoothStronglyConvex_nonQuadExample :
    IsSmoothStronglyConvex 6 1 nonQuadExample := by
  have hquad : ∀ x y : EuclideanSpace ℝ (Fin 2),
      nonQuadExample y - nonQuadExample x - ⟪∇ nonQuadExample x, y - x⟫_ℝ =
        1 / 2 * (y 0 - x 0) ^ 2 + 5 / 2 * (y 1 - x 1) ^ 2 +
          ((1 - Real.cos (y 1)) / 2 - (1 - Real.cos (x 1)) / 2 -
            Real.sin (x 1) / 2 * (y 1 - x 1)) := fun x y ↦ by
    rw [grad_nonQuadExample_eq, nonQuadExample_apply, nonQuadExample_apply]
    simp only [nonQuadGrad, inner_add_left, EuclideanSpace.inner_single_left, PiLp.sub_apply,
      conj_trivial]
    ring
  have hnorm_sq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := fun x y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hlow : ∀ x y : EuclideanSpace ℝ (Fin 2),
      nonQuadExample x + ⟪∇ nonQuadExample x, y - x⟫_ℝ + 1 / 2 * ‖y - x‖ ^ 2 ≤
        nonQuadExample y := fun x y ↦ by
    have hq := hquad x y
    have ht := (abs_le.mp (half_sub_cos_taylor_abs (x 1) (y 1))).1
    rw [hnorm_sq x y]
    nlinarith [sq_nonneg (y 1 - x 1)]
  have hhigh : ∀ x y : EuclideanSpace ℝ (Fin 2),
      nonQuadExample y ≤
        nonQuadExample x + ⟪∇ nonQuadExample x, y - x⟫_ℝ + 6 / 2 * ‖y - x‖ ^ 2 := fun x y ↦ by
    have hq := hquad x y
    have ht := (abs_le.mp (half_sub_cos_taylor_abs (x 1) (y 1))).2
    rw [hnorm_sq x y]
    nlinarith [sq_nonneg (y 0 - x 0)]
  have hconv : ConvexOn ℝ univ nonQuadExample := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      simp only [z]
      rw [show a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
          (a - a * (a + b)) • x + (b - b * (a + b)) • y by module, hab]; simp
    have hinner : a * ⟪∇ nonQuadExample z, x - z⟫_ℝ + b * ⟪∇ nonQuadExample z, y - z⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
    have hzx : nonQuadExample z + ⟪∇ nonQuadExample z, x - z⟫_ℝ ≤ nonQuadExample x := by
      linarith [hlow z x, sq_nonneg ‖x - z‖]
    have hzy : nonQuadExample z + ⟪∇ nonQuadExample z, y - z⟫_ℝ ≤ nonQuadExample y := by
      linarith [hlow z y, sq_nonneg ‖y - z‖]
    simp only [smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hzx ha, mul_le_mul_of_nonneg_left hzy hb,
      show (a + b) * nonQuadExample z = nonQuadExample z by rw [hab, one_mul]]
  rw [isSmoothStronglyConvex_iff]
  exact ⟨by norm_num, zero_lt_one, fun x ↦ (hasGradientAt_nonQuadExample x).differentiableAt,
    hconv, hhigh, hlow⟩

/-- The unique minimizer of `nonQuadExample` is `0`. -/
theorem minimizer_nonQuadExample : minimizer nonQuadExample = 0 := by
  symm
  rw [isSmoothStronglyConvex_nonQuadExample.eq_minimizer_iff_gradient_eq_zero,
    grad_nonQuadExample_eq]
  ext i; fin_cases i <;> simp [nonQuadGrad]

/-- `nonQuadExample` is genuinely non-quadratic (`¬ IsQuadraticObjective nonQuadExample`). -/
theorem not_isQuadraticObjective_nonQuadExample : ¬ IsQuadraticObjective nonQuadExample := by
  intro hq
  have hconst := hq.hessianOp_const (EuclideanSpace.single 1 Real.pi) 0
  rw [hessianOp_nonQuadExample, hessianOp_nonQuadExample] at hconst
  have h1 := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    T (EuclideanSpace.single 1 1) 1) hconst
  simp [nonQuadHessLin_apply, Real.cos_pi] at h1
  norm_num at h1

/-- `nonQuadExample` has globally (hence locally) Lipschitz Hessian at `0`. -/
theorem hasLocallyLipschitzHessianAt_nonQuadExample :
    HasLocallyLipschitzHessianAt nonQuadExample (minimizer nonQuadExample) := by
  rw [hasLocallyLipschitzHessianAt_iff, minimizer_nonQuadExample]
  refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun z _ ↦ ?_⟩
  refine ⟨by rw [grad_nonQuadExample_eq]; exact (hasFDerivAt_nonQuadGrad z).differentiableAt, ?_⟩
  rw [hessianOp_nonQuadExample, hessianOp_nonQuadExample, sub_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hdiff : (nonQuadHessLin z - nonQuadHessLin 0) v =
      EuclideanSpace.single (1 : Fin 2) ((Real.cos (z 1) - 1) / 2 * v 1) := by
    simp only [sub_apply, nonQuadHessLin_apply]
    ext i; fin_cases i <;> simp; ring
  have hnorm_single : ‖EuclideanSpace.single (1 : Fin 2) ((Real.cos (z 1) - 1) / 2 * v 1)‖ =
      |(Real.cos (z 1) - 1) / 2 * v 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
      norm_zero, OfNat.ofNat_ne_zero, zero_pow, PiLp.single_eq_same, norm_mul, norm_div,
      Real.norm_eq_abs, zero_add, abs_mul]
    rw [Real.sqrt_sq (by positivity), abs_div, abs_two]
  rw [hdiff, hnorm_single, abs_mul, abs_div, abs_two]
  have hcos : |Real.cos (z 1) - 1| ≤ |z 1| := by
    simpa [Real.cos_zero, sub_zero] using Real.abs_cos_sub_cos_le (z 1) 0
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 2), |w 1| ≤ ‖w‖ := fun w ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_sq (abs_nonneg (w 1))).symm.trans_le
      (Real.sqrt_le_sqrt (by simp only [Real.norm_eq_abs]; linarith [sq_nonneg |w 0|]))
  have hz1 : |z 1| ≤ ‖z‖ := hcoord z
  have hv1 : |v 1| ≤ ‖v‖ := hcoord v
  calc
    |Real.cos (z 1) - 1| / 2 * |v 1| ≤ |z 1| / 2 * ‖v‖ :=
      mul_le_mul (div_le_div_of_nonneg_right hcos zero_le_two) hv1 (abs_nonneg _) (by positivity)
    _ ≤ ‖z‖ / 2 * ‖v‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz1 zero_le_two) (norm_nonneg _)
    _ = 1 / 2 * ‖z‖ * ‖v‖ := by ring

/-- Ordered Hessian eigenvalues of `nonQuadExample` at `0` are `1` and `11 / 2`. -/
theorem hessianEigenvalues_nonQuadExample :
    hessianEigenvalues nonQuadExample 0 0 = 1 ∧
      hessianEigenvalues nonQuadExample 0 1 = 11 / 2 := by
  have hgrad0 : DifferentiableAt ℝ (∇ nonQuadExample) 0 := by
    rw [grad_nonQuadExample_eq]; exact (hasFDerivAt_nonQuadGrad 0).differentiableAt
  have hSym := isSymmetric_hessianOp isSmoothStronglyConvex_nonQuadExample.differentiable hgrad0
  have hH0 : ∀ v : EuclideanSpace ℝ (Fin 2), hessianOp nonQuadExample 0 v =
      EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 ((11 / 2 : ℝ) * v 1) := fun v ↦ by
    rw [hessianOp_nonQuadExample, nonQuadHessLin_apply]; simp; norm_num
  have hmono : hessianEigenvalues nonQuadExample 0 0 ≤ hessianEigenvalues nonQuadExample 0 1 :=
    monotone_hessianEigenvalues hSym (by decide : (0 : Fin 2) ≤ 1)
  have hval : ∀ i : Fin 2,
      hessianEigenvalues nonQuadExample 0 i = 1 ∨
        hessianEigenvalues nonQuadExample 0 i = 11 / 2 := fun i ↦ by
    set v := hessianEigenbasis nonQuadExample 0 i
    have hv_ne : v ≠ 0 := by
      have hnorm : ‖v‖ = 1 := (hessianEigenbasis nonQuadExample 0).orthonormal.1 i
      intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have heig := hessianOp_apply_hessianEigenbasis hSym i
    rw [hH0] at heig
    have hc0 : v 0 = hessianEigenvalues nonQuadExample 0 i * v 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heig; simpa using this
    have hc1 : 11 / 2 * v 1 = hessianEigenvalues nonQuadExample 0 i * v 1 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heig; simpa using this
    by_cases hv0 : v 0 ≠ 0
    · left; exact mul_right_cancel₀ hv0 (by linarith)
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro hv1; apply hv_ne; ext j; fin_cases j <;> simp [hv0, hv1]
      right; exact mul_right_cancel₀ hv1 (by linarith)
  have htr : hessianEigenvalues nonQuadExample 0 0 + hessianEigenvalues nonQuadExample 0 1 =
      1 + 11 / 2 := by
    have hsum : ∀ p : Fin 2,
        ⟪hessianOp nonQuadExample 0 (EuclideanSpace.single p 1), EuclideanSpace.single p 1⟫_ℝ =
          ∑ i : Fin 2, hessianEigenvalues nonQuadExample 0 i *
            eigenCoord nonQuadExample 0 (EuclideanSpace.single p 1) i ^ 2 := fun p ↦ by
      have hb := (hessianEigenbasis nonQuadExample 0).sum_repr' (EuclideanSpace.single p 1)
      have hH_rep : hessianOp nonQuadExample 0 (EuclideanSpace.single p 1) =
          ∑ i : Fin 2, (hessianEigenvalues nonQuadExample 0 i *
            eigenCoord nonQuadExample 0 (EuclideanSpace.single p 1) i) •
              hessianEigenbasis nonQuadExample 0 i := by
        conv_lhs => rw [← hb]
        rw [map_sum]; apply Finset.sum_congr rfl; intro i _
        rw [map_smul, hessianOp_apply_hessianEigenbasis hSym i, smul_smul, mul_comm,
          ← eigenCoord_eq_inner]
      rw [hH_rep, sum_inner]
      apply Finset.sum_congr rfl; intro i _
      rw [real_inner_smul_left, ← eigenCoord_eq_inner]; ring
    have hp0 := hsum 0; have hp1 := hsum 1
    have hl0 : ⟪hessianOp nonQuadExample 0 (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫_ℝ = 1 := by
      rw [hH0]; simp [inner_add_left, EuclideanSpace.inner_single_left]
    have hl1 : ⟪hessianOp nonQuadExample 0 (EuclideanSpace.single 1 1),
        EuclideanSpace.single 1 1⟫_ℝ = 11 / 2 := by
      rw [hH0]; simp [inner_add_left, EuclideanSpace.inner_single_left]
    have hnorm_b : ∀ i : Fin 2,
        eigenCoord nonQuadExample 0 (EuclideanSpace.single 0 1) i ^ 2 +
          eigenCoord nonQuadExample 0 (EuclideanSpace.single 1 1) i ^ 2 = 1 := fun i ↦ by
      set v := hessianEigenbasis nonQuadExample 0 i
      have h0 : eigenCoord nonQuadExample 0 (EuclideanSpace.single 0 1) i = v 0 := by
        rw [eigenCoord_eq_inner, real_inner_comm, EuclideanSpace.inner_single_left]; simp [v]
      have h1 : eigenCoord nonQuadExample 0 (EuclideanSpace.single 1 1) i = v 1 := by
        rw [eigenCoord_eq_inner, real_inner_comm, EuclideanSpace.inner_single_left]; simp [v]
      rw [h0, h1]
      have hn := (hessianEigenbasis nonQuadExample 0).orthonormal.1 i
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs] using hsq
    simp only [Fin.sum_univ_two] at hp0 hp1
    have h0 := hnorm_b 0; have h1 := hnorm_b 1
    linear_combination -hp0 - hp1 + hl0 + hl1 -
      hessianEigenvalues nonQuadExample 0 0 * h0 -
      hessianEigenvalues nonQuadExample 0 1 * h1
  rcases hval 0 with h0 | h0 <;> rcases hval 1 with h1 | h1 <;> constructor <;> linarith

/-- Joint non-vacuity witness for local acceleration: on the genuinely
non-quadratic objective `nonQuadExample ∈ \mathcal{S}(6, 1)` (`\kappa = 6 ≥ 4`,
`\bar{L} = 7 > 6`, `\gamma = 2`), there exist `C > 0`, `\epsilon > 0`, and a nontrivial starting
point `x₀ ≠ 0` with `‖x₀ - minimizer f‖ ≤ \epsilon` such that `nagFreeGeom` satisfies all
hypotheses of `nagFreeGeom_local_acceleration` and its accelerated convergence conclusion. -/
theorem nonQuadExample_local_acceleration_witness :
    let L : ℝ := 6; let m : ℝ := 1; let LBar : ℝ := 7; let γ : ℝ := 2
    let f := nonQuadExample
    f ∈ lsscSet 2 L m ∧ ¬ IsQuadraticObjective f ∧ 4 ≤ L / m ∧ L < LBar ∧
    HasLocallyLipschitzHessianAt f (minimizer f) ∧
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      x₀ ≠ minimizer f ∧ ‖x₀ - minimizer f‖ ≤ ε ∧
      IsNagFreeTrajectory L f LBar (nagFreeGeomX f LBar γ x₀ m)
        (nagFreeGeomY f LBar γ x₀ m) (nagFreeGeomM f LBar γ x₀ m) ∧
      SatisfiesGeometricUpdate m γ (nagFreeGeomM f LBar γ x₀ m) ∧
      SatisfiesEigenvalueSeparation L m f (minimizer f) (nagFreeGeomM f LBar γ x₀ m) ∧
      SatisfiesInitialModeBound f (minimizer f) x₀ ∧
      ∀ t : ℕ,
        ‖nagFreeGeomX f LBar γ x₀ m (t + 1) - minimizer f‖ ≤
          C * accRate (localAccSigma γ * (LBar / m)) ^ t * ‖x₀ - minimizer f‖ := by
  intro L m LBar γ f
  have hf : IsSmoothStronglyConvex L m f := isSmoothStronglyConvex_nonQuadExample
  have hH : HasLocallyLipschitzHessianAt f (minimizer f) :=
    hasLocallyLipschitzHessianAt_nonQuadExample
  obtain ⟨C, hC, ε, hε, hmain⟩ := nagFreeGeom_local_acceleration (LBar := LBar) (γ := γ)
    (δLam := 1 / 2) (ω := 1) hf hH (by norm_num [L, m]) (by norm_num [L, LBar]) le_rfl
    ⟨by norm_num, by norm_num⟩ zero_lt_one
  set x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ε
  have hmin : minimizer f = 0 := minimizer_nonQuadExample
  have hx0_ne : x₀ ≠ minimizer f := by
    rw [hmin]; intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x₀] at this; linarith
  have hx0_norm : ‖x₀ - minimizer f‖ = ε := by
    rw [hmin, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x₀, Real.norm_eq_abs, abs_of_pos hε, Real.sqrt_sq hε.le]
  have hm0 : m ∈ Icc m L := ⟨le_rfl, by norm_num [m, L]⟩
  have hmEst_const : ∀ t : ℕ, nagFreeGeomM f LBar γ x₀ m t = 1 := by
    intro t; induction t with
    | zero => exact nagFreeGeomM_zero f LBar γ x₀ m
    | succ t ih =>
      rw [nagFreeGeomM_succ]
      split_ifs with heq hlt
      · exact ih
      · exfalso
        have hc := (hf.effectiveCurvature_mem_Icc heq).1
        linarith
      · exact ih
  have hsep_δ : HasEigenvalueSeparation (1 / 2) L m f (minimizer f)
      (nagFreeGeomM f LBar γ x₀ m) := by
    rw [hasEigenvalueSeparation_def, hmin]
    obtain ⟨hlam0, hlam1⟩ := hessianEigenvalues_nonQuadExample
    refine ⟨⟨by norm_num, by norm_num⟩, hlam0, fun t i hlt ↦ ?_⟩
    rw [hmEst_const t]
    fin_cases i
    · change 1 < hessianEigenvalues nonQuadExample 0 0 at hlt; linarith
    · change (1 / 2 : ℝ) * 6 < |1 - hessianEigenvalues nonQuadExample 0 1|
      rw [hlam1, abs_of_neg (by norm_num)]; norm_num
  have hinit_ω : HasInitialModeBound 1 f (minimizer f) x₀ := by
    rw [hasInitialModeBound_def, hmin, sub_zero]
    refine ⟨zero_lt_one, ?_⟩
    have hgrad0 : DifferentiableAt ℝ (∇ f) 0 := by
      rw [grad_nonQuadExample_eq]; exact (hasFDerivAt_nonQuadGrad 0).differentiableAt
    have hSym := isSymmetric_hessianOp hf.differentiable hgrad0
    obtain ⟨_, hlam1⟩ := hessianEigenvalues_nonQuadExample
    have hx0_op : hessianOp f 0 x₀ = x₀ := by
      rw [hessianOp_nonQuadExample, nonQuadHessLin_apply]; ext j; fin_cases j <;> simp [x₀]
    have hc1 : eigenCoord f 0 x₀ 1 = 0 := by
      have h1 := eigenCoord_hessianOp hSym x₀ 1
      change eigenCoord nonQuadExample 0 (hessianOp nonQuadExample 0 x₀) 1 =
        hessianEigenvalues nonQuadExample 0 1 * eigenCoord nonQuadExample 0 x₀ 1 at h1
      rw [hx0_op, hlam1] at h1; linarith
    have hsum := sum_eigenCoord_sq_eq_norm_sq f 0 x₀
    rw [Fin.sum_univ_two, hc1] at hsum; linarith
  refine ⟨mem_lsscSet_iff.mpr hf, not_isQuadraticObjective_nonQuadExample,
    by norm_num [L, m], by norm_num [L, LBar], hH, C, hC, ε, hε, x₀, hx0_ne, hx0_norm.le,
    (hf.nagFreeGeom_trajectory_and_update LBar (by norm_num [γ]) x₀ hm0).1,
    hf.satisfiesGeometricUpdate_nagFreeGeom LBar le_rfl x₀ hm0,
    (satisfiesEigenvalueSeparation_def L m f (minimizer f) _).mpr ⟨1 / 2, hsep_δ⟩,
    (satisfiesInitialModeBound_def f (minimizer f) x₀).mpr ⟨1, hinit_ω⟩,
    hmain x₀ hm0 hsep_δ hinit_ω hx0_norm.le⟩

end

end

end Papers.arxiv_2506_13033
