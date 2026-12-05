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

public import Papers.arxiv_2506_13033.QuadraticModes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Local Perturbation Mode Dynamics and Duhamel/Gronwall Infrastructure

Taylor remainder bounds, perturbed `2 × 2` companion-matrix mode dynamics, first-step open-loop
error, and discrete Duhamel/Gronwall helpers under local Hessian Lipschitz continuity
(`arXiv:2506.13033v3`) under standard Lean axioms:

- `gradPert`, `norm_gradPert_sub_le`, `norm_grad_sub_hessianOp_le`: quadratic Taylor remainder.
- `modePertVec`, `modeState_succ_eq_companionMat_add`, `norm_modePertVec_le`,
  `sub_nagFreeDrivenX_one_eq`, `norm_sub_nagFreeDrivenX_one_le`: mode recurrence and first step.
- `localPertModeVecNorm`, `localPertDiscreteGronwallIco`, `localPertDuhamelIco`,
  `localPertNormXSubMinimizerLeOfGe`, `localPertSumIcoPowSubTwoLe`: perturbation helpers.
-/

namespace Papers.arxiv_2506_13033

open scoped Gradient Matrix

public section

/-! ### Gradient Taylor Remainder Under Local Hessian Lipschitz Continuity -/

/-- Nonlinear gradient perturbation remainder `∇ f x - ∇² f(xStar)(x - xStar)`. -/
noncomputable def gradPert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (f : E → ℝ) (xStar x : E) : E :=
  ∇ f x - hessianOp f xStar (x - xStar)

theorem gradPert_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xStar x : E) :
    gradPert f xStar x = ∇ f x - hessianOp f xStar (x - xStar) := by rfl

@[simp, grind =]
theorem gradPert_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xStar x : E) :
    gradPert f xStar x = ∇ f x - hessianOp f xStar (x - xStar) := by rfl

/-- Mean-value secant bound on the gradient perturbation remainder `gradPert f xStar` inside the
Hessian-Lipschitz ball `‖z - xStar‖ ≤ ε_H`. -/
theorem norm_gradPert_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {xStar : E} {L_H ε_H : ℝ} (hLH : 0 ≤ L_H)
    (hlip : ∀ z : E, ‖z - xStar‖ ≤ ε_H →
      DifferentiableAt ℝ (∇ f) z ∧ ‖hessianOp f z - hessianOp f xStar‖ ≤ L_H * ‖z - xStar‖)
    {u v : E} (hu : ‖u - xStar‖ ≤ ε_H) (hv : ‖v - xStar‖ ≤ ε_H) :
    ‖gradPert f xStar u - gradPert f xStar v‖ ≤
      L_H * max ‖u - xStar‖ ‖v - xStar‖ * ‖u - v‖ := by
  set r := max ‖u - xStar‖ ‖v - xStar‖
  have hr_le : r ≤ ε_H := max_le hu hv
  have hu_mem : u ∈ Metric.closedBall xStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _
  have hv_mem : v ∈ Metric.closedBall xStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _
  have hderiv : ∀ z ∈ Metric.closedBall xStar r,
      HasFDerivWithinAt (gradPert f xStar) (hessianOp f z - hessianOp f xStar)
        (Metric.closedBall xStar r) z := fun z hz ↦ by
    have hz_norm : ‖z - xStar‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have hgrad_z := (hlip z (hz_norm.trans hr_le)).1.hasFDerivAt
    rw [← hessianOp_def] at hgrad_z
    have hlin : HasFDerivAt (fun w : E ↦ hessianOp f xStar (w - xStar)) (hessianOp f xStar) z := by
      have hsub : HasFDerivAt (fun w : E ↦ w - xStar) (ContinuousLinearMap.id ℝ E) z :=
        (hasFDerivAt_id z).sub_const xStar
      simpa [Function.comp_def] using (hessianOp f xStar).hasFDerivAt.comp z hsub
    exact (hgrad_z.sub hlin).hasFDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall xStar r,
      ‖hessianOp f z - hessianOp f xStar‖ ≤ L_H * r := fun z hz ↦ by
    have hz_norm : ‖z - xStar‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hlip z (hz_norm.trans hr_le)).2.trans (mul_le_mul_of_nonneg_left hz_norm hLH)
  exact (convex_closedBall xStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound hv_mem hu_mem

/-- Quadratic Taylor remainder bound `‖∇ f x - ∇² f(xStar)(x - xStar)‖ ≤ L_H ‖x - xStar‖ ^ 2`
near `xStar = minimizer f`. -/
theorem norm_grad_sub_hessianOp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L m L_H ε_H : ℝ} {f : E → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hLH : 0 ≤ L_H) (hεH : 0 ≤ ε_H)
    (hlip : ∀ z : E, ‖z - minimizer f‖ ≤ ε_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖)
    {x : E} (hx : ‖x - minimizer f‖ ≤ ε_H) :
    ‖∇ f x - hessianOp f (minimizer f) (x - minimizer f)‖ ≤ L_H * ‖x - minimizer f‖ ^ 2 := by
  have h := norm_gradPert_sub_le (v := minimizer f) hLH hlip hx
    (by rw [sub_self, norm_zero]; exact hεH)
  have h0 : gradPert f (minimizer f) (minimizer f) = 0 := by
    rw [gradPert_apply, sub_self, map_zero, hf.gradient_minimizer, sub_zero]
  rw [h0, sub_zero, gradPert_apply, sub_self, norm_zero, max_eq_left (norm_nonneg _)] at h
  linarith [show L_H * ‖x - minimizer f‖ * ‖x - minimizer f‖ = L_H * ‖x - minimizer f‖ ^ 2 by ring]

/-! ### Perturbed Mode Dynamics and First-Step Error -/

/-- Nonlinear perturbation vector entering the `2 × 2` companion-matrix mode recurrence at step `k`.
-/
noncomputable def modePertVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (f : E → ℝ) (LBar : ℝ) (xStar : E) (x : ℕ → E) (mEst : ℕ → ℝ) (k : ℕ) : E :=
  -((1 + nagFreeMomentum LBar (mEst k)) / LBar) • (∇ f (x k) - hessianOp f xStar (x k - xStar)) +
    (nagFreeMomentum LBar (mEst k) / LBar) •
      (∇ f (x (k - 1)) - hessianOp f xStar (x (k - 1) - xStar))

theorem modePertVec_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (xStar : E) (x : ℕ → E) (mEst : ℕ → ℝ) (k : ℕ) :
    modePertVec f LBar xStar x mEst k =
      -((1 + nagFreeMomentum LBar (mEst k)) / LBar) •
          (∇ f (x k) - hessianOp f xStar (x k - xStar)) +
        (nagFreeMomentum LBar (mEst k) / LBar) •
          (∇ f (x (k - 1)) - hessianOp f xStar (x (k - 1) - xStar)) := by rfl

@[simp, grind =]
theorem modePertVec_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (xStar : E) (x : ℕ → E) (mEst : ℕ → ℝ) (k : ℕ) :
    modePertVec f LBar xStar x mEst k =
      -((1 + nagFreeMomentum LBar (mEst k)) / LBar) •
          (∇ f (x k) - hessianOp f xStar (x k - xStar)) +
        (nagFreeMomentum LBar (mEst k) / LBar) •
          (∇ f (x (k - 1)) - hessianOp f xStar (x (k - 1) - xStar)) := by rfl

private lemma eigenCoord_nagFreeDescentStep_pert {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp f xStar).toLinearMap.IsSymmetric)
    (LBar : ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord f xStar (nagFreeDescentStep f LBar z - xStar) i =
      (1 - hessianEigenvalues f xStar i / LBar) * eigenCoord f xStar (z - xStar) i -
        LBar⁻¹ * eigenCoord f xStar (∇ f z - hessianOp f xStar (z - xStar)) i := by
  rw [nagFreeDescentStep_apply,
    show z - LBar⁻¹ • ∇ f z - xStar =
      (z - xStar) - LBar⁻¹ • hessianOp f xStar (z - xStar) -
        LBar⁻¹ • (∇ f z - hessianOp f xStar (z - xStar)) by module,
    eigenCoord_sub_eq, eigenCoord_sub_eq, eigenCoord_smul_eq, eigenCoord_smul_eq,
    eigenCoord_hessianOp hSym (z - xStar) i]
  ring

/-- Perturbed `2 × 2` companion-matrix mode recurrence: for every
`k ≥ 1` and mode `i : Fin d`, `modeState` evolves by `companionMat` plus the perturbation
coordinate of `modePertVec`. -/
theorem modeState_succ_eq_companionMat_add {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp f xStar).toLinearMap.IsSymmetric)
    (LBar : ℝ) {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (i : Fin d) {k : ℕ} (hk : 1 ≤ k) :
    modeState f xStar x i (k + 1) =
      companionMat LBar (mEst k) (hessianEigenvalues f xStar i) *ᵥ modeState f xStar x i k +
        ![0, eigenCoord f xStar (modePertVec f LBar xStar x mEst k) i] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  ext p; fin_cases p
  · simp
  · simp only [Fin.mk_one, modeState_succ, Pi.add_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, companionMat_mulVec_one, Matrix.cons_val_zero]
    rw [hx_step (j + 1), eigenCoord_nagFreeExtrapStep, hy_step (j + 1), hy_step j,
      eigenCoord_nagFreeDescentStep_pert hSym LBar (x (j + 1)) i,
      eigenCoord_nagFreeDescentStep_pert hSym LBar (x j) i,
      modePertVec_apply, Nat.add_sub_cancel, eigenCoord_add_eq, eigenCoord_smul_eq,
      eigenCoord_smul_eq]
    ring

/-- Norm bound on `modePertVec` inside the Hessian-Lipschitz ball. -/
theorem norm_modePertVec_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L m LBar L_H ε_H : ℝ} {f : E → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hLBar : 0 < LBar) (hLH : 0 ≤ L_H) (hεH : 0 ≤ ε_H)
    (hlip : ∀ z : E, ‖z - minimizer f‖ ≤ ε_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖)
    {x : ℕ → E} {mEst : ℕ → ℝ} {k : ℕ} (hm0 : 0 < mEst k) (hmL : mEst k ≤ LBar)
    (hxk : ‖x k - minimizer f‖ ≤ ε_H) (hxkm : ‖x (k - 1) - minimizer f‖ ≤ ε_H) :
    ‖modePertVec f LBar (minimizer f) x mEst k‖ ≤
      (2 * L_H / LBar) * (‖x (k - 1) - minimizer f‖ ^ 2 + ‖x k - minimizer f‖ ^ 2) := by
  set β := nagFreeMomentum LBar (mEst k)
  have hβ0 : 0 ≤ β := nagFreeMomentum_nonneg hmL
  have hβ1 : β ≤ 1 := (nagFreeMomentum_lt_one LBar hm0).le
  have hc1 : |(1 + β) / LBar| ≤ 2 / LBar := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (by linarith) hLBar.le
  have hc2 : |β / LBar| ≤ 2 / LBar := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (by linarith) hLBar.le
  have hg1 := norm_grad_sub_hessianOp_le hf hLH hεH hlip hxk
  have hg2 := norm_grad_sub_hessianOp_le hf hLH hεH hlip hxkm
  rw [modePertVec_apply]
  calc
    ‖-((1 + β) / LBar) • (∇ f (x k) - hessianOp f (minimizer f) (x k - minimizer f)) +
        (β / LBar) • (∇ f (x (k - 1)) - hessianOp f (minimizer f) (x (k - 1) - minimizer f))‖
      ≤ ‖-((1 + β) / LBar) • (∇ f (x k) - hessianOp f (minimizer f) (x k - minimizer f))‖ +
          ‖(β / LBar) • (∇ f (x (k - 1)) - hessianOp f (minimizer f) (x (k - 1) - minimizer f))‖ :=
        norm_add_le _ _
    _ = |(1 + β) / LBar| * ‖∇ f (x k) - hessianOp f (minimizer f) (x k - minimizer f)‖ +
          |β / LBar| *
            ‖∇ f (x (k - 1)) - hessianOp f (minimizer f) (x (k - 1) - minimizer f)‖ := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (2 / LBar) * (L_H * ‖x k - minimizer f‖ ^ 2) +
          (2 / LBar) * (L_H * ‖x (k - 1) - minimizer f‖ ^ 2) :=
        add_le_add (mul_le_mul hc1 hg1 (norm_nonneg _) (by positivity))
          (mul_le_mul hc2 hg2 (norm_nonneg _) (by positivity))
    _ = (2 * L_H / LBar) * (‖x (k - 1) - minimizer f‖ ^ 2 + ‖x k - minimizer f‖ ^ 2) := by ring

/-- Exact first-step difference `x 1 - xQ 1` between a trajectory of `f` and the open-loop
trajectory on `quadraticModel (hessianOp f xStar) xStar`. -/
theorem sub_nagFreeDrivenX_one_eq {d : ℕ} {L m LBar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hgrad : DifferentiableAt ℝ (∇ f) (minimizer f))
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} (hy0 : y 0 = x 0)
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t)) :
    let xStar := minimizer f
    let fQ := quadraticModel (hessianOp f xStar) xStar
    x 1 - nagFreeDrivenX fQ LBar (x 0) mEst 1 =
      -((1 + nagFreeMomentum LBar (mEst 0)) / LBar) •
        (∇ f (x 0) - hessianOp f xStar (x 0 - xStar)) := by
  intro xStar fQ
  have hgradQ := (hf.quadraticModel_hessian hgrad).2.2.2.2 (x 0)
  rw [hx_step 0, nagFreeDrivenX_succ, hy_step 0, nagFreeDrivenY_succ, hy0, nagFreeDrivenY_zero,
    nagFreeDrivenX_zero, nagFreeExtrapStep_apply, nagFreeExtrapStep_apply, nagFreeDescentStep_apply,
    nagFreeDescentStep_apply, hgradQ]
  rw [show -((1 + nagFreeMomentum LBar (mEst 0)) / LBar) =
      -(1 + nagFreeMomentum LBar (mEst 0)) * LBar⁻¹ by ring]
  module

/-- First-step norm error bound `‖x 1 - xQ 1‖ ≤ (2 * L_H / LBar) * ‖x 0 - minimizer f‖ ^ 2`. -/
theorem norm_sub_nagFreeDrivenX_one_le {d : ℕ} {L m LBar L_H ε_H : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f) (hLBar : 0 < LBar)
    (hLH : 0 ≤ L_H) (hεH : 0 ≤ ε_H)
    (hlip : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ ε_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} (hy0 : y 0 = x 0)
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hm0 : 0 < mEst 0) (hm0L : mEst 0 ≤ LBar) (hx0 : ‖x 0 - minimizer f‖ ≤ ε_H) :
    let xStar := minimizer f
    let fQ := quadraticModel (hessianOp f xStar) xStar
    ‖x 1 - nagFreeDrivenX fQ LBar (x 0) mEst 1‖ ≤
      (2 * L_H / LBar) * ‖x 0 - xStar‖ ^ 2 := by
  intro xStar fQ
  have hgrad0 : DifferentiableAt ℝ (∇ f) xStar :=
    (hlip xStar (by rw [sub_self, norm_zero]; exact hεH)).1
  rw [sub_nagFreeDrivenX_one_eq hf hgrad0 hy0 hy_step hx_step, norm_smul, norm_neg,
    Real.norm_eq_abs]
  set β := nagFreeMomentum LBar (mEst 0)
  have hβ0 : 0 ≤ β := nagFreeMomentum_nonneg hm0L
  have hβ1 : β ≤ 1 := (nagFreeMomentum_lt_one LBar hm0).le
  have hc : |(1 + β) / LBar| ≤ 2 / LBar := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (by linarith) hLBar.le
  have hg := norm_grad_sub_hessianOp_le hf hLH hεH hlip hx0
  exact (mul_le_mul hc hg (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### Elementary Mode `ℓ²` Norm, Duhamel Formula, and Discrete Gronwall -/

/-- Euclidean `ℓ²` norm across all `Fin d` `2 × 2` mode states for local perturbation error
bounds. -/
noncomputable def localPertModeVecNorm {d : ℕ} (v : Fin d → Fin 2 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, modeNormSq (v i))

/-- Definition of `localPertModeVecNorm` in terms of `modeNormSq`. -/
theorem localPertModeVecNorm_apply {d : ℕ} (v : Fin d → Fin 2 → ℝ) :
    localPertModeVecNorm v = Real.sqrt (∑ i : Fin d, modeNormSq (v i)) := by rfl

/-- Nonnegativity of `localPertModeVecNorm`. -/
theorem localPertModeVecNorm_nonneg {d : ℕ} (v : Fin d → Fin 2 → ℝ) :
    0 ≤ localPertModeVecNorm v :=
  Real.sqrt_nonneg _

/-- Squared `localPertModeVecNorm` equals the sum of mode squared norms. -/
theorem localPertModeVecNorm_sq {d : ℕ} (v : Fin d → Fin 2 → ℝ) :
    localPertModeVecNorm v ^ 2 = ∑ i : Fin d, modeNormSq (v i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ modeNormSq_nonneg _)

/-- Zero vector has zero `localPertModeVecNorm`. -/
theorem localPertModeVecNorm_zero {d : ℕ} :
    localPertModeVecNorm (0 : Fin d → Fin 2 → ℝ) = 0 := by
  rw [localPertModeVecNorm_apply]
  simp [modeNormSq_apply]

/-- Triangle inequality for `localPertModeVecNorm`. -/
theorem localPertModeVecNorm_add_le {d : ℕ} (v w : Fin d → Fin 2 → ℝ) :
    localPertModeVecNorm (v + w) ≤ localPertModeVecNorm v + localPertModeVecNorm w := by
  have hv0 := localPertModeVecNorm_nonneg v; have hw0 := localPertModeVecNorm_nonneg w
  refine (Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩)
  have hcs : ∑ i : Fin d, (v i 0 * w i 0 + v i 1 * w i 1) ≤
    localPertModeVecNorm v * localPertModeVecNorm w := by
    set A := localPertModeVecNorm v; set B := localPertModeVecNorm w
    have hA2 : A ^ 2 = ∑ i : Fin d, (v i 0 ^ 2 + v i 1 ^ 2) := by
      simpa only [modeNormSq_apply] using localPertModeVecNorm_sq v
    have hB2 : B ^ 2 = ∑ i : Fin d, (w i 0 ^ 2 + w i 1 ^ 2) := by
      simpa only [modeNormSq_apply] using localPertModeVecNorm_sq w
    rcases eq_or_lt_of_le hv0 with hA0 | hApos
    · have hvz : ∀ i : Fin d, v i 0 = 0 ∧ v i 1 = 0 := fun i ↦ by
        have hsum0 : ∑ j : Fin d, (v j 0 ^ 2 + v j 1 ^ 2) = 0 := by
          rw [← hA2, ← hA0]; ring
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsum0 i
          (Finset.mem_univ i)
        exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v i 0), sq_nonneg (v i 1)]),
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v i 0), sq_nonneg (v i 1)])⟩
      have h0 : ∑ i : Fin d, (v i 0 * w i 0 + v i 1 * w i 1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hvz i).1, (hvz i).2]; ring
      rw [h0]; positivity
    · rcases eq_or_lt_of_le hw0 with hB0 | hBpos
      · have hwz : ∀ i : Fin d, w i 0 = 0 ∧ w i 1 = 0 := fun i ↦ by
          have hsum0 : ∑ j : Fin d, (w j 0 ^ 2 + w j 1 ^ 2) = 0 := by
            rw [← hB2, ← hB0]; ring
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsum0 i
            (Finset.mem_univ i)
          exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w i 0), sq_nonneg (w i 1)]),
            sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w i 0), sq_nonneg (w i 1)])⟩
        have h0 : ∑ i : Fin d, (v i 0 * w i 0 + v i 1 * w i 1) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [(hwz i).1, (hwz i).2]; ring
        rw [h0]; positivity
      · have hsq_nn : 0 ≤ ∑ i : Fin d,
            ((B * v i 0 - A * w i 0) ^ 2 + (B * v i 1 - A * w i 1) ^ 2) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hexp : ∑ i : Fin d, ((B * v i 0 - A * w i 0) ^ 2 + (B * v i 1 - A * w i 1) ^ 2) =
            B ^ 2 * (∑ i : Fin d, (v i 0 ^ 2 + v i 1 ^ 2)) +
              A ^ 2 * (∑ i : Fin d, (w i 0 ^ 2 + w i 1 ^ 2)) -
              2 * A * B * (∑ i : Fin d, (v i 0 * w i 0 + v i 1 * w i 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hexp, ← hA2, ← hB2] at hsq_nn
        nlinarith [mul_pos hApos hBpos]
  have hsum_add : ∑ i : Fin d, modeNormSq ((v + w) i) =
      localPertModeVecNorm v ^ 2 + localPertModeVecNorm w ^ 2 + 2 * ∑ i : Fin d, (v i 0 * w i 0 +
        v i 1 * w i 1) := by
    rw [localPertModeVecNorm_sq, localPertModeVecNorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [modeNormSq_apply, Pi.add_apply]; ring
  rw [hsum_add]; nlinarith

/-- Finite-sum triangle inequality for `localPertModeVecNorm`. -/
theorem localPertModeVecNorm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Fin d → Fin 2 → ℝ) :
    localPertModeVecNorm (fun i ↦ ∑ j ∈ s, F j i) ≤ ∑ j ∈ s, localPertModeVecNorm (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change localPertModeVecNorm 0 ≤ 0
    rw [localPertModeVecNorm_zero]
  | insert a s ha ih =>
    have hfun : (fun i : Fin d ↦ ∑ j ∈ insert a s, F j i) =
        F a + (fun i : Fin d ↦ ∑ j ∈ s, F j i) := by
      ext i p; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (localPertModeVecNorm_add_le _ _).trans (by linarith)

/-- Discrete Gronwall inequality on `Finset.Ico a b`. -/
theorem localPertDiscreteGronwallIco {a b : ℕ} (hab : a ≤ b) {A : ℝ} (hA : 0 ≤ A)
    {c w : ℕ → ℝ} (hc : ∀ j ∈ Finset.Ico a b, 0 ≤ c j)
    (hineq : ∀ n ∈ Finset.Icc a b, w n ≤ A + ∑ j ∈ Finset.Ico a n, c j * w j) :
    w b ≤ A * Real.exp (∑ j ∈ Finset.Ico a b, c j) := by
  let W : ℕ → ℝ := fun n ↦ A + ∑ j ∈ Finset.Ico a n, c j * w j
  have hW : ∀ n, a ≤ n → n ≤ b → W n ≤ A * ∏ j ∈ Finset.Ico a n, (1 + c j) := by
    intro n han hnb
    induction n, han using Nat.le_induction with
    | base => simp [W]
    | succ n han ih =>
      have hn_ico : n ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨han, by omega⟩
      have hIco : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hn_not : n ∉ Finset.Ico a n := by simp
      have hW_step : W (n + 1) = W n + c n * w n := by
        dsimp [W]; rw [hIco, Finset.sum_insert hn_not]; ring
      have hwn : w n ≤ W n := hineq n (Finset.mem_Icc.mpr ⟨han, by omega⟩)
      have h1 : W (n + 1) ≤ (1 + c n) * W n := by
        rw [hW_step]; nlinarith [mul_le_mul_of_nonneg_left hwn (hc n hn_ico)]
      rw [hIco, Finset.prod_insert hn_not]
      exact (h1.trans (mul_le_mul_of_nonneg_left (ih (by omega))
        (by linarith [hc n hn_ico]))).trans_eq (by ring)
  have hprod_le : ∏ j ∈ Finset.Ico a b, (1 + c j) ≤ Real.exp (∑ j ∈ Finset.Ico a b, c j) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j hj ↦ by linarith [hc j hj]) ?_
    intro j _
    linarith [Real.add_one_le_exp (c j)]
  exact (hineq b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)).trans
    ((hW b hab le_rfl).trans (mul_le_mul_of_nonneg_left hprod_le hA))

/-- Discrete Duhamel variation-of-constants formula on `Finset.Ico a b`. -/
theorem localPertDuhamelIco {d : ℕ} {G : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    {E e : ℕ → Fin d → Fin 2 → ℝ} {a b : ℕ}
    (hstep : ∀ k ∈ Finset.Ico a b, ∀ i : Fin d, E (k + 1) i = G i *ᵥ E k i + e k i) :
    ∀ n ∈ Finset.Icc a b, ∀ i : Fin d,
      E n i = (G i ^ (n - a)) *ᵥ E a i +
        ∑ j ∈ Finset.Ico a n, (G i ^ (n - 1 - j)) *ᵥ e j i := by
  intro n hn i
  obtain ⟨han, hnb⟩ := Finset.mem_Icc.mp hn
  clear hn
  revert hnb
  induction n, han using Nat.le_induction with
  | base => intro _; simp
  | succ n han ih =>
    intro hnb
    have hn_ico : n ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨han, by omega⟩
    have hIco : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hn_not : n ∉ Finset.Ico a n := by simp
    rw [hstep n hn_ico i, ih (by omega), Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', show n - a + 1 = n + 1 - a by omega, Matrix.mulVec_sum, hIco,
      Finset.sum_insert hn_not, show n + 1 - 1 - n = 0 by omega, pow_zero, Matrix.one_mulVec]
    have hsum_eq : ∑ j ∈ Finset.Ico a n, G i *ᵥ ((G i ^ (n - 1 - j)) *ᵥ e j i) =
        ∑ j ∈ Finset.Ico a n, (G i ^ (n + 1 - 1 - j)) *ᵥ e j i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_hi := (Finset.mem_Ico.mp hj).2
      rw [Matrix.mulVec_mulVec, ← pow_succ', show n - 1 - j + 1 = n + 1 - 1 - j by omega]
    rw [hsum_eq]; abel

/-- High-phase (`m ≤ mEst r`) iterate distance decay bound for `x k - minimizer f`. -/
theorem localPertNormXSubMinimizerLeOfGe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L m LBar : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hmL : m ≤ L) (hL : L ≤ LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    {n : ℕ} (hm_ge : ∀ r < n, m ≤ mEst r) :
    ∀ k ≤ n, ‖x k - minimizer f‖ ≤
      6 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ (k - 1) *
        ‖x 0 - minimizer f‖ := by
  obtain ⟨_, _, hx_step, hant, hm0_le, _, _, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hm := hf.strong_pos; have hLBar := hf.smooth_pos.trans_le hL
  have hκ1 : 1 ≤ LBar / m := (one_le_div hm).mpr (hmL.trans hL)
  have hgd_nn : 0 ≤ gdRate (LBar / m) := by
    rw [gdRate_apply]; exact div_nonneg (by linarith) (by linarith)
  have hgd_le1 : gdRate (LBar / m) ≤ 1 := by
    rw [gdRate_apply, div_le_one (by linarith)]; linarith
  have hq_nn : 0 ≤ Real.sqrt (gdRate (LBar / m)) := Real.sqrt_nonneg _
  have hq_le1 : Real.sqrt (gdRate (LBar / m)) ≤ 1 := Real.sqrt_le_one.mpr hgd_le1
  have hy_bd : ∀ j ≤ n, ‖y j - minimizer f‖ ≤
      2 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ j * ‖x 0 - minimizer f‖ := by
    intro j hj
    have hsq := norm_y_sub_minimizer_sq_le hf hL htraj j (fun r hr ↦ hm_ge r (hr.trans_le hj))
    have hrhs_eq : 4 * (LBar / m) * gdRate (LBar / m) ^ j * ‖x 0 - minimizer f‖ ^ 2 =
        (2 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ j *
          ‖x 0 - minimizer f‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLBar.le hm.le), ← pow_mul,
        mul_comm j 2, pow_mul, Real.sq_sqrt hgd_nn]; ring
    rw [hrhs_eq] at hsq
    have hnn : 0 ≤ 2 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ j *
        ‖x 0 - minimizer f‖ := by positivity
    nlinarith [norm_nonneg (y j - minimizer f)]
  intro k hk
  cases k with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, mul_one]
    have h1 : 1 ≤ 6 * Real.sqrt (LBar / m) := by linarith [Real.one_le_sqrt.mpr hκ1]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmk_pos : 0 < mEst k := hm.trans_le (hm_ge k (by omega))
    have hmk_le : mEst k ≤ LBar := (hant (Nat.zero_le k)).trans (hm0_le.trans hL)
    set β := nagFreeMomentum LBar (mEst k)
    have hβ0 : 0 ≤ β := nagFreeMomentum_nonneg hmk_le
    have hβ1 : β ≤ 1 := (nagFreeMomentum_lt_one LBar hmk_pos).le
    rw [hx_step k, nagFreeExtrapStep_apply,
      show y (k + 1) + β • (y (k + 1) - y k) - minimizer f =
        (1 + β) • (y (k + 1) - minimizer f) + (-β) • (y k - minimizer f) by module]
    have h1 := hy_bd (k + 1) hk
    have h2 := hy_bd k (by omega)
    have hq_dec : (Real.sqrt (gdRate (LBar / m))) ^ (k + 1) ≤
        (Real.sqrt (gdRate (LBar / m))) ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq_nn k) hq_le1
    have h1' : ‖y (k + 1) - minimizer f‖ ≤
        2 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ k * ‖x 0 - minimizer f‖ :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_dec (by positivity)) (norm_nonneg _))
    calc
      ‖(1 + β) • (y (k + 1) - minimizer f) + (-β) • (y k - minimizer f)‖
        ≤ ‖(1 + β) • (y (k + 1) - minimizer f)‖ + ‖(-β) • (y k - minimizer f)‖ := norm_add_le _ _
      _ = (1 + β) * ‖y (k + 1) - minimizer f‖ + β * ‖y k - minimizer f‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), norm_neg,
            Real.norm_of_nonneg hβ0]
      _ ≤ 2 * (2 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ k *
            ‖x 0 - minimizer f‖) +
          1 * (2 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ k *
            ‖x 0 - minimizer f‖) :=
          add_le_add (mul_le_mul (by linarith) h1' (norm_nonneg _) zero_le_two)
            (mul_le_mul hβ1 h2 (norm_nonneg _) zero_le_one)
      _ = 6 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ k *
            ‖x 0 - minimizer f‖ := by ring

/-- Geometric sum bound `∑ j ∈ Finset.Ico 1 n, q ^ (j - 2) ≤ 2 / (1 - q)`. -/
theorem localPertSumIcoPowSubTwoLe {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, q ^ (j - 2) ≤ 2 / (1 - q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, q ^ k ≤ 1 / (1 - q) := fun m ↦ by
    have hid : (∑ k ∈ Finset.range m, q ^ k) * (1 - q) = 1 - q ^ m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    rw [le_div_iff₀ h1mq, hid]; linarith [pow_nonneg hq0 m]
  by_cases hn : n ≤ 1
  · have hemp : Finset.Ico 1 n = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hn
    have hsplit : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Finset.Ico 2 n := by simp
    rw [hsplit, Finset.sum_insert h1not, show 1 - 2 = 0 by omega, pow_zero]
    have hbij : ∑ j ∈ Finset.Ico 2 n, q ^ (j - 2) = ∑ k ∈ Finset.range (n - 2), q ^ k := by
      refine Finset.sum_nbij (fun j ↦ j - 2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩
    rw [hbij]
    have h1_le : (1 : ℝ) ≤ 1 / (1 - q) := (one_le_div h1mq).mpr (by linarith)
    linarith [hgeom (n - 2), show (2 : ℝ) / (1 - q) = 1 / (1 - q) + 1 / (1 - q) by ring]

end

end Papers.arxiv_2506_13033
