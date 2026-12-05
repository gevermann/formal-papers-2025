module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import Papers.arxiv_2510_08854.NonlinearLinearization
public import Papers.arxiv_2510_08854.SpaceApplications

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fréchet Linearization and Local LQR Verification for Aerospace Dynamics

Formalization bridging the nonlinear discrete-time aerospace models in Sections 4.1–4.2
(`attitudeDiscreteStep` and `rendezvousRelativeDiscreteStep`) to the Fréchet linearization and
local nonlinear LQR theory in Section 2.1 of Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman
Sharma, and Suman Chakravorty, *Optimal Control with Lyapunov Stability Guarantees for Space
Applications* (`arXiv:2510.08854`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Spacecraft attitude control (`attitudeDiscreteStep`)**: exact Fréchet state and input
   Jacobians (`attitudeDiscreteStep_linearizedStateMatrix`,
   `attitudeDiscreteStep_linearizedInputMatrix`), controllability of the linearization
   (`attitudeDiscreteStep_linearizationControllable`), local $C^2$ smoothness around the origin
   (`attitudeDiscreteStep_contDiffAt`), and end-to-end local nonlinear LQR ellipsoidal invariance
   (`attitude_nonlinear_local_lqr_nonvacuous`).
2. **Spacecraft rendezvous relative dynamics (`rendezvousRelativeDiscreteStep`)**: exact Fréchet
   state and input Jacobians (`rendezvousRelativeDiscreteStep_linearizedStateMatrix`,
   `rendezvousRelativeDiscreteStep_linearizedInputMatrix`) recovering the gravity-gradient
   linearization at nonzero target position $\boldsymbol{r}_0 \ne 0$, and controllability of the
   linearization (`rendezvousRelativeDiscreteStep_linearizationControllable`).
-/

public section

open Filter Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2510_08854

/-! ### Private Fréchet-derivative helpers -/

private lemma linearizedStateMatrix_eq_of_hasFDerivAt
    {n m : Type*} [Fintype n] [DecidableEq n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {A : Matrix n n ℝ}
    (h : HasFDerivAt (fun x ↦ f x 0) A.toLin'.toContinuousLinearMap 0) :
    linearizedStateMatrix f = A := by
  rw [linearizedStateMatrix_def, h.fderiv]
  ext i j
  simp

private lemma linearizedInputMatrix_eq_of_hasFDerivAt
    {n m : Type*} [Fintype m] [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {B : Matrix n m ℝ}
    (h : HasFDerivAt (fun u ↦ f 0 u) B.toLin'.toContinuousLinearMap 0) :
    linearizedInputMatrix f = B := by
  rw [linearizedInputMatrix_def, h.fderiv]
  ext i j
  simp

private lemma hasFDerivAt_mul_clm_of_continuousAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContinuousAt g 0) (L : E →L[ℝ] ℝ) :
    HasFDerivAt (fun x ↦ g x * L x) (g 0 • L) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun h : E ↦ g h - g 0) =o[𝓝 (0 : E)] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using hg.tendsto.sub_const (g 0)
  have hL : (fun h : E ↦ L h) =O[𝓝 (0 : E)] (fun h : E ↦ ‖h‖) :=
    (L.isBigO_id (𝓝 (0 : E))).norm_right
  have hprod : (fun h : E ↦ (g h - g 0) * L h) =o[𝓝 (0 : E)] (fun h : E ↦ ‖h‖) := by
    simpa using hsub.mul_isBigO hL
  have hfin : (fun h : E ↦ (g h - g 0) * L h) =o[𝓝 (0 : E)] (fun h : E ↦ h) :=
    Asymptotics.isLittleO_norm_right.mp hprod
  simpa [sub_mul, mul_assoc] using hfin

private lemma hasFDerivAt_eulerStep_state
    {n m : Type*} [Fintype n] [DecidableEq n]
    {F : (n → ℝ) → (m → ℝ) → (n → ℝ)} {dt : ℝ} {A₀ : Matrix n n ℝ}
    (hF : HasFDerivAt (fun x ↦ F x 0) A₀.toLin'.toContinuousLinearMap 0) :
    HasFDerivAt (fun x ↦ eulerStep F dt x 0)
      (1 + dt • A₀).toLin'.toContinuousLinearMap 0 := by
  have hlin : (1 + dt • A₀).toLin'.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (n → ℝ) + dt • A₀.toLin'.toContinuousLinearMap := by
    ext x i; simp
  rw [hlin]
  have heq : (fun x ↦ eulerStep F dt x 0) = fun x ↦ x + dt • F x 0 := by
    ext x i; simp [eulerStep_apply]
  rw [heq]
  exact (hasFDerivAt_id (0 : n → ℝ)).add (hF.const_smul dt)

private lemma hasFDerivAt_mulVec_const_zero
    {n m : Type*} [Fintype m] [DecidableEq m]
    {f : (m → ℝ) → (n → ℝ)} {B : Matrix n m ℝ}
    (hf : ∀ u, f u = B *ᵥ u) :
    HasFDerivAt f B.toLin'.toContinuousLinearMap 0 := by
  have heq : f = B.toLin'.toContinuousLinearMap := by
    ext u i; exact congrFun (hf u) i
  rw [heq]
  exact B.toLin'.toContinuousLinearMap.hasFDerivAt

/-! ### 1. Spacecraft Attitude Control (`attitudeDiscreteStep`) -/

section AttitudeLinearization

private def attitudeLinearA0 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

private lemma attitudeContinuousRHS_state_hasFDerivAt (J : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun x ↦ attitudeContinuousRHS J x 0)
      attitudeLinearA0.toLin'.toContinuousLinearMap 0 := by
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hinv_cos : ContinuousAt (fun x : Fin 6 → ℝ ↦ 1 / Real.cos (x 1)) 0 :=
    continuousAt_const.div
      (Real.continuous_cos.continuousAt.comp (p 1).continuous.continuousAt) (by simp)
  have hsin1 : ContinuousAt (fun x : Fin 6 → ℝ ↦ Real.sin (x 1)) 0 :=
    Real.continuous_sin.continuousAt.comp (p 1).continuous.continuousAt
  have hcos1 : ContinuousAt (fun x : Fin 6 → ℝ ↦ Real.cos (x 1)) 0 :=
    Real.continuous_cos.continuousAt.comp (p 1).continuous.continuousAt
  have hsin2 : ContinuousAt (fun x : Fin 6 → ℝ ↦ Real.sin (x 2)) 0 :=
    Real.continuous_sin.continuousAt.comp (p 2).continuous.continuousAt
  have hcos2 : ContinuousAt (fun x : Fin 6 → ℝ ↦ Real.cos (x 2)) 0 :=
    Real.continuous_cos.continuousAt.comp (p 2).continuous.continuousAt
  have hmul0 : ∀ (a : Fin 6) (b : Fin 3),
      HasFDerivAt (fun x : Fin 6 → ℝ ↦ x a * (J *ᵥ ![x 3, x 4, x 5]) b)
        (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 := fun a b ↦ by
    let L : (Fin 6 → ℝ) →L[ℝ] ℝ := J b 0 • p 3 + J b 1 • p 4 + J b 2 • p 5
    have hfun : (fun x : Fin 6 → ℝ ↦ x a * (J *ᵥ ![x 3, x 4, x 5]) b) = fun x ↦ x a * L x := by
      ext x; simp [L, p, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [hfun]
    simpa [p] using hasFDerivAt_mul_clm_of_continuousAt_zero (p a).continuous.continuousAt L
  have hcross : ∀ k : Fin 3, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5]) k)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 := fun k ↦ by
    fin_cases k
    · dsimp
      have h := (hmul0 4 2).sub (hmul0 5 1)
      rwa [sub_self] at h
    · dsimp
      have h := (hmul0 5 0).sub (hmul0 3 2)
      rwa [sub_self] at h
    · dsimp
      have h := (hmul0 3 1).sub (hmul0 4 0)
      rwa [sub_self] at h
  have hωDot : ∀ k : Fin 3, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦
        -(J⁻¹ *ᵥ crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5])) k)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 := fun k ↦ by
    have heq : (fun x : Fin 6 → ℝ ↦
        -(J⁻¹ *ᵥ crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5])) k) =
        fun x ↦ -(J⁻¹ k 0 * crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5]) 0 +
          J⁻¹ k 1 * crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5]) 1 +
          J⁻¹ k 2 * crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5]) 2) := by
      ext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    have h := ((((hcross 0).const_mul (J⁻¹ k 0)).add ((hcross 1).const_mul (J⁻¹ k 1))).add
      ((hcross 2).const_mul (J⁻¹ k 2))).neg
    rwa [smul_zero, smul_zero, smul_zero, add_zero, add_zero, neg_zero] at h
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · have hfun : (fun x : Fin 6 → ℝ ↦ attitudeContinuousRHS J x 0 0) =
        fun x ↦ (1 / Real.cos (x 1) * Real.sin (x 2)) * x 4 +
          (1 / Real.cos (x 1) * Real.cos (x 2)) * x 5 := by
      ext x
      simp [attitudeContinuousRHS_def, euler321KinematicMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    have hL : p 0 ∘SL attitudeLinearA0.toLin'.toContinuousLinearMap =
        (1 / Real.cos ((0 : Fin 6 → ℝ) 1) * Real.sin ((0 : Fin 6 → ℝ) 2)) • p 4 +
          (1 / Real.cos ((0 : Fin 6 → ℝ) 1) * Real.cos ((0 : Fin 6 → ℝ) 2)) • p 5 := by
      ext v; simp [p, attitudeLinearA0, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]
    exact (hasFDerivAt_mul_clm_of_continuousAt_zero (hinv_cos.mul hsin2) (p 4)).add
      (hasFDerivAt_mul_clm_of_continuousAt_zero (hinv_cos.mul hcos2) (p 5))
  · have hfun : (fun x : Fin 6 → ℝ ↦ attitudeContinuousRHS J x 0 1) =
        fun x ↦ (1 / Real.cos (x 1) * (Real.cos (x 1) * Real.cos (x 2))) * x 4 +
          (1 / Real.cos (x 1) * -(Real.cos (x 1) * Real.sin (x 2))) * x 5 := by
      ext x
      simp [attitudeContinuousRHS_def, euler321KinematicMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    have hL : p 1 ∘SL attitudeLinearA0.toLin'.toContinuousLinearMap =
        (1 / Real.cos ((0 : Fin 6 → ℝ) 1) *
          (Real.cos ((0 : Fin 6 → ℝ) 1) * Real.cos ((0 : Fin 6 → ℝ) 2))) • p 4 +
          (1 / Real.cos ((0 : Fin 6 → ℝ) 1) *
            -(Real.cos ((0 : Fin 6 → ℝ) 1) * Real.sin ((0 : Fin 6 → ℝ) 2))) • p 5 := by
      ext v; simp [p, attitudeLinearA0, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]
    exact (hasFDerivAt_mul_clm_of_continuousAt_zero
        (hinv_cos.mul (hcos1.mul hcos2)) (p 4)).add
      (hasFDerivAt_mul_clm_of_continuousAt_zero
        (hinv_cos.mul (hcos1.mul hsin2).neg) (p 5))
  · have hfun : (fun x : Fin 6 → ℝ ↦ attitudeContinuousRHS J x 0 2) =
        fun x ↦ (1 / Real.cos (x 1) * Real.cos (x 1)) * x 3 +
          (1 / Real.cos (x 1) * (Real.sin (x 1) * Real.sin (x 2))) * x 4 +
          (1 / Real.cos (x 1) * (Real.sin (x 1) * Real.cos (x 2))) * x 5 := by
      ext x
      simp [attitudeContinuousRHS_def, euler321KinematicMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, add_assoc]
    have hL : p 2 ∘SL attitudeLinearA0.toLin'.toContinuousLinearMap =
        (1 / Real.cos ((0 : Fin 6 → ℝ) 1) * Real.cos ((0 : Fin 6 → ℝ) 1)) • p 3 +
          (1 / Real.cos ((0 : Fin 6 → ℝ) 1) *
            (Real.sin ((0 : Fin 6 → ℝ) 1) * Real.sin ((0 : Fin 6 → ℝ) 2))) • p 4 +
          (1 / Real.cos ((0 : Fin 6 → ℝ) 1) *
            (Real.sin ((0 : Fin 6 → ℝ) 1) * Real.cos ((0 : Fin 6 → ℝ) 2))) • p 5 := by
      ext v; simp [p, attitudeLinearA0, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]
    exact ((hasFDerivAt_mul_clm_of_continuousAt_zero (hinv_cos.mul hcos1) (p 3)).add
      (hasFDerivAt_mul_clm_of_continuousAt_zero
        (hinv_cos.mul (hsin1.mul hsin2)) (p 4))).add
      (hasFDerivAt_mul_clm_of_continuousAt_zero
        (hinv_cos.mul (hsin1.mul hcos2)) (p 5))
  · have hfun : (fun x : Fin 6 → ℝ ↦ attitudeContinuousRHS J x 0 3) =
        fun x ↦ -(J⁻¹ *ᵥ crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5])) 0 := by
      ext x; simp [attitudeContinuousRHS_def]
    have hL : p 3 ∘SL attitudeLinearA0.toLin'.toContinuousLinearMap = 0 := by
      ext v; simp [p, attitudeLinearA0, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]; exact hωDot 0
  · have hfun : (fun x : Fin 6 → ℝ ↦ attitudeContinuousRHS J x 0 4) =
        fun x ↦ -(J⁻¹ *ᵥ crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5])) 1 := by
      ext x; simp [attitudeContinuousRHS_def]
    have hL : p 4 ∘SL attitudeLinearA0.toLin'.toContinuousLinearMap = 0 := by
      ext v; simp [p, attitudeLinearA0, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]; exact hωDot 1
  · have hfun : (fun x : Fin 6 → ℝ ↦ attitudeContinuousRHS J x 0 5) =
        fun x ↦ -(J⁻¹ *ᵥ crossProduct ![x 3, x 4, x 5] (J *ᵥ ![x 3, x 4, x 5])) 2 := by
      ext x; simp [attitudeContinuousRHS_def]
    have hL : p 5 ∘SL attitudeLinearA0.toLin'.toContinuousLinearMap = 0 := by
      ext v; simp [p, attitudeLinearA0, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]; exact hωDot 2

/-- The state Jacobian `linearizedStateMatrix (attitudeDiscreteStep J dt)` at `(0, 0)` equals
`attitudeDiscreteLinearA J dt`. -/
theorem attitudeDiscreteStep_linearizedStateMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    linearizedStateMatrix (attitudeDiscreteStep J dt) = attitudeDiscreteLinearA J dt := by
  have hA : 1 + dt • attitudeLinearA0 = attitudeDiscreteLinearA J dt := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [attitudeLinearA0, attitudeDiscreteLinearA_def]
  have hderiv := hasFDerivAt_eulerStep_state (dt := dt) (attitudeContinuousRHS_state_hasFDerivAt J)
  rw [hA] at hderiv
  exact linearizedStateMatrix_eq_of_hasFDerivAt hderiv

/-- The input Jacobian `linearizedInputMatrix (attitudeDiscreteStep J dt)` at `(0, 0)` equals
`attitudeDiscreteLinearB J dt`. -/
theorem attitudeDiscreteStep_linearizedInputMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    linearizedInputMatrix (attitudeDiscreteStep J dt) = attitudeDiscreteLinearB J dt := by
  refine linearizedInputMatrix_eq_of_hasFDerivAt (hasFDerivAt_mulVec_const_zero fun u ↦ ?_)
  have hzero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  ext i
  fin_cases i <;>
    simp [attitudeDiscreteStep_apply, attitudeContinuousRHS_def, attitudeDiscreteLinearB_def,
      hzero, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_add, mul_assoc]

/-- For nonzero step size `dt ≠ 0` and invertible inertia tensor `J`, the Jacobian linearization of
`attitudeDiscreteStep J dt` around `(0, 0)` satisfies Assumption 3 (`LinearizationControllable`). -/
theorem attitudeDiscreteStep_linearizationControllable {J : Matrix (Fin 3) (Fin 3) ℝ} {dt : ℝ}
    (hdt : dt ≠ 0) (hJ : IsUnit J) :
    LinearizationControllable (attitudeDiscreteStep J dt) := by
  rw [linearizationControllable_def, attitudeDiscreteStep_linearizedStateMatrix,
    attitudeDiscreteStep_linearizedInputMatrix]
  exact attitudeDiscreteLinear_isControllable hdt hJ

/-- Local $C^2$ smoothness of the nonlinear discrete-time spacecraft attitude dynamics
`attitudeDiscreteStep J dt` around the equilibrium `(0, 0)`. -/
theorem attitudeDiscreteStep_contDiffAt (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (attitudeDiscreteStep J dt)) (0, 0) := by
  have hx : ∀ k : Fin 6, ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ p.1 k) (0, 0) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) k).comp contDiff_fst).contDiffAt
  have hu : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ p.2 k) (0, 0) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp contDiff_snd).contDiffAt
  have hsin1 : ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ Real.sin (p.1 1)) (0, 0) :=
    Real.contDiff_sin.contDiffAt.comp (0, 0) (hx 1)
  have hcos1 : ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ Real.cos (p.1 1)) (0, 0) :=
    Real.contDiff_cos.contDiffAt.comp (0, 0) (hx 1)
  have hsin2 : ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ Real.sin (p.1 2)) (0, 0) :=
    Real.contDiff_sin.contDiffAt.comp (0, 0) (hx 2)
  have hcos2 : ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ Real.cos (p.1 2)) (0, 0) :=
    Real.contDiff_cos.contDiffAt.comp (0, 0) (hx 2)
  have hinv_cos : ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ 1 / Real.cos (p.1 1)) (0, 0) :=
    contDiffAt_const.div hcos1 (by simp)
  have hJω : ∀ j : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ (J *ᵥ ![p.1 3, p.1 4, p.1 5]) j) (0, 0) := fun j ↦ by
    have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ (J *ᵥ ![p.1 3, p.1 4, p.1 5]) j) =
        fun p ↦ J j 0 * p.1 3 + J j 1 * p.1 4 + J j 2 * p.1 5 := by
      ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact ((contDiffAt_const.mul (hx 3)).add (contDiffAt_const.mul (hx 4))).add
      (contDiffAt_const.mul (hx 5))
  have hcross : ∀ k : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5]) k) (0, 0) := fun k ↦ by
    fin_cases k
    · dsimp; exact ((hx 4).mul (hJω 2)).sub ((hx 5).mul (hJω 1))
    · dsimp; exact ((hx 5).mul (hJω 0)).sub ((hx 3).mul (hJω 2))
    · dsimp; exact ((hx 3).mul (hJω 1)).sub ((hx 4).mul (hJω 0))
  have hωDot : ∀ k : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5])) +
          J⁻¹ *ᵥ p.2) k) (0, 0) := fun k ↦ by
    have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5])) +
          J⁻¹ *ᵥ p.2) k) =
        fun p ↦ -(J⁻¹ k 0 * crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5]) 0 +
          J⁻¹ k 1 * crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5]) 1 +
          J⁻¹ k 2 * crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5]) 2) +
          (J⁻¹ k 0 * p.2 0 + J⁻¹ k 1 * p.2 1 + J⁻¹ k 2 * p.2 2) := by
      ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact ((((contDiffAt_const.mul (hcross 0)).add (contDiffAt_const.mul (hcross 1))).add
      (contDiffAt_const.mul (hcross 2))).neg).add
      (((contDiffAt_const.mul (hu 0)).add (contDiffAt_const.mul (hu 1))).add
        (contDiffAt_const.mul (hu 2)))
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (attitudeDiscreteStep J dt) p 0) =
        fun p ↦ p.1 0 + dt * (1 / Real.cos (p.1 1) * Real.sin (p.1 2) * p.1 4 +
          1 / Real.cos (p.1 1) * Real.cos (p.1 2) * p.1 5) := by
      ext p
      simp [Function.uncurry, attitudeDiscreteStep_apply, attitudeContinuousRHS_def,
        euler321KinematicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp; rw [heq]
    exact (hx 0).add (contDiffAt_const.mul
      (((hinv_cos.mul hsin2).mul (hx 4)).add ((hinv_cos.mul hcos2).mul (hx 5))))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (attitudeDiscreteStep J dt) p 1) =
        fun p ↦ p.1 1 + dt * (1 / Real.cos (p.1 1) * (Real.cos (p.1 1) * Real.cos (p.1 2)) * p.1 4 +
          1 / Real.cos (p.1 1) * -(Real.cos (p.1 1) * Real.sin (p.1 2)) * p.1 5) := by
      ext p
      simp [Function.uncurry, attitudeDiscreteStep_apply, attitudeContinuousRHS_def,
        euler321KinematicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp; rw [heq]
    exact (hx 1).add (contDiffAt_const.mul
      (((hinv_cos.mul (hcos1.mul hcos2)).mul (hx 4)).add
        ((hinv_cos.mul (hcos1.mul hsin2).neg).mul (hx 5))))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (attitudeDiscreteStep J dt) p 2) =
        fun p ↦ p.1 2 + dt * (1 / Real.cos (p.1 1) * Real.cos (p.1 1) * p.1 3 +
          1 / Real.cos (p.1 1) * (Real.sin (p.1 1) * Real.sin (p.1 2)) * p.1 4 +
          1 / Real.cos (p.1 1) * (Real.sin (p.1 1) * Real.cos (p.1 2)) * p.1 5) := by
      ext p
      simp [Function.uncurry, attitudeDiscreteStep_apply, attitudeContinuousRHS_def,
        euler321KinematicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    dsimp; rw [heq]
    exact (hx 2).add (contDiffAt_const.mul
      ((((hinv_cos.mul hcos1).mul (hx 3)).add
        ((hinv_cos.mul (hsin1.mul hsin2)).mul (hx 4))).add
        ((hinv_cos.mul (hsin1.mul hcos2)).mul (hx 5))))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (attitudeDiscreteStep J dt) p 3) =
        fun p ↦ p.1 3 + dt * (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5]
          (J *ᵥ ![p.1 3, p.1 4, p.1 5])) + J⁻¹ *ᵥ p.2) 0 := by
      ext p; simp [Function.uncurry, attitudeDiscreteStep_apply, attitudeContinuousRHS_def]
    dsimp; rw [heq]; exact (hx 3).add (contDiffAt_const.mul (hωDot 0))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (attitudeDiscreteStep J dt) p 4) =
        fun p ↦ p.1 4 + dt * (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5]
          (J *ᵥ ![p.1 3, p.1 4, p.1 5])) + J⁻¹ *ᵥ p.2) 1 := by
      ext p; simp [Function.uncurry, attitudeDiscreteStep_apply, attitudeContinuousRHS_def]
    dsimp; rw [heq]; exact (hx 4).add (contDiffAt_const.mul (hωDot 1))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (attitudeDiscreteStep J dt) p 5) =
        fun p ↦ p.1 5 + dt * (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5]
          (J *ᵥ ![p.1 3, p.1 4, p.1 5])) + J⁻¹ *ᵥ p.2) 2 := by
      ext p; simp [Function.uncurry, attitudeDiscreteStep_apply, attitudeContinuousRHS_def]
    dsimp; rw [heq]; exact (hx 5).add (contDiffAt_const.mul (hωDot 2))

private lemma attitudeStepSize_eq : attitudeStepSize = 0.1 := rfl

/-- **End-to-end local nonlinear LQR verification for spacecraft attitude control**: applying
`existsUnique_posDef_dare_of_posDef` and `local_nonlinear_lqr_ellipsoid_invariant_of_contDiff`
directly to the nonlinear discrete-time attitude dynamics
`f = attitudeDiscreteStep attitudeInertiaDefault attitudeStepSize` with `Q = 1` and `R = 1` yields
controllability of the linearization, a positive-definite stabilizing DARE solution `P`, and
positively invariant strictly decreasing terminal ellipsoids around the origin. -/
theorem attitude_nonlinear_local_lqr_nonvacuous :
    let f := attitudeDiscreteStep attitudeInertiaDefault attitudeStepSize
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1
    let R : Matrix (Fin 3) (Fin 3) ℝ := 1
    LinearizationControllable f ∧
      ∃ P : Matrix (Fin 6) (Fin 6) ℝ,
        Matrix.IsStabilizingDARE (linearizedStateMatrix f) (linearizedInputMatrix f) Q R P ∧
        P.PosDef ∧
          (let π_loc := fun x ↦
              -(Matrix.lqrGain (linearizedStateMatrix f) (linearizedInputMatrix f) R P *ᵥ x)
           let W := fun x ↦ x ⬝ᵥ (P *ᵥ x)
           ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ →
             (0 : Fin 6 → ℝ) ∈ interior (Dynamics.hittingLevelSet W M) ∧
             Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_loc x)) Set.univ
               (Dynamics.hittingLevelSet W M) ∧
             (∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ →
               η ≤ W x - W (f x (π_loc x)))) := by
  intro f Q R
  have hQ : Q.PosDef := PosDef.one
  have hR : R.PosDef := PosDef.one
  have hdt : attitudeStepSize ≠ 0 := by rw [attitudeStepSize_eq]; norm_num
  have hctrl : LinearizationControllable f :=
    attitudeDiscreteStep_linearizationControllable hdt attitudeInertiaDefault_isUnit
  have hf0 : f 0 0 = 0 := by
    simp [f, attitudeDiscreteStep_apply, attitudeContinuousRHS_zero]
  have hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) :=
    attitudeDiscreteStep_contDiffAt attitudeInertiaDefault attitudeStepSize
  obtain ⟨P, ⟨hP, hP_pos⟩, -⟩ :=
    existsUnique_posDef_dare_of_posDef hQ hR (linearizationControllable_def f ▸ hctrl)
  exact ⟨hctrl, P, hP, hP_pos,
    local_nonlinear_lqr_ellipsoid_invariant_of_contDiff hf0 hfsmooth hQ hR hP hP_pos⟩

end AttitudeLinearization

/-! ### 2. Spacecraft Rendezvous Relative Dynamics (`rendezvousRelativeDiscreteStep`) -/

section RendezvousLinearization

private lemma rendezvousGravityGradient_eq (μ : ℝ) (r₀ : Fin 3 → ℝ) :
    rendezvousGravityGradient μ r₀ =
      (μ / Real.sqrt (r₀ ⬝ᵥ r₀) ^ 3) •
        ((3 / Real.sqrt (r₀ ⬝ᵥ r₀) ^ 2) • Matrix.vecMulVec r₀ r₀ - 1) := rfl

private lemma rendezvousRelativeLinearA_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    rendezvousRelativeLinearA G dt =
      Matrix.of fun i j ↦
        if _hi : i.1 < 3 then
          if _hj : j.1 < 3 then (if i = j then 1 else 0) else (if i.1 = j.1 - 3 then dt else 0)
        else
          if hj : j.1 < 3 then dt * G ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩
          else (if i = j then 1 else 0) := rfl

private lemma rendezvousRelativeLinearB_eq (m₀ dt : ℝ) :
    rendezvousRelativeLinearB m₀ dt =
      Matrix.of fun i j ↦
        if _hi : i.1 < 3 then 0 else if i.1 - 3 = j.1 then -(dt / m₀) else 0 := rfl

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hsum : v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    simp [dotProduct, Fin.sum_univ_three, add_assoc]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h1, h2⟩
    exact hv (by ext i; fin_cases i <;> assumption)
  rcases hne with h0 | h1 | h2
  · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  · nlinarith [mul_self_nonneg (v 0), mul_self_pos.mpr h1, mul_self_nonneg (v 2)]
  · nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_pos.mpr h2]

private lemma hasDerivAt_div_sqrt_cube {μ s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ ↦ μ / Real.sqrt s ^ 3)
      (-(3 * μ) / (2 * Real.sqrt s₀ ^ 5)) s₀ := by
  have hR₀_ne : Real.sqrt s₀ ≠ 0 := (Real.sqrt_pos.mpr hs₀).ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s₀)) s₀ :=
    Real.hasDerivAt_sqrt hs₀.ne'
  have hpow : HasDerivAt (fun s : ℝ ↦ Real.sqrt s ^ 3)
      (3 * Real.sqrt s₀ ^ 2 * (1 / (2 * Real.sqrt s₀))) s₀ := by
    have h := (hasDerivAt_pow 3 (Real.sqrt s₀)).comp s₀ hsqrt
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one] using h
  have hdiv := (hasDerivAt_const s₀ μ).div hpow (pow_ne_zero 3 hR₀_ne)
  convert hdiv using 1
  field_simp [hR₀_ne]
  ring

private def rendezvousLinearA0 (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    if _hi : i.1 < 3 then
      if _hj : j.1 < 3 then (0 : ℝ) else (if i.1 = j.1 - 3 then 1 else 0)
    else
      if hj : j.1 < 3 then G ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩ else 0

private lemma rendezvousRelativeContinuousRHS_state_hasFDerivAt
    (μ m₀ : ℝ) {r₀ : Fin 3 → ℝ} (hr₀ : r₀ ≠ 0) :
    HasFDerivAt (fun x ↦ rendezvousRelativeContinuousRHS μ m₀ r₀ x 0)
      (rendezvousLinearA0 (rendezvousGravityGradient μ r₀)).toLin'.toContinuousLinearMap 0 := by
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let G : Matrix (Fin 3) (Fin 3) ℝ := rendezvousGravityGradient μ r₀
  let s₀ : ℝ := r₀ ⬝ᵥ r₀
  let R₀ : ℝ := Real.sqrt s₀
  have hs₀ : 0 < s₀ := dotProduct_self_pos_of_ne_zero hr₀
  have hR₀_ne : R₀ ≠ 0 := (Real.sqrt_pos.mpr hs₀).ne'
  have hrc_coord : ∀ k : Fin 3, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ r₀ k - x ⟨k.1, by omega⟩) (-p ⟨k.1, by omega⟩) 0 := fun k ↦ by
    have h := (hasFDerivAt_const (r₀ k) (0 : Fin 6 → ℝ)).sub (p ⟨k.1, by omega⟩).hasFDerivAt
    have hfun : ((fun _ : Fin 6 → ℝ ↦ r₀ k) - ⇑(p ⟨k.1, by omega⟩)) =
        fun x ↦ r₀ k - x ⟨k.1, by omega⟩ := by
      ext x; simp [p]
    rw [hfun, zero_sub] at h
    exact h
  have hrc_sq : ∀ k : Fin 3, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ (r₀ k - x ⟨k.1, by omega⟩) * (r₀ k - x ⟨k.1, by omega⟩))
      ((-2 * r₀ k) • p ⟨k.1, by omega⟩) 0 := fun k ↦ by
    have h := (hrc_coord k).mul (hrc_coord k)
    have hder : (r₀ k - (0 : Fin 6 → ℝ) ⟨k.1, by omega⟩) • -p ⟨k.1, by omega⟩ +
        (r₀ k - (0 : Fin 6 → ℝ) ⟨k.1, by omega⟩) • -p ⟨k.1, by omega⟩ =
        (-2 * r₀ k) • p ⟨k.1, by omega⟩ := by
      ext v; simp [p]; ring
    rw [hder] at h
    exact h
  let Ls : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    (-2 * r₀ 0) • p 0 + (-2 * r₀ 1) • p 1 + (-2 * r₀ 2) • p 2
  have hs_deriv : HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ (r₀ - ![x 0, x 1, x 2]) ⬝ᵥ (r₀ - ![x 0, x 1, x 2])) Ls 0 := by
    have heq : (fun x : Fin 6 → ℝ ↦ (r₀ - ![x 0, x 1, x 2]) ⬝ᵥ (r₀ - ![x 0, x 1, x 2])) =
        fun x ↦ (r₀ 0 - x 0) * (r₀ 0 - x 0) + (r₀ 1 - x 1) * (r₀ 1 - x 1) +
          (r₀ 2 - x 2) * (r₀ 2 - x 2) := by
      ext x; simp [dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact ((hrc_sq 0).add (hrc_sq 1)).add (hrc_sq 2)
  have h0 : (r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2]) ⬝ᵥ
      (r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2]) = s₀ := by
    have hz : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
    simp [s₀, hz]
  have hγ_deriv : HasFDerivAt
      (fun x : Fin 6 → ℝ ↦
        μ / Real.sqrt ((r₀ - ![x 0, x 1, x 2]) ⬝ᵥ (r₀ - ![x 0, x 1, x 2])) ^ 3)
      ((-(3 * μ) / (2 * R₀ ^ 5)) • Ls) 0 := by
    have houter : HasDerivAt (fun s : ℝ ↦ μ / Real.sqrt s ^ 3)
        (-(3 * μ) / (2 * R₀ ^ 5))
        ((r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2]) ⬝ᵥ
          (r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2])) := by
      rw [h0]
      exact hasDerivAt_div_sqrt_cube (μ := μ) hs₀
    have hcomp := houter.comp_hasFDerivAt (0 : Fin 6 → ℝ) hs_deriv
    exact hcomp
  have hevDot : ∀ k : Fin 3, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦
        (-(μ / R₀ ^ 3) * r₀ k +
          (μ / Real.sqrt ((r₀ - ![x 0, x 1, x 2]) ⬝ᵥ (r₀ - ![x 0, x 1, x 2])) ^ 3) *
            (r₀ k - x ⟨k.1, by omega⟩)))
      (G k 0 • p 0 + G k 1 • p 1 + G k 2 • p 2) 0 := fun k ↦ by
    have hadd := (hasFDerivAt_const (-(μ / R₀ ^ 3) * r₀ k) (0 : Fin 6 → ℝ)).add
      (hγ_deriv.mul (hrc_coord k))
    have hder : (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) +
        ((μ / Real.sqrt ((r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2]) ⬝ᵥ
          (r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2])) ^ 3) •
          (-p ⟨k.1, by omega⟩) +
        (r₀ k - (0 : Fin 6 → ℝ) ⟨k.1, by omega⟩) • ((-(3 * μ) / (2 * R₀ ^ 5)) • Ls)) =
        G k 0 • p 0 + G k 1 • p 1 + G k 2 • p 2 := by
      rw [h0]
      ext v
      have hG : ∀ j : Fin 3, G k j =
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ k * r₀ j) - if k = j then 1 else 0) := fun j ↦ by
        simp only [G, rendezvousGravityGradient_eq, R₀, s₀, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
      simp only [zero_add, add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
        p, Ls, ContinuousLinearMap.proj_apply, hG]
      change (μ / R₀ ^ 3) * -(v ⟨k.1, by omega⟩) +
          r₀ k * (-(3 * μ) / (2 * R₀ ^ 5) *
            (-2 * r₀ 0 * v 0 + -2 * r₀ 1 * v 1 + -2 * r₀ 2 * v 2)) =
        (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ k * r₀ 0) - if k = 0 then 1 else 0) * v 0 +
        (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ k * r₀ 1) - if k = 1 then 1 else 0) * v 1 +
        (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ k * r₀ 2) - if k = 2 then 1 else 0) * v 2
      fin_cases k
      · change (μ / R₀ ^ 3) * -(v 0) +
            r₀ 0 * (-(3 * μ) / (2 * R₀ ^ 5) *
              (-2 * r₀ 0 * v 0 + -2 * r₀ 1 * v 1 + -2 * r₀ 2 * v 2)) =
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 0 * r₀ 0) - 1) * v 0 +
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 0 * r₀ 1) - 0) * v 1 +
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 0 * r₀ 2) - 0) * v 2
        field_simp [hR₀_ne]; ring
      · change (μ / R₀ ^ 3) * -(v 1) +
            r₀ 1 * (-(3 * μ) / (2 * R₀ ^ 5) *
              (-2 * r₀ 0 * v 0 + -2 * r₀ 1 * v 1 + -2 * r₀ 2 * v 2)) =
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 1 * r₀ 0) - 0) * v 0 +
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 1 * r₀ 1) - 1) * v 1 +
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 1 * r₀ 2) - 0) * v 2
        field_simp [hR₀_ne]; ring
      · change (μ / R₀ ^ 3) * -(v 2) +
            r₀ 2 * (-(3 * μ) / (2 * R₀ ^ 5) *
              (-2 * r₀ 0 * v 0 + -2 * r₀ 1 * v 1 + -2 * r₀ 2 * v 2)) =
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 2 * r₀ 0) - 0) * v 0 +
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 2 * r₀ 1) - 0) * v 1 +
          (μ / R₀ ^ 3) * ((3 / R₀ ^ 2) * (r₀ 2 * r₀ 2) - 1) * v 2
        field_simp [hR₀_ne]; ring
    rw [hder] at hadd
    exact hadd
  have hfun_ev : ∀ (k : Fin 3),
      (fun x : Fin 6 → ℝ ↦ rendezvousRelativeContinuousRHS μ m₀ r₀ x 0 ⟨k.1 + 3, by omega⟩) =
        fun x ↦ -(μ / R₀ ^ 3) * r₀ k +
          (μ / Real.sqrt ((r₀ - ![x 0, x 1, x 2]) ⬝ᵥ (r₀ - ![x 0, x 1, x 2])) ^ 3) *
            (r₀ k - x ⟨k.1, by omega⟩) := fun k ↦ by
    ext x
    have her : (![x 0, x 1, x 2] : Fin 3 → ℝ) k = x ⟨k.1, by omega⟩ := by
      fin_cases k <;> rfl
    have heval : rendezvousRelativeContinuousRHS μ m₀ r₀ x 0 ⟨k.1 + 3, by omega⟩ =
        (-(μ / R₀ ^ 3) • r₀ +
          (μ / Real.sqrt ((r₀ - ![x 0, x 1, x 2]) ⬝ᵥ (r₀ - ![x 0, x 1, x 2])) ^ 3) •
            (r₀ - ![x 0, x 1, x 2]) - (1 / m₀) • (0 : Fin 3 → ℝ)) k := by
      fin_cases k <;> rfl
    rw [heval]
    simp only [smul_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      sub_zero, smul_eq_mul, neg_mul, her]
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · have hfun : (fun x : Fin 6 → ℝ ↦ rendezvousRelativeContinuousRHS μ m₀ r₀ x 0 0) =
        fun x ↦ x 3 := by ext x; simp [rendezvousRelativeContinuousRHS_def]
    have hL : p 0 ∘SL (rendezvousLinearA0 G).toLin'.toContinuousLinearMap = p 3 := by
      ext v; simp [p, rendezvousLinearA0, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]; exact (p 3).hasFDerivAt
  · have hfun : (fun x : Fin 6 → ℝ ↦ rendezvousRelativeContinuousRHS μ m₀ r₀ x 0 1) =
        fun x ↦ x 4 := by ext x; simp [rendezvousRelativeContinuousRHS_def]
    have hL : p 1 ∘SL (rendezvousLinearA0 G).toLin'.toContinuousLinearMap = p 4 := by
      ext v; simp [p, rendezvousLinearA0, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]; exact (p 4).hasFDerivAt
  · have hfun : (fun x : Fin 6 → ℝ ↦ rendezvousRelativeContinuousRHS μ m₀ r₀ x 0 2) =
        fun x ↦ x 5 := by ext x; simp [rendezvousRelativeContinuousRHS_def]
    have hL : p 2 ∘SL (rendezvousLinearA0 G).toLin'.toContinuousLinearMap = p 5 := by
      ext v; simp [p, rendezvousLinearA0, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    dsimp; rw [hfun, hL]; exact (p 5).hasFDerivAt
  · have hL : p 3 ∘SL (rendezvousLinearA0 G).toLin'.toContinuousLinearMap =
        G 0 0 • p 0 + G 0 1 • p 1 + G 0 2 • p 2 := by
      ext v; simp [p, rendezvousLinearA0, Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc]
    dsimp; rw [hL]; exact (hfun_ev 0).symm ▸ hevDot 0
  · have hL : p 4 ∘SL (rendezvousLinearA0 G).toLin'.toContinuousLinearMap =
        G 1 0 • p 0 + G 1 1 • p 1 + G 1 2 • p 2 := by
      ext v; simp [p, rendezvousLinearA0, Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc]
    dsimp; rw [hL]; exact (hfun_ev 1).symm ▸ hevDot 1
  · have hL : p 5 ∘SL (rendezvousLinearA0 G).toLin'.toContinuousLinearMap =
        G 2 0 • p 0 + G 2 1 • p 1 + G 2 2 • p 2 := by
      ext v; simp [p, rendezvousLinearA0, Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc]
    dsimp; rw [hL]; exact (hfun_ev 2).symm ▸ hevDot 2

/-- The state Jacobian `linearizedStateMatrix (rendezvousRelativeDiscreteStep μ m₀ dt r₀)` at
`(0, 0)` equals `rendezvousRelativeLinearA (rendezvousGravityGradient μ r₀) dt` for any nonzero
target position `r₀ ≠ 0`. -/
theorem rendezvousRelativeDiscreteStep_linearizedStateMatrix (μ m₀ dt : ℝ) {r₀ : Fin 3 → ℝ}
    (hr₀ : r₀ ≠ 0) :
    linearizedStateMatrix (rendezvousRelativeDiscreteStep μ m₀ dt r₀) =
      rendezvousRelativeLinearA (rendezvousGravityGradient μ r₀) dt := by
  have hA : 1 + dt • rendezvousLinearA0 (rendezvousGravityGradient μ r₀) =
      rendezvousRelativeLinearA (rendezvousGravityGradient μ r₀) dt := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rendezvousLinearA0, rendezvousRelativeLinearA_eq]
  have hderiv := hasFDerivAt_eulerStep_state (dt := dt)
    (rendezvousRelativeContinuousRHS_state_hasFDerivAt μ m₀ hr₀)
  rw [hA] at hderiv
  exact linearizedStateMatrix_eq_of_hasFDerivAt hderiv

/-- The input Jacobian `linearizedInputMatrix (rendezvousRelativeDiscreteStep μ m₀ dt r₀)` at
`(0, 0)` equals `rendezvousRelativeLinearB m₀ dt`. -/
theorem rendezvousRelativeDiscreteStep_linearizedInputMatrix (μ m₀ dt : ℝ) (r₀ : Fin 3 → ℝ) :
    linearizedInputMatrix (rendezvousRelativeDiscreteStep μ m₀ dt r₀) =
      rendezvousRelativeLinearB m₀ dt := by
  refine linearizedInputMatrix_eq_of_hasFDerivAt (hasFDerivAt_mulVec_const_zero fun u ↦ ?_)
  have hzero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  ext i
  fin_cases i <;>
    simp [rendezvousRelativeDiscreteStep_apply, rendezvousRelativeContinuousRHS_def,
      rendezvousRelativeLinearB_eq, hzero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      div_eq_mul_inv, mul_assoc]

/-- For nonzero target position `r₀ ≠ 0`, nonzero step size `dt ≠ 0`, and nonzero chaser mass
`m₀ ≠ 0`, the Jacobian linearization of `rendezvousRelativeDiscreteStep μ m₀ dt r₀` around `(0, 0)`
satisfies Assumption 3 (`LinearizationControllable`). -/
theorem rendezvousRelativeDiscreteStep_linearizationControllable (μ : ℝ) {r₀ : Fin 3 → ℝ}
    (hr₀ : r₀ ≠ 0) {m₀ dt : ℝ} (hdt : dt ≠ 0) (hm₀ : m₀ ≠ 0) :
    LinearizationControllable (rendezvousRelativeDiscreteStep μ m₀ dt r₀) := by
  rw [linearizationControllable_def,
    rendezvousRelativeDiscreteStep_linearizedStateMatrix μ m₀ dt hr₀,
    rendezvousRelativeDiscreteStep_linearizedInputMatrix μ m₀ dt r₀]
  exact rendezvousRelativeLinearized_isControllable (rendezvousGravityGradient μ r₀) hdt hm₀

/-- Local $C^2$ smoothness of the nonlinear discrete-time relative rendezvous dynamics
`rendezvousRelativeDiscreteStep μ m₀ dt r₀` around `(0, 0)` whenever the target position
`r₀` is nonzero (`r₀ ≠ 0`). -/
theorem rendezvousRelativeDiscreteStep_contDiffAt (μ m₀ dt : ℝ) {r₀ : Fin 3 → ℝ}
    (hr₀ : r₀ ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (rendezvousRelativeDiscreteStep μ m₀ dt r₀)) (0, 0) := by
  have hx : ∀ k : Fin 6, ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ p.1 k) (0, 0) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) k).comp contDiff_fst).contDiffAt
  have hu : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ p.2 k) (0, 0) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp contDiff_snd).contDiffAt
  have hs₀ : 0 < r₀ ⬝ᵥ r₀ := dotProduct_self_pos_of_ne_zero hr₀
  have hR₀_ne : Real.sqrt (r₀ ⬝ᵥ r₀) ≠ 0 := (Real.sqrt_pos.mpr hs₀).ne'
  have hrc : ∀ k : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦ r₀ k - p.1 ⟨k.1, by omega⟩) (0, 0) := fun k ↦
    contDiffAt_const.sub (hx ⟨k.1, by omega⟩)
  have hs : ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        (r₀ - ![p.1 0, p.1 1, p.1 2]) ⬝ᵥ (r₀ - ![p.1 0, p.1 1, p.1 2])) (0, 0) := by
    have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        (r₀ - ![p.1 0, p.1 1, p.1 2]) ⬝ᵥ (r₀ - ![p.1 0, p.1 1, p.1 2])) =
        fun p ↦ (r₀ 0 - p.1 0) * (r₀ 0 - p.1 0) + (r₀ 1 - p.1 1) * (r₀ 1 - p.1 1) +
          (r₀ 2 - p.1 2) * (r₀ 2 - p.1 2) := by
      ext p; simp [dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact (((hrc 0).mul (hrc 0)).add ((hrc 1).mul (hrc 1))).add ((hrc 2).mul (hrc 2))
  have hs_zero : (r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2]) ⬝ᵥ
      (r₀ - ![(0 : Fin 6 → ℝ) 0, (0 : Fin 6 → ℝ) 1, (0 : Fin 6 → ℝ) 2]) = r₀ ⬝ᵥ r₀ := by
    have hz : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
    simp [hz]
  have hsqrt : ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Real.sqrt ((r₀ - ![p.1 0, p.1 1, p.1 2]) ⬝ᵥ (r₀ - ![p.1 0, p.1 1, p.1 2]))) (0, 0) :=
    hs.sqrt (by rw [hs_zero]; exact hs₀.ne')
  have hinv_Rcube : ContDiffAt ℝ 2
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        μ / Real.sqrt ((r₀ - ![p.1 0, p.1 1, p.1 2]) ⬝ᵥ
          (r₀ - ![p.1 0, p.1 1, p.1 2])) ^ 3) (0, 0) :=
    contDiffAt_const.div (hsqrt.pow 3) (by rw [hs_zero]; exact pow_ne_zero 3 hR₀_ne)
  let R₀ := Real.sqrt (r₀ ⬝ᵥ r₀)
  have hev_step : ∀ k : Fin 3,
      (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (rendezvousRelativeDiscreteStep μ m₀ dt r₀) p ⟨k.1 + 3, by omega⟩) =
        fun p ↦ p.1 ⟨k.1 + 3, by omega⟩ + dt * (-(μ / R₀ ^ 3) * r₀ k +
          (μ / Real.sqrt ((r₀ - ![p.1 0, p.1 1, p.1 2]) ⬝ᵥ
            (r₀ - ![p.1 0, p.1 1, p.1 2])) ^ 3) * (r₀ k - p.1 ⟨k.1, by omega⟩) -
          (1 / m₀) * p.2 k) := fun k ↦ by
    ext p
    have her : (![p.1 0, p.1 1, p.1 2] : Fin 3 → ℝ) k = p.1 ⟨k.1, by omega⟩ := by
      fin_cases k <;> rfl
    have heval : Function.uncurry (rendezvousRelativeDiscreteStep μ m₀ dt r₀) p
          ⟨k.1 + 3, by omega⟩ =
        p.1 ⟨k.1 + 3, by omega⟩ + dt * ((-(μ / R₀ ^ 3) • r₀ +
          (μ / Real.sqrt ((r₀ - ![p.1 0, p.1 1, p.1 2]) ⬝ᵥ
            (r₀ - ![p.1 0, p.1 1, p.1 2])) ^ 3) • (r₀ - ![p.1 0, p.1 1, p.1 2]) -
          (1 / m₀) • p.2) k) := by
      fin_cases k <;> rfl
    rw [heval]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_mul, her]
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (rendezvousRelativeDiscreteStep μ m₀ dt r₀) p 0) =
        fun p ↦ p.1 0 + dt * p.1 3 := by
      ext p; simp [Function.uncurry, rendezvousRelativeDiscreteStep_apply,
        rendezvousRelativeContinuousRHS_def]
    dsimp; rw [heq]; exact (hx 0).add (contDiffAt_const.mul (hx 3))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (rendezvousRelativeDiscreteStep μ m₀ dt r₀) p 1) =
        fun p ↦ p.1 1 + dt * p.1 4 := by
      ext p; simp [Function.uncurry, rendezvousRelativeDiscreteStep_apply,
        rendezvousRelativeContinuousRHS_def]
    dsimp; rw [heq]; exact (hx 1).add (contDiffAt_const.mul (hx 4))
  · have heq : (fun p : (Fin 6 → ℝ) × (Fin 3 → ℝ) ↦
        Function.uncurry (rendezvousRelativeDiscreteStep μ m₀ dt r₀) p 2) =
        fun p ↦ p.1 2 + dt * p.1 5 := by
      ext p; simp [Function.uncurry, rendezvousRelativeDiscreteStep_apply,
        rendezvousRelativeContinuousRHS_def]
    dsimp; rw [heq]; exact (hx 2).add (contDiffAt_const.mul (hx 5))
  · exact (hev_step 0).symm ▸ (hx 3).add (contDiffAt_const.mul
      (((contDiffAt_const.add (hinv_Rcube.mul (hrc 0))).sub (contDiffAt_const.mul (hu 0)))))
  · exact (hev_step 1).symm ▸ (hx 4).add (contDiffAt_const.mul
      (((contDiffAt_const.add (hinv_Rcube.mul (hrc 1))).sub (contDiffAt_const.mul (hu 1)))))
  · exact (hev_step 2).symm ▸ (hx 5).add (contDiffAt_const.mul
      (((contDiffAt_const.add (hinv_Rcube.mul (hrc 2))).sub (contDiffAt_const.mul (hu 2)))))

private lemma rendezvousStepSize_eq : rendezvousStepSize = 2 := rfl

/-- **End-to-end local nonlinear LQR verification for spacecraft rendezvous**: applying
`existsUnique_posDef_dare_of_posDef` and `local_nonlinear_lqr_ellipsoid_invariant_of_contDiff`
directly to the nonlinear discrete-time relative rendezvous dynamics
`f = rendezvousRelativeDiscreteStep earthGravParam m₀ rendezvousStepSize`
`targetInitialInertialPosVel.1` at the Table 2 target position for any nonzero chaser mass
`m₀ ≠ 0` (with `Q = 1`, `R = 1`) yields controllability of the gravity-gradient linearization,
a positive-definite stabilizing DARE solution `P`, and positively invariant strictly decreasing
terminal ellipsoids around `(0, 0)`. -/
theorem rendezvous_nonlinear_local_lqr_nonvacuous {m₀ : ℝ} (hm₀ : m₀ ≠ 0) :
    let f := rendezvousRelativeDiscreteStep earthGravParam m₀ rendezvousStepSize
      targetInitialInertialPosVel.1
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1
    let R : Matrix (Fin 3) (Fin 3) ℝ := 1
    LinearizationControllable f ∧
      ∃ P : Matrix (Fin 6) (Fin 6) ℝ,
        Matrix.IsStabilizingDARE (linearizedStateMatrix f) (linearizedInputMatrix f) Q R P ∧
        P.PosDef ∧
          (let π_loc := fun x ↦
              -(Matrix.lqrGain (linearizedStateMatrix f) (linearizedInputMatrix f) R P *ᵥ x)
           let W := fun x ↦ x ⬝ᵥ (P *ᵥ x)
           ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ →
             (0 : Fin 6 → ℝ) ∈ interior (Dynamics.hittingLevelSet W M) ∧
             Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_loc x)) Set.univ
               (Dynamics.hittingLevelSet W M) ∧
             (∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ →
               η ≤ W x - W (f x (π_loc x)))) := by
  intro f Q R
  have hQ : Q.PosDef := PosDef.one
  have hR : R.PosDef := PosDef.one
  have hdt : rendezvousStepSize ≠ 0 := by rw [rendezvousStepSize_eq]; norm_num
  have hr₀ : targetInitialInertialPosVel.1 ≠ 0 := targetInitialInertialPos_ne_zero
  have hctrl : LinearizationControllable f :=
    rendezvousRelativeDiscreteStep_linearizationControllable earthGravParam hr₀ hdt hm₀
  have hf0 : f 0 0 = 0 :=
    rendezvousRelativeDiscreteStep_zero earthGravParam m₀ rendezvousStepSize
      targetInitialInertialPosVel.1
  have hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) :=
    rendezvousRelativeDiscreteStep_contDiffAt earthGravParam m₀ rendezvousStepSize hr₀
  obtain ⟨P, ⟨hP, hP_pos⟩, -⟩ :=
    existsUnique_posDef_dare_of_posDef hQ hR (linearizationControllable_def f ▸ hctrl)
  exact ⟨hctrl, P, hP, hP_pos,
    local_nonlinear_lqr_ellipsoid_invariant_of_contDiff hf0 hfsmooth hQ hR hP hP_pos⟩

end RendezvousLinearization

end Papers.arxiv_2510_08854
