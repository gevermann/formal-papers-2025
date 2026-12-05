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

public import Papers.arxiv_2510_08854.SpaceApplications
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mars Powered Soft-Landing Dynamics, Coordinate Normalization, and Cost Conjugacy

Formalization of Sections 4.3 and 5.3 (and Table 1) of Abhijeet, Mohamed Naveed Gul Mohamed,
Aayushman Sharma, and Suman Chakravorty, *Optimal Control with Lyapunov Stability Guarantees for
Space Applications* (`arXiv:2510.08854`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Continuous and Euler-discretized 6-DOF Mars soft-landing dynamics**: `marsGravityVec`,
   `softLandingContinuousRHS`, `softLandingDiscreteStep`, hovering-thrust equilibrium
   characterization `softLanding_no_zero_thrust_equilibrium`, and non-existence of full-state
   equilibrium `softLandingContinuousRHS_ne_zero_of_pos`.
2. **Smoothness away from singularities**: `softLandingContinuousRHS_contDiffAt` establishing
   $C^2$ regularity whenever $\cos \theta \ne 0$, $m \ne 0$, and $\boldsymbol{u} \ne 0$.
3. **Table 1 initial conditions and exponential altitude penalty**: `softLandingInitialAttitudeDeg`,
   `softLandingInitialAttitudeRad`, `softLandingInitialPosVel`, `softLandingInitialState13`,
   `softLandingInitialAttitudeRad_cos_pitch_ne_zero`, `softLandingAltitudePenalty`, and
   `softLandingPenalizedCost`.
4. **Coordinate normalization and exact dynamics/cost conjugacy**: `softLandingNormalizeState`,
   `softLandingDenormalizeState`, `softLandingNormalizeControl`, `softLandingDenormalizeControl`,
   `softLandingScaleStateMatrix`, `softLandingScaleControlMatrix`,
   `softLandingNormalizedContinuousRHS`, `softLandingNormalizedDiscreteStep`,
   `softLandingNormalizedPenalizedCost`, `softLandingNormalizeState_discreteStep`, and
   `softLandingPenalizedCost_conjugacy`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2510_08854

section SoftLanding

/-- Mars surface gravitational acceleration vector
$\boldsymbol{g}_{\mathrm{ref}} = [0, 0, -3.7114]^T\;\mathrm{m}/\mathrm{s}^2$ (Section 4.3). -/
def marsGravityVec : Fin 3 → ℝ :=
  ![0, 0, -3.7114]

/-- Mars gravitational acceleration vector is nonzero. -/
theorem marsGravityVec_ne_zero : marsGravityVec ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  norm_num [marsGravityVec] at h2

/-- Continuous-time right-hand side for Mars 6-DOF powered soft-landing (Section 4.3) with
13-dimensional state $x = [\psi, \theta, \phi, \omega_1, \omega_2, \omega_3, r_1, r_2, r_3,
v_1, v_2, v_3, m]^T \in \mathbb{R}^{13}$ and 6-dimensional control input
$[\boldsymbol{M}; \boldsymbol{u}] = [M_1, M_2, M_3, u_1, u_2, u_3]^T \in \mathbb{R}^6$. -/
noncomputable def softLandingContinuousRHS (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar : ℝ) (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) : Fin 13 → ℝ :=
  let ω : Fin 3 → ℝ := ![x 3, x 4, x 5]; let v : Fin 3 → ℝ := ![x 9, x 10, x 11]
  let m : ℝ := x 12
  let M : Fin 3 → ℝ := ![u 0, u 1, u 2]; let thrust : Fin 3 → ℝ := ![u 3, u 4, u 5]
  let eDot : Fin 3 → ℝ := euler321KinematicMatrix (x 0) (x 1) (x 2) *ᵥ ω
  let ωDot : Fin 3 → ℝ := -(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)) + J⁻¹ *ᵥ M
  let rDot : Fin 3 → ℝ := v
  let vDot : Fin 3 → ℝ := (1 / m) • thrust + marsGravityVec
  let mDot : ℝ := -(Real.sqrt (thrust ⬝ᵥ thrust) / (isp * gRefScalar))
  ![eDot 0, eDot 1, eDot 2, ωDot 0, ωDot 1, ωDot 2,
    rDot 0, rDot 1, rDot 2, vDot 0, vDot 1, vDot 2, mDot]

/-- Defining expression for `softLandingContinuousRHS`. -/
theorem softLandingContinuousRHS_def (J : Matrix (Fin 3) (Fin 3) ℝ) (isp gRefScalar : ℝ)
    (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) :
    softLandingContinuousRHS J isp gRefScalar x u =
      let ω : Fin 3 → ℝ := ![x 3, x 4, x 5]; let v : Fin 3 → ℝ := ![x 9, x 10, x 11]
      let m : ℝ := x 12
      let M : Fin 3 → ℝ := ![u 0, u 1, u 2]; let thrust : Fin 3 → ℝ := ![u 3, u 4, u 5]
      let eDot : Fin 3 → ℝ := euler321KinematicMatrix (x 0) (x 1) (x 2) *ᵥ ω
      let ωDot : Fin 3 → ℝ := -(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)) + J⁻¹ *ᵥ M
      let rDot : Fin 3 → ℝ := v
      let vDot : Fin 3 → ℝ := (1 / m) • thrust + marsGravityVec
      let mDot : ℝ := -(Real.sqrt (thrust ⬝ᵥ thrust) / (isp * gRefScalar))
      ![eDot 0, eDot 1, eDot 2, ωDot 0, ωDot 1, ωDot 2,
        rDot 0, rDot 1, rDot 2, vDot 0, vDot 1, vDot 2, mDot] := rfl

/-- Explicit Euler discrete-time dynamics for Mars soft-landing with step size $\Delta t$. -/
noncomputable def softLandingDiscreteStep (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar dt : ℝ) : (Fin 13 → ℝ) → (Fin 6 → ℝ) → (Fin 13 → ℝ) :=
  eulerStep (softLandingContinuousRHS J isp gRefScalar) dt

/-- Defining expression for `softLandingDiscreteStep`. -/
theorem softLandingDiscreteStep_def (J : Matrix (Fin 3) (Fin 3) ℝ) (isp gRefScalar dt : ℝ) :
    softLandingDiscreteStep J isp gRefScalar dt =
      eulerStep (softLandingContinuousRHS J isp gRefScalar) dt := rfl

/-- Pointwise evaluation of `softLandingDiscreteStep`. -/
@[simp, grind =]
lemma softLandingDiscreteStep_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (isp gRefScalar dt : ℝ)
    (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) :
    softLandingDiscreteStep J isp gRefScalar dt x u =
      x + dt • softLandingContinuousRHS J isp gRefScalar x u := rfl

/-- Hover thrust equilibrium characterization (Section 5.3): for positive lander mass $m > 0$,
translational acceleration $\frac{1}{m}\boldsymbol{u} + \boldsymbol{g}_{\mathrm{ref}}$ vanishes
if and only if $\boldsymbol{u} = -m \boldsymbol{g}_{\mathrm{ref}}$, so zero thrust cannot hold
the lander in equilibrium. -/
theorem softLanding_no_zero_thrust_equilibrium {m : ℝ} (hm : 0 < m) (u : Fin 3 → ℝ) :
    (1 / m) • u + marsGravityVec = 0 ↔ u = -(m • marsGravityVec) := by
  have hm0 : m ≠ 0 := hm.ne'
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h2 : m • ((1 / m) • u) = m • (-marsGravityVec) :=
      congrArg (m • ·) (eq_neg_of_add_eq_zero_left h)
    rwa [smul_smul, one_div, mul_inv_cancel₀ hm0, one_smul, smul_neg] at h2
  · rintro rfl; rw [smul_neg, smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul, neg_add_cancel]

/-- Non-existence of full 13-state equilibrium for Mars soft-landing (Section 5.3): whenever
$I_{\mathrm{sp}} > 0$, $g_{\mathrm{ref}} > 0$, and $m = x_{12} > 0$, vanishing translational
acceleration forces $\boldsymbol{u} = -m \boldsymbol{g}_{\mathrm{ref}} \ne 0$, which forces
$\dot{m} < 0$, making linearization about a full-state equilibrium point infeasible. -/
theorem softLandingContinuousRHS_ne_zero_of_pos (J : Matrix (Fin 3) (Fin 3) ℝ)
    {isp gRefScalar : ℝ} (hisp : 0 < isp) (hg : 0 < gRefScalar)
    (x : Fin 13 → ℝ) (hm : 0 < x 12) (u : Fin 6 → ℝ) :
    softLandingContinuousRHS J isp gRefScalar x u ≠ 0 := by
  intro h
  let thrust : Fin 3 → ℝ := ![u 3, u 4, u 5]
  have hv : (1 / x 12) • thrust + marsGravityVec = 0 := by
    ext j; fin_cases j <;> [simpa [softLandingContinuousRHS, thrust] using congrFun h 9;
      simpa [softLandingContinuousRHS, thrust] using congrFun h 10;
      simpa [softLandingContinuousRHS, thrust] using congrFun h 11]
  have hthrust := (softLanding_no_zero_thrust_equilibrium hm thrust).mp hv
  have ht2 : thrust 2 = 3.7114 * x 12 := by
    have h2 := congrFun hthrust 2
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, marsGravityVec, Matrix.cons_val] at h2
    linarith
  have hdot_pos : 0 < thrust ⬝ᵥ thrust := by
    have hsum : thrust ⬝ᵥ thrust =
        thrust 0 * thrust 0 + thrust 1 * thrust 1 + thrust 2 * thrust 2 := by
      simp [dotProduct, Fin.sum_univ_three, add_assoc]
    nlinarith [mul_self_nonneg (thrust 0), mul_self_nonneg (thrust 1),
      mul_pos (by linarith : 0 < thrust 2) (by linarith : 0 < thrust 2)]
  have hm_dot : -(Real.sqrt (thrust ⬝ᵥ thrust) / (isp * gRefScalar)) = 0 := by
    simpa [softLandingContinuousRHS, thrust] using congrFun h 12
  linarith [div_pos (Real.sqrt_pos.mpr hdot_pos) (mul_pos hisp hg)]

private lemma dotProduct_self_pos_of_ne_zero_sl {v : Fin 3 → ℝ} (hv : v ≠ 0) :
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

/-- Smoothness away from singularities: `softLandingContinuousRHS J isp gRefScalar` is $C^2$ at
`(x, u)` whenever $\cos(x_1) \ne 0$, $x_{12} \ne 0$, and the thrust vector
$[u_3, u_4, u_5]^T \ne 0$. -/
theorem softLandingContinuousRHS_contDiffAt (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar : ℝ) {x : Fin 13 → ℝ} {u : Fin 6 → ℝ}
    (hcos : Real.cos (x 1) ≠ 0) (hm : x 12 ≠ 0) (hthrust : (![u 3, u 4, u 5] : Fin 3 → ℝ) ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (softLandingContinuousRHS J isp gRefScalar)) (x, u) := by
  have hx : ∀ k : Fin 13,
      ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ p.1 k) (x, u) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 13 ↦ ℝ) k).comp contDiff_fst).contDiffAt
  have hu : ∀ k : Fin 6,
      ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ p.2 k) (x, u) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) k).comp contDiff_snd).contDiffAt
  have hsin1 : ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ Real.sin (p.1 1)) (x, u) :=
    Real.contDiff_sin.contDiffAt.comp (x, u) (hx 1)
  have hcos1 : ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ Real.cos (p.1 1)) (x, u) :=
    Real.contDiff_cos.contDiffAt.comp (x, u) (hx 1)
  have hsin2 : ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ Real.sin (p.1 2)) (x, u) :=
    Real.contDiff_sin.contDiffAt.comp (x, u) (hx 2)
  have hcos2 : ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ Real.cos (p.1 2)) (x, u) :=
    Real.contDiff_cos.contDiffAt.comp (x, u) (hx 2)
  have hinv_cos : ContDiffAt ℝ 2
      (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ 1 / Real.cos (p.1 1)) (x, u) :=
    contDiffAt_const.div hcos1 hcos
  have hJω : ∀ j : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ (J *ᵥ ![p.1 3, p.1 4, p.1 5]) j) (x, u) :=
    fun j ↦ by
      have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ (J *ᵥ ![p.1 3, p.1 4, p.1 5]) j) =
          fun p ↦ J j 0 * p.1 3 + J j 1 * p.1 4 + J j 2 * p.1 5 := by
        ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact ((contDiffAt_const.mul (hx 3)).add (contDiffAt_const.mul (hx 4))).add
        (contDiffAt_const.mul (hx 5))
  have hcross : ∀ k : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5]) k) (x, u) :=
    fun k ↦ by
      fin_cases k
      · exact ((hx 4).mul (hJω 2)).sub ((hx 5).mul (hJω 1))
      · exact ((hx 5).mul (hJω 0)).sub ((hx 3).mul (hJω 2))
      · exact ((hx 3).mul (hJω 1)).sub ((hx 4).mul (hJω 0))
  have hωDot : ∀ k : Fin 3, ContDiffAt ℝ 2
      (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5])) +
          J⁻¹ *ᵥ ![p.2 0, p.2 1, p.2 2]) k) (x, u) := fun k ↦ by
    have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5] (J *ᵥ ![p.1 3, p.1 4, p.1 5])) +
          J⁻¹ *ᵥ ![p.2 0, p.2 1, p.2 2]) k) =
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
  have hinv_m : ContDiffAt ℝ 2 (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦ 1 / p.1 12) (x, u) :=
    contDiffAt_const.div (hx 12) hm
  have hthrust_sq : ContDiffAt ℝ 2
      (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        (![p.2 3, p.2 4, p.2 5] : Fin 3 → ℝ) ⬝ᵥ ![p.2 3, p.2 4, p.2 5]) (x, u) := by
    have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        (![p.2 3, p.2 4, p.2 5] : Fin 3 → ℝ) ⬝ᵥ ![p.2 3, p.2 4, p.2 5]) =
        fun p ↦ p.2 3 * p.2 3 + p.2 4 * p.2 4 + p.2 5 * p.2 5 := by
      ext p; simp [dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact (((hu 3).mul (hu 3)).add ((hu 4).mul (hu 4))).add ((hu 5).mul (hu 5))
  have hthrust_ne : ((![u 3, u 4, u 5] : Fin 3 → ℝ) ⬝ᵥ ![u 3, u 4, u 5]) ≠ 0 :=
    (dotProduct_self_pos_of_ne_zero_sl hthrust).ne'
  have hsqrt_thrust : ContDiffAt ℝ 2
      (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Real.sqrt ((![p.2 3, p.2 4, p.2 5] : Fin 3 → ℝ) ⬝ᵥ ![p.2 3, p.2 4, p.2 5])) (x, u) :=
    hthrust_sq.sqrt hthrust_ne
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 0) =
        fun p ↦ 1 / Real.cos (p.1 1) * Real.sin (p.1 2) * p.1 4 +
          1 / Real.cos (p.1 1) * Real.cos (p.1 2) * p.1 5 := by
      ext p
      simp [Function.uncurry, softLandingContinuousRHS_def, euler321KinematicMatrix_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp; rw [heq]
    exact ((hinv_cos.mul hsin2).mul (hx 4)).add ((hinv_cos.mul hcos2).mul (hx 5))
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 1) =
        fun p ↦ 1 / Real.cos (p.1 1) * (Real.cos (p.1 1) * Real.cos (p.1 2)) * p.1 4 +
          1 / Real.cos (p.1 1) * -(Real.cos (p.1 1) * Real.sin (p.1 2)) * p.1 5 := by
      ext p
      simp [Function.uncurry, softLandingContinuousRHS_def, euler321KinematicMatrix_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp; rw [heq]
    exact ((hinv_cos.mul (hcos1.mul hcos2)).mul (hx 4)).add
      ((hinv_cos.mul (hcos1.mul hsin2).neg).mul (hx 5))
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 2) =
        fun p ↦ 1 / Real.cos (p.1 1) * Real.cos (p.1 1) * p.1 3 +
          1 / Real.cos (p.1 1) * (Real.sin (p.1 1) * Real.sin (p.1 2)) * p.1 4 +
          1 / Real.cos (p.1 1) * (Real.sin (p.1 1) * Real.cos (p.1 2)) * p.1 5 := by
      ext p
      simp [Function.uncurry, softLandingContinuousRHS_def, euler321KinematicMatrix_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    dsimp; rw [heq]
    exact (((hinv_cos.mul hcos1).mul (hx 3)).add
      ((hinv_cos.mul (hsin1.mul hsin2)).mul (hx 4))).add
      ((hinv_cos.mul (hsin1.mul hcos2)).mul (hx 5))
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 3) =
        fun p ↦ (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5]
          (J *ᵥ ![p.1 3, p.1 4, p.1 5])) + J⁻¹ *ᵥ ![p.2 0, p.2 1, p.2 2]) 0 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact hωDot 0
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 4) =
        fun p ↦ (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5]
          (J *ᵥ ![p.1 3, p.1 4, p.1 5])) + J⁻¹ *ᵥ ![p.2 0, p.2 1, p.2 2]) 1 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact hωDot 1
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 5) =
        fun p ↦ (-(J⁻¹ *ᵥ crossProduct ![p.1 3, p.1 4, p.1 5]
          (J *ᵥ ![p.1 3, p.1 4, p.1 5])) + J⁻¹ *ᵥ ![p.2 0, p.2 1, p.2 2]) 2 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact hωDot 2
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 6) = fun p ↦ p.1 9 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact hx 9
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 7) = fun p ↦ p.1 10 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact hx 10
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 8) = fun p ↦ p.1 11 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact hx 11
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 9) =
        fun p ↦ (1 / p.1 12) * p.2 3 + marsGravityVec 0 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact (hinv_m.mul (hu 3)).add contDiffAt_const
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 10) =
        fun p ↦ (1 / p.1 12) * p.2 4 + marsGravityVec 1 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact (hinv_m.mul (hu 4)).add contDiffAt_const
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 11) =
        fun p ↦ (1 / p.1 12) * p.2 5 + marsGravityVec 2 := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact (hinv_m.mul (hu 5)).add contDiffAt_const
  · have heq : (fun p : (Fin 13 → ℝ) × (Fin 6 → ℝ) ↦
        Function.uncurry (softLandingContinuousRHS J isp gRefScalar) p 12) =
        fun p ↦ -(Real.sqrt ((![p.2 3, p.2 4, p.2 5] : Fin 3 → ℝ) ⬝ᵥ ![p.2 3, p.2 4, p.2 5]) /
          (isp * gRefScalar)) := by
      ext p; simp [Function.uncurry, softLandingContinuousRHS_def]
    dsimp; rw [heq]; exact (hsqrt_thrust.div_const (isp * gRefScalar)).neg

/-- Smooth exponential altitude soft-constraint penalty $m e^{-n r_3} - m$ introduced in
Section 5.3 to penalize negative altitude $r_3 < 0$. -/
noncomputable def softLandingAltitudePenalty (mPen nPen r₃ : ℝ) : ℝ :=
  mPen * Real.exp (-nPen * r₃) - mPen

/-- Defining formula for `softLandingAltitudePenalty`. -/
theorem softLandingAltitudePenalty_def (mPen nPen r₃ : ℝ) :
    softLandingAltitudePenalty mPen nPen r₃ = mPen * Real.exp (-nPen * r₃) - mPen := rfl

/-- At ground level $r_3 = 0$, the exponential altitude penalty vanishes. -/
@[simp]
theorem softLandingAltitudePenalty_zero (mPen nPen : ℝ) :
    softLandingAltitudePenalty mPen nPen 0 = 0 := by simp [softLandingAltitudePenalty]

/-- Strictly below ground level ($r_3 < 0$), the altitude penalty is strictly positive whenever
$m_{\mathrm{pen}} > 0$ and $n_{\mathrm{pen}} > 0$. -/
theorem softLandingAltitudePenalty_pos_of_neg {mPen nPen r₃ : ℝ} (hm : 0 < mPen) (hn : 0 < nPen)
    (hr : r₃ < 0) : 0 < softLandingAltitudePenalty mPen nPen r₃ := by
  rw [softLandingAltitudePenalty_def]
  nlinarith [Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hn) hr)]

/-- For $m_{\mathrm{pen}} > 0$ and $n_{\mathrm{pen}} > 0$, `softLandingAltitudePenalty mPen nPen`
is strictly antitone in the altitude $r_3$. -/
theorem softLandingAltitudePenalty_strictAnti {mPen nPen : ℝ} (hm : 0 < mPen) (hn : 0 < nPen) :
    StrictAnti (softLandingAltitudePenalty mPen nPen) := by
  intro r₁ r₂ hr; rw [softLandingAltitudePenalty_def, softLandingAltitudePenalty_def]
  nlinarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hr (neg_lt_zero.mpr hn))]

/-- State normalization map of Section 5.3:
$\overline{\boldsymbol{r}} = \boldsymbol{r}/10000$,
$\overline{\boldsymbol{v}} = \boldsymbol{v}/1000$, with attitude angles, angular velocity,
and mass unchanged. -/
noncomputable def softLandingNormalizeState (x : Fin 13 → ℝ) : Fin 13 → ℝ :=
  ![x 0, x 1, x 2, x 3, x 4, x 5,
    x 6 / 10000, x 7 / 10000, x 8 / 10000, x 9 / 1000, x 10 / 1000, x 11 / 1000, x 12]

/-- Inverse state rescaling map recovering physical soft-landing state variables from normalized
coordinates. -/
def softLandingDenormalizeState (xNorm : Fin 13 → ℝ) : Fin 13 → ℝ :=
  ![xNorm 0, xNorm 1, xNorm 2, xNorm 3, xNorm 4, xNorm 5,
    10000 * xNorm 6, 10000 * xNorm 7, 10000 * xNorm 8,
    1000 * xNorm 9, 1000 * xNorm 10, 1000 * xNorm 11, xNorm 12]

/-- Control normalization map of Section 5.3:
$\overline{\boldsymbol{M}} = \boldsymbol{M}/100$ and
$\overline{\boldsymbol{u}} = \boldsymbol{u}/10000$. -/
noncomputable def softLandingNormalizeControl (u : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![u 0 / 100, u 1 / 100, u 2 / 100, u 3 / 10000, u 4 / 10000, u 5 / 10000]

/-- Inverse control rescaling map recovering physical moment and thrust inputs from normalized
controls. -/
def softLandingDenormalizeControl (uNorm : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![100 * uNorm 0, 100 * uNorm 1, 100 * uNorm 2, 10000 * uNorm 3, 10000 * uNorm 4, 10000 * uNorm 5]

/-- Left inverse identity `softLandingDenormalizeState ∘ softLandingNormalizeState = id`. -/
@[simp]
theorem softLandingDenormalizeState_normalizeState (x : Fin 13 → ℝ) :
    softLandingDenormalizeState (softLandingNormalizeState x) = x := by
  ext i; fin_cases i <;> simp [softLandingDenormalizeState, softLandingNormalizeState] <;> ring

/-- Right inverse identity `softLandingNormalizeState ∘ softLandingDenormalizeState = id`. -/
@[simp]
theorem softLandingNormalizeState_denormalizeState (xNorm : Fin 13 → ℝ) :
    softLandingNormalizeState (softLandingDenormalizeState xNorm) = xNorm := by
  ext i; fin_cases i <;> simp [softLandingDenormalizeState, softLandingNormalizeState]

/-- State normalization `softLandingNormalizeState` is bijective. -/
theorem softLandingNormalizeState_bijective : Function.Bijective softLandingNormalizeState :=
  Function.bijective_iff_has_inverse.mpr
    ⟨softLandingDenormalizeState, softLandingDenormalizeState_normalizeState,
      softLandingNormalizeState_denormalizeState⟩

/-- Left inverse identity `softLandingDenormalizeControl ∘ softLandingNormalizeControl = id`. -/
@[simp]
theorem softLandingDenormalizeControl_normalizeControl (u : Fin 6 → ℝ) :
    softLandingDenormalizeControl (softLandingNormalizeControl u) = u := by
  ext i; fin_cases i <;> simp [softLandingDenormalizeControl, softLandingNormalizeControl] <;> ring

/-- Right inverse identity `softLandingNormalizeControl ∘ softLandingDenormalizeControl = id`. -/
@[simp]
theorem softLandingNormalizeControl_denormalizeControl (uNorm : Fin 6 → ℝ) :
    softLandingNormalizeControl (softLandingDenormalizeControl uNorm) = uNorm := by
  ext i; fin_cases i <;> simp [softLandingDenormalizeControl, softLandingNormalizeControl]

/-- Control normalization `softLandingNormalizeControl` is bijective. -/
theorem softLandingNormalizeControl_bijective :
    Function.Bijective softLandingNormalizeControl :=
  Function.bijective_iff_has_inverse.mpr
    ⟨softLandingDenormalizeControl, softLandingDenormalizeControl_normalizeControl,
      softLandingNormalizeControl_denormalizeControl⟩

/-- Diagonal state rescaling matrix $S_x = \mathrm{diag}(1,\dots,1, 10000,10000,10000,
1000,1000,1000, 1)$ such that $x = S_x \overline{x}$. -/
def softLandingScaleStateMatrix : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.diagonal ![1, 1, 1, 1, 1, 1, 10000, 10000, 10000, 1000, 1000, 1000, 1]

/-- Diagonal control rescaling matrix $S_u = \mathrm{diag}(100,100,100, 10000,10000,10000)$
such that $u = S_u \overline{u}$. -/
def softLandingScaleControlMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![100, 100, 100, 10000, 10000, 10000]

/-- Matrix representation of `softLandingDenormalizeState`. -/
theorem softLandingDenormalizeState_eq_mulVec (xNorm : Fin 13 → ℝ) :
    softLandingDenormalizeState xNorm = softLandingScaleStateMatrix *ᵥ xNorm := by
  ext i
  fin_cases i <;>
    simp [softLandingDenormalizeState, softLandingScaleStateMatrix, Matrix.mulVec_diagonal]

/-- Matrix representation of `softLandingDenormalizeControl`. -/
theorem softLandingDenormalizeControl_eq_mulVec (uNorm : Fin 6 → ℝ) :
    softLandingDenormalizeControl uNorm = softLandingScaleControlMatrix *ᵥ uNorm := by
  ext i
  fin_cases i <;>
    simp [softLandingDenormalizeControl, softLandingScaleControlMatrix, Matrix.mulVec_diagonal]

private lemma softLandingScaleStateMatrix_posDef : softLandingScaleStateMatrix.PosDef := by
  rw [softLandingScaleStateMatrix]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma softLandingScaleControlMatrix_posDef : softLandingScaleControlMatrix.PosDef := by
  rw [softLandingScaleControlMatrix]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Reconstructed normalized continuous-time right-hand side for Mars 6-DOF powered
soft-landing (Section 5.3) in scaled coordinates
$\overline{\boldsymbol{r}} = \boldsymbol{r}/10000$,
$\overline{\boldsymbol{v}} = \boldsymbol{v}/1000$,
$\overline{\boldsymbol{M}} = \boldsymbol{M}/100$,
$\overline{\boldsymbol{u}} = \boldsymbol{u}/10000$. -/
noncomputable def softLandingNormalizedContinuousRHS (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar : ℝ) (xNorm : Fin 13 → ℝ) (uNorm : Fin 6 → ℝ) : Fin 13 → ℝ :=
  let ω : Fin 3 → ℝ := ![xNorm 3, xNorm 4, xNorm 5]
  let vNorm : Fin 3 → ℝ := ![xNorm 9, xNorm 10, xNorm 11]
  let m : ℝ := xNorm 12; let MNorm : Fin 3 → ℝ := ![uNorm 0, uNorm 1, uNorm 2]
  let thrustNorm : Fin 3 → ℝ := ![uNorm 3, uNorm 4, uNorm 5]
  let eDot : Fin 3 → ℝ := euler321KinematicMatrix (xNorm 0) (xNorm 1) (xNorm 2) *ᵥ ω
  let ωDot : Fin 3 → ℝ := -(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)) + J⁻¹ *ᵥ ((100 : ℝ) • MNorm)
  let rNormDot : Fin 3 → ℝ := (1 / 10 : ℝ) • vNorm
  let vNormDot : Fin 3 → ℝ := (10 / m) • thrustNorm + (1 / 1000 : ℝ) • marsGravityVec
  let mDot : ℝ := -(10000 * Real.sqrt (thrustNorm ⬝ᵥ thrustNorm) / (isp * gRefScalar))
  ![eDot 0, eDot 1, eDot 2, ωDot 0, ωDot 1, ωDot 2,
    rNormDot 0, rNormDot 1, rNormDot 2, vNormDot 0, vNormDot 1, vNormDot 2, mDot]

/-- Defining expression for `softLandingNormalizedContinuousRHS`. -/
theorem softLandingNormalizedContinuousRHS_def (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar : ℝ) (xNorm : Fin 13 → ℝ) (uNorm : Fin 6 → ℝ) :
    softLandingNormalizedContinuousRHS J isp gRefScalar xNorm uNorm =
      let ω : Fin 3 → ℝ := ![xNorm 3, xNorm 4, xNorm 5]
      let vNorm : Fin 3 → ℝ := ![xNorm 9, xNorm 10, xNorm 11]
      let m : ℝ := xNorm 12; let MNorm : Fin 3 → ℝ := ![uNorm 0, uNorm 1, uNorm 2]
      let thrustNorm : Fin 3 → ℝ := ![uNorm 3, uNorm 4, uNorm 5]
      let eDot : Fin 3 → ℝ := euler321KinematicMatrix (xNorm 0) (xNorm 1) (xNorm 2) *ᵥ ω
      let ωDot : Fin 3 → ℝ := -(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)) + J⁻¹ *ᵥ ((100 : ℝ) • MNorm)
      let rNormDot : Fin 3 → ℝ := (1 / 10 : ℝ) • vNorm
      let vNormDot : Fin 3 → ℝ := (10 / m) • thrustNorm + (1 / 1000 : ℝ) • marsGravityVec
      let mDot : ℝ := -(10000 * Real.sqrt (thrustNorm ⬝ᵥ thrustNorm) / (isp * gRefScalar))
      ![eDot 0, eDot 1, eDot 2, ωDot 0, ωDot 1, ωDot 2,
        rNormDot 0, rNormDot 1, rNormDot 2, vNormDot 0, vNormDot 1, vNormDot 2, mDot] := rfl

/-- Explicit Euler discrete-time dynamics for normalized Mars soft-landing with step $\Delta t$. -/
noncomputable def softLandingNormalizedDiscreteStep (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar dt : ℝ) : (Fin 13 → ℝ) → (Fin 6 → ℝ) → (Fin 13 → ℝ) :=
  eulerStep (softLandingNormalizedContinuousRHS J isp gRefScalar) dt

/-- Defining expression for `softLandingNormalizedDiscreteStep`. -/
theorem softLandingNormalizedDiscreteStep_def (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar dt : ℝ) : softLandingNormalizedDiscreteStep J isp gRefScalar dt =
      eulerStep (softLandingNormalizedContinuousRHS J isp gRefScalar) dt := rfl

/-- Pointwise evaluation of `softLandingNormalizedDiscreteStep`. -/
@[simp, grind =]
lemma softLandingNormalizedDiscreteStep_apply (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar dt : ℝ) (xNorm : Fin 13 → ℝ) (uNorm : Fin 6 → ℝ) :
    softLandingNormalizedDiscreteStep J isp gRefScalar dt xNorm uNorm =
      xNorm + dt • softLandingNormalizedContinuousRHS J isp gRefScalar xNorm uNorm := rfl

private lemma softLandingNormalizeState_add_smul (x y : Fin 13 → ℝ) (dt : ℝ) :
    softLandingNormalizeState (x + dt • y) =
      softLandingNormalizeState x + dt • softLandingNormalizeState y := by
  ext i; fin_cases i <;> simp [softLandingNormalizeState] <;> ring

/-- Continuous-time conjugacy between physical and normalized Mars soft-landing dynamics. -/
theorem softLandingNormalizeState_continuousRHS (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar : ℝ) (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) :
    softLandingNormalizeState (softLandingContinuousRHS J isp gRefScalar x u) =
      softLandingNormalizedContinuousRHS J isp gRefScalar
        (softLandingNormalizeState x) (softLandingNormalizeControl u) := by
  have hM : (100 : ℝ) • (![u 0 / 100, u 1 / 100, u 2 / 100] : Fin 3 → ℝ) =
      ![u 0, u 1, u 2] := by ext j; fin_cases j <;> simp <;> ring
  ext i; fin_cases i
  case «0» | «1» | «2» | «3» | «4» | «5» =>
    simp [softLandingNormalizeState, softLandingNormalizeControl,
      softLandingContinuousRHS, softLandingNormalizedContinuousRHS, hM]
  case «12» =>
    let w : Fin 3 → ℝ := ![u 3, u 4, u 5]
    let v : Fin 3 → ℝ := ![u 3 / 10000, u 4 / 10000, u 5 / 10000]
    have hdot : w ⬝ᵥ w = (10000 : ℝ) ^ 2 * (v ⬝ᵥ v) := by
      simp [w, v, dotProduct, Fin.sum_univ_three]; ring
    have h12 : -(Real.sqrt (w ⬝ᵥ w) / (isp * gRefScalar)) = -(10000 * Real.sqrt (v ⬝ᵥ v) /
        (isp * gRefScalar)) := by rw [hdot, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    simpa [w, v, softLandingNormalizeState, softLandingNormalizeControl,
      softLandingContinuousRHS, softLandingNormalizedContinuousRHS] using h12
  all_goals
    simp [softLandingNormalizeState, softLandingNormalizeControl,
      softLandingContinuousRHS, softLandingNormalizedContinuousRHS]
    ring

/-- Discrete-time conjugacy of Euler steps under normalization (Section 5.3). -/
theorem softLandingNormalizeState_discreteStep (J : Matrix (Fin 3) (Fin 3) ℝ)
    (isp gRefScalar dt : ℝ) (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) :
    softLandingNormalizeState (softLandingDiscreteStep J isp gRefScalar dt x u) =
      softLandingNormalizedDiscreteStep J isp gRefScalar dt
        (softLandingNormalizeState x) (softLandingNormalizeControl u) := by
  rw [softLandingDiscreteStep_apply, softLandingNormalizedDiscreteStep_apply,
    softLandingNormalizeState_add_smul, softLandingNormalizeState_continuousRHS]

/-- Penalized soft-landing stage cost $\frac{1}{2}(x^T Q x + u^T R u) + (m e^{-n x_8} - m)$. -/
noncomputable def softLandingPenalizedCost (Q : Matrix (Fin 13) (Fin 13) ℝ)
    (R : Matrix (Fin 6) (Fin 6) ℝ) (mPen nPen : ℝ) (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) : ℝ :=
  (1 / 2) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) + softLandingAltitudePenalty mPen nPen (x 8)

/-- Defining expression for `softLandingPenalizedCost`. -/
theorem softLandingPenalizedCost_def (Q : Matrix (Fin 13) (Fin 13) ℝ)
    (R : Matrix (Fin 6) (Fin 6) ℝ) (mPen nPen : ℝ) (x : Fin 13 → ℝ) (u : Fin 6 → ℝ) :
    softLandingPenalizedCost Q R mPen nPen x u =
      (1 / 2) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) + softLandingAltitudePenalty mPen nPen (x 8) := rfl

/-- At the origin $(x, u) = (0, 0)$, the penalized soft-landing stage cost vanishes. -/
@[simp]
theorem softLandingPenalizedCost_zero (Q : Matrix (Fin 13) (Fin 13) ℝ)
    (R : Matrix (Fin 6) (Fin 6) ℝ) (mPen nPen : ℝ) :
    softLandingPenalizedCost Q R mPen nPen 0 0 = 0 := by simp [softLandingPenalizedCost]

/-- Reconstructed penalized soft-landing stage cost in normalized coordinates
$(\overline{x}, \overline{u})$ using $r_3 = 10000 \overline{x}_8$. -/
noncomputable def softLandingNormalizedPenalizedCost (QNorm : Matrix (Fin 13) (Fin 13) ℝ)
    (RNorm : Matrix (Fin 6) (Fin 6) ℝ) (mPen nPen : ℝ)
    (xNorm : Fin 13 → ℝ) (uNorm : Fin 6 → ℝ) : ℝ :=
  (1 / 2) * (xNorm ⬝ᵥ (QNorm *ᵥ xNorm) + uNorm ⬝ᵥ (RNorm *ᵥ uNorm)) +
    softLandingAltitudePenalty mPen nPen (10000 * xNorm 8)

/-- Defining expression for `softLandingNormalizedPenalizedCost`. -/
theorem softLandingNormalizedPenalizedCost_def (QNorm : Matrix (Fin 13) (Fin 13) ℝ)
    (RNorm : Matrix (Fin 6) (Fin 6) ℝ) (mPen nPen : ℝ)
    (xNorm : Fin 13 → ℝ) (uNorm : Fin 6 → ℝ) :
    softLandingNormalizedPenalizedCost QNorm RNorm mPen nPen xNorm uNorm =
      (1 / 2) * (xNorm ⬝ᵥ (QNorm *ᵥ xNorm) + uNorm ⬝ᵥ (RNorm *ᵥ uNorm)) +
        softLandingAltitudePenalty mPen nPen (10000 * xNorm 8) := rfl

/-- At the normalized origin $(0, 0)$, the reconstructed penalized soft-landing stage cost
vanishes. -/
@[simp]
theorem softLandingNormalizedPenalizedCost_zero (QNorm : Matrix (Fin 13) (Fin 13) ℝ)
    (RNorm : Matrix (Fin 6) (Fin 6) ℝ) (mPen nPen : ℝ) :
    softLandingNormalizedPenalizedCost QNorm RNorm mPen nPen 0 0 = 0 := by
  simp [softLandingNormalizedPenalizedCost]

private lemma posDef_transpose_mul_self_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {S Q : Matrix k k ℝ} (hS : IsUnit S) (hQ : Q.PosDef) : (Sᵀ * Q * S).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · have hQt : Qᵀ = Q := hQ.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQt,
      Matrix.mul_assoc]
  · have hSv_ne : S *ᵥ v ≠ 0 := by
      intro h0
      have hinv := (Matrix.isUnit_iff_isUnit_det S).mp hS
      have : v = 0 := by
        calc
          v = (S⁻¹ * S) *ᵥ v := by rw [Matrix.nonsing_inv_mul S hinv, Matrix.one_mulVec]
          _ = S⁻¹ *ᵥ (S *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hv this
    have hquad : star v ⬝ᵥ ((Sᵀ * Q * S) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (Q *ᵥ (S *ᵥ v)) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hquad]
    exact hQ.dotProduct_mulVec_pos hSv_ne

/-- **Exact cost conjugacy for normalized Mars soft-landing (Section 5.3)**: transforming the
stage-cost matrices via $Q_{\mathrm{norm}} = S_x^T Q S_x$ and $R_{\mathrm{norm}} = S_u^T R S_u$
preserves positive definiteness (`QNorm.PosDef` and `RNorm.PosDef`) and equates
`softLandingNormalizedPenalizedCost` on normalized states/controls with `softLandingPenalizedCost`
on physical states/controls. -/
theorem softLandingPenalizedCost_conjugacy {Q : Matrix (Fin 13) (Fin 13) ℝ}
    {R : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (mPen nPen : ℝ) :
    let QNorm := softLandingScaleStateMatrixᵀ * Q * softLandingScaleStateMatrix
    let RNorm := softLandingScaleControlMatrixᵀ * R * softLandingScaleControlMatrix
    QNorm.PosDef ∧ RNorm.PosDef ∧
      ∀ (x : Fin 13 → ℝ) (u : Fin 6 → ℝ),
        softLandingNormalizedPenalizedCost QNorm RNorm mPen nPen
            (softLandingNormalizeState x) (softLandingNormalizeControl u) =
          softLandingPenalizedCost Q R mPen nPen x u := by
  intro QNorm RNorm
  refine ⟨posDef_transpose_mul_self_of_isUnit softLandingScaleStateMatrix_posDef.isUnit hQ,
    posDef_transpose_mul_self_of_isUnit softLandingScaleControlMatrix_posDef.isUnit hR,
    fun x u ↦ ?_⟩
  have hx : softLandingScaleStateMatrix *ᵥ softLandingNormalizeState x = x := by
    rw [← softLandingDenormalizeState_eq_mulVec, softLandingDenormalizeState_normalizeState]
  have hu : softLandingScaleControlMatrix *ᵥ softLandingNormalizeControl u = u := by
    rw [← softLandingDenormalizeControl_eq_mulVec, softLandingDenormalizeControl_normalizeControl]
  have hqx : softLandingNormalizeState x ⬝ᵥ (QNorm *ᵥ softLandingNormalizeState x) =
      x ⬝ᵥ (Q *ᵥ x) := by
    dsimp [QNorm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hx]
  have hru : softLandingNormalizeControl u ⬝ᵥ (RNorm *ᵥ softLandingNormalizeControl u) =
      u ⬝ᵥ (R *ᵥ u) := by
    dsimp [RNorm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hu]
  have hr3 : 10000 * softLandingNormalizeState x 8 = x 8 := by
    simp [softLandingNormalizeState]
    ring
  rw [softLandingNormalizedPenalizedCost_def, softLandingPenalizedCost_def, hqx, hru, hr3]

/-- Default altitude penalty scale $m = 100$ for Mars soft-landing (Section 5.3). -/
def softLandingPenaltyMDefault : ℝ := 100

/-- Default altitude penalty exponent $n = 1$ for Mars soft-landing (Section 5.3). -/
def softLandingPenaltyNDefault : ℝ := 1

/-- Time horizon $T = 30\;\mathrm{s}$ for Mars soft-landing (Section 5.3). -/
def softLandingHorizonSec : ℝ := 30

/-- Discretization step size $\delta t = 0.2\;\mathrm{s}$ for Mars soft-landing (Section 5.3). -/
def softLandingStepSize : ℝ := 0.2

/-- Initial soft-landing attitude state in degrees/s from Table 1:
$[22.91^\circ, 17.18^\circ, 11.45^\circ, 5.72^\circ/\mathrm{s},
11.45^\circ/\mathrm{s}, -11.45^\circ/\mathrm{s}]^T$. -/
def softLandingInitialAttitudeDeg : Fin 6 → ℝ := ![22.91, 17.18, 11.45, 5.72, 11.45, -11.45]

/-- Initial soft-landing attitude state converted from degrees to radians (Table 1). -/
noncomputable def softLandingInitialAttitudeRad : Fin 6 → ℝ :=
  (Real.pi / 180) • softLandingInitialAttitudeDeg

/-- Initial soft-landing position (m) and velocity (m/s) from Table 1:
$[300\,\mathrm{m}, -200\,\mathrm{m}, 1000\,\mathrm{m}, 100\,\mathrm{m}/\mathrm{s},
120\,\mathrm{m}/\mathrm{s}, 0\,\mathrm{m}/\mathrm{s}]^T$. -/
def softLandingInitialPosVel : Fin 6 → ℝ := ![300, -200, 1000, 100, 120, 0]

/-- Initial 13-dimensional Mars soft-landing state vector from Table 1
with initial mass $m_0$. -/
noncomputable def softLandingInitialState13 (m₀ : ℝ) : Fin 13 → ℝ :=
  ![softLandingInitialAttitudeRad 0, softLandingInitialAttitudeRad 1,
    softLandingInitialAttitudeRad 2, softLandingInitialAttitudeRad 3,
    softLandingInitialAttitudeRad 4, softLandingInitialAttitudeRad 5,
    softLandingInitialPosVel 0, softLandingInitialPosVel 1, softLandingInitialPosVel 2,
    softLandingInitialPosVel 3, softLandingInitialPosVel 4, softLandingInitialPosVel 5, m₀]

/-- The initial soft-landing pitch angle $\theta_0 = 17.18^\circ$ avoids the $\cos \theta = 0$
gimbal singularity. -/
theorem softLandingInitialAttitudeRad_cos_pitch_ne_zero :
    Real.cos (softLandingInitialAttitudeRad 1) ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : softLandingInitialAttitudeRad 1 = (Real.pi / 180) * 17.18 := by
    simp [softLandingInitialAttitudeRad, softLandingInitialAttitudeDeg]
  have hlt : |softLandingInitialAttitudeRad 1| < Real.pi / 2 := by
    rw [hval, abs_mul, abs_of_pos (div_pos hpi (by norm_num))]
    norm_num; nlinarith
  exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)).ne'

end SoftLanding

end Papers.arxiv_2510_08854
