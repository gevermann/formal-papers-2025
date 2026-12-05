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

public import PaperLib.Dynamics.Kepler.OrbitalElements
public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Aerospace Dynamical Models, Controllability, and $\mathrm{SO}(3)$ Kinematics

Formalization of Sections 4.1–4.2 and 5.1–5.2 of Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman
Sharma, and Suman Chakravorty, *Optimal Control with Lyapunov Stability Guarantees for Space
Applications* (`arXiv:2510.08854`):

1. **Explicit Euler discretization (`\label{sec:sys_dyn}`, Eq. `\eqref{eq.dynamics}`)**:
   `eulerStep` advancing $x_{k+1} = x_k + \Delta t \, F(x_k, u_k)$.
2. **Spacecraft attitude control (`\label{eq:att_con_dyn}`, Section 5.1, Table 1)**:
   `euler321KinematicMatrix`, `det_euler321KinematicMatrix`, `euler321Rotation`,
   `euler321_kinematic_SO3_identity`, `attitudeContinuousRHS`, `attitudeDiscreteStep`,
   `attitudeInertiaDefault`, `attitudeContinuousRHS_zero`,
   `attitude_torqueFree_kineticEnergy_deriv_zero`, `attitudeDiscreteLinear_isControllable`, and
   initial attitude parameters (`attitudeInitialStateRad`) avoiding $\cos\theta = 0$.
3. **Spacecraft rendezvous maneuver (`\label{eq:rend}`, Section 5.2, Table 2)**:
   `rendezvousContinuousRHS`, `rendezvousDiscreteStep`, `rendezvous_mass_rate_nonpos`,
   `rendezvous_target_kepler_invariants`, `rendezvous_relative_error_equilibrium`,
   `rendezvousRelativeContinuousRHS`, `rendezvousRelativeDiscreteStep`,
   `rendezvousRelativeLinearized_isControllable`, simulation parameters, canonical
   `Dynamics.OrbitalElements` initial parameters (`chaserInitialElements`, `targetInitialElements`),
   and inertial ECI initial state (`rendezvousInitialState13`) with exact vis-viva energy.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2510_08854

/-! ### 1. Explicit Euler Discretization -/

section EulerStep

variable {n m : Type*}

/-- Explicit forward Euler discretization $x_{k+1} = x_k + \Delta t \, F(x_k, u_k)$ of
continuous-time control dynamics $\dot{x} = F(x, u)$ with step size $\Delta t$. -/
def eulerStep (F : (n → ℝ) → (m → ℝ) → (n → ℝ)) (dt : ℝ) (x : n → ℝ) (u : m → ℝ) :
    n → ℝ := x + dt • F x u

/-- Defining formula for `eulerStep`. -/
theorem eulerStep_def (F : (n → ℝ) → (m → ℝ) → (n → ℝ)) (dt : ℝ) :
    eulerStep F dt = fun x u ↦ x + dt • F x u := rfl

/-- Pointwise evaluation of `eulerStep`. -/
@[simp, grind =]
lemma eulerStep_apply (F : (n → ℝ) → (m → ℝ) → (n → ℝ)) (dt : ℝ) (x : n → ℝ) (u : m → ℝ) :
    eulerStep F dt x u = x + dt • F x u := rfl

/-- Zero step size leaves the state unchanged under `eulerStep`. -/
lemma eulerStep_zero_dt (F : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    eulerStep F 0 x u = x := by simp [eulerStep_apply]

/-- Any equilibrium `(x, u)` of `F` is a fixed point of `eulerStep F dt`. -/
lemma eulerStep_eq_self_of_rhs_zero {F : (n → ℝ) → (m → ℝ) → (n → ℝ)} {dt : ℝ}
    {x : n → ℝ} {u : m → ℝ} (h : F x u = 0) :
    eulerStep F dt x u = x := by simp [eulerStep_apply, h]

end EulerStep

/-! ### 2. Spacecraft Attitude Control (Section 4.1 & Section 5.1) -/

section AttitudeControl

/-- The 3-2-1 Euler angle kinematic transformation matrix mapping body angular rates
$\boldsymbol{\omega} = [\omega_1, \omega_2, \omega_3]^T$ to Euler angle rates
$[\dot{\psi}, \dot{\theta}, \dot{\phi}]^T$ (Eq. `\eqref{eq:att_con_dyn}`). -/
noncomputable def euler321KinematicMatrix (_ψ θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / Real.cos θ) •
    !![0, Real.sin φ, Real.cos φ; 0, Real.cos θ * Real.cos φ, -(Real.cos θ * Real.sin φ);
       Real.cos θ, Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ]

/-- Defining matrix formula for `euler321KinematicMatrix`. -/
theorem euler321KinematicMatrix_def (ψ θ φ : ℝ) :
    euler321KinematicMatrix ψ θ φ =
      (1 / Real.cos θ) •
        !![0, Real.sin φ, Real.cos φ; 0, Real.cos θ * Real.cos φ, -(Real.cos θ * Real.sin φ);
           Real.cos θ, Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ] := rfl

/-- At zero attitude $(\psi, \theta, \phi) = (0, 0, 0)$, the 3-2-1 Euler kinematic matrix reduces
to the anti-diagonal permutation matrix swapping $\omega_1$ and $\omega_3$. -/
@[simp]
lemma euler321KinematicMatrix_zero :
    euler321KinematicMatrix 0 0 0 = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [euler321KinematicMatrix]

/-- Determinant and invertibility of the 3-2-1 Euler kinematic matrix away from the gimbal
singularity $\cos \theta = 0$: $\det K_{321}(\psi, \theta, \phi) = -1 / \cos \theta$. -/
theorem det_euler321KinematicMatrix (ψ θ φ : ℝ) (hθ : Real.cos θ ≠ 0) :
    (euler321KinematicMatrix ψ θ φ).det = -1 / Real.cos θ ∧
      IsUnit (euler321KinematicMatrix ψ θ φ) := by
  have hdet : (euler321KinematicMatrix ψ θ φ).det = -1 / Real.cos θ := by
    rw [euler321KinematicMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    field_simp [hθ]
    linear_combination -(Real.cos θ ^ 2) * hsc
  refine ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) hθ)

/-- Proper 3-2-1 ($Z$--$Y$--$X$) Euler-angle rotation matrix
`Dynamics.rotMatZ ψ * Dynamics.rotMatY θ * Dynamics.rotMatX φ`. -/
noncomputable def euler321Rotation (ψ θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ ψ * Dynamics.rotMatY θ * Dynamics.rotMatX φ

/-- Definitional expansion of `euler321Rotation`. -/
theorem euler321Rotation_def (ψ θ φ : ℝ) :
    euler321Rotation ψ θ φ = Dynamics.rotMatZ ψ * Dynamics.rotMatY θ * Dynamics.rotMatX φ := rfl

/-- Every 3-2-1 Euler-angle rotation matrix lies in $\mathrm{SO}(3)$. -/
theorem euler321Rotation_mem_specialOrthogonalGroup (ψ θ φ : ℝ) :
    euler321Rotation ψ θ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup ψ)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup θ))
    (Dynamics.rotMatX_mem_specialOrthogonalGroup φ)

private lemma hasDerivAt_mul_entry_321 {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i j : Fin 3) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  have hsum : HasDerivAt (fun s ↦ A s i 0 * B s 0 j + A s i 1 * B s 1 j + A s i 2 * B s 2 j)
      ((A' i 0 * B t 0 j + A t i 0 * B' 0 j) + (A' i 1 * B t 1 j + A t i 1 * B' 1 j) +
        (A' i 2 * B t 2 j + A t i 2 * B' 2 j)) t :=
    (((hA i 0).fun_mul (hB 0 j)).fun_add ((hA i 1).fun_mul (hB 1 j))).fun_add
      ((hA i 2).fun_mul (hB 2 j))
  refine hsum.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma mul_crossProductMatrix_eq_321 {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ u * U = U * TauCeti.crossProductMatrix ℝ (Uᵀ *ᵥ u) := by
  rw [← Dynamics.transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup hU u,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hU.1, Matrix.one_mul]

/-- Entrywise derivative of a 3-2-1 Euler-angle curve `s ↦ euler321Rotation (ψ s) (θ s) (φ s)`
in terms of its body angular velocity skew-symmetric matrix. -/
theorem hasDerivAt_euler321Rotation {ψ θ φ : ℝ → ℝ} {ψ' θ' φ' t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ euler321Rotation (ψ s) (θ s) (φ s) i j)
      ((euler321Rotation (ψ t) (θ t) (φ t) *
        TauCeti.crossProductMatrix ℝ
          ![φ' - ψ' * Real.sin (θ t),
            θ' * Real.cos (φ t) + ψ' * Real.cos (θ t) * Real.sin (φ t),
            -(θ' * Real.sin (φ t)) + ψ' * Real.cos (θ t) * Real.cos (φ t)]) i j) t := by
  let D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatZ (ψ s)
  let C : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatY (θ s)
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatX (φ s)
  let D' : Matrix (Fin 3) (Fin 3) ℝ :=
    D t * TauCeti.crossProductMatrix ℝ (ψ' • ![0, 0, 1])
  let C' : Matrix (Fin 3) (Fin 3) ℝ :=
    C t * TauCeti.crossProductMatrix ℝ (θ' • ![0, 1, 0])
  let B' : Matrix (Fin 3) (Fin 3) ℝ :=
    B t * TauCeti.crossProductMatrix ℝ (φ' • ![1, 0, 0])
  have hD : ∀ a b, HasDerivAt (fun s ↦ D s a b) (D' a b) t := fun a b ↦ by
    refine ((Dynamics.hasDerivAt_rotMatZ (ψ t) a b).comp t hψ).congr_deriv ?_
    simp only [D', D, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm ψ']
  have hC : ∀ a b, HasDerivAt (fun s ↦ C s a b) (C' a b) t := fun a b ↦ by
    refine ((Dynamics.hasDerivAt_rotMatY (θ t) a b).comp t hθ).congr_deriv ?_
    simp only [C', C, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm θ']
  have hB : ∀ a b, HasDerivAt (fun s ↦ B s a b) (B' a b) t := fun a b ↦ by
    refine ((Dynamics.hasDerivAt_rotMatX (φ t) a b).comp t hφ).congr_deriv ?_
    simp only [B', B, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm φ']
  have hDC : ∀ a b, HasDerivAt (fun s ↦ (D s * C s) a b) ((D' * C t + D t * C') a b) t :=
    hasDerivAt_mul_entry_321 hD hC
  refine (hasDerivAt_mul_entry_321 hDC hB i j).congr_deriv ?_
  have hCB_SO : C t * B t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Dynamics.rotMatY_mem_specialOrthogonalGroup (θ t))
      (Dynamics.rotMatX_mem_specialOrthogonalGroup (φ t))
  have hB_SO : B t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Dynamics.rotMatX_mem_specialOrthogonalGroup (φ t)
  have h1 : D' * C t * B t = D t * C t * B t *
      TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (ψ' • ![0, 0, 1])) := by
    calc
      D' * C t * B t = D t * (TauCeti.crossProductMatrix ℝ (ψ' • ![0, 0, 1]) * (C t * B t)) := by
        simp only [D', Matrix.mul_assoc]
      _ = D t * ((C t * B t) *
          TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (ψ' • ![0, 0, 1]))) := by
        rw [mul_crossProductMatrix_eq_321 hCB_SO]
      _ = D t * C t * B t *
          TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (ψ' • ![0, 0, 1])) := by
        simp only [Matrix.mul_assoc]
  have h2 : D t * C' * B t = D t * C t * B t *
      TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (θ' • ![0, 1, 0])) := by
    calc
      D t * C' * B t = D t * C t * (TauCeti.crossProductMatrix ℝ (θ' • ![0, 1, 0]) * B t) := by
        simp only [C', Matrix.mul_assoc]
      _ = D t * C t * (B t * TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (θ' • ![0, 1, 0]))) := by
        rw [mul_crossProductMatrix_eq_321 hB_SO]
      _ = D t * C t * B t *
          TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (θ' • ![0, 1, 0])) := by
        simp only [Matrix.mul_assoc]
  have h3 : D t * C t * B' = D t * C t * B t * TauCeti.crossProductMatrix ℝ (φ' • ![1, 0, 0]) := by
    simp only [B', Matrix.mul_assoc]
  have hvec : (C t * B t)ᵀ *ᵥ (ψ' • ![0, 0, 1]) + (B t)ᵀ *ᵥ (θ' • ![0, 1, 0]) + φ' • ![1, 0, 0] =
      ![φ' - ψ' * Real.sin (θ t),
        θ' * Real.cos (φ t) + ψ' * Real.cos (θ t) * Real.sin (φ t),
        -(θ' * Real.sin (φ t)) + ψ' * Real.cos (θ t) * Real.cos (φ t)] := by
    ext k
    fin_cases k <;>
      simp only [C, B, Matrix.transpose_mul, Dynamics.rotMatY_transpose,
        Dynamics.rotMatX_transpose, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Dynamics.rotMatY_apply,
        Dynamics.rotMatX_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  have hmat : (D' * C t + D t * C') * B t + D t * C t * B' =
      euler321Rotation (ψ t) (θ t) (φ t) *
        TauCeti.crossProductMatrix ℝ
          ![φ' - ψ' * Real.sin (θ t),
            θ' * Real.cos (φ t) + ψ' * Real.cos (θ t) * Real.sin (φ t),
            -(θ' * Real.sin (φ t)) + ψ' * Real.cos (θ t) * Real.cos (φ t)] := by
    rw [Matrix.add_mul, h1, h2, h3, ← Matrix.mul_add, ← Matrix.mul_add, ← map_add, ← map_add,
      hvec, euler321Rotation_def]
  exact congrFun₂ hmat i j

/-- **First-principles $\mathrm{SO}(3)$ 3-2-1 kinematic verification (`\eqref{eq:att_con_dyn}`)**:
for any 3-2-1 Euler-angle curve $R(s) = R_z(\psi(s)) R_y(\theta(s)) R_x(\phi(s)) \in
\mathrm{SO}(3)$ differentiable at $t$ with $\cos \theta(t) \ne 0$, applying
`euler321KinematicMatrix` to the body angular velocity
$\boldsymbol{\omega} = \mathrm{Dynamics.bodyAngularVel}\;R(t)\;\dot{R}(t)$ recovers the exact
Euler angle rates $[\dot{\psi}(t), \dot{\theta}(t), \dot{\phi}(t)]^T$. -/
theorem euler321_kinematic_SO3_identity {ψ θ φ ψ' θ' φ' : ℝ → ℝ} {t : ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hψ : HasDerivAt ψ (ψ' t) t) (hθ : HasDerivAt θ (θ' t) t) (hφ : HasDerivAt φ (φ' t) t)
    (hR' : ∀ i j, HasDerivAt (fun s ↦ euler321Rotation (ψ s) (θ s) (φ s) i j) (R' i j) t)
    (hcos : Real.cos (θ t) ≠ 0) :
    euler321Rotation (ψ t) (θ t) (φ t) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      euler321KinematicMatrix (ψ t) (θ t) (φ t) *ᵥ
        Dynamics.bodyAngularVel (euler321Rotation (ψ t) (θ t) (φ t)) R' =
          ![ψ' t, θ' t, φ' t] := by
  refine ⟨euler321Rotation_mem_specialOrthogonalGroup _ _ _, ?_⟩
  let ωVec : Fin 3 → ℝ :=
    ![φ' t - ψ' t * Real.sin (θ t),
      θ' t * Real.cos (φ t) + ψ' t * Real.cos (θ t) * Real.sin (φ t),
      -(θ' t * Real.sin (φ t)) + ψ' t * Real.cos (θ t) * Real.cos (φ t)]
  have heq : R' = euler321Rotation (ψ t) (θ t) (φ t) * TauCeti.crossProductMatrix ℝ ωVec := by
    ext i j
    exact (hR' i j).unique (hasDerivAt_euler321Rotation hψ hθ hφ i j)
  have hω : Dynamics.bodyAngularVel (euler321Rotation (ψ t) (θ t) (φ t)) R' = ωVec :=
    Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix
      (euler321Rotation_mem_specialOrthogonalGroup (ψ t) (θ t) (φ t)).1 heq
  rw [hω, euler321KinematicMatrix_def]
  have hsc_φ : Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ t)
  ext i
  fin_cases i <;>
    simp only [ωVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    field_simp [hcos]
  · linear_combination ψ' t * Real.cos (θ t) * hsc_φ
  · linear_combination θ' t * Real.cos (θ t) * hsc_φ
  · linear_combination Real.cos (θ t) * ψ' t * Real.sin (θ t) * hsc_φ

/-- Continuous-time right-hand side for spacecraft attitude control
with state $x = [\psi, \theta, \phi, \omega_1, \omega_2, \omega_3]^T \in \mathbb{R}^6$, inertia
matrix $J \in \mathbb{R}^{3 \times 3}$, and control torque $\boldsymbol{M} \in \mathbb{R}^3$. -/
noncomputable def attitudeContinuousRHS (J : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 6 → ℝ)
    (M : Fin 3 → ℝ) : Fin 6 → ℝ :=
  let ω : Fin 3 → ℝ := ![x 3, x 4, x 5]
  let eDot : Fin 3 → ℝ := euler321KinematicMatrix (x 0) (x 1) (x 2) *ᵥ ω
  let ωDot : Fin 3 → ℝ := -(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)) + J⁻¹ *ᵥ M
  ![eDot 0, eDot 1, eDot 2, ωDot 0, ωDot 1, ωDot 2]

/-- Defining expression for `attitudeContinuousRHS`. -/
theorem attitudeContinuousRHS_def (J : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 6 → ℝ)
    (M : Fin 3 → ℝ) :
    attitudeContinuousRHS J x M =
      let ω : Fin 3 → ℝ := ![x 3, x 4, x 5]
      let eDot : Fin 3 → ℝ := euler321KinematicMatrix (x 0) (x 1) (x 2) *ᵥ ω
      let ωDot : Fin 3 → ℝ := -(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)) + J⁻¹ *ᵥ M
      ![eDot 0, eDot 1, eDot 2, ωDot 0, ωDot 1, ωDot 2] := rfl

/-- Explicit Euler discrete-time dynamics for spacecraft attitude control with step size
$\Delta t$. -/
noncomputable def attitudeDiscreteStep (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    (Fin 6 → ℝ) → (Fin 3 → ℝ) → (Fin 6 → ℝ) := eulerStep (attitudeContinuousRHS J) dt

/-- Defining expression for `attitudeDiscreteStep`. -/
theorem attitudeDiscreteStep_def (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    attitudeDiscreteStep J dt = eulerStep (attitudeContinuousRHS J) dt := rfl

/-- Pointwise evaluation of `attitudeDiscreteStep`. -/
@[simp, grind =]
lemma attitudeDiscreteStep_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) (x : Fin 6 → ℝ)
    (M : Fin 3 → ℝ) :
    attitudeDiscreteStep J dt x M = x + dt • attitudeContinuousRHS J x M := rfl

/-- Diagonal spacecraft moment of inertia matrix $J = \mathrm{diag}(4500, 2000, 7500)$ from
Section 5.1. -/
def attitudeInertiaDefault : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4500, 2000, 7500]

/-- Defining diagonal matrix for `attitudeInertiaDefault`. -/
theorem attitudeInertiaDefault_def :
    attitudeInertiaDefault = Matrix.diagonal ![4500, 2000, 7500] := rfl

/-- The default spacecraft inertia matrix `attitudeInertiaDefault` is symmetric. -/
lemma attitudeInertiaDefault_isSymm : attitudeInertiaDefault.IsSymm := Matrix.isSymm_diagonal _

/-- The default spacecraft inertia matrix `attitudeInertiaDefault` is positive definite. -/
theorem attitudeInertiaDefault_posDef : attitudeInertiaDefault.PosDef := by
  rw [attitudeInertiaDefault_def]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- The default spacecraft inertia matrix `attitudeInertiaDefault` is invertible (`IsUnit`). -/
lemma attitudeInertiaDefault_isUnit : IsUnit attitudeInertiaDefault :=
    attitudeInertiaDefault_posDef.isUnit

/-- The origin $(x, \boldsymbol{M}) = (0, 0)$ is an equilibrium of `attitudeContinuousRHS`. -/
@[simp]
theorem attitudeContinuousRHS_zero (J : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeContinuousRHS J 0 0 = 0 := by
  have hzero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  ext i; fin_cases i <;> simp [attitudeContinuousRHS, hzero]

/-- Torque-free rotational kinetic energy conservation: when $J$ is symmetric and invertible,
the time derivative $(J \boldsymbol{\omega}) \cdot (-J^{-1}(\boldsymbol{\omega} \times
J \boldsymbol{\omega}))$ of $\frac{1}{2} \boldsymbol{\omega}^T J \boldsymbol{\omega}$ vanishes
identically. -/
theorem attitude_torqueFree_kineticEnergy_deriv_zero {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJsymm : J.IsSymm) (hJunit : IsUnit J) (ω : Fin 3 → ℝ) :
    (J *ᵥ ω) ⬝ᵥ (-(J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω))) = 0 := by
  have hmul : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJunit)
  let w : Fin 3 → ℝ := J⁻¹ *ᵥ crossProduct ω (J *ᵥ ω)
  have hsymm : (J *ᵥ ω) ⬝ᵥ w = ω ⬝ᵥ (J *ᵥ w) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJsymm.eq,
      dotProduct_comm]
  rw [dotProduct_neg, hsymm]
  dsimp [w]
  rw [mulVec_mulVec, hmul, one_mulVec, dot_self_cross, neg_zero]

/-- Discrete-time linearized state transition matrix $A_{\mathrm{att}}(J, \Delta t)$ of the
attitude dynamics around $(x, \boldsymbol{M}) = (0, 0)$. -/
def attitudeDiscreteLinearA (_J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, dt; 0, 1, 0, 0, dt, 0; 0, 0, 1, dt, 0, 0;
     0, 0, 0, 1, 0, 0;  0, 0, 0, 0, 1, 0;  0, 0, 0, 0, 0, 1]

/-- Defining matrix for `attitudeDiscreteLinearA`. -/
theorem attitudeDiscreteLinearA_def (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    attitudeDiscreteLinearA J dt =
      !![1, 0, 0, 0, 0, dt; 0, 1, 0, 0, dt, 0; 0, 0, 1, dt, 0, 0;
         0, 0, 0, 1, 0, 0;  0, 0, 0, 0, 1, 0;  0, 0, 0, 0, 0, 1] := rfl

/-- Discrete-time linearized input matrix $B_{\mathrm{att}}(J, \Delta t)$ of the attitude
dynamics around $(x, \boldsymbol{M}) = (0, 0)$. -/
noncomputable def attitudeDiscreteLinearB (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if _hi : i.1 < 3 then 0 else dt * J⁻¹ ⟨i.1 - 3, by omega⟩ j

/-- Defining entrywise expression for `attitudeDiscreteLinearB`. -/
theorem attitudeDiscreteLinearB_def (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    attitudeDiscreteLinearB J dt =
      Matrix.of fun i j ↦
        if _hi : i.1 < 3 then 0 else dt * J⁻¹ ⟨i.1 - 3, by omega⟩ j := rfl

private lemma attitudeDiscreteLinearB_mulVec (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ)
    (u : Fin 3 → ℝ) :
    attitudeDiscreteLinearB J dt *ᵥ u =
      let w := dt • (J⁻¹ *ᵥ u)
      ![0, 0, 0, w 0, w 1, w 2] := by
  ext i; fin_cases i <;>
    simp [attitudeDiscreteLinearB, mulVec, dotProduct, Fin.sum_univ_three, mul_add, mul_assoc]

private lemma attitudeDiscreteLinearA_mul_B_mulVec (J : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ)
    (u : Fin 3 → ℝ) :
    (attitudeDiscreteLinearA J dt * attitudeDiscreteLinearB J dt) *ᵥ u =
      let w := dt • (J⁻¹ *ᵥ u)
      ![dt * w 2, dt * w 1, dt * w 0, w 0, w 1, w 2] := by
  rw [← mulVec_mulVec, attitudeDiscreteLinearB_mulVec]
  ext i; fin_cases i <;>
    simp [attitudeDiscreteLinearA, mulVec, dotProduct, Fin.sum_univ_six, add_comm]

/-- Discrete-time linear controllability of the linearized spacecraft attitude dynamics around
$(0, 0)$ for any nonzero step size $\Delta t \ne 0$ and invertible inertia tensor $J$. -/
theorem attitudeDiscreteLinear_isControllable {J : Matrix (Fin 3) (Fin 3) ℝ} {dt : ℝ}
    (hdt : dt ≠ 0) (hJ : IsUnit J) :
    Matrix.IsControllable (attitudeDiscreteLinearA J dt) (attitudeDiscreteLinearB J dt) := by
  have hJJinv : J⁻¹ * J = 1 :=
    Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ)
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  let q : Fin 3 → ℝ := ![x 2, x 1, x 0]
  let u₁ : Fin 3 → ℝ := (dt ^ 2)⁻¹ • (J *ᵥ q)
  let r : Fin 3 → ℝ := ![x 3 - dt⁻¹ * x 2, x 4 - dt⁻¹ * x 1, x 5 - dt⁻¹ * x 0]
  let u₀ : Fin 3 → ℝ := dt⁻¹ • (J *ᵥ r)
  have hw₁ : J⁻¹ *ᵥ u₁ = (dt ^ 2)⁻¹ • q := by
    dsimp [u₁]; rw [mulVec_smul, mulVec_mulVec, hJJinv, one_mulVec]
  have hu₁ : (attitudeDiscreteLinearA J dt * attitudeDiscreteLinearB J dt) *ᵥ u₁ =
      ![x 0, x 1, x 2, dt⁻¹ * x 2, dt⁻¹ * x 1, dt⁻¹ * x 0] := by
    rw [attitudeDiscreteLinearA_mul_B_mulVec]
    ext i; fin_cases i <;> simp [hw₁, q] <;> field_simp
  have hw₀ : J⁻¹ *ᵥ u₀ = dt⁻¹ • r := by
    dsimp [u₀]; rw [mulVec_smul, mulVec_mulVec, hJJinv, one_mulVec]
  have hu₀ : attitudeDiscreteLinearB J dt *ᵥ u₀ =
      ![0, 0, 0, x 3 - dt⁻¹ * x 2, x 4 - dt⁻¹ * x 1, x 5 - dt⁻¹ * x 0] := by
    rw [attitudeDiscreteLinearB_mulVec]
    ext i; fin_cases i <;> simp [hw₀, r] <;> field_simp
  have hdecomp :
      attitudeDiscreteLinearB J dt *ᵥ u₀ +
        (attitudeDiscreteLinearA J dt * attitudeDiscreteLinearB J dt) *ᵥ u₁ = x := by
    rw [hu₀, hu₁]; ext i; fin_cases i <;> simp [sub_add_cancel]
  rw [← hdecomp]
  refine add_mem ?_ ?_
  · exact Matrix.mulVec_mem_reachableSubmodule _ _ u₀
  · simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
      (attitudeDiscreteLinearA J dt) (attitudeDiscreteLinearB J dt) 1 u₁

/-- Time horizon $T = 200\;\mathrm{s}$ for the attitude control simulation (Section 5.1). -/
def attitudeHorizonSec : ℝ := 200

/-- Discretization step size $\Delta t = 0.1\;\mathrm{s}$ for attitude control (Section 5.1). -/
def attitudeStepSize : ℝ := 0.1

/-- Number of discrete steps $N = 2000$ for the attitude control simulation (Section 5.1). -/
def attitudeNumSteps : ℕ := 2000

/-- Initial state in degrees/s from Table 1:
$[85.94^\circ, -68.75^\circ, -120.32^\circ, 5.72^\circ/\mathrm{s},
-5.72^\circ/\mathrm{s}, 2.86^\circ/\mathrm{s}]^T$. -/
def attitudeInitialStateDeg : Fin 6 → ℝ := ![85.94, -68.75, -120.32, 5.72, -5.72, 2.86]

/-- Initial attitude control state converted from degrees to radians (Table 1). -/
noncomputable def attitudeInitialStateRad : Fin 6 → ℝ := (Real.pi / 180) • attitudeInitialStateDeg

/-- The initial pitch angle $\theta_0 = -68.75^\circ$ satisfies $|\theta_0| < \pi / 2$. -/
theorem attitudeInitialStateRad_pitch_lt_pi_div_two :
    |attitudeInitialStateRad 1| < Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : attitudeInitialStateRad 1 = (Real.pi / 180) * (-68.75) := by
    simp [attitudeInitialStateRad, attitudeInitialStateDeg]
  rw [hval, abs_mul, abs_of_pos (div_pos hpi (by norm_num))]
  norm_num; nlinarith

/-- The initial pitch angle avoids the $\cos \theta = 0$ gimbal singularity in
`\eqref{eq:att_con_dyn}`. -/
theorem attitudeInitialStateRad_cos_pitch_ne_zero :
    Real.cos (attitudeInitialStateRad 1) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo (abs_lt.mp attitudeInitialStateRad_pitch_lt_pi_div_two)).ne'

end AttitudeControl

/-! ### 3. Spacecraft Rendezvous Maneuver (Section 4.2 & Section 5.2) -/

section RendezvousManeuver

/-- Earth's standard gravitational parameter $\mu = 398600\;\mathrm{km}^3/\mathrm{s}^2$
(Section 4.2). -/
def earthGravParam : ℝ := 398600

/-- Continuous-time right-hand side for spacecraft rendezvous (`\label{eq:rend}` and target
Keplerian propagation) with state $x = [e_{r,1}, e_{r,2}, e_{r,3}, e_{v,1}, e_{v,2}, e_{v,3}, m,
r_{t,1}, r_{t,2}, r_{t,3}, v_{t,1}, v_{t,2}, v_{t,3}]^T \in \mathbb{R}^{13}$ and thrust control
$\boldsymbol{u} = [u_1, u_2, u_3]^T \in \mathbb{R}^3$. -/
noncomputable def rendezvousContinuousRHS (μ α : ℝ) (x : Fin 13 → ℝ) (u : Fin 3 → ℝ) :
    Fin 13 → ℝ :=
  let er : Fin 3 → ℝ := ![x 0, x 1, x 2]; let ev : Fin 3 → ℝ := ![x 3, x 4, x 5]
  let m : ℝ := x 6
  let rt : Fin 3 → ℝ := ![x 7, x 8, x 9]; let vt : Fin 3 → ℝ := ![x 10, x 11, x 12]
  let rc : Fin 3 → ℝ := rt - er; let vc : Fin 3 → ℝ := vt - ev
  let Rt : ℝ := Real.sqrt (rt ⬝ᵥ rt); let Rc : ℝ := Real.sqrt (rc ⬝ᵥ rc)
  let erDot : Fin 3 → ℝ := vt - vc
  let evDot : Fin 3 → ℝ := -(μ / Rt ^ 3) • rt + (μ / Rc ^ 3) • rc - (1 / m) • u
  let mDot : ℝ := -(α * Real.sqrt (u ⬝ᵥ u))
  let rtDot : Fin 3 → ℝ := vt; let vtDot : Fin 3 → ℝ := -(μ / Rt ^ 3) • rt
  ![erDot 0, erDot 1, erDot 2, evDot 0, evDot 1, evDot 2, mDot,
    rtDot 0, rtDot 1, rtDot 2, vtDot 0, vtDot 1, vtDot 2]

/-- Defining expression for `rendezvousContinuousRHS`. -/
theorem rendezvousContinuousRHS_def (μ α : ℝ) (x : Fin 13 → ℝ) (u : Fin 3 → ℝ) :
    rendezvousContinuousRHS μ α x u =
      let er : Fin 3 → ℝ := ![x 0, x 1, x 2]; let ev : Fin 3 → ℝ := ![x 3, x 4, x 5]
      let m : ℝ := x 6
      let rt : Fin 3 → ℝ := ![x 7, x 8, x 9]; let vt : Fin 3 → ℝ := ![x 10, x 11, x 12]
      let rc : Fin 3 → ℝ := rt - er; let vc : Fin 3 → ℝ := vt - ev
      let Rt : ℝ := Real.sqrt (rt ⬝ᵥ rt); let Rc : ℝ := Real.sqrt (rc ⬝ᵥ rc)
      let erDot : Fin 3 → ℝ := vt - vc
      let evDot : Fin 3 → ℝ := -(μ / Rt ^ 3) • rt + (μ / Rc ^ 3) • rc - (1 / m) • u
      let mDot : ℝ := -(α * Real.sqrt (u ⬝ᵥ u))
      let rtDot : Fin 3 → ℝ := vt; let vtDot : Fin 3 → ℝ := -(μ / Rt ^ 3) • rt
      ![erDot 0, erDot 1, erDot 2, evDot 0, evDot 1, evDot 2, mDot,
        rtDot 0, rtDot 1, rtDot 2, vtDot 0, vtDot 1, vtDot 2] := rfl

/-- Explicit Euler discrete-time dynamics for spacecraft rendezvous with step size $\Delta t$. -/
noncomputable def rendezvousDiscreteStep (μ α dt : ℝ) :
    (Fin 13 → ℝ) → (Fin 3 → ℝ) → (Fin 13 → ℝ) := eulerStep (rendezvousContinuousRHS μ α) dt

/-- Defining expression for `rendezvousDiscreteStep`. -/
theorem rendezvousDiscreteStep_def (μ α dt : ℝ) :
    rendezvousDiscreteStep μ α dt = eulerStep (rendezvousContinuousRHS μ α) dt := rfl

/-- Pointwise evaluation of `rendezvousDiscreteStep`. -/
@[simp, grind =]
lemma rendezvousDiscreteStep_apply (μ α dt : ℝ) (x : Fin 13 → ℝ) (u : Fin 3 → ℝ) :
    rendezvousDiscreteStep μ α dt x u = x + dt • rendezvousContinuousRHS μ α x u := rfl

/-- For $\alpha \ge 0$, the chaser mass derivative $\dot{m} = -\alpha \|\boldsymbol{u}\|_2$ is
nonpositive, and vanishes when $\boldsymbol{u} = 0$. -/
theorem rendezvous_mass_rate_nonpos {μ α : ℝ} (hα : 0 ≤ α) (x : Fin 13 → ℝ) (u : Fin 3 → ℝ) :
    rendezvousContinuousRHS μ α x u 6 ≤ 0 := by
  simp only [rendezvousContinuousRHS_def, Matrix.cons_val]
  exact neg_nonpos.mpr (mul_nonneg hα (Real.sqrt_nonneg _))

/-- Under zero thrust $\boldsymbol{u} = 0$, the chaser mass derivative $\dot{m}$ is zero. -/
@[simp]
theorem rendezvous_mass_rate_zero_thrust (μ α : ℝ) (x : Fin 13 → ℝ) :
    rendezvousContinuousRHS μ α x 0 6 = 0 := by simp [rendezvousContinuousRHS_def]

private lemma sqrt_dotProduct_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < Real.sqrt (v ⬝ᵥ v) := by
  refine Real.sqrt_pos.mpr ?_
  have hsum : v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    simp [dotProduct, Fin.sum_univ_three, add_assoc]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h1, h2⟩
    apply hv
    ext i
    fin_cases i <;> assumption
  rcases hne with h0 | h1 | h2
  · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  · nlinarith [mul_self_nonneg (v 0), mul_self_pos.mpr h1, mul_self_nonneg (v 2)]
  · nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_pos.mpr h2]

/-- Conservation of specific orbital energy and specific angular momentum along the target
Keplerian dynamics $\dot{\boldsymbol{r}}_t = \boldsymbol{v}_t$,
$\dot{\boldsymbol{v}}_t = -\frac{\mu}{R_t^3} \boldsymbol{r}_t$ at nonzero target position
$\boldsymbol{r}_t \ne 0$ (certifying $R_t = \|\boldsymbol{r}_t\|_2 > 0$). -/
theorem rendezvous_target_kepler_invariants (μ : ℝ) (rt vt : Fin 3 → ℝ) (hrt : rt ≠ 0) :
    let Rt := Real.sqrt (rt ⬝ᵥ rt)
    0 < Rt ∧ vt ⬝ᵥ (-(μ / Rt ^ 3) • rt) + (μ / Rt ^ 3) * (rt ⬝ᵥ vt) = 0 ∧
      crossProduct rt (-(μ / Rt ^ 3) • rt) + crossProduct vt vt = 0 := by
  refine ⟨sqrt_dotProduct_pos_of_ne_zero hrt, ?_, ?_⟩
  · rw [dotProduct_smul, dotProduct_comm vt rt, smul_eq_mul, neg_mul, neg_add_cancel]
  · rw [map_smul, cross_self, cross_self, smul_zero, add_zero]

/-- When the relative position error $\boldsymbol{e}_r = 0$, relative velocity error
$\boldsymbol{e}_v = 0$, target position $\boldsymbol{r}_t \ne 0$, and thrust $\boldsymbol{u} = 0$,
the target radius $R_t > 0$ is strictly positive and the relative error and mass derivatives
(indices $0, \dots, 6$) of `rendezvousContinuousRHS` vanish identically. -/
theorem rendezvous_relative_error_equilibrium (μ α : ℝ) (x : Fin 13 → ℝ)
    (her : ![x 0, x 1, x 2] = 0) (hev : ![x 3, x 4, x 5] = 0)
    (hrt : ![x 7, x 8, x 9] ≠ 0) :
    0 < Real.sqrt (![x 7, x 8, x 9] ⬝ᵥ ![x 7, x 8, x 9]) ∧
      ∀ i : Fin 13, i.1 < 7 → rendezvousContinuousRHS μ α x 0 i = 0 := by
  refine ⟨sqrt_dotProduct_pos_of_ne_zero hrt, ?_⟩
  have hx0 : x 0 = 0 := by simpa using congrFun her 0
  have hx1 : x 1 = 0 := by simpa using congrFun her 1
  have hx2 : x 2 = 0 := by simpa using congrFun her 2
  have hx3 : x 3 = 0 := by simpa using congrFun hev 0
  have hx4 : x 4 = 0 := by simpa using congrFun hev 1
  have hx5 : x 5 = 0 := by simpa using congrFun hev 2
  intro i hi; fin_cases i <;> simp_all [rendezvousContinuousRHS_def]

/-- Continuous-time right-hand side for the 6-state relative rendezvous subsystem
$(\boldsymbol{e}_r, \boldsymbol{e}_v) \in \mathbb{R}^6$ at fixed target position
$\boldsymbol{r}_0 \in \mathbb{R}^3$ and chaser mass $m_0 \in \mathbb{R}$. -/
noncomputable def rendezvousRelativeContinuousRHS (μ m₀ : ℝ) (r₀ : Fin 3 → ℝ)
    (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) : Fin 6 → ℝ :=
  let er : Fin 3 → ℝ := ![x 0, x 1, x 2]
  let ev : Fin 3 → ℝ := ![x 3, x 4, x 5]
  let rc : Fin 3 → ℝ := r₀ - er
  let R₀ : ℝ := Real.sqrt (r₀ ⬝ᵥ r₀)
  let Rc : ℝ := Real.sqrt (rc ⬝ᵥ rc)
  let evDot : Fin 3 → ℝ := -(μ / R₀ ^ 3) • r₀ + (μ / Rc ^ 3) • rc - (1 / m₀) • u
  ![ev 0, ev 1, ev 2, evDot 0, evDot 1, evDot 2]

/-- Defining expression for `rendezvousRelativeContinuousRHS`. -/
theorem rendezvousRelativeContinuousRHS_def (μ m₀ : ℝ) (r₀ : Fin 3 → ℝ)
    (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) :
    rendezvousRelativeContinuousRHS μ m₀ r₀ x u =
      let er : Fin 3 → ℝ := ![x 0, x 1, x 2]
      let ev : Fin 3 → ℝ := ![x 3, x 4, x 5]
      let rc : Fin 3 → ℝ := r₀ - er
      let R₀ : ℝ := Real.sqrt (r₀ ⬝ᵥ r₀)
      let Rc : ℝ := Real.sqrt (rc ⬝ᵥ rc)
      let evDot : Fin 3 → ℝ := -(μ / R₀ ^ 3) • r₀ + (μ / Rc ^ 3) • rc - (1 / m₀) • u
      ![ev 0, ev 1, ev 2, evDot 0, evDot 1, evDot 2] := rfl

/-- Explicit Euler discrete-time dynamics for the 6-state relative rendezvous subsystem with step
size $\Delta t$. -/
noncomputable def rendezvousRelativeDiscreteStep (μ m₀ dt : ℝ) (r₀ : Fin 3 → ℝ) :
    (Fin 6 → ℝ) → (Fin 3 → ℝ) → (Fin 6 → ℝ) :=
  eulerStep (rendezvousRelativeContinuousRHS μ m₀ r₀) dt

/-- Defining expression for `rendezvousRelativeDiscreteStep`. -/
theorem rendezvousRelativeDiscreteStep_def (μ m₀ dt : ℝ) (r₀ : Fin 3 → ℝ) :
    rendezvousRelativeDiscreteStep μ m₀ dt r₀ =
      eulerStep (rendezvousRelativeContinuousRHS μ m₀ r₀) dt := rfl

/-- Pointwise evaluation of `rendezvousRelativeDiscreteStep`. -/
@[simp, grind =]
lemma rendezvousRelativeDiscreteStep_apply (μ m₀ dt : ℝ) (r₀ : Fin 3 → ℝ)
    (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) :
    rendezvousRelativeDiscreteStep μ m₀ dt r₀ x u =
      x + dt • rendezvousRelativeContinuousRHS μ m₀ r₀ x u := rfl

/-- The origin $(0, 0)$ is an equilibrium of `rendezvousRelativeContinuousRHS`. -/
@[simp]
theorem rendezvousRelativeContinuousRHS_zero (μ m₀ : ℝ) (r₀ : Fin 3 → ℝ) :
    rendezvousRelativeContinuousRHS μ m₀ r₀ 0 0 = 0 := by
  have hzero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  ext i; fin_cases i <;> simp [rendezvousRelativeContinuousRHS, hzero]

/-- The origin $(0, 0)$ is a fixed point of `rendezvousRelativeDiscreteStep`. -/
theorem rendezvousRelativeDiscreteStep_zero (μ m₀ dt : ℝ) (r₀ : Fin 3 → ℝ) :
    rendezvousRelativeDiscreteStep μ m₀ dt r₀ 0 0 = 0 := by
  simp [rendezvousRelativeDiscreteStep_apply]

/-- Consistency of the 6-state relative rendezvous subsystem with the first 6 coordinates of the
full 13-state spacecraft rendezvous equations `rendezvousContinuousRHS`. -/
theorem rendezvousRelativeContinuousRHS_eq_rendezvousContinuousRHS (μ α : ℝ)
    (x : Fin 13 → ℝ) (u : Fin 3 → ℝ) (i : Fin 6) :
    rendezvousRelativeContinuousRHS μ (x 6) ![x 7, x 8, x 9]
        ![x 0, x 1, x 2, x 3, x 4, x 5] u i =
      rendezvousContinuousRHS μ α x u ⟨i.1, by omega⟩ := by
  fin_cases i <;> simp [rendezvousRelativeContinuousRHS, rendezvousContinuousRHS]

/-- Gravity-gradient matrix $G(\boldsymbol{r}_0) = \frac{\mu}{R_0^3}\left(\frac{3}{R_0^2}
\boldsymbol{r}_0 \boldsymbol{r}_0^T - I_3\right)$ of the relative rendezvous acceleration
linearized around $(\boldsymbol{e}_r, \boldsymbol{e}_v) = (0, 0)$ at target position
$\boldsymbol{r}_0$ with radius $R_0 = \|\boldsymbol{r}_0\|_2$. -/
noncomputable def rendezvousGravityGradient (μ : ℝ) (r₀ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let R₀ := Real.sqrt (r₀ ⬝ᵥ r₀)
  (μ / R₀ ^ 3) • ((3 / R₀ ^ 2) • Matrix.vecMulVec r₀ r₀ - 1)

/-- Discrete-time linearized state transition matrix $A_{\mathrm{rend}}(G, \Delta t)$ of the
6-state relative rendezvous dynamics around $(\boldsymbol{e}_r, \boldsymbol{e}_v) = (0, 0)$. -/
def rendezvousRelativeLinearA (G : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if _hi : i.1 < 3 then
      if _hj : j.1 < 3 then (if i = j then 1 else 0) else (if i.1 = j.1 - 3 then dt else 0)
    else
      if hj : j.1 < 3 then dt * G ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩
      else (if i = j then 1 else 0)

/-- Discrete-time linearized input matrix $B_{\mathrm{rend}}(m_0, \Delta t)$ of the 6-state
relative rendezvous dynamics around $(\boldsymbol{e}_r, \boldsymbol{e}_v) = (0, 0)$. -/
noncomputable def rendezvousRelativeLinearB (m₀ dt : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if _hi : i.1 < 3 then 0 else if i.1 - 3 = j.1 then -(dt / m₀) else 0

private lemma rendezvousRelativeLinearB_mulVec (m₀ dt : ℝ) (u : Fin 3 → ℝ) :
    rendezvousRelativeLinearB m₀ dt *ᵥ u =
      let s := -(dt / m₀)
      ![0, 0, 0, s * u 0, s * u 1, s * u 2] := by
  ext i; fin_cases i <;>
    simp [rendezvousRelativeLinearB, mulVec, dotProduct, Fin.sum_univ_three]

private lemma rendezvousRelativeLinearA_mul_B_mulVec (G : Matrix (Fin 3) (Fin 3) ℝ) (m₀ dt : ℝ)
    (u : Fin 3 → ℝ) :
    (rendezvousRelativeLinearA G dt * rendezvousRelativeLinearB m₀ dt) *ᵥ u =
      let s := -(dt / m₀)
      ![dt * (s * u 0), dt * (s * u 1), dt * (s * u 2), s * u 0, s * u 1, s * u 2] := by
  rw [← mulVec_mulVec, rendezvousRelativeLinearB_mulVec]
  ext i; fin_cases i <;>
    simp [rendezvousRelativeLinearA, mulVec, dotProduct, Fin.sum_univ_six]

/-- Discrete-time linear controllability of the 6-state relative rendezvous dynamics around
$(\boldsymbol{e}_r, \boldsymbol{e}_v) = (0, 0)$ for any nonzero step size $\Delta t \ne 0$,
nonzero mass $m_0 \ne 0$, and gravity-gradient matrix $G$ (in particular
$G = \mathrm{rendezvousGravityGradient}\;\mu\;\boldsymbol{r}_0$ at target radius $R_0 \ne 0$). -/
theorem rendezvousRelativeLinearized_isControllable (G : Matrix (Fin 3) (Fin 3) ℝ)
    {m₀ dt : ℝ} (hdt : dt ≠ 0) (hm₀ : m₀ ≠ 0) :
    Matrix.IsControllable (rendezvousRelativeLinearA G dt) (rendezvousRelativeLinearB m₀ dt) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  let s := -(dt / m₀)
  let u₁ : Fin 3 → ℝ := ![(dt * s)⁻¹ * x 0, (dt * s)⁻¹ * x 1, (dt * s)⁻¹ * x 2]
  let u₀ : Fin 3 → ℝ :=
    ![s⁻¹ * (x 3 - dt⁻¹ * x 0), s⁻¹ * (x 4 - dt⁻¹ * x 1), s⁻¹ * (x 5 - dt⁻¹ * x 2)]
  have hu₁ : (rendezvousRelativeLinearA G dt * rendezvousRelativeLinearB m₀ dt) *ᵥ u₁ =
      ![x 0, x 1, x 2, dt⁻¹ * x 0, dt⁻¹ * x 1, dt⁻¹ * x 2] := by
    rw [rendezvousRelativeLinearA_mul_B_mulVec]
    ext i; fin_cases i <;> simp [u₁, s] <;> field_simp
  have hu₀ : rendezvousRelativeLinearB m₀ dt *ᵥ u₀ =
      ![0, 0, 0, x 3 - dt⁻¹ * x 0, x 4 - dt⁻¹ * x 1, x 5 - dt⁻¹ * x 2] := by
    rw [rendezvousRelativeLinearB_mulVec]
    ext i; fin_cases i <;> simp [u₀, s] <;> field_simp
  have hdecomp :
      rendezvousRelativeLinearB m₀ dt *ᵥ u₀ +
        (rendezvousRelativeLinearA G dt * rendezvousRelativeLinearB m₀ dt) *ᵥ u₁ = x := by
    rw [hu₀, hu₁]; ext i; fin_cases i <;> simp [sub_add_cancel]
  rw [← hdecomp]
  refine add_mem ?_ ?_
  · exact Matrix.mulVec_mem_reachableSubmodule _ _ u₀
  · simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
      (rendezvousRelativeLinearA G dt) (rendezvousRelativeLinearB m₀ dt) 1 u₁

/-- Discrete-time linear controllability of the 6-state relative rendezvous dynamics around
$(\boldsymbol{e}_r, \boldsymbol{e}_v) = (0, 0)$ specialized to the gravity-gradient matrix
`rendezvousGravityGradient μ r₀` at nonzero target position $\boldsymbol{r}_0 \ne 0$
(certifying $R_0 = \|\boldsymbol{r}_0\|_2 > 0$). -/
theorem rendezvousRelativeLinearized_isControllable_at_target (μ : ℝ) {r₀ : Fin 3 → ℝ}
    (hr₀ : r₀ ≠ 0) {m₀ dt : ℝ} (hdt : dt ≠ 0) (hm₀ : m₀ ≠ 0) :
    0 < Real.sqrt (r₀ ⬝ᵥ r₀) ∧
      Matrix.IsControllable
        (rendezvousRelativeLinearA (rendezvousGravityGradient μ r₀) dt)
        (rendezvousRelativeLinearB m₀ dt) :=
  ⟨sqrt_dotProduct_pos_of_ne_zero hr₀,
    rendezvousRelativeLinearized_isControllable (rendezvousGravityGradient μ r₀) hdt hm₀⟩

/-- Fuel mass-flow parameter $\alpha = 5 \times 10^{-4}$ for rendezvous (Section 5.2). -/
def rendezvousAlphaDefault : ℝ := 5e-4

/-- Specific impulse $I_{\mathrm{sp}} = 225\;\mathrm{s}$ for rendezvous (Section 5.2). -/
def rendezvousIspDefault : ℝ := 225

/-- Reference gravitational acceleration $g_{\mathrm{ref}} = 3.7114\;\mathrm{m}/\mathrm{s}^2$
used in the rendezvous simulation (Section 5.2). -/
def rendezvousGRefDefault : ℝ := 3.7114

/-- Time horizon $T = 6000\;\mathrm{s}$ for the rendezvous simulation (Section 5.2). -/
def rendezvousHorizonSec : ℝ := 6000

/-- Discretization step size $\Delta t = 2\;\mathrm{s}$ for rendezvous (Section 5.2). -/
def rendezvousStepSize : ℝ := 2

/-- Number of discrete steps $N = 3000$ for the rendezvous simulation (Section 5.2). -/
def rendezvousNumSteps : ℕ := 3000

/-- Initial chaser spacecraft orbital elements from Table 2,
converted from degrees to radians. -/
noncomputable abbrev chaserInitialElements : Dynamics.OrbitalElements :=
  ⟨7200, 0.22, 64 * (Real.pi / 180), 66 * (Real.pi / 180), 28 * (Real.pi / 180),
    81 * (Real.pi / 180)⟩

/-- Initial target spacecraft orbital elements from Table 2,
converted from degrees to radians. -/
noncomputable abbrev targetInitialElements : Dynamics.OrbitalElements :=
  ⟨7000, 0.1, 40 * (Real.pi / 180), 35 * (Real.pi / 180), 10 * (Real.pi / 180),
    120 * (Real.pi / 180)⟩

/-- The initial chaser orbit in Table 2 is elliptical ($a = 7200 > 0$, $e = 0.22 \in [0, 1)$). -/
theorem chaserInitialElements_isElliptical : chaserInitialElements.IsElliptical := by
  norm_num [Dynamics.OrbitalElements.isElliptical_def]

/-- The initial target orbit in Table 2 is elliptical ($a = 7000 > 0$, $e = 0.1 \in [0, 1)$). -/
theorem targetInitialElements_isElliptical : targetInitialElements.IsElliptical := by
  norm_num [Dynamics.OrbitalElements.isElliptical_def]

/-- The initial target orbit in Table 2 has strictly positive periapsis radius. -/
theorem targetInitialElements_periapsis_pos : 0 < targetInitialElements.periapsisRadius := by
  norm_num [Dynamics.OrbitalElements.periapsisRadius_def]

/-- Initial chaser ECI position and velocity $(\boldsymbol{r}_c, \boldsymbol{v}_c)$ computed from
Table 2 orbital elements (`chaserInitialElements`) and `earthGravParam`. -/
noncomputable def chaserInitialInertialPosVel : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  chaserInitialElements.toInertialPosVel earthGravParam

/-- Initial target ECI position and velocity $(\boldsymbol{r}_t, \boldsymbol{v}_t)$ computed from
Table 2 orbital elements (`targetInitialElements`) and `earthGravParam`. -/
noncomputable def targetInitialInertialPosVel : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  targetInitialElements.toInertialPosVel earthGravParam

/-- Initial 13-dimensional rendezvous state vector
$[\boldsymbol{r}_t - \boldsymbol{r}_c, \boldsymbol{v}_t - \boldsymbol{v}_c, m_0,
\boldsymbol{r}_t, \boldsymbol{v}_t]^T \in \mathbb{R}^{13}$ constructed from Table 2 ECI states. -/
noncomputable def rendezvousInitialState13 (m₀ : ℝ) : Fin 13 → ℝ :=
  let rc := chaserInitialInertialPosVel.1
  let vc := chaserInitialInertialPosVel.2
  let rt := targetInitialInertialPosVel.1
  let vt := targetInitialInertialPosVel.2
  let er := rt - rc
  let ev := vt - vc
  ![er 0, er 1, er 2, ev 0, ev 1, ev 2, m₀, rt 0, rt 1, rt 2, vt 0, vt 1, vt 2]

/-- The initial target ECI position vector from Table 2 is nonzero. -/
theorem targetInitialInertialPos_ne_zero : targetInitialInertialPosVel.1 ≠ 0 :=
  targetInitialElements_isElliptical.inertialPos_ne_zero earthGravParam

/-- The initial target ECI state satisfies the exact Keplerian vis-viva specific mechanical energy
identity $\frac{1}{2}\|\boldsymbol{v}_t\|_2^2 - \frac{\mu}{\|\boldsymbol{r}_t\|_2} =
-\frac{\mu}{2 \cdot 7000}$. -/
theorem targetInitialInertial_specificEnergy :
    (1 / 2 : ℝ) * (targetInitialInertialPosVel.2 ⬝ᵥ targetInitialInertialPosVel.2) -
        earthGravParam /
          Real.sqrt (targetInitialInertialPosVel.1 ⬝ᵥ targetInitialInertialPosVel.1) =
      -earthGravParam / (2 * 7000) := by
  have hμ : 0 < earthGravParam := by norm_num [earthGravParam]
  simpa [targetInitialInertialPosVel, neg_div] using
    Dynamics.OrbitalElements.specificEnergy_toInertialPosVel hμ targetInitialElements_isElliptical

end RendezvousManeuver

end Papers.arxiv_2510_08854
