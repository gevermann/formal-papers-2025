module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19112.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Twistcar Kinematics, Rayleigh Dissipation, and Constrained Dynamics

This module formalizes Sections II and III (Eqs. (3)–(13)) of Levy, Dantus, Yu, and Or:
1. Wheel rolling and lateral skid velocities via row Jacobians `J_i(q)` and `J_{⊥,i}(q)`,
   together with rear-wheel roll-velocity sum and sum-of-squares identities.
2. Symmetry and non-negativity of Rayleigh rolling dissipation `R(q, q̇)` and `D(q, q̇)`.
3. Symmetry and positive definiteness of the `4 × 4` inertia matrix `M(q)` and quadratic
   form representation of the total kinetic energy `T(q, q̇)`.
4. Worklessness of the nonholonomic constraint forces `W(q)ᵀ Λ`, vanishing of gyroscopic
   power along trajectories, and the instantaneous mechanical energy balance `dT/dt = τ φ̇ - 2 R`.
5. Passive–active block decomposition `(q_p, q_a)` and invertibility of the `6 × 6` linear
   simulation system for `(q̈_p, τ, Λ)` whenever `l₂ + l₁ cos φ ≠ 0`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Matrix

@[expose] public section

noncomputable section

/-! ### 1. Wheel Kinematics & Jacobians (Eqs. (3)–(6)) -/

/-- Rear wheel 1 roll velocity equals the matrix-vector product `(J₁(q) q̇)_0` (Eq. (6)). -/
theorem rollVel1_eq_mulVec (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel1 p q dq = ((rollJac1 p q).mulVec dq) 0 := by
  simp [rollVel1_def, rollJac1_def, mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Rear wheel 2 roll velocity equals the matrix-vector product `(J₂(q) q̇)_0` (Eq. (6)). -/
theorem rollVel2_eq_mulVec (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel2 p q dq = ((rollJac2 p q).mulVec dq) 0 := by
  simp [rollVel2_def, rollJac2_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- Front wheel 3 roll velocity equals the matrix-vector product `(J₃(q) q̇)_0` (Eq. (6)). -/
theorem rollVel3_eq_mulVec (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel3 p q dq = ((rollJac3 p q).mulVec dq) 0 := by
  simp [rollVel3_def, rollJac3_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- Rear lateral skid velocity equals `(J_{⊥,1}(q) q̇)_0` (Eq. (3)). -/
theorem skidVelRear_eq_mulVec (q : GenCoord) (dq : GenVel) :
    skidVelRear q dq = ((skidJacRear q).mulVec dq) 0 := by
  simp [skidVelRear_def, skidJacRear_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- Front lateral skid velocity equals `(J_{⊥,3}(q) q̇)_0` (Eq. (3)). -/
theorem skidVelFront_eq_mulVec (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    skidVelFront p q dq = ((skidJacFront p q).mulVec dq) 0 := by
  simp [skidVelFront_def, skidJacFront_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- The nonholonomic constraint vector `W(q) q̇` stacks the rear and front skid velocities
(Eqs. (4)–(5)). -/
theorem constraintMatrix_mulVec (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    (constraintMatrix p q).mulVec dq = ![skidVelRear q dq, skidVelFront p q dq] := by
  ext i
  fin_cases i <;>
    simp [constraintMatrix_def, skidVelRear_def, skidVelFront_def, mulVec, dotProduct,
      Fin.sum_univ_four]

/-- Sum of rear-wheel roll velocities cancels the differential yaw term `± d θ̇`. -/
theorem rollVel1_add_rollVel2 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel1 p q dq + rollVel2 p q dq = 2 * (cos (q 2) * dq 0 + sin (q 2) * dq 1) := by
  simp only [rollVel1_def, rollVel2_def]
  ring

/-- Sum of squares of rear-wheel roll velocities decouples forward speed and yaw rate. -/
theorem rollVel1_sq_add_rollVel2_sq (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 =
      2 * (cos (q 2) * dq 0 + sin (q 2) * dq 1) ^ 2 + 2 * p.d ^ 2 * dq 2 ^ 2 := by
  simp only [rollVel1_def, rollVel2_def]
  ring

/-! ### 2. Rayleigh Dissipation & Dissipation Matrix (Eqs. (7)–(8)) -/

/-- The rolling-resistance dissipation matrix `C_diss(q)` is symmetric (Eq. (8)). -/
theorem dissipationMatrix_isSymm (p : TwistcarParams) (q : GenCoord) :
    (dissipationMatrix p q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dissipationMatrix_def, rollJac1_def, rollJac2_def, rollJac3_def,
      Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      smul_eq_mul] <;>
    ring

/-- Quadratic-form identity `R(q, q̇) = (1/2) q̇ᵀ D(q, q̇)` (Eqs. (7)–(8)). -/
theorem rayleighDissipation_eq_half_dot (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rayleighDissipation p q dq = (1 / 2) * dotProduct dq (dissipationVector p q dq) := by
  simp only [rayleighDissipation_def, dissipationVector_def, dissipationMatrix_def,
    rollVel1_def, rollVel2_def, rollVel3_def, rollJac1_def, rollJac2_def, rollJac3_def,
    mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  ring

/-- Rayleigh dissipation is non-negative whenever `c ≥ 0`. -/
theorem rayleighDissipation_nonneg (p : TwistcarParams) (q : GenCoord) (dq : GenVel)
    (hc : 0 ≤ p.c) :
    0 ≤ rayleighDissipation p q dq := by
  rw [rayleighDissipation_def]
  positivity

/-! ### 3. Mass Matrix & Kinetic Energy (Eqs. (9)–(10)) -/

/-- The `4 × 4` generalized inertia matrix `M(q)` is symmetric (Eq. (10)). -/
theorem massMatrix_isSymm (p : TwistcarParams) (q : GenCoord) :
    (massMatrix p q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [massMatrix_def]

private lemma cos_sub_angles (a b : ℝ) :
    cos b = cos (a + b) * cos a + sin (a + b) * sin a := by
  have h : b = (a + b) - a := by ring
  conv_lhs => rw [h, Real.cos_sub]

private lemma sin_sub_angles (a b : ℝ) :
    sin b = sin (a + b) * cos a - cos (a + b) * sin a := by
  have h : b = (a + b) - a := by ring
  conv_lhs => rw [h, Real.sin_sub]

/-- Total kinetic energy equals the quadratic form `(1/2) q̇ᵀ M(q) q̇` (Eq. (9)). -/
theorem kineticEnergy_eq_half_dot (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    kineticEnergy p q dq = (1 / 2) * dotProduct dq ((massMatrix p q).mulVec dq) := by
  simp only [kineticEnergy_def, velCom0_def, velCom1_def, velCom2_def, massMatrix_def,
    mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.tail_cons, Matrix.vecHead]
  rw [cos_sub_angles (q 2) (q 3)]
  have h1 := sin_sq_add_cos_sq (q 2)
  have h2 := sin_sq_add_cos_sq (q 2 + q 3)
  linear_combination
    (1 / 2) * (p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.m₂ * p.l₁ ^ 2) * dq 2 ^ 2 * h1 +
    (1 / 2) * p.m₂ * p.b₂ ^ 2 * (dq 2 + dq 3) ^ 2 * h2

/-- Total kinetic energy is non-negative when masses and moments of inertia are non-negative. -/
theorem kineticEnergy_nonneg (p : TwistcarParams) (q : GenCoord) (dq : GenVel)
    (hv : p.Valid) :
    0 ≤ kineticEnergy p q dq := by
  rcases hv with ⟨_, _, hm₁, hm₂, hm₀, hJ₁, hJ₂, _, _⟩
  rw [kineticEnergy_def]
  positivity

/-- Total kinetic energy is strictly positive for every nonzero generalized velocity `q̇ ≠ 0`
when `p.Valid`, `J₁ > 0`, and `J₂ > 0`. -/
theorem kineticEnergy_pos (p : TwistcarParams) (q : GenCoord) (dq : GenVel)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂) (hdq : dq ≠ 0) :
    0 < kineticEnergy p q dq := by
  by_contra hle
  push Not at hle
  have h0 : kineticEnergy p q dq = 0 := le_antisymm hle (kineticEnergy_nonneg p q dq hv)
  rcases hv with ⟨_, _, hm₁, hm₂, hm₀, _, _, _, _⟩
  rw [kineticEnergy_def] at h0
  have hsum :
      p.m₀ * (velCom0 p q dq 0 ^ 2 + velCom0 p q dq 1 ^ 2) +
      p.m₁ * (velCom1 p q dq 0 ^ 2 + velCom1 p q dq 1 ^ 2) + p.J₁ * dq 2 ^ 2 +
      p.m₂ * (velCom2 p q dq 0 ^ 2 + velCom2 p q dq 1 ^ 2) + p.J₂ * (dq 2 + dq 3) ^ 2 = 0 := by
    linarith
  have ht0 : 0 ≤ p.m₀ * (velCom0 p q dq 0 ^ 2 + velCom0 p q dq 1 ^ 2) := by positivity
  have ht1 : 0 ≤ p.m₁ * (velCom1 p q dq 0 ^ 2 + velCom1 p q dq 1 ^ 2) := by positivity
  have ht2 : 0 ≤ p.J₁ * dq 2 ^ 2 := by positivity
  have ht3 : 0 ≤ p.m₂ * (velCom2 p q dq 0 ^ 2 + velCom2 p q dq 1 ^ 2) := by positivity
  have ht4 : 0 ≤ p.J₂ * (dq 2 + dq 3) ^ 2 := by positivity
  have eq1 : p.m₁ * (velCom1 p q dq 0 ^ 2 + velCom1 p q dq 1 ^ 2) = 0 := by linarith
  have eq2 : p.J₁ * dq 2 ^ 2 = 0 := by linarith
  have eq4 : p.J₂ * (dq 2 + dq 3) ^ 2 = 0 := by linarith
  have hdq2 : dq 2 = 0 := by
    have : dq 2 ^ 2 = 0 := (mul_eq_zero.mp eq2).resolve_left (ne_of_gt hJ₁)
    exact sq_eq_zero_iff.mp this
  have hdq3 : dq 3 = 0 := by
    have h23 : (dq 2 + dq 3) ^ 2 = 0 := (mul_eq_zero.mp eq4).resolve_left (ne_of_gt hJ₂)
    have : dq 2 + dq 3 = 0 := sq_eq_zero_iff.mp h23
    linarith
  have hv1sq : velCom1 p q dq 0 ^ 2 + velCom1 p q dq 1 ^ 2 = 0 :=
    (mul_eq_zero.mp eq1).resolve_left (ne_of_gt hm₁)
  have hv10 : velCom1 p q dq 0 = 0 := by
    have : velCom1 p q dq 0 ^ 2 = 0 := by nlinarith [sq_nonneg (velCom1 p q dq 1)]
    exact sq_eq_zero_iff.mp this
  have hv11 : velCom1 p q dq 1 = 0 := by
    have : velCom1 p q dq 1 ^ 2 = 0 := by nlinarith [sq_nonneg (velCom1 p q dq 0)]
    exact sq_eq_zero_iff.mp this
  rw [velCom1_def] at hv10 hv11
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv10 hv11
  have hdq0 : dq 0 = 0 := by rw [hdq2] at hv10; linarith
  have hdq1 : dq 1 = 0 := by rw [hdq2] at hv11; linarith
  apply hdq
  ext i
  fin_cases i <;> simp [hdq0, hdq1, hdq2, hdq3]

/-! ### 4. Workless Nonholonomic Constraints & Energy Balance (Eq. (10)) -/

/-- Ideal nonholonomic constraint forces `W(q)ᵀ Λ` perform zero virtual/actual power on any
admissible velocity `W(q) q̇ = 0`. -/
theorem constraintForce_workless (p : TwistcarParams) (q : GenCoord) (dq : GenVel)
    (Λ : Fin 2 → ℝ) (hW : (constraintMatrix p q).mulVec dq = 0) :
    dotProduct dq ((constraintMatrix p q)ᵀ.mulVec Λ) = 0 := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hW, zero_dotProduct]

/-- Time derivative of kinetic energy along a smooth trajectory equals `q̇ᵀ (M(q) q̈ + B(q, q̇))`,
reflecting skew-symmetry of `Ṁ - 2 C` (vanishing gyroscopic power). -/
theorem kineticEnergy_hasDerivAt (p : TwistcarParams) (q dq ddq : ℝ → GenCoord) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t) :
    HasDerivAt (fun s => kineticEnergy p (q s) (dq s))
      (dotProduct (dq t)
        ((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t))) t := by
  have hqi : ∀ i : Fin 4, HasDerivAt (fun s => q s i) (dq t i) t :=
    fun i => (hasDerivAt_pi.mp hq) i
  have hdqi : ∀ i : Fin 4, HasDerivAt (fun s => dq s i) (ddq t i) t :=
    fun i => (hasDerivAt_pi.mp hdq) i
  have hs2 : HasDerivAt (fun s => sin (q s 2)) (cos (q t 2) * dq t 2) t :=
    HasDerivAt.sin (hqi 2)
  have hc2 : HasDerivAt (fun s => cos (q s 2)) (-sin (q t 2) * dq t 2) t :=
    HasDerivAt.cos (hqi 2)
  have h23 : HasDerivAt (fun s => q s 2 + q s 3) (dq t 2 + dq t 3) t := (hqi 2).add (hqi 3)
  have hs23 : HasDerivAt (fun s => sin (q s 2 + q s 3))
      (cos (q t 2 + q t 3) * (dq t 2 + dq t 3)) t :=
    HasDerivAt.sin h23
  have hc23 : HasDerivAt (fun s => cos (q s 2 + q s 3))
      (-sin (q t 2 + q t 3) * (dq t 2 + dq t 3)) t :=
    HasDerivAt.cos h23
  have hv00 : HasDerivAt (fun s => velCom0 p (q s) (dq s) 0)
      (ddq t 0 - p.b₀ * (ddq t 2 * sin (q t 2) + dq t 2 * (cos (q t 2) * dq t 2))) t := by
    convert (hdqi 0).sub (((hdqi 2).mul hs2).const_mul p.b₀) using 1
    ext s
    simp only [velCom0_def, Matrix.cons_val_zero, Pi.sub_apply, Pi.mul_apply]
    ring
  have hv01 : HasDerivAt (fun s => velCom0 p (q s) (dq s) 1)
      (ddq t 1 + p.b₀ * (ddq t 2 * cos (q t 2) + dq t 2 * (-sin (q t 2) * dq t 2))) t := by
    convert (hdqi 1).add (((hdqi 2).mul hc2).const_mul p.b₀) using 1
    ext s
    simp only [velCom0_def, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.mul_apply]
    ring
  have hv10 : HasDerivAt (fun s => velCom1 p (q s) (dq s) 0)
      (ddq t 0 - p.b₁ * (ddq t 2 * sin (q t 2) + dq t 2 * (cos (q t 2) * dq t 2))) t := by
    convert (hdqi 0).sub (((hdqi 2).mul hs2).const_mul p.b₁) using 1
    ext s
    simp only [velCom1_def, Matrix.cons_val_zero, Pi.sub_apply, Pi.mul_apply]
    ring
  have hv11 : HasDerivAt (fun s => velCom1 p (q s) (dq s) 1)
      (ddq t 1 + p.b₁ * (ddq t 2 * cos (q t 2) + dq t 2 * (-sin (q t 2) * dq t 2))) t := by
    convert (hdqi 1).add (((hdqi 2).mul hc2).const_mul p.b₁) using 1
    ext s
    simp only [velCom1_def, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.mul_apply]
    ring
  have hd23 : HasDerivAt (fun s => dq s 2 + dq s 3) (ddq t 2 + ddq t 3) t :=
    (hdqi 2).add (hdqi 3)
  have hv20 : HasDerivAt (fun s => velCom2 p (q s) (dq s) 0)
      (ddq t 0 - p.l₁ * (ddq t 2 * sin (q t 2) + dq t 2 * (cos (q t 2) * dq t 2)) -
        p.b₂ * ((ddq t 2 + ddq t 3) * sin (q t 2 + q t 3) +
          (dq t 2 + dq t 3) * (cos (q t 2 + q t 3) * (dq t 2 + dq t 3)))) t := by
    convert ((hdqi 0).sub (((hdqi 2).mul hs2).const_mul p.l₁)).sub
      ((hd23.mul hs23).const_mul p.b₂) using 1
    ext s
    simp only [velCom2_def, Matrix.cons_val_zero, Pi.sub_apply, Pi.mul_apply]
    ring
  have hv21 : HasDerivAt (fun s => velCom2 p (q s) (dq s) 1)
      (ddq t 1 + p.l₁ * (ddq t 2 * cos (q t 2) + dq t 2 * (-sin (q t 2) * dq t 2)) +
        p.b₂ * ((ddq t 2 + ddq t 3) * cos (q t 2 + q t 3) +
          (dq t 2 + dq t 3) * (-sin (q t 2 + q t 3) * (dq t 2 + dq t 3)))) t := by
    convert ((hdqi 1).add (((hdqi 2).mul hc2).const_mul p.l₁)).add
      ((hd23.mul hc23).const_mul p.b₂) using 1
    ext s
    simp only [velCom2_def, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.mul_apply]
    ring
  have hT : HasDerivAt (fun s => kineticEnergy p (q s) (dq s))
      ((p.m₀ * (2 * velCom0 p (q t) (dq t) 0 *
          (ddq t 0 - p.b₀ * (ddq t 2 * sin (q t 2) + dq t 2 * (cos (q t 2) * dq t 2))) +
        2 * velCom0 p (q t) (dq t) 1 *
          (ddq t 1 + p.b₀ * (ddq t 2 * cos (q t 2) + dq t 2 * (-sin (q t 2) * dq t 2)))) +
       p.m₁ * (2 * velCom1 p (q t) (dq t) 0 *
          (ddq t 0 - p.b₁ * (ddq t 2 * sin (q t 2) + dq t 2 * (cos (q t 2) * dq t 2))) +
        2 * velCom1 p (q t) (dq t) 1 *
          (ddq t 1 + p.b₁ * (ddq t 2 * cos (q t 2) + dq t 2 * (-sin (q t 2) * dq t 2)))) +
       p.J₁ * (2 * dq t 2 * ddq t 2) +
       p.m₂ * (2 * velCom2 p (q t) (dq t) 0 *
          (ddq t 0 - p.l₁ * (ddq t 2 * sin (q t 2) + dq t 2 * (cos (q t 2) * dq t 2)) -
            p.b₂ * ((ddq t 2 + ddq t 3) * sin (q t 2 + q t 3) +
              (dq t 2 + dq t 3) * (cos (q t 2 + q t 3) * (dq t 2 + dq t 3)))) +
        2 * velCom2 p (q t) (dq t) 1 *
          (ddq t 1 + p.l₁ * (ddq t 2 * cos (q t 2) + dq t 2 * (-sin (q t 2) * dq t 2)) +
            p.b₂ * ((ddq t 2 + ddq t 3) * cos (q t 2 + q t 3) +
              (dq t 2 + dq t 3) * (-sin (q t 2 + q t 3) * (dq t 2 + dq t 3))))) +
       p.J₂ * (2 * (dq t 2 + dq t 3) * (ddq t 2 + ddq t 3))) / 2) t := by
    have h0 := ((hv00.mul hv00).add (hv01.mul hv01)).const_mul p.m₀
    have h1 := ((hv10.mul hv10).add (hv11.mul hv11)).const_mul p.m₁
    have hJ1 := ((hdqi 2).mul (hdqi 2)).const_mul p.J₁
    have h2 := ((hv20.mul hv20).add (hv21.mul hv21)).const_mul p.m₂
    have hJ2 := (hd23.mul hd23).const_mul p.J₂
    convert ((((h0.add h1).add hJ1).add h2).add hJ2).div_const 2 using 1
    · ext s
      simp only [kineticEnergy_def, Pi.add_apply, Pi.mul_apply, sq, div_eq_mul_inv]
    · ring
  have vecHead_const : ∀ x : ℝ, Matrix.vecHead (fun _ : Fin 1 => x) = x := fun _ => rfl
  convert hT using 1
  simp only [velCom0_def, velCom1_def, velCom2_def, massMatrix_def, coriolisVector_def,
    Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, vecHead_const]
  rw [cos_sub_angles (q t 2) (q t 3), sin_sub_angles (q t 2) (q t 3)]
  have h1 := sin_sq_add_cos_sq (q t 2)
  have h2 := sin_sq_add_cos_sq (q t 2 + q t 3)
  linear_combination
    -(p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.m₂ * p.l₁ ^ 2) * dq t 2 * ddq t 2 * h1 -
    p.m₂ * p.b₂ ^ 2 * (dq t 2 + dq t 3) * (ddq t 2 + ddq t 3) * h2

/-- Instantaneous mechanical energy balance along a constrained trajectory:
`dT/dt = τ φ̇ - 2 R(q, q̇)` (Eqs. (7)–(10)). -/
theorem energy_balance_constrained (p : TwistcarParams) (q dq ddq : ℝ → GenCoord)
    (τ : ℝ → ℝ) (Λ : ℝ → Fin 2 → ℝ) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t)
    (hdyn : SatisfiesConstrainedDyn p (q t) (dq t) (ddq t) (τ t) (Λ t))
    (hW : (constraintMatrix p (q t)).mulVec (dq t) = 0) :
    HasDerivAt (fun s => kineticEnergy p (q s) (dq s))
      (τ t * dq t 3 - 2 * rayleighDissipation p (q t) (dq t)) t := by
  have hT := kineticEnergy_hasDerivAt p q dq ddq t hq hdq
  convert hT using 1
  rw [satisfiesConstrainedDyn_def] at hdyn
  have hmb : (massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t) =
      genForce (τ t) + (constraintMatrix p (q t))ᵀ.mulVec (Λ t) -
        dissipationVector p (q t) (dq t) := by
    calc (massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)
        = ((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t) +
            dissipationVector p (q t) (dq t)) - dissipationVector p (q t) (dq t) := by abel
      _ = genForce (τ t) + (constraintMatrix p (q t))ᵀ.mulVec (Λ t) -
            dissipationVector p (q t) (dq t) := by rw [hdyn]
  rw [hmb, dotProduct_sub, dotProduct_add,
    constraintForce_workless p (q t) (dq t) (Λ t) hW,
    rayleighDissipation_eq_half_dot p (q t) (dq t)]
  have hgen : dotProduct (dq t) (genForce (τ t)) = τ t * dq t 3 := by
    simp [genForce_def, dotProduct, Fin.sum_univ_four, mul_comm]
  rw [hgen]
  ring

/-- When viscous rolling resistance vanishes (`c = 0`), mechanical energy rate equals actuator
power `τ φ̇`. -/
theorem energy_balance_conservative (p : TwistcarParams) (q dq ddq : ℝ → GenCoord)
    (τ : ℝ → ℝ) (Λ : ℝ → Fin 2 → ℝ) (t : ℝ) (hc : p.c = 0)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t)
    (hdyn : SatisfiesConstrainedDyn p (q t) (dq t) (ddq t) (τ t) (Λ t))
    (hW : (constraintMatrix p (q t)).mulVec (dq t) = 0) :
    HasDerivAt (fun s => kineticEnergy p (q s) (dq s)) (τ t * dq t 3) t := by
  have h := energy_balance_constrained p q dq ddq τ Λ t hq hdq hdyn hW
  have hR : rayleighDissipation p (q t) (dq t) = 0 := by
    simp [rayleighDissipation_def, hc]
  rwa [hR, mul_zero, sub_zero] at h

/-! ### 5. Passive–Active `6 × 6` Block Formulation (Section III, Eqs. (12)–(13)) -/

/-- Passive–passive `3 × 3` subblock `M_{pp}(q)` of `M(q)` (Section III, Eq. (12)). -/
def M_pp (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => massMatrix p q i.castSucc j.castSucc

theorem M_pp_def (p : TwistcarParams) (q : GenCoord) :
    M_pp p q = fun i j => massMatrix p q i.castSucc j.castSucc := rfl

/-- Passive–active `3 × 1` subblock `M_{pa}(q)` of `M(q)` (Section III, Eq. (12)). -/
def M_pa (p : TwistcarParams) (q : GenCoord) : Fin 3 → ℝ :=
  fun i => massMatrix p q i.castSucc 3

theorem M_pa_def (p : TwistcarParams) (q : GenCoord) :
    M_pa p q = fun i => massMatrix p q i.castSucc 3 := rfl

/-- Active–active scalar inertia `M_{aa}(q)` of `M(q)` (Section III, Eq. (12)). -/
def M_aa (p : TwistcarParams) (q : GenCoord) : ℝ :=
  massMatrix p q 3 3

theorem M_aa_def (p : TwistcarParams) (q : GenCoord) :
    M_aa p q = massMatrix p q 3 3 := rfl

/-- Passive `3 × 1` Coriolis/centrifugal vector `B_p(q, q̇)` (Section III, Eq. (12)). -/
def B_p (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 3 → ℝ :=
  fun i => coriolisVector p q dq i.castSucc

theorem B_p_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    B_p p q dq = fun i => coriolisVector p q dq i.castSucc := rfl

/-- Active scalar Coriolis/centrifugal term `B_a(q, q̇)` (Section III, Eq. (12)). -/
def B_a (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  coriolisVector p q dq 3

theorem B_a_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    B_a p q dq = coriolisVector p q dq 3 := rfl

/-- Passive `3 × 1` viscous dissipation force vector `D_p(q, q̇)` (Section III, Eq. (12)). -/
def D_p (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 3 → ℝ :=
  fun i => dissipationVector p q dq i.castSucc

theorem D_p_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    D_p p q dq = fun i => dissipationVector p q dq i.castSucc := rfl

/-- Active scalar viscous dissipation torque `D_a(q, q̇)` (Section III, Eq. (12)). -/
def D_a (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  dissipationVector p q dq 3

theorem D_a_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    D_a p q dq = dissipationVector p q dq 3 := rfl

/-- Passive `2 × 3` constraint submatrix `W_p(q)` (Section III, Eq. (12)). -/
def W_p (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j => constraintMatrix p q i j.castSucc

theorem W_p_def (p : TwistcarParams) (q : GenCoord) :
    W_p p q = fun i j => constraintMatrix p q i j.castSucc := rfl

/-- Active `2 × 1` constraint column `W_a(q)` (Section III, Eq. (12)). -/
def W_a (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  fun i => constraintMatrix p q i 3

theorem W_a_def (p : TwistcarParams) (q : GenCoord) :
    W_a p q = fun i => constraintMatrix p q i 3 := rfl

/-- Passive `2 × 3` constraint-derivative submatrix `Ẇ_p(q, q̇)` (Section III, Eq. (12)). -/
def Wdot_p (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j => constraintMatrixDot p q dq i j.castSucc

theorem Wdot_p_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    Wdot_p p q dq = fun i j => constraintMatrixDot p q dq i j.castSucc := rfl

/-- Active `2 × 1` constraint-derivative column `Ẇ_a(q, q̇)` (Section III, Eq. (12)). -/
def Wdot_a (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  fun i => constraintMatrixDot p q dq i 3

theorem Wdot_a_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    Wdot_a p q dq = fun i => constraintMatrixDot p q dq i 3 := rfl

/-- The `6 × 6` block coefficient matrix for `[q̈_p, τ, Λ]ᵀ` in Section III, Eq. (13). -/
def simBlockMatrix (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 6) (Fin 6) ℝ :=
  let Mpp := M_pp p q
  let Mpa := M_pa p q
  let Wp := W_p p q
  let Wa := W_a p q
  !![Mpp 0 0, Mpp 0 1, Mpp 0 2, 0, -Wp 0 0, -Wp 1 0;
     Mpp 1 0, Mpp 1 1, Mpp 1 2, 0, -Wp 0 1, -Wp 1 1;
     Mpp 2 0, Mpp 2 1, Mpp 2 2, 0, -Wp 0 2, -Wp 1 2;
     Mpa 0, Mpa 1, Mpa 2, -1, -Wa 0, -Wa 1;
     Wp 0 0, Wp 0 1, Wp 0 2, 0, 0, 0;
     Wp 1 0, Wp 1 1, Wp 1 2, 0, 0, 0]

theorem simBlockMatrix_def (p : TwistcarParams) (q : GenCoord) :
    simBlockMatrix p q =
      let Mpp := M_pp p q
      let Mpa := M_pa p q
      let Wp := W_p p q
      let Wa := W_a p q
      !![Mpp 0 0, Mpp 0 1, Mpp 0 2, 0, -Wp 0 0, -Wp 1 0;
         Mpp 1 0, Mpp 1 1, Mpp 1 2, 0, -Wp 0 1, -Wp 1 1;
         Mpp 2 0, Mpp 2 1, Mpp 2 2, 0, -Wp 0 2, -Wp 1 2;
         Mpa 0, Mpa 1, Mpa 2, -1, -Wa 0, -Wa 1;
         Wp 0 0, Wp 0 1, Wp 0 2, 0, 0, 0;
         Wp 1 0, Wp 1 1, Wp 1 2, 0, 0, 0] := rfl

/-- The `6 × 1` right-hand side vector for `[q̈_p, τ, Λ]ᵀ` in Section III, Eq. (13). -/
def simBlockRhs (p : TwistcarParams) (q : GenCoord) (dq : GenVel) (ddqa : ℝ) : Fin 6 → ℝ :=
  let Mpa := M_pa p q
  let Bp := B_p p q dq
  let Dp := D_p p q dq
  let Wa := W_a p q
  let wdot := (Wdot_p p q dq).mulVec (passivePart dq)
  let Wdota := Wdot_a p q dq
  ![-(Mpa 0 * ddqa + Bp 0 + Dp 0),
    -(Mpa 1 * ddqa + Bp 1 + Dp 1),
    -(Mpa 2 * ddqa + Bp 2 + Dp 2),
    -(M_aa p q * ddqa + B_a p q dq + D_a p q dq),
    -(Wa 0 * ddqa + wdot 0 + Wdota 0 * dq 3),
    -(Wa 1 * ddqa + wdot 1 + Wdota 1 * dq 3)]

theorem simBlockRhs_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) (ddqa : ℝ) :
    simBlockRhs p q dq ddqa =
      let Mpa := M_pa p q
      let Bp := B_p p q dq
      let Dp := D_p p q dq
      let Wa := W_a p q
      let wdot := (Wdot_p p q dq).mulVec (passivePart dq)
      let Wdota := Wdot_a p q dq
      ![-(Mpa 0 * ddqa + Bp 0 + Dp 0),
        -(Mpa 1 * ddqa + Bp 1 + Dp 1),
        -(Mpa 2 * ddqa + Bp 2 + Dp 2),
        -(M_aa p q * ddqa + B_a p q dq + D_a p q dq),
        -(Wa 0 * ddqa + wdot 0 + Wdota 0 * dq 3),
        -(Wa 1 * ddqa + wdot 1 + Wdota 1 * dq 3)] := rfl

private lemma fin4_eq_iff (u v : Fin 4 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption

private lemma fin2_eq_iff (u v : Fin 2 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma fin6_eq_iff (u v : Fin 6 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4 ∧ u 5 = v 5 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩; ext i; fin_cases i <;> assumption

private lemma vecCons_four {n : ℕ} (a b c d : ℝ) (f : Fin (n + 1) → ℝ) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d f))) 4 = f 0 := rfl

private lemma vecCons_five {n : ℕ} (a b c d e : ℝ) (f : Fin (n + 1) → ℝ) :
    Matrix.vecCons a
      (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d (Matrix.vecCons e f)))) 5 = f 0 :=
  rfl

private lemma fin3_castSucc_two : (Fin.castSucc (2 : Fin 3)) = (2 : Fin 4) := rfl

/-- Equivalence between the constrained DAE system (Eq. (10)) and the `6 × 6` passive–active
linear system (Eqs. (12)–(13)). -/
theorem simBlockSystem_iff (p : TwistcarParams) (q : GenCoord) (dq : GenVel)
    (ddqp : PassiveCoord) (ddqa τ : ℝ) (Λ : Fin 2 → ℝ) :
    let ddq : GenVel := ![ddqp 0, ddqp 1, ddqp 2, ddqa]
    (SatisfiesConstrainedDyn p q dq ddq τ Λ ∧ SatisfiesConstraintAcc p q dq ddq) ↔
      (simBlockMatrix p q).mulVec ![ddqp 0, ddqp 1, ddqp 2, τ, Λ 0, Λ 1] =
        simBlockRhs p q dq ddqa := by
  dsimp only
  have hsym := massMatrix_isSymm p q
  have hm30 : massMatrix p q 3 0 = massMatrix p q 0 3 := congrFun (congrFun hsym 3) 0
  have hm31 : massMatrix p q 3 1 = massMatrix p q 1 3 := congrFun (congrFun hsym 3) 1
  have hm32 : massMatrix p q 3 2 = massMatrix p q 2 3 := congrFun (congrFun hsym 3) 2
  rw [satisfiesConstrainedDyn_def, satisfiesConstraintAcc_def,
    fin4_eq_iff, fin2_eq_iff, fin6_eq_iff]
  simp only [simBlockMatrix_def, simBlockRhs_def, M_pp_def, M_pa_def, M_aa_def,
    B_p_def, B_a_def, D_p_def, D_a_def, W_p_def, W_a_def, Wdot_p_def, Wdot_a_def,
    genForce_def, passivePart_0, passivePart_1, passivePart_2,
    Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, fin3_castSucc_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, vecCons_four, vecCons_five,
    hm30, hm31, hm32]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨g0, g1, g2, g3, g4, g5⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Non-singularity of the `6 × 6` passive–active simulation matrix whenever `p.Valid`,
`J₁ > 0`, `J₂ > 0`, and `l₂ + l₁ cos φ ≠ 0` (Section III, Eq. (13)). -/
theorem simBlockMatrix_det_ne_zero (p : TwistcarParams) (q : GenCoord)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂)
    (hdet : p.l₂ + p.l₁ * cos (q 3) ≠ 0) :
    (simBlockMatrix p q).det ≠ 0 := by
  intro hdet0
  obtain ⟨u, hu_ne, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hu_rows := (fin6_eq_iff _ _).mp hu
  simp only [simBlockMatrix_def, M_pp_def, M_pa_def, W_p_def, W_a_def, massMatrix_def,
    Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_six, Fin.isValue,
    Fin.castSucc_zero, Fin.castSucc_one, fin3_castSucc_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, vecCons_four, vecCons_five] at hu_rows
  rcases hu_rows with ⟨r0, r1, r2, r3, r4, r5⟩
  let dq4 : GenVel := ![u 0, u 1, u 2, 0]
  have hkin0 : kineticEnergy p q dq4 = 0 := by
    have hqform := kineticEnergy_eq_half_dot p q dq4
    have hdot : dotProduct dq4 ((massMatrix p q).mulVec dq4) = 0 := by
      simp only [dq4, massMatrix_def, mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination u 0 * r0 + u 1 * r1 + u 2 * r2 + u 4 * r4 + u 5 * r5
    linarith
  have hdq4_zero : dq4 = 0 := by
    by_contra hne
    exact ne_of_gt (kineticEnergy_pos p q dq4 hv hJ₁ hJ₂ hne) hkin0
  have hu0 : u 0 = 0 := by simpa [dq4] using congrFun hdq4_zero 0
  have hu1 : u 1 = 0 := by simpa [dq4] using congrFun hdq4_zero 1
  have hu2 : u 2 = 0 := by simpa [dq4] using congrFun hdq4_zero 2
  rw [hu0, hu1, hu2] at r0 r1 r2 r3
  simp only [constraintMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at r0 r1 r2 r3
  have hu5 : u 5 = 0 := by
    have : (p.l₂ + p.l₁ * cos (q 3)) * u 5 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hdet
  rw [hu5] at r0 r1 r3
  have hu4 : u 4 = 0 := by
    have hsc := sin_sq_add_cos_sq (q 2)
    linear_combination sin (q 2) * r0 - cos (q 2) * r1 - u 4 * hsc
  rw [hu4] at r3
  have hu3 : u 3 = 0 := by linarith
  apply hu_ne
  ext i
  fin_cases i <;> simp [hu0, hu1, hu2, hu3, hu4, hu5]

end

end

end Papers.arxiv_2506_19112
