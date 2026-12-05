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
public import Papers.arxiv_2506_19112.Mechanics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First-Principles Kinematics, Euler–Lagrange Equations, and `6 × 6` Inversion

This module formalizes the analytical derivations underlying Sections II–III (Eqs. (2)–(13)) of
Levy, Dantus, Yu, and Or (*Analysis and experiments of the dissipative Twistcar: direction
reversal and asymptotic approximations*, `arXiv:2506.19112v3`):

1. **Steering input derivatives (Eq. (2))**: exact first and second time derivatives of
   `φ(t) = φ₀ + ε cos(ω t)`.
2. **Center-of-mass & wheel kinematics (Fig. 1(a), Eqs. (3)–(6))**: differentiation of
   `posCom{0,1,2}` and `posWheel{1,2,3}` along `q(s)`, and projection of each wheel's velocity
   onto its rolling and lateral unit directions to recover `rollVel{1,2,3}`, `skidVelRear`,
   and `skidVelFront`.
3. **Differentiated nonholonomic constraints (Eqs. (4)–(5), (10))**: differentiation of
   `W(q(s)) q̇(s)` yields `W(q) q̈ + Ẇ(q, q̇) q̇`, so `W q̇ ≡ 0` implies
   `SatisfiesConstraintAcc`.
4. **Euler–Lagrange & Rayleigh variational derivatives (Eqs. (7)–(10))**: explicit partial
   derivatives `∂R/∂q̇ = D`, `∂T/∂q̇ = M(q) q̇`, `∂²T/(∂q̇_i ∂q̇_j) = M_{ij}(q)`, `∂T/∂q`, and
   the Euler–Lagrange identity `d/dt (∂T/∂q̇)_i - ∂T/∂q_i = (M(q) q̈ + B(q, q̇))_i`.
5. **Unique solution of the `6 × 6` simulation system (Eq. (13))**: invertibility
   `IsUnit (simBlockMatrix p q).det` and existence and uniqueness of `[q̈_p, τ, Λ]` given by
   `(simBlockMatrix p q)⁻¹ (simBlockRhs p q q̇ φ̈)`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Matrix

public section

noncomputable section

private lemma hasDerivAt_linear_zero (a b : ℝ) : HasDerivAt (fun h : ℝ => a + b * h) b 0 := by
  have h1 : HasDerivAt (fun h : ℝ => b * h) b 0 := by
    convert (hasDerivAt_id' (0 : ℝ)).const_mul b using 1; ring
  convert (hasDerivAt_const (0 : ℝ) a).add h1 using 1; ring

private lemma hasDerivAt_quad_zero (a b c : ℝ) :
    HasDerivAt (fun h : ℝ => a + b * h + c * h * h) b 0 := by
  have h1 : HasDerivAt (fun h : ℝ => b * h) b 0 := by
    convert (hasDerivAt_id' (0 : ℝ)).const_mul b using 1; ring
  have h2 : HasDerivAt (fun h : ℝ => c * h * h) 0 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul c).mul (hasDerivAt_id' (0 : ℝ))) using 1; ring
  convert ((hasDerivAt_const (0 : ℝ) a).add h1).add h2 using 1; ring

private lemma fin2_pi_hasDerivAt {f : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s => f s 0) (v 0) t) (h1 : HasDerivAt (fun s => f s 1) (v 1) t) :
    HasDerivAt f v t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

private lemma fin4_eq_iff (u v : Fin 4 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption

private lemma fin4_update_add_single (dq : GenVel) (i : Fin 4) (h : ℝ) :
    Function.update dq i (dq i + h) = dq + h • Pi.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma quadForm_partial_hasDerivAt (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : M.IsSymm) (v : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (fun h => (1 / 2 : ℝ) * dotProduct (Function.update v i (v i + h))
        (M.mulVec (Function.update v i (v i + h)))) ((M.mulVec v) i) 0 := by
  let ei : Fin 4 → ℝ := Pi.single i (1 : ℝ)
  have hfun : (fun h => (1 / 2 : ℝ) * dotProduct (Function.update v i (v i + h))
      (M.mulVec (Function.update v i (v i + h)))) =
      fun h => (1 / 2 : ℝ) * dotProduct v (M.mulVec v) +
        ((M.mulVec v) i) * h + ((1 / 2 : ℝ) * dotProduct ei (M.mulVec ei)) * h * h := by
    ext h
    rw [fin4_update_add_single]
    have hdot1 : dotProduct ei (M.mulVec v) = (M.mulVec v) i := by
      simp [ei, dotProduct, Pi.single_apply]
    have hdot2 : dotProduct v (M.mulVec ei) = (M.mulVec v) i := by
      rw [← hdot1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
      exact dotProduct_comm _ _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hdot1, hdot2]
    simp only [smul_eq_mul]; ring
  rw [hfun]
  exact hasDerivAt_quad_zero ((1 / 2 : ℝ) * dotProduct v (M.mulVec v)) ((M.mulVec v) i)
    ((1 / 2 : ℝ) * dotProduct ei (M.mulVec ei))

/-! ### 1. Steering Input Derivatives (Eq. 2) -/

/-- Steering angle `φ(t) = φ₀ + ε cos(ω t)` has derivative `u.vel t` (Section II, Eq. (2)). -/
theorem SteeringInput.angle_hasDerivAt (u : SteeringInput) (t : ℝ) :
    HasDerivAt u.angle (u.vel t) t := by
  have hfun : u.angle = fun s => u.φ₀ + u.ε * cos (u.ω * s) := funext (SteeringInput.angle_def u)
  rw [hfun, SteeringInput.vel_def]
  have hmul : HasDerivAt (fun s => u.ω * s) u.ω t := by simpa using (hasDerivAt_id t).const_mul u.ω
  convert ((hasDerivAt_const t u.φ₀).add ((hmul.cos).const_mul u.ε)) using 1; ring

/-- Steering angular velocity `φ̇(t) = -ε ω sin(ω t)` has derivative `u.acc t` (Eq. (2)). -/
theorem SteeringInput.vel_hasDerivAt (u : SteeringInput) (t : ℝ) :
    HasDerivAt u.vel (u.acc t) t := by
  have hfun : u.vel = fun s => -u.ε * u.ω * sin (u.ω * s) := funext (SteeringInput.vel_def u)
  rw [hfun, SteeringInput.acc_def]
  have hmul : HasDerivAt (fun s => u.ω * s) u.ω t := by simpa using (hasDerivAt_id t).const_mul u.ω
  convert (hmul.sin).const_mul (-u.ε * u.ω) using 1; ring

/-! ### 2. Center-of-Mass & Wheel Kinematics (Fig. 1(a), Eqs. (3)–(6)) -/

private lemma link1_pos_hasDerivAt (a b : ℝ) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => ![q s 0 + a * cos (q s 2) + b * sin (q s 2),
        q s 1 + a * sin (q s 2) - b * cos (q s 2)])
      ![dq t 0 - a * dq t 2 * sin (q t 2) + b * dq t 2 * cos (q t 2),
        dq t 1 + a * dq t 2 * cos (q t 2) + b * dq t 2 * sin (q t 2)] t := by
  have hqi : ∀ i : Fin 4, HasDerivAt (fun s => q s i) (dq t i) t := fun i => (hasDerivAt_pi.mp hq) i
  refine fin2_pi_hasDerivAt ?_ ?_
  · convert ((hqi 0).add ((hqi 2).cos.const_mul a)).add ((hqi 2).sin.const_mul b) using 1
    · ext s; simp [Pi.add_apply]
    · simp only [Matrix.cons_val_zero]; ring
  · convert ((hqi 1).add ((hqi 2).sin.const_mul a)).sub ((hqi 2).cos.const_mul b) using 1
    · ext s; simp [Pi.add_apply, Pi.sub_apply]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private lemma link2_pos_hasDerivAt (l₁ a : ℝ) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => ![q s 0 + l₁ * cos (q s 2) + a * cos (q s 2 + q s 3),
        q s 1 + l₁ * sin (q s 2) + a * sin (q s 2 + q s 3)])
      ![dq t 0 - l₁ * dq t 2 * sin (q t 2) - a * (dq t 2 + dq t 3) * sin (q t 2 + q t 3),
        dq t 1 + l₁ * dq t 2 * cos (q t 2) + a * (dq t 2 + dq t 3) * cos (q t 2 + q t 3)] t := by
  have hqi : ∀ i : Fin 4, HasDerivAt (fun s => q s i) (dq t i) t := fun i => (hasDerivAt_pi.mp hq) i
  have h23 : HasDerivAt (fun s => q s 2 + q s 3) (dq t 2 + dq t 3) t := (hqi 2).add (hqi 3)
  refine fin2_pi_hasDerivAt ?_ ?_
  · convert ((hqi 0).add ((hqi 2).cos.const_mul l₁)).add (h23.cos.const_mul a) using 1
    · ext s; simp [Pi.add_apply]
    · simp only [Matrix.cons_val_zero]; ring
  · convert ((hqi 1).add ((hqi 2).sin.const_mul l₁)).add (h23.sin.const_mul a) using 1
    · ext s; simp [Pi.add_apply]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Time derivative of point-mass position `posCom0 p (q s)` equals `velCom0` (Fig. 1(a)). -/
theorem posCom0_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => posCom0 p (q s)) (velCom0 p (q t) (dq t)) t := by
  convert link1_pos_hasDerivAt p.b₀ 0 q dq t hq using 1
  · ext s i; simp [posCom0_def]
  · simp [velCom0_def]

/-- Time derivative of link 1 CoM position `posCom1 p (q s)` equals `velCom1` (Fig. 1(a)). -/
theorem posCom1_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => posCom1 p (q s)) (velCom1 p (q t) (dq t)) t := by
  convert link1_pos_hasDerivAt p.b₁ 0 q dq t hq using 1
  · ext s i; simp [posCom1_def]
  · simp [velCom1_def]

/-- Time derivative of link 2 CoM position `posCom2 p (q s)` equals `velCom2` (Fig. 1(a)). -/
theorem posCom2_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => posCom2 p (q s)) (velCom2 p (q t) (dq t)) t := by
  convert link2_pos_hasDerivAt p.l₁ p.b₂ q dq t hq using 1
  · ext s i; simp [posCom2_def]
  · simp [velCom2_def]

/-- Inertial velocity of rear wheel 1 (left, `+d e₂'`) as a function of `(q, q̇)`. -/
def velWheel1 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  ![dq 0 - p.d * dq 2 * cos (q 2), dq 1 - p.d * dq 2 * sin (q 2)]

/-- Unfolding identity for `velWheel1`. -/
theorem velWheel1_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    velWheel1 p q dq = ![dq 0 - p.d * dq 2 * cos (q 2), dq 1 - p.d * dq 2 * sin (q 2)] := by
  unfold velWheel1; rfl

/-- Inertial velocity of rear wheel 2 (right, `-d e₂'`) as a function of `(q, q̇)`. -/
def velWheel2 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  ![dq 0 + p.d * dq 2 * cos (q 2), dq 1 + p.d * dq 2 * sin (q 2)]

/-- Unfolding identity for `velWheel2`. -/
theorem velWheel2_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    velWheel2 p q dq = ![dq 0 + p.d * dq 2 * cos (q 2), dq 1 + p.d * dq 2 * sin (q 2)] := by
  unfold velWheel2; rfl

/-- Inertial velocity of front wheel 3 at the apex of link 2 as a function of `(q, q̇)`. -/
def velWheel3 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  ![dq 0 - p.l₁ * dq 2 * sin (q 2) - p.l₂ * (dq 2 + dq 3) * sin (q 2 + q 3),
    dq 1 + p.l₁ * dq 2 * cos (q 2) + p.l₂ * (dq 2 + dq 3) * cos (q 2 + q 3)]

/-- Unfolding identity for `velWheel3`. -/
theorem velWheel3_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    velWheel3 p q dq =
      ![dq 0 - p.l₁ * dq 2 * sin (q 2) - p.l₂ * (dq 2 + dq 3) * sin (q 2 + q 3),
        dq 1 + p.l₁ * dq 2 * cos (q 2) + p.l₂ * (dq 2 + dq 3) * cos (q 2 + q 3)] := by
  unfold velWheel3; rfl

/-- Time derivative of rear wheel 1 position `posWheel1 p (q s)` equals `velWheel1` (Fig. 1(a)). -/
theorem posWheel1_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => posWheel1 p (q s)) (velWheel1 p (q t) (dq t)) t := by
  convert link1_pos_hasDerivAt 0 (-p.d) q dq t hq using 1
  · ext s i; fin_cases i <;> simp [posWheel1_def, sub_eq_add_neg]
  · ext i; fin_cases i <;> simp [velWheel1_def] <;> ring

/-- Time derivative of rear wheel 2 position `posWheel2 p (q s)` equals `velWheel2` (Fig. 1(a)). -/
theorem posWheel2_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => posWheel2 p (q s)) (velWheel2 p (q t) (dq t)) t := by
  convert link1_pos_hasDerivAt 0 p.d q dq t hq using 1
  · ext s i; fin_cases i <;> simp [posWheel2_def, sub_eq_add_neg]
  · ext i; fin_cases i <;> simp [velWheel2_def]

/-- Time derivative of front wheel 3 position `posWheel3 p (q s)` equals `velWheel3` (Fig. 1(a)). -/
theorem posWheel3_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord) (dq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => posWheel3 p (q s)) (velWheel3 p (q t) (dq t)) t := by
  convert link2_pos_hasDerivAt p.l₁ p.l₂ q dq t hq using 1
  · ext s i; simp [posWheel3_def]
  · simp [velWheel3_def]

/-- Rolling projection of rear wheel 1 velocity along `(cos θ, sin θ)` equals `rollVel1`
(Eq. (6)). -/
theorem velWheel1_dot_roll (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dotProduct (velWheel1 p q dq) ![cos (q 2), sin (q 2)] = rollVel1 p q dq := by
  simp only [velWheel1_def, rollVel1_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination -p.d * dq 2 * sin_sq_add_cos_sq (q 2)

/-- Lateral projection of rear wheel 1 velocity along `(-sin θ, cos θ)` equals `skidVelRear`. -/
theorem velWheel1_dot_skid (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dotProduct (velWheel1 p q dq) ![-sin (q 2), cos (q 2)] = skidVelRear q dq := by
  simp only [velWheel1_def, skidVelRear_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Rolling projection of rear wheel 2 velocity along `(cos θ, sin θ)` equals `rollVel2`
(Eq. (6)). -/
theorem velWheel2_dot_roll (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dotProduct (velWheel2 p q dq) ![cos (q 2), sin (q 2)] = rollVel2 p q dq := by
  simp only [velWheel2_def, rollVel2_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination p.d * dq 2 * sin_sq_add_cos_sq (q 2)

/-- Lateral projection of rear wheel 2 velocity along `(-sin θ, cos θ)` equals `skidVelRear`. -/
theorem velWheel2_dot_skid (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dotProduct (velWheel2 p q dq) ![-sin (q 2), cos (q 2)] = skidVelRear q dq := by
  simp only [velWheel2_def, skidVelRear_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

private lemma sin_diff_angles (a b : ℝ) : sin b = sin (a + b) * cos a - cos (a + b) * sin a := by
  have h : b = (a + b) - a := by ring
  conv_lhs => rw [h, Real.sin_sub]

private lemma cos_diff_angles (a b : ℝ) : cos b = cos (a + b) * cos a + sin (a + b) * sin a := by
  have h : b = (a + b) - a := by ring
  conv_lhs => rw [h, Real.cos_sub]

/-- Rolling projection of front wheel 3 velocity along `(cos(θ + φ), sin(θ + φ))` equals
`rollVel3` (Eq. (6)). -/
theorem velWheel3_dot_roll (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dotProduct (velWheel3 p q dq) ![cos (q 2 + q 3), sin (q 2 + q 3)] = rollVel3 p q dq := by
  simp only [velWheel3_def, rollVel3_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [sin_diff_angles (q 2) (q 3)]; ring

/-- Lateral projection of front wheel 3 velocity along `(-sin(θ + φ), cos(θ + φ))` equals
`skidVelFront` (Eq. (3)). -/
theorem velWheel3_dot_skid (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dotProduct (velWheel3 p q dq) ![-sin (q 2 + q 3), cos (q 2 + q 3)] = skidVelFront p q dq := by
  simp only [velWheel3_def, skidVelFront_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [cos_diff_angles (q 2) (q 3)]
  linear_combination p.l₂ * (dq 2 + dq 3) * sin_sq_add_cos_sq (q 2 + q 3)

/-! ### 3. Time-Differentiated Nonholonomic Constraint (Eqs. (4), (10)) -/

private lemma fin2_eq_iff (u v : Fin 2 → ℝ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma constraintMatrixDot_mulVec (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    (constraintMatrixDot p q dq).mulVec dq =
      ![-dq 2 * cos (q 2) * dq 0 - dq 2 * sin (q 2) * dq 1,
        -(dq 2 + dq 3) * cos (q 2 + q 3) * dq 0 - (dq 2 + dq 3) * sin (q 2 + q 3) * dq 1 -
          p.l₁ * dq 3 * sin (q 3) * dq 2] := by
  rw [fin2_eq_iff]
  constructor <;>
    simp only [constraintMatrixDot_def, mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- Time derivative of `W(q(s)) q̇(s)` equals `W(q(t)) q̈(t) + Ẇ(q(t), q̇(t)) q̇(t)` (Eq. (10)). -/
theorem constraintMatrix_mulVec_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord)
    (dq ddq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t) :
    HasDerivAt (fun s => (constraintMatrix p (q s)).mulVec (dq s))
      ((constraintMatrix p (q t)).mulVec (ddq t) +
        (constraintMatrixDot p (q t) (dq t)).mulVec (dq t)) t := by
  have hqi : ∀ i : Fin 4, HasDerivAt (fun s => q s i) (dq t i) t := fun i => (hasDerivAt_pi.mp hq) i
  have hdqi : ∀ i : Fin 4, HasDerivAt (fun s => dq s i) (ddq t i) t :=
    fun i => (hasDerivAt_pi.mp hdq) i
  have h23 := (hqi 2).add (hqi 3)
  have hs2 := (hqi 2).sin; have hc2 := (hqi 2).cos
  have hs23 := h23.sin; have hc23 := h23.cos; have hc3 := (hqi 3).cos
  refine fin2_pi_hasDerivAt ?_ ?_
  · convert ((hs2.neg.mul (hdqi 0)).add (hc2.mul (hdqi 1))) using 1
    · ext s; simp [constraintMatrix_mulVec, skidVelRear_def]
    · simp only [constraintMatrix_mulVec, constraintMatrixDot_mulVec, skidVelRear_def,
        Matrix.cons_val_zero, Pi.add_apply, Pi.neg_apply]; ring
  · have hterm2 : HasDerivAt (fun s => (p.l₂ + p.l₁ * cos (q s 3)) * dq s 2)
        ((-p.l₁ * sin (q t 3) * dq t 3) * dq t 2 + (p.l₂ + p.l₁ * cos (q t 3)) * ddq t 2) t := by
      convert (((hasDerivAt_const t p.l₂).add (hc3.const_mul p.l₁)).mul (hdqi 2)) using 1
      simp only [Pi.add_apply]; ring
    convert (((hs23.neg.mul (hdqi 0)).add (hc23.mul (hdqi 1))).add hterm2).add
        ((hdqi 3).const_mul p.l₂) using 1
    · ext s; simp [constraintMatrix_mulVec, skidVelFront_def]
    · simp only [constraintMatrix_mulVec, constraintMatrixDot_mulVec, skidVelFront_def,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, Pi.neg_apply]; ring

/-- Nonholonomic velocity constraint `W(q(s)) q̇(s) = 0` for all `s` implies
`SatisfiesConstraintAcc` at `t` (Eqs. (4), (10)). -/
theorem satisfiesConstraintAcc_of_nonholonomic (p : TwistcarParams) (q : ℝ → GenCoord)
    (dq ddq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t)
    (hW : ∀ s, (constraintMatrix p (q s)).mulVec (dq s) = 0) :
    SatisfiesConstraintAcc p (q t) (dq t) (ddq t) := by
  have hderiv := constraintMatrix_mulVec_hasDerivAt p q dq ddq t hq hdq
  have hconst : HasDerivAt (fun s => (constraintMatrix p (q s)).mulVec (dq s)) 0 t := by
    have hfun : (fun s => (constraintMatrix p (q s)).mulVec (dq s)) = fun _ => 0 := funext hW
    rw [hfun]; exact hasDerivAt_const t 0
  rw [satisfiesConstraintAcc_def]
  exact hderiv.unique hconst

/-! ### 4. Euler–Lagrange & Rayleigh Variational Derivatives (Eqs. (7)–(10)) -/

/-- Generalized momentum `∂T / ∂q̇ = M(q) q̇ ∈ ℝ⁴` (Section II, Eqs. (9)–(10)). -/
def kineticEnergyVelGrad (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : GenVel :=
  (massMatrix p q).mulVec dq

/-- Unfolding identity for `kineticEnergyVelGrad`. -/
theorem kineticEnergyVelGrad_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    kineticEnergyVelGrad p q dq = (massMatrix p q).mulVec dq := by
  unfold kineticEnergyVelGrad; rfl

/-- Gradient of Rayleigh's dissipation function `∂R / ∂q̇ = D(q, q̇) ∈ ℝ⁴` (Eqs. (7)–(8)). -/
def rayleighGrad (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : GenVel :=
  dissipationVector p q dq

/-- Unfolding identity for `rayleighGrad`. -/
theorem rayleighGrad_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rayleighGrad p q dq = dissipationVector p q dq := by
  unfold rayleighGrad; rfl

/-- Coordinate partial gradient `∂T / ∂q ∈ ℝ⁴` of kinetic energy with `(q, q̇)` independent
(Section II, Eqs. (9)–(10)). -/
def kineticEnergyPosGrad (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 4 → ℝ :=
  let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  let h2 := p.m₂ * p.b₂
  ![0, 0,
    -(h1 * cos (q 2) * dq 2 + h2 * cos (q 2 + q 3) * (dq 2 + dq 3)) * dq 0 -
      (h1 * sin (q 2) * dq 2 + h2 * sin (q 2 + q 3) * (dq 2 + dq 3)) * dq 1,
    -(h2 * cos (q 2 + q 3) * dq 0 + h2 * sin (q 2 + q 3) * dq 1 +
      p.m₂ * p.l₁ * p.b₂ * sin (q 3) * dq 2) * (dq 2 + dq 3)]

/-- Unfolding identity for `kineticEnergyPosGrad`. -/
theorem kineticEnergyPosGrad_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    kineticEnergyPosGrad p q dq =
      let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
      let h2 := p.m₂ * p.b₂
      ![0, 0,
        -(h1 * cos (q 2) * dq 2 + h2 * cos (q 2 + q 3) * (dq 2 + dq 3)) * dq 0 -
          (h1 * sin (q 2) * dq 2 + h2 * sin (q 2 + q 3) * (dq 2 + dq 3)) * dq 1,
        -(h2 * cos (q 2 + q 3) * dq 0 + h2 * sin (q 2 + q 3) * dq 1 +
          p.m₂ * p.l₁ * p.b₂ * sin (q 3) * dq 2) * (dq 2 + dq 3)] := by
  unfold kineticEnergyPosGrad; rfl

/-- The `x`-partial derivative of kinetic energy vanishes: `(∂T / ∂q)_0 = 0`. -/
theorem kineticEnergyPosGrad_zero (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    kineticEnergyPosGrad p q dq 0 = 0 := by simp [kineticEnergyPosGrad_def]

/-- The `y`-partial derivative of kinetic energy vanishes: `(∂T / ∂q)_1 = 0`. -/
theorem kineticEnergyPosGrad_one (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    kineticEnergyPosGrad p q dq 1 = 0 := by simp [kineticEnergyPosGrad_def]

/-- Componentwise partial derivative `∂R / ∂q̇_i = D_i(q, q̇)` (Eqs. (7)–(8)). -/
theorem rayleighDissipation_partial_hasDerivAt (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (i : Fin 4) :
    HasDerivAt (fun h => rayleighDissipation p q (Function.update dq i (dq i + h)))
      (dissipationVector p q dq i) 0 := by
  have hfun : (fun h => rayleighDissipation p q (Function.update dq i (dq i + h))) =
      fun h => (1 / 2 : ℝ) * dotProduct (Function.update dq i (dq i + h))
        ((dissipationMatrix p q).mulVec (Function.update dq i (dq i + h))) := by
    ext h; rw [rayleighDissipation_eq_half_dot, dissipationVector_def]
  rw [hfun, dissipationVector_def]
  exact quadForm_partial_hasDerivAt (dissipationMatrix p q) (dissipationMatrix_isSymm p q) dq i

/-- Componentwise partial derivative `∂T / ∂q̇_i = (M(q) q̇)_i` (Eqs. (9)–(10)). -/
theorem kineticEnergy_partial_vel_hasDerivAt (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (i : Fin 4) :
    HasDerivAt (fun h => kineticEnergy p q (Function.update dq i (dq i + h)))
      (((massMatrix p q).mulVec dq) i) 0 := by
  have hfun : (fun h => kineticEnergy p q (Function.update dq i (dq i + h))) =
      fun h => (1 / 2 : ℝ) * dotProduct (Function.update dq i (dq i + h))
        ((massMatrix p q).mulVec (Function.update dq i (dq i + h))) := by
    ext h; exact kineticEnergy_eq_half_dot p q _
  rw [hfun]
  exact quadForm_partial_hasDerivAt (massMatrix p q) (massMatrix_isSymm p q) dq i

/-- Mixed second partial derivative `∂²T / (∂q̇_i ∂q̇_j) = M_{ij}(q)` (Eq. (10)). -/
theorem kineticEnergy_hessian_vel_hasDerivAt (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (i j : Fin 4) :
    HasDerivAt (fun h => ((massMatrix p q).mulVec (Function.update dq j (dq j + h))) i)
      (massMatrix p q i j) 0 := by
  have hfun : (fun h => ((massMatrix p q).mulVec (Function.update dq j (dq j + h))) i) =
      fun h => (massMatrix p q).mulVec dq i + massMatrix p q i j * h := by
    ext h
    rw [fin4_update_add_single, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsingle : ((massMatrix p q).mulVec (Pi.single j (1 : ℝ))) i = massMatrix p q i j := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hsingle, mul_comm h]
  rw [hfun]
  exact hasDerivAt_linear_zero ((massMatrix p q).mulVec dq i) (massMatrix p q i j)

private lemma massMatrix_mulVec_eq (p : TwistcarParams) (q : GenCoord) (v : GenVel) :
    let mTot := p.m₀ + p.m₁ + p.m₂
    let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
    let h2 := p.m₂ * p.b₂
    let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
      p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂
    let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂
    let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
    (massMatrix p q).mulVec v =
      ![mTot * v 0 - h1 * sin (q 2) * v 2 - h2 * sin (q 2 + q 3) * (v 2 + v 3),
        mTot * v 1 + h1 * cos (q 2) * v 2 + h2 * cos (q 2 + q 3) * (v 2 + v 3),
        (-h1 * sin (q 2) - h2 * sin (q 2 + q 3)) * v 0 +
          (h1 * cos (q 2) + h2 * cos (q 2 + q 3)) * v 1 + i11 * v 2 + i12 * v 3,
        -h2 * sin (q 2 + q 3) * v 0 + h2 * cos (q 2 + q 3) * v 1 + i12 * v 2 + i22 * v 3] := by
  rw [fin4_eq_iff]
  have hvh : ∀ x : ℝ, Matrix.vecHead (fun _ : Fin 1 => x) = x := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [massMatrix_def, mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
  · ring
  · ring
  · simp only [hvh]

private lemma kineticEnergy_eq_expanded (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    let mTot := p.m₀ + p.m₁ + p.m₂
    let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
    let h2 := p.m₂ * p.b₂
    let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
      p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂
    let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂
    let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
    kineticEnergy p q dq =
      (1 / 2 : ℝ) * (mTot * (dq 0 ^ 2 + dq 1 ^ 2) +
        i11 * dq 2 ^ 2 + 2 * i12 * dq 2 * dq 3 + i22 * dq 3 ^ 2) -
      h1 * dq 0 * dq 2 * sin (q 2) - h2 * dq 0 * (dq 2 + dq 3) * sin (q 2 + q 3) +
      h1 * dq 1 * dq 2 * cos (q 2) + h2 * dq 1 * (dq 2 + dq 3) * cos (q 2 + q 3) := by
  rw [kineticEnergy_eq_half_dot, massMatrix_mulVec_eq]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Componentwise partial derivative of kinetic energy `∂T / ∂q_i` (Section II, Eqs. (9)–(10)). -/
theorem kineticEnergy_partial_pos_hasDerivAt (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (i : Fin 4) :
    HasDerivAt (fun h => kineticEnergy p (Function.update q i (q i + h)) dq)
      (kineticEnergyPosGrad p q dq i) 0 := by
  have h0 : HasDerivAt (fun h => kineticEnergy p (Function.update q 0 (q 0 + h)) dq)
      (kineticEnergyPosGrad p q dq 0) 0 := by
    have hfun : (fun h => kineticEnergy p (Function.update q 0 (q 0 + h)) dq) =
        fun _ => kineticEnergy p q dq := by
      ext h
      simp only [kineticEnergy_eq_expanded, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    rw [hfun, kineticEnergyPosGrad_zero]; exact hasDerivAt_const 0 (kineticEnergy p q dq)
  have h1 : HasDerivAt (fun h => kineticEnergy p (Function.update q 1 (q 1 + h)) dq)
      (kineticEnergyPosGrad p q dq 1) 0 := by
    have hfun : (fun h => kineticEnergy p (Function.update q 1 (q 1 + h)) dq) =
        fun _ => kineticEnergy p q dq := by
      ext h
      simp only [kineticEnergy_eq_expanded, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    rw [hfun, kineticEnergyPosGrad_one]; exact hasDerivAt_const 0 (kineticEnergy p q dq)
  have hq2 : HasDerivAt (fun h => q 2 + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (q 2)).add (hasDerivAt_id' (0 : ℝ)) using 1; ring
  have hq3 : HasDerivAt (fun h => q 3 + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (q 3)).add (hasDerivAt_id' (0 : ℝ)) using 1; ring
  have hq23 : HasDerivAt (fun h => q 2 + q 3 + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (q 2 + q 3)).add (hasDerivAt_id' (0 : ℝ)) using 1; ring
  let h1c := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  let h2c := p.m₂ * p.b₂
  let mTot := p.m₀ + p.m₁ + p.m₂
  have h2 : HasDerivAt (fun h => kineticEnergy p (Function.update q 2 (q 2 + h)) dq)
      (kineticEnergyPosGrad p q dq 2) 0 := by
    let c2 := (1 / 2 : ℝ) * (mTot * (dq 0 ^ 2 + dq 1 ^ 2) +
      (p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
        p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂) * dq 2 ^ 2 +
      2 * (p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂) * dq 2 * dq 3 +
      (p.m₂ * p.b₂ ^ 2 + p.J₂) * dq 3 ^ 2)
    have hfun : (fun h => kineticEnergy p (Function.update q 2 (q 2 + h)) dq) = fun h =>
        c2 - h1c * dq 0 * dq 2 * sin (q 2 + h) -
          h2c * dq 0 * (dq 2 + dq 3) * sin (q 2 + q 3 + h) +
          h1c * dq 1 * dq 2 * cos (q 2 + h) + h2c * dq 1 * (dq 2 + dq 3) * cos (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergy_eq_expanded, Function.update_self,
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
      have hadd : q 2 + h + q 3 = q 2 + q 3 + h := by ring
      rw [hadd]
    rw [hfun]
    convert ((((hasDerivAt_const (0 : ℝ) c2).sub (hq2.sin.const_mul (h1c * dq 0 * dq 2))).sub
      (hq23.sin.const_mul (h2c * dq 0 * (dq 2 + dq 3)))).add
      (hq2.cos.const_mul (h1c * dq 1 * dq 2))).add
      (hq23.cos.const_mul (h2c * dq 1 * (dq 2 + dq 3))) using 1
    simp only [kineticEnergyPosGrad_def, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_zero]
    dsimp only [h1c, h2c]; ring
  have h3 : HasDerivAt (fun h => kineticEnergy p (Function.update q 3 (q 3 + h)) dq)
      (kineticEnergyPosGrad p q dq 3) 0 := by
    let i11B := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ + p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2) + p.J₂
    let i12B := p.m₂ * p.b₂ ^ 2 + p.J₂
    let c3 := (1 / 2 : ℝ) * (mTot * (dq 0 ^ 2 + dq 1 ^ 2) +
      i11B * dq 2 ^ 2 + 2 * i12B * dq 2 * dq 3 + i12B * dq 3 ^ 2) -
      h1c * dq 0 * dq 2 * sin (q 2) + h1c * dq 1 * dq 2 * cos (q 2)
    have hfun : (fun h => kineticEnergy p (Function.update q 3 (q 3 + h)) dq) = fun h =>
        c3 - h2c * dq 0 * (dq 2 + dq 3) * sin (q 2 + q 3 + h) +
          h2c * dq 1 * (dq 2 + dq 3) * cos (q 2 + q 3 + h) +
          p.m₂ * p.l₁ * p.b₂ * dq 2 * (dq 2 + dq 3) * cos (q 3 + h) := by
      ext h
      simp only [kineticEnergy_eq_expanded, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
        Function.update_self]
      have hadd : q 2 + (q 3 + h) = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c3, mTot, h1c, h2c, i11B, i12B]; ring
    rw [hfun]
    convert (((hasDerivAt_const (0 : ℝ) c3).sub
      (hq23.sin.const_mul (h2c * dq 0 * (dq 2 + dq 3)))).add
      (hq23.cos.const_mul (h2c * dq 1 * (dq 2 + dq 3)))).add
      (hq3.cos.const_mul (p.m₂ * p.l₁ * p.b₂ * dq 2 * (dq 2 + dq 3))) using 1
    simp only [kineticEnergyPosGrad_def, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, add_zero]
    dsimp only [h2c]; ring
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Time derivative of generalized momentum `(∂T / ∂q̇)_i = (M(q) q̇)_i` along a smooth trajectory
(Section II, Eqs. (9)–(10)). -/
theorem kineticEnergyVelGrad_hasDerivAt (p : TwistcarParams) (q : ℝ → GenCoord)
    (dq ddq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t) (i : Fin 4) :
    HasDerivAt (fun s => kineticEnergyVelGrad p (q s) (dq s) i)
      (((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)) i +
        kineticEnergyPosGrad p (q t) (dq t) i) t := by
  have hqi : ∀ k : Fin 4, HasDerivAt (fun s => q s k) (dq t k) t := fun k => (hasDerivAt_pi.mp hq) k
  have hdqi : ∀ k : Fin 4, HasDerivAt (fun s => dq s k) (ddq t k) t :=
    fun k => (hasDerivAt_pi.mp hdq) k
  have h23 := (hqi 2).add (hqi 3)
  have hs2 := (hqi 2).sin; have hc2 := (hqi 2).cos
  have hs23 := h23.sin; have hc23 := h23.cos; have hc3 := (hqi 3).cos
  let mTot := p.m₀ + p.m₁ + p.m₂
  let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  let h2 := p.m₂ * p.b₂
  let i11B := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ + p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2) + p.J₂
  let i12B := p.m₂ * p.b₂ ^ 2 + p.J₂
  have h0 : HasDerivAt (fun s => kineticEnergyVelGrad p (q s) (dq s) 0)
      (((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)) 0 +
        kineticEnergyPosGrad p (q t) (dq t) 0) t := by
    convert (((hdqi 0).const_mul mTot).sub ((hs2.mul (hdqi 2)).const_mul h1)).sub
      ((hs23.mul ((hdqi 2).add (hdqi 3))).const_mul h2) using 1
    · ext s
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_zero,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      dsimp only [mTot, h1, h2]; ring
    · simp only [massMatrix_mulVec_eq, coriolisVector_def, kineticEnergyPosGrad_def,
        Matrix.cons_val_zero, Pi.add_apply]; dsimp only [mTot, h1, h2]; ring
  have h1d : HasDerivAt (fun s => kineticEnergyVelGrad p (q s) (dq s) 1)
      (((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)) 1 +
        kineticEnergyPosGrad p (q t) (dq t) 1) t := by
    convert (((hdqi 1).const_mul mTot).add ((hc2.mul (hdqi 2)).const_mul h1)).add
      ((hc23.mul ((hdqi 2).add (hdqi 3))).const_mul h2) using 1
    · ext s
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, Pi.add_apply, Pi.mul_apply]
      dsimp only [mTot, h1, h2]; ring
    · simp only [massMatrix_mulVec_eq, coriolisVector_def, kineticEnergyPosGrad_def,
        Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply]
      dsimp only [mTot, h1, h2]; ring
  have h2d : HasDerivAt (fun s => kineticEnergyVelGrad p (q s) (dq s) 2)
      (((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)) 2 +
        kineticEnergyPosGrad p (q t) (dq t) 2) t := by
    have hX := ((hs2.const_mul (-h1)).sub (hs23.const_mul h2)).mul (hdqi 0)
    have hY := ((hc2.const_mul h1).add (hc23.const_mul h2)).mul (hdqi 1)
    have hC3 := (hc3.const_mul (p.m₂ * p.l₁ * p.b₂)).mul (((hdqi 2).const_mul 2).add (hdqi 3))
    convert (((hX.add hY).add ((hdqi 2).const_mul i11B)).add ((hdqi 3).const_mul i12B)).add
      hC3 using 1
    · ext s
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      dsimp only [h1, h2, i11B, i12B]; ring
    · simp only [massMatrix_mulVec_eq, coriolisVector_def, kineticEnergyPosGrad_def,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.sub_apply]
      dsimp only [h1, h2, i11B, i12B]; ring
  have h3d : HasDerivAt (fun s => kineticEnergyVelGrad p (q s) (dq s) 3)
      (((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)) 3 +
        kineticEnergyPosGrad p (q t) (dq t) 3) t := by
    have hC3 := (hc3.const_mul (p.m₂ * p.l₁ * p.b₂)).mul (hdqi 2)
    convert (((((hs23.mul (hdqi 0)).const_mul (-h2)).add
      ((hc23.mul (hdqi 1)).const_mul h2)).add (((hdqi 2).add (hdqi 3)).const_mul i12B)).add
      hC3) using 1
    · ext s
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.mul_apply]
      dsimp only [h2, i12B]; ring
    · simp only [massMatrix_mulVec_eq, coriolisVector_def, kineticEnergyPosGrad_def,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply]
      dsimp only [h2, i12B]; ring
  fin_cases i
  · exact h0
  · exact h1d
  · exact h2d
  · exact h3d

/-- Euler–Lagrange equation identity in matrix form (Section II, Eqs. (9)–(10)):
`d/dt (∂T / ∂q̇)_i - ∂T / ∂q_i = (M(q) q̈ + B(q, q̇))_i` for every `i : Fin 4`. -/
theorem euler_lagrange_eq_matrix_form (p : TwistcarParams) (q : ℝ → GenCoord)
    (dq ddq : ℝ → GenVel) (t : ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t) (i : Fin 4) :
    deriv (fun s => kineticEnergyVelGrad p (q s) (dq s) i) t -
      kineticEnergyPosGrad p (q t) (dq t) i =
      ((massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t)) i := by
  rw [(kineticEnergyVelGrad_hasDerivAt p q dq ddq t hq hdq i).deriv]
  ring

/-- Mixed second partial derivative `∂²T / (∂q̇_i ∂q_j) = (∂/∂q_j)(M(q) q̇)_i` with `(q, q̇)`
independent (Section II, Eq. (10)). -/
theorem kineticEnergyVelGrad_partial_pos_hasDerivAt (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (i j : Fin 4) :
    let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
    let h2 := p.m₂ * p.b₂
    let c12 := p.m₂ * p.l₁ * p.b₂
    let J : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 0, -h1 * cos (q 2) * dq 2 - h2 * cos (q 2 + q 3) * (dq 2 + dq 3),
           -h2 * cos (q 2 + q 3) * (dq 2 + dq 3);
         0, 0, -h1 * sin (q 2) * dq 2 - h2 * sin (q 2 + q 3) * (dq 2 + dq 3),
           -h2 * sin (q 2 + q 3) * (dq 2 + dq 3);
         0, 0, -(h1 * cos (q 2) + h2 * cos (q 2 + q 3)) * dq 0 -
             (h1 * sin (q 2) + h2 * sin (q 2 + q 3)) * dq 1,
           -h2 * cos (q 2 + q 3) * dq 0 - h2 * sin (q 2 + q 3) * dq 1 -
             c12 * sin (q 3) * (2 * dq 2 + dq 3);
         0, 0, -h2 * cos (q 2 + q 3) * dq 0 - h2 * sin (q 2 + q 3) * dq 1,
           -h2 * cos (q 2 + q 3) * dq 0 - h2 * sin (q 2 + q 3) * dq 1 -
             c12 * sin (q 3) * dq 2]
    HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q j (q j + h)) dq i)
      (J i j) 0 := by
  dsimp only
  set h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  set h2 := p.m₂ * p.b₂
  set c12 := p.m₂ * p.l₁ * p.b₂
  set mTot := p.m₀ + p.m₁ + p.m₂
  have hq2 : HasDerivAt (fun h => q 2 + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (q 2)).add (hasDerivAt_id' (0 : ℝ)) using 1; ring
  have hq3 : HasDerivAt (fun h => q 3 + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (q 3)).add (hasDerivAt_id' (0 : ℝ)) using 1; ring
  have hq23 : HasDerivAt (fun h => q 2 + q 3 + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) (q 2 + q 3)).add (hasDerivAt_id' (0 : ℝ)) using 1; ring
  have hj0 : ∀ k : Fin 4,
      HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 0 (q 0 + h)) dq k) 0 0 := by
    intro k
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 0 (q 0 + h)) dq k) =
        fun _ => kineticEnergyVelGrad p q dq k := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    rw [hfun]; exact hasDerivAt_const 0 _
  have hj1 : ∀ k : Fin 4,
      HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 1 (q 1 + h)) dq k) 0 0 := by
    intro k
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 1 (q 1 + h)) dq k) =
        fun _ => kineticEnergyVelGrad p q dq k := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    rw [hfun]; exact hasDerivAt_const 0 _
  have h2_0 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 0)
      (-h1 * cos (q 2) * dq 2 - h2 * cos (q 2 + q 3) * (dq 2 + dq 3)) 0 := by
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 0) =
        fun h => mTot * dq 0 - h1 * dq 2 * sin (q 2 + h) -
          h2 * (dq 2 + dq 3) * sin (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_zero,
        Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
      have hadd : q 2 + h + q 3 = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [mTot, h1, h2]; ring
    rw [hfun]
    convert ((hasDerivAt_const (0 : ℝ) (mTot * dq 0)).sub
      (hq2.sin.const_mul (h1 * dq 2))).sub
      (hq23.sin.const_mul (h2 * (dq 2 + dq 3))) using 1
    simp only [add_zero]; ring
  have h2_1 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 1)
      (-h1 * sin (q 2) * dq 2 - h2 * sin (q 2 + q 3) * (dq 2 + dq 3)) 0 := by
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 1) =
        fun h => mTot * dq 1 + h1 * dq 2 * cos (q 2 + h) +
          h2 * (dq 2 + dq 3) * cos (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
      have hadd : q 2 + h + q 3 = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [mTot, h1, h2]; ring
    rw [hfun]
    convert ((hasDerivAt_const (0 : ℝ) (mTot * dq 1)).add
      (hq2.cos.const_mul (h1 * dq 2))).add
      (hq23.cos.const_mul (h2 * (dq 2 + dq 3))) using 1
    simp only [add_zero]; ring
  have h2_2 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 2)
      (-(h1 * cos (q 2) + h2 * cos (q 2 + q 3)) * dq 0 -
        (h1 * sin (q 2) + h2 * sin (q 2 + q 3)) * dq 1) 0 := by
    let c22 := (p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
      p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂) * dq 2 +
      (p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂) * dq 3
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 2) =
        fun h => c22 - h1 * dq 0 * sin (q 2 + h) - h2 * dq 0 * sin (q 2 + q 3 + h) +
          h1 * dq 1 * cos (q 2 + h) + h2 * dq 1 * cos (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Function.update_self,
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
      have hadd : q 2 + h + q 3 = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c22, h1, h2]; ring
    rw [hfun]
    convert ((((hasDerivAt_const (0 : ℝ) c22).sub
      (hq2.sin.const_mul (h1 * dq 0))).sub (hq23.sin.const_mul (h2 * dq 0))).add
      (hq2.cos.const_mul (h1 * dq 1))).add (hq23.cos.const_mul (h2 * dq 1)) using 1
    simp only [add_zero]; ring
  have h2_3 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 3)
      (-h2 * cos (q 2 + q 3) * dq 0 - h2 * sin (q 2 + q 3) * dq 1) 0 := by
    let c23 := (p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂) * dq 2 +
      (p.m₂ * p.b₂ ^ 2 + p.J₂) * dq 3
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 2 (q 2 + h)) dq 3) =
        fun h => c23 - h2 * dq 0 * sin (q 2 + q 3 + h) +
          h2 * dq 1 * cos (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Function.update_self,
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
      have hadd : q 2 + h + q 3 = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c23, h2]; ring
    rw [hfun]
    convert ((hasDerivAt_const (0 : ℝ) c23).sub
      (hq23.sin.const_mul (h2 * dq 0))).add
      (hq23.cos.const_mul (h2 * dq 1)) using 1
    simp only [add_zero]; ring
  have h3_0 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 0)
      (-h2 * cos (q 2 + q 3) * (dq 2 + dq 3)) 0 := by
    let c30 := mTot * dq 0 - h1 * sin (q 2) * dq 2
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 0) =
        fun h => c30 - h2 * (dq 2 + dq 3) * sin (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_zero,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self]
      have hadd : q 2 + (q 3 + h) = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c30, mTot, h1, h2]; ring
    rw [hfun]
    convert (hasDerivAt_const (0 : ℝ) c30).sub
      (hq23.sin.const_mul (h2 * (dq 2 + dq 3))) using 1
    simp only [add_zero]; ring
  have h3_1 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 1)
      (-h2 * sin (q 2 + q 3) * (dq 2 + dq 3)) 0 := by
    let c31 := mTot * dq 1 + h1 * cos (q 2) * dq 2
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 1) =
        fun h => c31 + h2 * (dq 2 + dq 3) * cos (q 2 + q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
        Function.update_self]
      have hadd : q 2 + (q 3 + h) = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c31, mTot, h1, h2]; ring
    rw [hfun]
    convert (hasDerivAt_const (0 : ℝ) c31).add
      (hq23.cos.const_mul (h2 * (dq 2 + dq 3))) using 1
    simp only [add_zero]; ring
  have h3_2 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 2)
      (-h2 * cos (q 2 + q 3) * dq 0 - h2 * sin (q 2 + q 3) * dq 1 -
        c12 * sin (q 3) * (2 * dq 2 + dq 3)) 0 := by
    let c32 := -h1 * sin (q 2) * dq 0 + h1 * cos (q 2) * dq 1 +
      (p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ + p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2) + p.J₂) * dq 2 +
      (p.m₂ * p.b₂ ^ 2 + p.J₂) * dq 3
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 2) =
        fun h => c32 - h2 * dq 0 * sin (q 2 + q 3 + h) + h2 * dq 1 * cos (q 2 + q 3 + h) +
          c12 * (2 * dq 2 + dq 3) * cos (q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self]
      have hadd : q 2 + (q 3 + h) = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c32, h1, h2, c12]; ring
    rw [hfun]
    convert (((hasDerivAt_const (0 : ℝ) c32).sub
      (hq23.sin.const_mul (h2 * dq 0))).add (hq23.cos.const_mul (h2 * dq 1))).add
      (hq3.cos.const_mul (c12 * (2 * dq 2 + dq 3))) using 1
    simp only [add_zero]; ring
  have h3_3 : HasDerivAt (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 3)
      (-h2 * cos (q 2 + q 3) * dq 0 - h2 * sin (q 2 + q 3) * dq 1 -
        c12 * sin (q 3) * dq 2) 0 := by
    let c33 := (p.m₂ * p.b₂ ^ 2 + p.J₂) * (dq 2 + dq 3)
    have hfun : (fun h => kineticEnergyVelGrad p (Function.update q 3 (q 3 + h)) dq 3) =
        fun h => c33 - h2 * dq 0 * sin (q 2 + q 3 + h) + h2 * dq 1 * cos (q 2 + q 3 + h) +
          c12 * dq 2 * cos (q 3 + h) := by
      ext h
      simp only [kineticEnergyVelGrad_def, massMatrix_mulVec_eq, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Function.update_self]
      have hadd : q 2 + (q 3 + h) = q 2 + q 3 + h := by ring
      rw [hadd]; dsimp only [c33, h2, c12]; ring
    rw [hfun]
    convert (((hasDerivAt_const (0 : ℝ) c33).sub
      (hq23.sin.const_mul (h2 * dq 0))).add (hq23.cos.const_mul (h2 * dq 1))).add
      (hq3.cos.const_mul (c12 * dq 2)) using 1
    simp only [add_zero]; ring
  fin_cases j
  · fin_cases i <;> simpa using hj0 _
  · fin_cases i <;> simpa using hj1 _
  · fin_cases i
    · simpa using h2_0
    · simpa using h2_1
    · simpa using h2_2
    · simpa using h2_3
  · fin_cases i
    · simpa using h3_0
    · simpa using h3_1
    · simpa using h3_2
    · simpa using h3_3

/-- Explicit Eq. (10) formula for the Coriolis and centrifugal vector:
`B(q, q̇)_i = ∑ j, (∂(∂T / ∂q̇)_i / ∂q_j) q̇_j - (∂T / ∂q)_i` (Section II, Eq. (10)). -/
theorem coriolisVector_eq_mixed_partial_sub_posGrad (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (i : Fin 4) :
    coriolisVector p q dq i =
      (∑ j : Fin 4,
        deriv (fun h => kineticEnergyVelGrad p (Function.update q j (q j + h)) dq i) 0 * dq j) -
        kineticEnergyPosGrad p q dq i := by
  have hd : ∀ j : Fin 4,
      deriv (fun h => kineticEnergyVelGrad p (Function.update q j (q j + h)) dq i) 0 =
        (!![0, 0,
            -(p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁) * cos (q 2) * dq 2 -
              (p.m₂ * p.b₂) * cos (q 2 + q 3) * (dq 2 + dq 3),
            -(p.m₂ * p.b₂) * cos (q 2 + q 3) * (dq 2 + dq 3);
           0, 0,
            -(p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁) * sin (q 2) * dq 2 -
              (p.m₂ * p.b₂) * sin (q 2 + q 3) * (dq 2 + dq 3),
            -(p.m₂ * p.b₂) * sin (q 2 + q 3) * (dq 2 + dq 3);
           0, 0,
            -((p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁) * cos (q 2) +
                (p.m₂ * p.b₂) * cos (q 2 + q 3)) * dq 0 -
              ((p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁) * sin (q 2) +
                (p.m₂ * p.b₂) * sin (q 2 + q 3)) * dq 1,
            -(p.m₂ * p.b₂) * cos (q 2 + q 3) * dq 0 - (p.m₂ * p.b₂) * sin (q 2 + q 3) * dq 1 -
              (p.m₂ * p.l₁ * p.b₂) * sin (q 3) * (2 * dq 2 + dq 3);
           0, 0,
            -(p.m₂ * p.b₂) * cos (q 2 + q 3) * dq 0 - (p.m₂ * p.b₂) * sin (q 2 + q 3) * dq 1,
            -(p.m₂ * p.b₂) * cos (q 2 + q 3) * dq 0 - (p.m₂ * p.b₂) * sin (q 2 + q 3) * dq 1 -
              (p.m₂ * p.l₁ * p.b₂) * sin (q 3) * dq 2] : Matrix (Fin 4) (Fin 4) ℝ) i j :=
    fun j => (kineticEnergyVelGrad_partial_pos_hasDerivAt p q dq i j).deriv
  rw [Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      coriolisVector_def, kineticEnergyPosGrad_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue] <;>
    ring

/-- Equivalence between the variational Euler–Lagrange–Rayleigh equation
`d/dt (∂T / ∂q̇) - ∂T / ∂q + ∂R / ∂q̇ = F_q + Wᵀ Λ` and `SatisfiesConstrainedDyn`
(Eqs. (9)–(10)). -/
theorem satisfiesConstrainedDyn_iff_euler_lagrange (p : TwistcarParams) (q : ℝ → GenCoord)
    (dq ddq : ℝ → GenVel) (t τ : ℝ) (Λ : Fin 2 → ℝ)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t) :
    SatisfiesConstrainedDyn p (q t) (dq t) (ddq t) τ Λ ↔
      ∀ i : Fin 4,
        deriv (fun s => kineticEnergyVelGrad p (q s) (dq s) i) t -
          kineticEnergyPosGrad p (q t) (dq t) i + rayleighGrad p (q t) (dq t) i =
          (genForce τ + (constraintMatrix p (q t))ᵀ.mulVec Λ) i := by
  rw [satisfiesConstrainedDyn_def]
  constructor
  · intro hdyn i
    have hrow := congrFun hdyn i
    simp only [Pi.add_apply] at hrow ⊢
    rw [euler_lagrange_eq_matrix_form p q dq ddq t hq hdq i, rayleighGrad_def]
    exact hrow
  · intro hel
    ext i
    have hrow := hel i
    rw [euler_lagrange_eq_matrix_form p q dq ddq t hq hdq i, rayleighGrad_def] at hrow
    exact hrow

/-! ### 5. Unique Inversion of the `6 × 6` Simulation System (Section III, Eq. (13)) -/

/-- Invertibility of `simBlockMatrix p q` (`IsUnit (simBlockMatrix p q).det`) under `p.Valid`,
`J₁ > 0`, `J₂ > 0`, and `l₂ + l₁ cos φ ≠ 0` (Section III, Eq. (13)). -/
theorem simBlockMatrix_det_isUnit (p : TwistcarParams) (q : GenCoord)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂)
    (hdet : p.l₂ + p.l₁ * cos (q 3) ≠ 0) :
    IsUnit (simBlockMatrix p q).det :=
  (simBlockMatrix_det_ne_zero p q hv hJ₁ hJ₂ hdet).isUnit

/-- Unique solution of the `6 × 6` constrained simulation system (Section III, Eq. (13)):
`(simBlockMatrix p q)⁻¹.mulVec (simBlockRhs p q q̇ φ̈)` gives the unique `[q̈_p, τ, Λ]`
satisfying both `SatisfiesConstrainedDyn` and `SatisfiesConstraintAcc`. -/
theorem simBlockMatrix_unique_solution (p : TwistcarParams) (q : GenCoord)
    (dq : GenVel) (ddqa : ℝ)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂)
    (hdet : p.l₂ + p.l₁ * cos (q 3) ≠ 0) :
    let sol := (simBlockMatrix p q)⁻¹.mulVec (simBlockRhs p q dq ddqa)
    IsUnit (simBlockMatrix p q).det ∧
    (SatisfiesConstrainedDyn p q dq ![sol 0, sol 1, sol 2, ddqa] (sol 3) ![sol 4, sol 5] ∧
      SatisfiesConstraintAcc p q dq ![sol 0, sol 1, sol 2, ddqa]) ∧
    (∀ (ddqp' : PassiveCoord) (τ' : ℝ) (Λ' : Fin 2 → ℝ),
      SatisfiesConstrainedDyn p q dq ![ddqp' 0, ddqp' 1, ddqp' 2, ddqa] τ' Λ' →
      SatisfiesConstraintAcc p q dq ![ddqp' 0, ddqp' 1, ddqp' 2, ddqa] →
      ddqp' = ![sol 0, sol 1, sol 2] ∧ τ' = sol 3 ∧ Λ' = ![sol 4, sol 5]) := by
  intro sol
  have hunit := simBlockMatrix_det_isUnit p q hv hJ₁ hJ₂ hdet
  refine ⟨hunit, ?_, ?_⟩
  · have hpack : ![sol 0, sol 1, sol 2, sol 3, sol 4, sol 5] = sol := by
      ext i; fin_cases i <;> rfl
    have heq : (simBlockMatrix p q).mulVec ![sol 0, sol 1, sol 2, sol 3, sol 4, sol 5] =
        simBlockRhs p q dq ddqa := by
      rw [hpack]; dsimp only [sol]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact (simBlockSystem_iff p q dq ![sol 0, sol 1, sol 2] ddqa (sol 3) ![sol 4, sol 5]).mpr heq
  · intro ddqp' τ' Λ' hdyn hacc
    have hmul : (simBlockMatrix p q).mulVec ![ddqp' 0, ddqp' 1, ddqp' 2, τ', Λ' 0, Λ' 1] =
        simBlockRhs p q dq ddqa :=
      (simBlockSystem_iff p q dq ddqp' ddqa τ' Λ').mp ⟨hdyn, hacc⟩
    have hsol : ![ddqp' 0, ddqp' 1, ddqp' 2, τ', Λ' 0, Λ' 1] = sol := by
      dsimp only [sol]
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    refine ⟨?_, congrFun hsol 3, ?_⟩
    · ext i; fin_cases i
      · exact congrFun hsol 0
      · exact congrFun hsol 1
      · exact congrFun hsol 2
    · ext i; fin_cases i
      · exact congrFun hsol 4
      · exact congrFun hsol 5

/-- Intended-domain joint non-vacuity witness on `simParamsBaseline` at the steered moving state
`q = [0, 0, 0, π / 3]ᵀ`, `q̇ = [1, 0, 2 √3 - 2 / 5, 1]ᵀ`, `φ̈ = 1`: verifies jointly `p.Valid`,
`0 < J₁`, `0 < J₂`, `l₂ + l₁ cos φ ≠ 0`, `W(q) q̇ = 0`, `0 < T(q, q̇)`, `0 < R(q, q̇)`,
`IsUnit (simBlockMatrix p q).det`, and existence of `[q̈_p, τ, Λ]` solving `SatisfiesConstrainedDyn`
and `SatisfiesConstraintAcc`. -/
theorem simParamsBaseline_joint_constrained_witness :
    let p := simParamsBaseline
    let q : GenCoord := mkGenCoord 0 0 0 (π / 3)
    let dq : GenVel := ![1, 0, 2 * Real.sqrt 3 - 2 / 5, 1]
    let ddqa : ℝ := 1
    p.Valid ∧ 0 < p.J₁ ∧ 0 < p.J₂ ∧ p.l₂ + p.l₁ * cos (q 3) ≠ 0 ∧
      (constraintMatrix p q).mulVec dq = 0 ∧ 0 < kineticEnergy p q dq ∧
      0 < rayleighDissipation p q dq ∧ IsUnit (simBlockMatrix p q).det ∧
      ∃ (ddqp : PassiveCoord) (τ : ℝ) (Λ : Fin 2 → ℝ),
        SatisfiesConstrainedDyn p q dq ![ddqp 0, ddqp 1, ddqp 2, ddqa] τ Λ ∧
        SatisfiesConstraintAcc p q dq ![ddqp 0, ddqp 1, ddqp 2, ddqa] := by
  dsimp only
  set p := simParamsBaseline
  set q : GenCoord := mkGenCoord 0 0 0 (π / 3)
  set dq : GenVel := ![1, 0, 2 * Real.sqrt 3 - 2 / 5, 1]
  set ddqa : ℝ := 1
  have hv : p.Valid := by
    rw [TwistcarParams.valid_def]; dsimp only [p]; rw [simParamsBaseline_def]; norm_num
  have hJ₁ : 0 < p.J₁ := by dsimp only [p]; rw [simParamsBaseline_def]; norm_num
  have hJ₂ : 0 < p.J₂ := by dsimp only [p]; rw [simParamsBaseline_def]; norm_num
  have hdet : p.l₂ + p.l₁ * cos (q 3) ≠ 0 := by
    simp only [p, q, simParamsBaseline_def, mkGenCoord_3, Real.cos_pi_div_three]; norm_num
  have hW : (constraintMatrix p q).mulVec dq = 0 := by
    rw [constraintMatrix_mulVec, fin2_eq_iff]
    refine ⟨?_, ?_⟩
    · simp [skidVelRear_def, q, dq]
    · simp only [skidVelFront_def, p, q, dq, simParamsBaseline_def, mkGenCoord_2, mkGenCoord_3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, zero_add, Real.sin_pi_div_three, Real.cos_pi_div_three,
        Pi.zero_apply]
      ring
  have hdq : dq ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [dq, Matrix.cons_val_zero, Pi.zero_apply] at h0
    norm_num at h0
  have hT : 0 < kineticEnergy p q dq := kineticEnergy_pos p q dq hv hJ₁ hJ₂ hdq
  have hR : 0 < rayleighDissipation p q dq := by
    have h12 := rollVel1_sq_add_rollVel2_sq p q dq
    rw [rayleighDissipation_def, h12]
    have hq2 : q 2 = 0 := by simp [q]
    have hdq0 : dq 0 = 1 := by simp [dq]
    have hdq1 : dq 1 = 0 := by simp [dq]
    have hc : p.c = 1 / 2 := by dsimp only [p]; rw [simParamsBaseline_def]
    have hd : p.d = 1 / 20 := by dsimp only [p]; rw [simParamsBaseline_def]
    rw [hq2, hdq0, hdq1, hc, hd, cos_zero, sin_zero]
    have h3 : 0 ≤ rollVel3 p q dq ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (1 / 20 : ℝ) ^ 2 * dq 2 ^ 2 := by positivity
    linarith
  obtain ⟨hunit, hsol, _⟩ := simBlockMatrix_unique_solution p q dq ddqa hv hJ₁ hJ₂ hdet
  let sol := (simBlockMatrix p q)⁻¹.mulVec (simBlockRhs p q dq ddqa)
  exact ⟨hv, hJ₁, hJ₂, hdet, hW, hT, hR, hunit,
    ⟨![sol 0, sol 1, sol 2], sol 3, ![sol 4, sol 5], hsol⟩⟩

end

end

end Papers.arxiv_2506_19112
