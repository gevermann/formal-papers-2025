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
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Section VI: Wheels' Skidding and Uphill Slope Extensions

This module formalizes Section VI (Fig. 11) of Levy, Dantus, Yu, and Or (*Analysis and
experiments of the dissipative Twistcar: direction reversal and asymptotic approximations*,
`arXiv:2506.19112v3`):

1. **Subsection VI-A (Wheels' skidding)**: replaces the no-skid constraints with lateral viscous
   skid dissipation `c_⊥`, defining `rayleighDissipationSkid`, `dissipationMatrixSkid`,
   `dissipationVectorSkid`, and `SatisfiesSkidDyn`. Proves symmetry, quadratic-form identity,
   non-negativity, `∂R_skid/∂q̇ = D_skid`, reduction when `c_⊥ = 0` or `W(q) q̇ = 0`, `4 × 4`
   block equivalence, unconditional invertibility (`p.Valid`, `0 < p.J₁`, `0 < p.J₂`), and
   `dT/dt = τ φ̇ - 2 R_skid`.
2. **Subsection VI-B (Uphill slope, Fig. 11)**: adds gravitational potential `V(q)` on an inclined
   plane of angle `φ` (taking `m₀ = 0`), defining `gravitySlopeVec`, `uphillPotential`,
   `uphillGravityGrad`, and `SatisfiesUphillDyn`. Proves `dV/dt = q̇ᵀ G`, `G = ∂V/∂q`, zero-slope
   reduction, `d(T + V)/dt = τ φ̇ - 2 R`, and the `6 × 6` uphill simulation block equivalence.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Matrix

public section

noncomputable section

/-! ### Helper Lemmas -/

private lemma fin4_eq_iff (u v : Fin 4 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩,
   by rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption⟩

private lemma fin2_eq_iff (u v : Fin 2 → ℝ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, by rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption⟩

private lemma fin6_eq_iff (u v : Fin 6 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4 ∧ u 5 = v 5 :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   by rintro ⟨h0, h1, h2, h3, h4, h5⟩; ext i; fin_cases i <;> assumption⟩

private lemma vecCons_four {n : ℕ} (a b c d : ℝ) (f : Fin (n + 1) → ℝ) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d f))) 4 = f 0 := rfl

private lemma vecCons_five {n : ℕ} (a b c d e : ℝ) (f : Fin (n + 1) → ℝ) :
    Matrix.vecCons a
      (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d (Matrix.vecCons e f)))) 5 = f 0 :=
  rfl

private lemma fin3_castSucc_two : (Fin.castSucc (2 : Fin 3)) = (2 : Fin 4) := rfl

private lemma vecHead_const (x : ℝ) : Matrix.vecHead (fun _ : Fin 1 => x) = x := rfl

private lemma jac_transpose_mul_isSymm (J : Matrix (Fin 1) (Fin 4) ℝ) : (Jᵀ * J).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_jac_mulVec (J : Matrix (Fin 1) (Fin 4) ℝ) (dq : GenVel) :
    dotProduct dq ((Jᵀ * J).mulVec dq) = (J.mulVec dq 0) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

private lemma jac_mulVec_update_add (J : Matrix (Fin 1) (Fin 4) ℝ)
    (dq : GenVel) (i : Fin 4) (h : ℝ) :
    (J.mulVec (Function.update dq i (dq i + h))) 0 = (J.mulVec dq) 0 + J 0 i * h := by
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private lemma jac_sq_half_partial_hasDerivAt (J : Matrix (Fin 1) (Fin 4) ℝ)
    (dq : GenVel) (i : Fin 4) :
    HasDerivAt (fun h => ((J.mulVec (Function.update dq i (dq i + h))) 0) ^ 2 / 2)
      (((Jᵀ * J).mulVec dq) i) 0 := by
  have hlin : HasDerivAt (fun h => (J.mulVec dq) 0 + J 0 i * h) (J 0 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (J 0 i)).const_add ((J.mulVec dq) 0)
  have hsq : HasDerivAt (fun h => ((J.mulVec dq) 0 + J 0 i * h) ^ 2 / 2)
      ((J 0 i * ((J.mulVec dq) 0 + J 0 i * 0) +
        ((J.mulVec dq) 0 + J 0 i * 0) * J 0 i) / 2) 0 := by
    simpa only [sq, Pi.mul_apply] using (hlin.mul hlin).div_const 2
  have hval : ((Jᵀ * J).mulVec dq) i =
      (J 0 i * ((J.mulVec dq) 0 + J 0 i * 0) + ((J.mulVec dq) 0 + J 0 i * 0) * J 0 i) / 2 := by
    rw [← Matrix.mulVec_mulVec]; simp [mulVec, dotProduct]; ring
  rw [hval]
  convert hsq using 1
  ext h; rw [jac_mulVec_update_add]

/-! ### 1. Wheels' Skidding Model (Section VI-A) -/

/-- Extended Rayleigh dissipation `R_skid(q, q̇)` with rolling damping `c` and lateral skid
damping `c_⊥` across all three wheels (Section VI-A). -/
def rayleighDissipationSkid (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) : ℝ :=
  p.c / 2 * (rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 + rollVel3 p q dq ^ 2) +
    cPerp / 2 * (2 * skidVelRear q dq ^ 2 + skidVelFront p q dq ^ 2)

/-- Definitional equation for `rayleighDissipationSkid`. -/
theorem rayleighDissipationSkid_def (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) :
    rayleighDissipationSkid p cPerp q dq =
      p.c / 2 * (rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 + rollVel3 p q dq ^ 2) +
        cPerp / 2 * (2 * skidVelRear q dq ^ 2 + skidVelFront p q dq ^ 2) := by
  unfold rayleighDissipationSkid; rfl

/-- Symmetric `4 × 4` combined rolling and lateral-skid dissipation matrix (Section VI-A). -/
def dissipationMatrixSkid (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  dissipationMatrix p q +
    cPerp • ((skidJacRear q)ᵀ * skidJacRear q + (skidJacRear q)ᵀ * skidJacRear q +
      (skidJacFront p q)ᵀ * skidJacFront p q)

/-- Definitional equation for `dissipationMatrixSkid`. -/
theorem dissipationMatrixSkid_def (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) :
    dissipationMatrixSkid p cPerp q =
      dissipationMatrix p q +
        cPerp • ((skidJacRear q)ᵀ * skidJacRear q + (skidJacRear q)ᵀ * skidJacRear q +
          (skidJacFront p q)ᵀ * skidJacFront p q) := by
  unfold dissipationMatrixSkid; rfl

/-- Generalized viscous dissipation vector `D_skid(q, q̇) = C_skid(q) q̇` (Section VI-A). -/
def dissipationVectorSkid (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) : Fin 4 → ℝ :=
  (dissipationMatrixSkid p cPerp q).mulVec dq

/-- Definitional equation for `dissipationVectorSkid`. -/
theorem dissipationVectorSkid_def (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) :
    dissipationVectorSkid p cPerp q dq = (dissipationMatrixSkid p cPerp q).mulVec dq := by
  unfold dissipationVectorSkid; rfl

/-- The combined rolling and skid dissipation matrix `dissipationMatrixSkid` is symmetric. -/
theorem dissipationMatrixSkid_isSymm (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) :
    (dissipationMatrixSkid p cPerp q).IsSymm := by
  rw [dissipationMatrixSkid_def]
  exact (dissipationMatrix_isSymm p q).add (Matrix.IsSymm.smul
    (((jac_transpose_mul_isSymm _).add (jac_transpose_mul_isSymm _)).add
      (jac_transpose_mul_isSymm _)) cPerp)

/-- Quadratic-form identity `R_skid(q, q̇) = (1/2) q̇ᵀ D_skid(q, q̇)`. -/
theorem rayleighDissipationSkid_eq_half_dot (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) :
    rayleighDissipationSkid p cPerp q dq =
      (1 / 2) * dotProduct dq (dissipationVectorSkid p cPerp q dq) := by
  rw [rayleighDissipationSkid_def, dissipationVectorSkid_def, dissipationMatrixSkid_def]
  have hroll : p.c / 2 * (rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 + rollVel3 p q dq ^ 2) =
      (1 / 2) * dotProduct dq ((dissipationMatrix p q).mulVec dq) := by
    rw [← rayleighDissipation_def, rayleighDissipation_eq_half_dot, dissipationVector_def]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_add,
    dotProduct_jac_mulVec, dotProduct_jac_mulVec,
    ← skidVelRear_eq_mulVec, ← skidVelFront_eq_mulVec, mul_add (1 / 2 : ℝ), ← hroll]
  simp only [smul_eq_mul]; ring

/-- Skid-extended Rayleigh dissipation is non-negative when `c ≥ 0` and `c_⊥ ≥ 0`. -/
theorem rayleighDissipationSkid_nonneg (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) (hc : 0 ≤ p.c) (hcPerp : 0 ≤ cPerp) :
    0 ≤ rayleighDissipationSkid p cPerp q dq := by
  rw [rayleighDissipationSkid_def]; positivity

/-- Partial derivative identity `∂R_skid / ∂q̇_i = D_skid_i` for `i : Fin 4` (Section VI-A). -/
theorem rayleighDissipationSkid_partial_hasDerivAt (p : TwistcarParams) (cPerp : ℝ)
    (q : GenCoord) (dq : GenVel) (i : Fin 4) :
    HasDerivAt (fun h => rayleighDissipationSkid p cPerp q (Function.update dq i (dq i + h)))
      (dissipationVectorSkid p cPerp q dq i) 0 := by
  have hsum := (((jac_sq_half_partial_hasDerivAt (rollJac1 p q) dq i).add
    (jac_sq_half_partial_hasDerivAt (rollJac2 p q) dq i)).add
    (jac_sq_half_partial_hasDerivAt (rollJac3 p q) dq i)).const_mul p.c |>.add
    ((((jac_sq_half_partial_hasDerivAt (skidJacRear q) dq i).add
      (jac_sq_half_partial_hasDerivAt (skidJacRear q) dq i)).add
      (jac_sq_half_partial_hasDerivAt (skidJacFront p q) dq i)).const_mul cPerp)
  have hval : p.c * ((((rollJac1 p q)ᵀ * rollJac1 p q).mulVec dq) i +
        (((rollJac2 p q)ᵀ * rollJac2 p q).mulVec dq) i +
        (((rollJac3 p q)ᵀ * rollJac3 p q).mulVec dq) i) +
      cPerp * ((((skidJacRear q)ᵀ * skidJacRear q).mulVec dq) i +
        (((skidJacRear q)ᵀ * skidJacRear q).mulVec dq) i +
        (((skidJacFront p q)ᵀ * skidJacFront p q).mulVec dq) i) =
      dissipationVectorSkid p cPerp q dq i := by
    rw [dissipationVectorSkid_def, dissipationMatrixSkid_def, dissipationMatrix_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hval] at hsum
  convert hsum using 1
  ext h
  rw [rayleighDissipationSkid_def, rollVel1_eq_mulVec, rollVel2_eq_mulVec, rollVel3_eq_mulVec,
    skidVelRear_eq_mulVec, skidVelFront_eq_mulVec]
  simp only [Pi.add_apply]; ring

/-- `rayleighDissipationSkid` reduces to `rayleighDissipation` when `c_⊥ = 0` or `W(q) q̇ = 0`. -/
theorem rayleighDissipationSkid_eq_no_skid (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) (h : cPerp = 0 ∨ (constraintMatrix p q).mulVec dq = 0) :
    rayleighDissipationSkid p cPerp q dq = rayleighDissipation p q dq := by
  rw [rayleighDissipationSkid_def, rayleighDissipation_def]
  rcases h with rfl | hW
  · ring
  · rw [constraintMatrix_mulVec] at hW
    have hR : skidVelRear q dq = 0 := congrFun hW 0
    have hF : skidVelFront p q dq = 0 := congrFun hW 1
    rw [hR, hF]; ring

/-- `dissipationVectorSkid` reduces to `dissipationVector` when `c_⊥ = 0` or `W(q) q̇ = 0`. -/
theorem dissipationVectorSkid_eq_no_skid (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) (h : cPerp = 0 ∨ (constraintMatrix p q).mulVec dq = 0) :
    dissipationVectorSkid p cPerp q dq = dissipationVector p q dq := by
  rw [dissipationVectorSkid_def, dissipationMatrixSkid_def, dissipationVector_def,
    Matrix.add_mulVec, Matrix.smul_mulVec]
  rcases h with rfl | hW
  · simp
  · rw [constraintMatrix_mulVec] at hW
    have hR0 : (skidJacRear q).mulVec dq 0 = 0 := by
      rw [← skidVelRear_eq_mulVec]; exact congrFun hW 0
    have hF0 : (skidJacFront p q).mulVec dq 0 = 0 := by
      rw [← skidVelFront_eq_mulVec]; exact congrFun hW 1
    have hR : (skidJacRear q).mulVec dq = 0 := by ext k; fin_cases k; exact hR0
    have hF : (skidJacFront p q).mulVec dq = 0 := by ext k; fin_cases k; exact hF0
    rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hR, hF, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero, smul_zero, add_zero]

/-- Unconstrained Euler–Lagrange equations of motion with lateral skid dissipation:
`M(q) q̈ + B(q, q̇) + D_skid(q, q̇) = F_q(τ)` (Section VI-A). -/
def SatisfiesSkidDyn (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) (dq ddq : GenVel)
    (τ : ℝ) : Prop :=
  (massMatrix p q).mulVec ddq + coriolisVector p q dq +
    dissipationVectorSkid p cPerp q dq = genForce τ

/-- Definitional characterization of `SatisfiesSkidDyn`. -/
theorem satisfiesSkidDyn_def (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) (dq ddq : GenVel)
    (τ : ℝ) :
    SatisfiesSkidDyn p cPerp q dq ddq τ ↔
      (massMatrix p q).mulVec ddq + coriolisVector p q dq +
        dissipationVectorSkid p cPerp q dq = genForce τ := by unfold SatisfiesSkidDyn; rfl

/-- The `4 × 4` passive–active simulation matrix for `[q̈_p, τ]ᵀ` (Section VI-A). -/
def skidSimBlockMatrix (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M_pp p q 0 0, M_pp p q 0 1, M_pp p q 0 2, 0;
     M_pp p q 1 0, M_pp p q 1 1, M_pp p q 1 2, 0;
     M_pp p q 2 0, M_pp p q 2 1, M_pp p q 2 2, 0;
     M_pa p q 0,   M_pa p q 1,   M_pa p q 2,  -1]

/-- Definitional equation for `skidSimBlockMatrix`. -/
theorem skidSimBlockMatrix_def (p : TwistcarParams) (q : GenCoord) :
    skidSimBlockMatrix p q =
      !![M_pp p q 0 0, M_pp p q 0 1, M_pp p q 0 2, 0;
         M_pp p q 1 0, M_pp p q 1 1, M_pp p q 1 2, 0;
         M_pp p q 2 0, M_pp p q 2 1, M_pp p q 2 2, 0;
         M_pa p q 0,   M_pa p q 1,   M_pa p q 2,  -1] := by unfold skidSimBlockMatrix; rfl

/-- The `4 × 1` right-hand side vector for `[q̈_p, τ]ᵀ` in the skid simulation system. -/
def skidSimBlockRhs (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) (dq : GenVel)
    (ddqa : ℝ) : Fin 4 → ℝ :=
  ![-(M_pa p q 0 * ddqa + B_p p q dq 0 + dissipationVectorSkid p cPerp q dq 0),
    -(M_pa p q 1 * ddqa + B_p p q dq 1 + dissipationVectorSkid p cPerp q dq 1),
    -(M_pa p q 2 * ddqa + B_p p q dq 2 + dissipationVectorSkid p cPerp q dq 2),
    -(M_aa p q * ddqa + B_a p q dq + dissipationVectorSkid p cPerp q dq 3)]

/-- Definitional equation for `skidSimBlockRhs`. -/
theorem skidSimBlockRhs_def (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) (dq : GenVel)
    (ddqa : ℝ) :
    skidSimBlockRhs p cPerp q dq ddqa =
      ![-(M_pa p q 0 * ddqa + B_p p q dq 0 + dissipationVectorSkid p cPerp q dq 0),
        -(M_pa p q 1 * ddqa + B_p p q dq 1 + dissipationVectorSkid p cPerp q dq 1),
        -(M_pa p q 2 * ddqa + B_p p q dq 2 + dissipationVectorSkid p cPerp q dq 2),
        -(M_aa p q * ddqa + B_a p q dq + dissipationVectorSkid p cPerp q dq 3)] := by
  unfold skidSimBlockRhs; rfl

/-- Equivalence between `SatisfiesSkidDyn` and the `4 × 4` block linear system (Section VI-A). -/
theorem skidSimBlockSystem_iff (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord) (dq : GenVel)
    (ddqp : PassiveCoord) (ddqa τ : ℝ) :
    let ddq : GenVel := ![ddqp 0, ddqp 1, ddqp 2, ddqa]
    SatisfiesSkidDyn p cPerp q dq ddq τ ↔
      (skidSimBlockMatrix p q).mulVec ![ddqp 0, ddqp 1, ddqp 2, τ] =
        skidSimBlockRhs p cPerp q dq ddqa := by
  dsimp only
  have hsym := massMatrix_isSymm p q
  have hm30 : massMatrix p q 3 0 = massMatrix p q 0 3 := congrFun (congrFun hsym 3) 0
  have hm31 : massMatrix p q 3 1 = massMatrix p q 1 3 := congrFun (congrFun hsym 3) 1
  have hm32 : massMatrix p q 3 2 = massMatrix p q 2 3 := congrFun (congrFun hsym 3) 2
  rw [satisfiesSkidDyn_def, fin4_eq_iff, fin4_eq_iff]
  simp only [skidSimBlockMatrix_def, skidSimBlockRhs_def, M_pp_def, M_pa_def, M_aa_def,
    B_p_def, B_a_def, genForce_def, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four,
    Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, fin3_castSucc_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    vecHead_const, hm30, hm31, hm32]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨g0, g1, g2, g3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Unconditional non-singularity of `skidSimBlockMatrix` whenever `p.Valid`, `0 < p.J₁`,
and `0 < p.J₂` (without requiring `l₂ + l₁ cos φ ≠ 0`). -/
theorem skidSimBlockMatrix_det_ne_zero (p : TwistcarParams) (q : GenCoord)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂) :
    (skidSimBlockMatrix p q).det ≠ 0 := by
  intro hdet0
  obtain ⟨u, hu_ne, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hu_rows := (fin4_eq_iff _ _).mp hu
  simp only [skidSimBlockMatrix_def, M_pp_def, M_pa_def, Pi.zero_apply, mulVec, dotProduct,
    Fin.sum_univ_four, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, fin3_castSucc_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, vecHead_const] at hu_rows
  rcases hu_rows with ⟨r0, r1, r2, r3⟩
  let dq4 : GenVel := ![u 0, u 1, u 2, 0]
  have hkin0 : kineticEnergy p q dq4 = 0 := by
    have hqform := kineticEnergy_eq_half_dot p q dq4
    have hdot : dotProduct dq4 ((massMatrix p q).mulVec dq4) = 0 := by
      simp only [dq4, mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination u 0 * r0 + u 1 * r1 + u 2 * r2
    linarith
  have hdq4_zero : dq4 = 0 := by
    by_contra hne; exact ne_of_gt (kineticEnergy_pos p q dq4 hv hJ₁ hJ₂ hne) hkin0
  have hu0 : u 0 = 0 := by simpa [dq4] using congrFun hdq4_zero 0
  have hu1 : u 1 = 0 := by simpa [dq4] using congrFun hdq4_zero 1
  have hu2 : u 2 = 0 := by simpa [dq4] using congrFun hdq4_zero 2
  rw [hu0, hu1, hu2] at r3
  have hu3 : u 3 = 0 := by linarith
  apply hu_ne; ext i; fin_cases i <;> simp [hu0, hu1, hu2, hu3]

/-- Invertibility of `skidSimBlockMatrix p q` (`IsUnit (skidSimBlockMatrix p q).det`) under
`p.Valid`, `0 < p.J₁`, and `0 < p.J₂` (Section VI-A). -/
theorem skidSimBlockMatrix_det_isUnit (p : TwistcarParams) (q : GenCoord)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂) :
    IsUnit (skidSimBlockMatrix p q).det :=
  (skidSimBlockMatrix_det_ne_zero p q hv hJ₁ hJ₂).isUnit

/-- Unique solution of the `4 × 4` skid-extended simulation system (Section VI-A):
`(skidSimBlockMatrix p q)⁻¹.mulVec (skidSimBlockRhs p cPerp q q̇ φ̈)` gives the unique `[q̈_p, τ]`
satisfying `SatisfiesSkidDyn`. -/
theorem skidSimBlockMatrix_unique_solution (p : TwistcarParams) (cPerp : ℝ) (q : GenCoord)
    (dq : GenVel) (ddqa : ℝ) (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂) :
    let sol := (skidSimBlockMatrix p q)⁻¹.mulVec (skidSimBlockRhs p cPerp q dq ddqa)
    IsUnit (skidSimBlockMatrix p q).det ∧
    SatisfiesSkidDyn p cPerp q dq ![sol 0, sol 1, sol 2, ddqa] (sol 3) ∧
    (∀ (ddqp' : PassiveCoord) (τ' : ℝ),
      SatisfiesSkidDyn p cPerp q dq ![ddqp' 0, ddqp' 1, ddqp' 2, ddqa] τ' →
      ddqp' = ![sol 0, sol 1, sol 2] ∧ τ' = sol 3) := by
  intro sol
  have hunit := skidSimBlockMatrix_det_isUnit p q hv hJ₁ hJ₂
  refine ⟨hunit, ?_, ?_⟩
  · have hpack : ![sol 0, sol 1, sol 2, sol 3] = sol := by
      ext i; fin_cases i <;> rfl
    have heq : (skidSimBlockMatrix p q).mulVec ![sol 0, sol 1, sol 2, sol 3] =
        skidSimBlockRhs p cPerp q dq ddqa := by
      rw [hpack]; dsimp only [sol]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact (skidSimBlockSystem_iff p cPerp q dq ![sol 0, sol 1, sol 2] ddqa (sol 3)).mpr heq
  · intro ddqp' τ' hdyn
    have hmul : (skidSimBlockMatrix p q).mulVec ![ddqp' 0, ddqp' 1, ddqp' 2, τ'] =
        skidSimBlockRhs p cPerp q dq ddqa :=
      (skidSimBlockSystem_iff p cPerp q dq ddqp' ddqa τ').mp hdyn
    have hsol : ![ddqp' 0, ddqp' 1, ddqp' 2, τ'] = sol := by
      dsimp only [sol]
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    refine ⟨?_, congrFun hsol 3⟩
    ext i; fin_cases i
    · exact congrFun hsol 0
    · exact congrFun hsol 1
    · exact congrFun hsol 2

/-- Instantaneous energy balance with wheel skidding: `dT/dt = τ φ̇ - 2 R_skid(q, q̇)`. -/
theorem energy_balance_skid (p : TwistcarParams) (cPerp : ℝ) (q dq ddq : ℝ → GenCoord)
    (τ : ℝ → ℝ) (t : ℝ) (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t)
    (hdyn : SatisfiesSkidDyn p cPerp (q t) (dq t) (ddq t) (τ t)) :
    HasDerivAt (fun s => kineticEnergy p (q s) (dq s))
      (τ t * dq t 3 - 2 * rayleighDissipationSkid p cPerp (q t) (dq t)) t := by
  convert kineticEnergy_hasDerivAt p q dq ddq t hq hdq using 1
  rw [satisfiesSkidDyn_def] at hdyn
  have hmb : (massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t) =
      genForce (τ t) - dissipationVectorSkid p cPerp (q t) (dq t) := by rw [← hdyn]; abel
  rw [hmb, dotProduct_sub, rayleighDissipationSkid_eq_half_dot p cPerp (q t) (dq t)]
  have hgen : dotProduct (dq t) (genForce (τ t)) = τ t * dq t 3 := by
    simp [genForce_def, dotProduct, Fin.sum_univ_four, mul_comm]
  rw [hgen]; ring

/-! ### 2. Uphill Slope Model (Section VI-B, Fig. 11) -/

/-- Effective planar gravitational vector `g [ -sin φ_slope, 0 ]` along an inclined plane of
slope angle `φ_slope` (Section VI-B, Fig. 11). -/
def gravitySlopeVec (g φSlope : ℝ) : Fin 2 → ℝ := ![g * (-sin φSlope), 0]

/-- Definitional equation for `gravitySlopeVec`. -/
theorem gravitySlopeVec_def (g φSlope : ℝ) :
    gravitySlopeVec g φSlope = ![g * (-sin φSlope), 0] := by unfold gravitySlopeVec; rfl

/-- Gravitational potential energy `V(q) = g_slope · (m₁ r_{c₁} + m₂ r_{c₂})` with `m₀ = 0`
(Section VI-B, Fig. 11). -/
def uphillPotential (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) : ℝ :=
  dotProduct (gravitySlopeVec g φSlope) (p.m₁ • posCom1 p q + p.m₂ • posCom2 p q)

/-- Definitional equation for `uphillPotential`. -/
theorem uphillPotential_def (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) :
    uphillPotential p g φSlope q =
      dotProduct (gravitySlopeVec g φSlope) (p.m₁ • posCom1 p q + p.m₂ • posCom2 p q) := by
  unfold uphillPotential; rfl

/-- Expanded scalar formula for the uphill gravitational potential energy `V(q)`. -/
theorem uphillPotential_eq (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) :
    uphillPotential p g φSlope q =
      -g * sin φSlope * ((p.m₁ + p.m₂) * q 0 +
        (p.m₁ * p.b₁ + p.m₂ * p.l₁) * cos (q 2) + p.m₂ * p.b₂ * cos (q 2 + q 3)) := by
  rw [uphillPotential_def, gravitySlopeVec_def, posCom1_def, posCom2_def]
  simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Gravitational generalized force vector `G(q) = ∂V / ∂q` on an uphill slope (Section VI-B). -/
def uphillGravityGrad (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) : Fin 4 → ℝ :=
  ![-g * (p.m₁ + p.m₂) * sin φSlope, 0,
    g * sin φSlope * ((p.b₁ * p.m₁ + p.l₁ * p.m₂) * sin (q 2) + p.b₂ * p.m₂ * sin (q 2 + q 3)),
    g * p.b₂ * p.m₂ * sin (q 2 + q 3) * sin φSlope]

/-- Definitional equation for `uphillGravityGrad`. -/
theorem uphillGravityGrad_def (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) :
    uphillGravityGrad p g φSlope q =
      ![-g * (p.m₁ + p.m₂) * sin φSlope, 0,
        g * sin φSlope *
          ((p.b₁ * p.m₁ + p.l₁ * p.m₂) * sin (q 2) + p.b₂ * p.m₂ * sin (q 2 + q 3)),
        g * p.b₂ * p.m₂ * sin (q 2 + q 3) * sin φSlope] := by unfold uphillGravityGrad; rfl

/-- Time derivative of `V(q)` along a smooth trajectory equals `q̇ᵀ G(q)` (Section VI-B). -/
theorem uphillPotential_hasDerivAt (p : TwistcarParams) (g φSlope : ℝ) (q dq : ℝ → GenCoord)
    (t : ℝ) (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun s => uphillPotential p g φSlope (q s))
      (dotProduct (dq t) (uphillGravityGrad p g φSlope (q t))) t := by
  have hqi : ∀ i : Fin 4, HasDerivAt (fun s => q s i) (dq t i) t :=
    fun i => (hasDerivAt_pi.mp hq) i
  have hc2 : HasDerivAt (fun s => cos (q s 2)) (-sin (q t 2) * dq t 2) t :=
    HasDerivAt.cos (hqi 2)
  have hc23 : HasDerivAt (fun s => cos (q s 2 + q s 3))
      (-sin (q t 2 + q t 3) * (dq t 2 + dq t 3)) t :=
    HasDerivAt.cos ((hqi 2).add (hqi 3))
  have hV := ((((hqi 0).const_mul (p.m₁ + p.m₂)).add
    (hc2.const_mul (p.m₁ * p.b₁ + p.m₂ * p.l₁))).add
    (hc23.const_mul (p.m₂ * p.b₂))).const_mul (-g * sin φSlope)
  convert hV using 1
  · ext s; exact uphillPotential_eq p g φSlope (q s)
  · rw [uphillGravityGrad_def]
    simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Coordinate-wise partial derivative identity `∂V / ∂q_i = G(q)_i` for `i : Fin 4`. -/
theorem uphillPotential_partial_hasDerivAt (p : TwistcarParams) (g φSlope : ℝ)
    (q : GenCoord) (i : Fin 4) :
    HasDerivAt (fun h => uphillPotential p g φSlope (Function.update q i (q i + h)))
      (uphillGravityGrad p g φSlope q i) 0 := by
  have hq : HasDerivAt (fun h => Function.update q i (q i + h)) (Pi.single i (1 : ℝ)) 0 := by
    rw [hasDerivAt_pi]; intro j
    by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using (hasDerivAt_id (0 : ℝ)).const_add (q j)
    · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (0 : ℝ) (q j)
  have hV := uphillPotential_hasDerivAt p g φSlope
    (fun h => Function.update q i (q i + h)) (fun _ => Pi.single i (1 : ℝ)) 0 hq
  have h0 : Function.update q i (q i + 0) = q := by simp
  rw [h0] at hV
  convert hV using 1
  simp [dotProduct, Pi.single_apply]

/-- Constrained Euler–Lagrange equations of motion on an uphill slope of angle `φ_slope`:
`M(q) q̈ + B(q, q̇) + D(q, q̇) + G(q) = F_q(τ) + W(q)ᵀ Λ` (Section VI-B). -/
def SatisfiesUphillDyn (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord)
    (dq ddq : GenVel) (τ : ℝ) (Λ : Fin 2 → ℝ) : Prop :=
  (massMatrix p q).mulVec ddq + coriolisVector p q dq + dissipationVector p q dq +
    uphillGravityGrad p g φSlope q = genForce τ + (constraintMatrix p q)ᵀ.mulVec Λ

/-- Definitional characterization of `SatisfiesUphillDyn`. -/
theorem satisfiesUphillDyn_def (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord)
    (dq ddq : GenVel) (τ : ℝ) (Λ : Fin 2 → ℝ) :
    SatisfiesUphillDyn p g φSlope q dq ddq τ Λ ↔
      (massMatrix p q).mulVec ddq + coriolisVector p q dq + dissipationVector p q dq +
        uphillGravityGrad p g φSlope q =
        genForce τ + (constraintMatrix p q)ᵀ.mulVec Λ := by unfold SatisfiesUphillDyn; rfl

/-- At zero slope angle `φ_slope = 0`, the gravitational gradient `G(q)` vanishes. -/
@[simp] theorem uphillGravityGrad_zero_slope (p : TwistcarParams) (g : ℝ) (q : GenCoord) :
    uphillGravityGrad p g 0 q = 0 := by rw [uphillGravityGrad_def]; ext i; fin_cases i <;> simp

/-- At zero slope angle `φ_slope = 0`, the gravitational potential `V(q)` vanishes. -/
@[simp] theorem uphillPotential_zero_slope (p : TwistcarParams) (g : ℝ) (q : GenCoord) :
    uphillPotential p g 0 q = 0 := by rw [uphillPotential_eq]; simp

/-- At zero slope angle `φ_slope = 0`, `SatisfiesUphillDyn` reduces to
`SatisfiesConstrainedDyn`. -/
theorem satisfiesUphillDyn_zero_slope (p : TwistcarParams) (g : ℝ) (q : GenCoord)
    (dq ddq : GenVel) (τ : ℝ) (Λ : Fin 2 → ℝ) :
    SatisfiesUphillDyn p g 0 q dq ddq τ Λ ↔ SatisfiesConstrainedDyn p q dq ddq τ Λ := by
  rw [satisfiesUphillDyn_def, satisfiesConstrainedDyn_def, uphillGravityGrad_zero_slope, add_zero]

/-- Instantaneous mechanical energy balance along a constrained uphill trajectory:
`d(T + V)/dt = τ φ̇ - 2 R(q, q̇)` (Section VI-B). -/
theorem energy_balance_uphill (p : TwistcarParams) (g φSlope : ℝ) (q dq ddq : ℝ → GenCoord)
    (τ : ℝ → ℝ) (Λ : ℝ → Fin 2 → ℝ) (t : ℝ) (hq : HasDerivAt q (dq t) t)
    (hdq : HasDerivAt dq (ddq t) t)
    (hdyn : SatisfiesUphillDyn p g φSlope (q t) (dq t) (ddq t) (τ t) (Λ t))
    (hW : (constraintMatrix p (q t)).mulVec (dq t) = 0) :
    HasDerivAt (fun s => kineticEnergy p (q s) (dq s) + uphillPotential p g φSlope (q s))
      (τ t * dq t 3 - 2 * rayleighDissipation p (q t) (dq t)) t := by
  convert (kineticEnergy_hasDerivAt p q dq ddq t hq hdq).add
    (uphillPotential_hasDerivAt p g φSlope q dq t hq) using 1
  rw [satisfiesUphillDyn_def] at hdyn
  have hsum : (massMatrix p (q t)).mulVec (ddq t) + coriolisVector p (q t) (dq t) +
      uphillGravityGrad p g φSlope (q t) =
      genForce (τ t) + (constraintMatrix p (q t))ᵀ.mulVec (Λ t) -
        dissipationVector p (q t) (dq t) := by rw [← hdyn]; abel
  rw [← dotProduct_add, hsum, dotProduct_sub, dotProduct_add,
    constraintForce_workless p (q t) (dq t) (Λ t) hW,
    rayleighDissipation_eq_half_dot p (q t) (dq t)]
  have hgen : dotProduct (dq t) (genForce (τ t)) = τ t * dq t 3 := by
    simp [genForce_def, dotProduct, Fin.sum_univ_four, mul_comm]
  rw [hgen]; ring

/-- When `c = 0`, the uphill total mechanical energy rate `d(T + V)/dt` equals `τ φ̇`. -/
theorem energy_balance_uphill_conservative (p : TwistcarParams) (g φSlope : ℝ)
    (q dq ddq : ℝ → GenCoord) (τ : ℝ → ℝ) (Λ : ℝ → Fin 2 → ℝ) (t : ℝ) (hc : p.c = 0)
    (hq : HasDerivAt q (dq t) t) (hdq : HasDerivAt dq (ddq t) t)
    (hdyn : SatisfiesUphillDyn p g φSlope (q t) (dq t) (ddq t) (τ t) (Λ t))
    (hW : (constraintMatrix p (q t)).mulVec (dq t) = 0) :
    HasDerivAt (fun s => kineticEnergy p (q s) (dq s) + uphillPotential p g φSlope (q s))
      (τ t * dq t 3) t := by
  have h := energy_balance_uphill p g φSlope q dq ddq τ Λ t hq hdq hdyn hW
  have hR : rayleighDissipation p (q t) (dq t) = 0 := by rw [rayleighDissipation_def, hc]; ring
  rwa [hR, mul_zero, sub_zero] at h

/-- The `6 × 1` right-hand side vector for `[q̈_p, τ, Λ]ᵀ` on an uphill slope (Section VI-B). -/
def uphillSimBlockRhs (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) (dq : GenVel)
    (ddqa : ℝ) : Fin 6 → ℝ :=
  let wdot := (Wdot_p p q dq).mulVec (passivePart dq)
  ![-(M_pa p q 0 * ddqa + B_p p q dq 0 + D_p p q dq 0 + uphillGravityGrad p g φSlope q 0),
    -(M_pa p q 1 * ddqa + B_p p q dq 1 + D_p p q dq 1 + uphillGravityGrad p g φSlope q 1),
    -(M_pa p q 2 * ddqa + B_p p q dq 2 + D_p p q dq 2 + uphillGravityGrad p g φSlope q 2),
    -(M_aa p q * ddqa + B_a p q dq + D_a p q dq + uphillGravityGrad p g φSlope q 3),
    -(W_a p q 0 * ddqa + wdot 0 + Wdot_a p q dq 0 * dq 3),
    -(W_a p q 1 * ddqa + wdot 1 + Wdot_a p q dq 1 * dq 3)]

/-- Definitional equation for `uphillSimBlockRhs`. -/
theorem uphillSimBlockRhs_def (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord) (dq : GenVel)
    (ddqa : ℝ) :
    uphillSimBlockRhs p g φSlope q dq ddqa =
      let wdot := (Wdot_p p q dq).mulVec (passivePart dq)
      ![-(M_pa p q 0 * ddqa + B_p p q dq 0 + D_p p q dq 0 + uphillGravityGrad p g φSlope q 0),
        -(M_pa p q 1 * ddqa + B_p p q dq 1 + D_p p q dq 1 + uphillGravityGrad p g φSlope q 1),
        -(M_pa p q 2 * ddqa + B_p p q dq 2 + D_p p q dq 2 + uphillGravityGrad p g φSlope q 2),
        -(M_aa p q * ddqa + B_a p q dq + D_a p q dq + uphillGravityGrad p g φSlope q 3),
        -(W_a p q 0 * ddqa + wdot 0 + Wdot_a p q dq 0 * dq 3),
        -(W_a p q 1 * ddqa + wdot 1 + Wdot_a p q dq 1 * dq 3)] := by
  unfold uphillSimBlockRhs; rfl

/-- At zero slope angle `φ_slope = 0`, `uphillSimBlockRhs` reduces to `simBlockRhs`. -/
@[simp] theorem uphillSimBlockRhs_zero_slope (p : TwistcarParams) (g : ℝ) (q : GenCoord)
    (dq : GenVel) (ddqa : ℝ) :
    uphillSimBlockRhs p g 0 q dq ddqa = simBlockRhs p q dq ddqa := by
  rw [uphillSimBlockRhs_def, simBlockRhs_def, uphillGravityGrad_zero_slope]; simp

/-- Equivalence between the constrained uphill DAE system and the `6 × 6` simulation system
(Section VI-B). -/
theorem uphillSimBlockSystem_iff (p : TwistcarParams) (g φSlope : ℝ) (q : GenCoord)
    (dq : GenVel) (ddqp : PassiveCoord) (ddqa τ : ℝ) (Λ : Fin 2 → ℝ) :
    let ddq : GenVel := ![ddqp 0, ddqp 1, ddqp 2, ddqa]
    (SatisfiesUphillDyn p g φSlope q dq ddq τ Λ ∧ SatisfiesConstraintAcc p q dq ddq) ↔
      (simBlockMatrix p q).mulVec ![ddqp 0, ddqp 1, ddqp 2, τ, Λ 0, Λ 1] =
        uphillSimBlockRhs p g φSlope q dq ddqa := by
  dsimp only
  have hsym := massMatrix_isSymm p q
  have hm30 : massMatrix p q 3 0 = massMatrix p q 0 3 := congrFun (congrFun hsym 3) 0
  have hm31 : massMatrix p q 3 1 = massMatrix p q 1 3 := congrFun (congrFun hsym 3) 1
  have hm32 : massMatrix p q 3 2 = massMatrix p q 2 3 := congrFun (congrFun hsym 3) 2
  rw [satisfiesUphillDyn_def, satisfiesConstraintAcc_def, fin4_eq_iff, fin2_eq_iff, fin6_eq_iff]
  simp only [simBlockMatrix_def, uphillSimBlockRhs_def, M_pp_def, M_pa_def, M_aa_def,
    B_p_def, B_a_def, D_p_def, D_a_def, W_p_def, W_a_def, Wdot_p_def, Wdot_a_def, genForce_def,
    passivePart_0, passivePart_1, passivePart_2, Pi.add_apply, Pi.zero_apply, mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, fin3_castSucc_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, vecCons_four, vecCons_five, hm30, hm31, hm32]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨g0, g1, g2, g3, g4, g5⟩; refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Unique solution of the `6 × 6` uphill constrained simulation system (Section VI-B):
`(simBlockMatrix p q)⁻¹.mulVec (uphillSimBlockRhs p g φSlope q q̇ φ̈)` gives the unique
`[q̈_p, τ, Λ]` satisfying both `SatisfiesUphillDyn` and `SatisfiesConstraintAcc`. -/
theorem uphillSimBlockMatrix_unique_solution (p : TwistcarParams) (g φSlope : ℝ)
    (q : GenCoord) (dq : GenVel) (ddqa : ℝ)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂)
    (hdet : p.l₂ + p.l₁ * cos (q 3) ≠ 0) :
    let sol := (simBlockMatrix p q)⁻¹.mulVec (uphillSimBlockRhs p g φSlope q dq ddqa)
    IsUnit (simBlockMatrix p q).det ∧
    (SatisfiesUphillDyn p g φSlope q dq ![sol 0, sol 1, sol 2, ddqa] (sol 3) ![sol 4, sol 5] ∧
      SatisfiesConstraintAcc p q dq ![sol 0, sol 1, sol 2, ddqa]) ∧
    (∀ (ddqp' : PassiveCoord) (τ' : ℝ) (Λ' : Fin 2 → ℝ),
      SatisfiesUphillDyn p g φSlope q dq ![ddqp' 0, ddqp' 1, ddqp' 2, ddqa] τ' Λ' →
      SatisfiesConstraintAcc p q dq ![ddqp' 0, ddqp' 1, ddqp' 2, ddqa] →
      ddqp' = ![sol 0, sol 1, sol 2] ∧ τ' = sol 3 ∧ Λ' = ![sol 4, sol 5]) := by
  intro sol
  have hunit : IsUnit (simBlockMatrix p q).det :=
    (simBlockMatrix_det_ne_zero p q hv hJ₁ hJ₂ hdet).isUnit
  refine ⟨hunit, ?_, ?_⟩
  · have hpack : ![sol 0, sol 1, sol 2, sol 3, sol 4, sol 5] = sol := by
      ext i; fin_cases i <;> rfl
    have heq : (simBlockMatrix p q).mulVec ![sol 0, sol 1, sol 2, sol 3, sol 4, sol 5] =
        uphillSimBlockRhs p g φSlope q dq ddqa := by
      rw [hpack]; dsimp only [sol]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact (uphillSimBlockSystem_iff p g φSlope q dq
      ![sol 0, sol 1, sol 2] ddqa (sol 3) ![sol 4, sol 5]).mpr heq
  · intro ddqp' τ' Λ' hdyn hacc
    have hmul : (simBlockMatrix p q).mulVec ![ddqp' 0, ddqp' 1, ddqp' 2, τ', Λ' 0, Λ' 1] =
        uphillSimBlockRhs p g φSlope q dq ddqa :=
      (uphillSimBlockSystem_iff p g φSlope q dq ddqp' ddqa τ' Λ').mp ⟨hdyn, hacc⟩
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

/-! ### 3. Experimental Section VI Parameter Admissibility -/

/-- The fitted skid-dissipation nominal robot (`c = 0.095`, `c_⊥ = 4`, Section VI-A) satisfies
`Valid`, `0 < J₁`, and `0 < J₂`, so `skidSimBlockMatrix` is invertible for all `q`. -/
theorem nominalRobotParams_skid_invertible (d : ℝ) (hd : 0 ≤ d) (q : GenCoord) :
    (skidSimBlockMatrix (nominalRobotParams (95 / 1000) d) q).det ≠ 0 := by
  refine skidSimBlockMatrix_det_ne_zero (nominalRobotParams (95 / 1000) d) q ?_ ?_ ?_
  · rw [TwistcarParams.valid_def, nominalRobotParams_def]; norm_num [hd]
  · rw [nominalRobotParams_def]; norm_num
  · rw [nominalRobotParams_def]; norm_num

/-- Intended-domain joint non-vacuity witness for the skid-extended model (Section VI-A) on the
nominal robot (`c = 0.095`, `d = 0.05`, `c_⊥ = 4`) at the steered, skidding state
`q = [0, 0, 0, π / 6]ᵀ`, `q̇ = [1, 1/2, 1, 1]ᵀ`, `φ̈ = 1`. -/
theorem nominalRobotParams_skid_joint_witness :
    let p := nominalRobotParams (95 / 1000) (1 / 20)
    let q : GenCoord := mkGenCoord 0 0 0 (π / 6)
    let dq : GenVel := ![1, 1 / 2, 1, 1]
    let ddqa : ℝ := 1
    p.Valid ∧ 0 < p.J₁ ∧ 0 < p.J₂ ∧ 0 < kineticEnergy p q dq ∧
      0 < rayleighDissipationSkid p 4 q dq ∧ IsUnit (skidSimBlockMatrix p q).det ∧
      ∃ (ddqp : PassiveCoord) (τ : ℝ),
        SatisfiesSkidDyn p 4 q dq ![ddqp 0, ddqp 1, ddqp 2, ddqa] τ := by
  dsimp only
  set p := nominalRobotParams (95 / 1000) (1 / 20)
  set q : GenCoord := mkGenCoord 0 0 0 (π / 6)
  set dq : GenVel := ![1, 1 / 2, 1, 1]
  set ddqa : ℝ := 1
  have hv : p.Valid := by
    rw [TwistcarParams.valid_def]; dsimp only [p]; rw [nominalRobotParams_def]; norm_num
  have hJ₁ : 0 < p.J₁ := by dsimp only [p]; rw [nominalRobotParams_def]; norm_num
  have hJ₂ : 0 < p.J₂ := by dsimp only [p]; rw [nominalRobotParams_def]; norm_num
  have hdq : dq ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [dq, Matrix.cons_val_zero, Pi.zero_apply] at h0
    norm_num at h0
  have hT : 0 < kineticEnergy p q dq := kineticEnergy_pos p q dq hv hJ₁ hJ₂ hdq
  have hR : 0 < rayleighDissipationSkid p 4 q dq := by
    rw [rayleighDissipationSkid_def]
    have hc : p.c = 95 / 1000 := by dsimp only [p]; rw [nominalRobotParams_def]
    have hsR : skidVelRear q dq = 1 / 2 := by
      simp [skidVelRear_def, q, dq]
    rw [hc, hsR]
    have hroll : 0 ≤ (95 / 1000 : ℝ) / 2 *
        (rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 + rollVel3 p q dq ^ 2) := by positivity
    have hfront : 0 ≤ skidVelFront p q dq ^ 2 := sq_nonneg _
    linarith
  obtain ⟨hunit, hsol, _⟩ := skidSimBlockMatrix_unique_solution p 4 q dq ddqa hv hJ₁ hJ₂
  let sol := (skidSimBlockMatrix p q)⁻¹.mulVec (skidSimBlockRhs p 4 q dq ddqa)
  exact ⟨hv, hJ₁, hJ₂, hT, hR, hunit, ⟨![sol 0, sol 1, sol 2], sol 3, hsol⟩⟩

/-- Intended-domain joint non-vacuity witness for the uphill-slope model (Section VI-B, Fig. 11)
on the nominal robot (`c = 0.234`, `d = 0.05`, `m₀ = 0`) with `g = 9.81`, `φ_slope = π / 180` at
the nonholonomic state `q = [0, 0, 0, π / 3]ᵀ`,
`q̇ = [1, 0, (125 √3 / 2 - 14) / 23, 1]ᵀ`, `φ̈ = 1`. -/
theorem nominalRobotParams_uphill_joint_witness :
    let p := nominalRobotParams (234 / 1000) (1 / 20)
    let g : ℝ := 981 / 100
    let φSlope : ℝ := π / 180
    let q : GenCoord := mkGenCoord 0 0 0 (π / 3)
    let dq : GenVel := ![1, 0, (125 * Real.sqrt 3 / 2 - 14) / 23, 1]
    let ddqa : ℝ := 1
    p.Valid ∧ p.m₀ = 0 ∧ 0 < p.J₁ ∧ 0 < p.J₂ ∧ p.l₂ + p.l₁ * cos (q 3) ≠ 0 ∧
      (constraintMatrix p q).mulVec dq = 0 ∧ 0 < kineticEnergy p q dq ∧
      0 < rayleighDissipation p q dq ∧ IsUnit (simBlockMatrix p q).det ∧
      ∃ (ddqp : PassiveCoord) (τ : ℝ) (Λ : Fin 2 → ℝ),
        SatisfiesUphillDyn p g φSlope q dq ![ddqp 0, ddqp 1, ddqp 2, ddqa] τ Λ ∧
        SatisfiesConstraintAcc p q dq ![ddqp 0, ddqp 1, ddqp 2, ddqa] := by
  dsimp only
  set p := nominalRobotParams (234 / 1000) (1 / 20)
  set g : ℝ := 981 / 100
  set φSlope : ℝ := π / 180
  set q : GenCoord := mkGenCoord 0 0 0 (π / 3)
  set dq : GenVel := ![1, 0, (125 * Real.sqrt 3 / 2 - 14) / 23, 1]
  set ddqa : ℝ := 1
  have hv : p.Valid := by
    rw [TwistcarParams.valid_def]; dsimp only [p]; rw [nominalRobotParams_def]; norm_num
  have hm₀ : p.m₀ = 0 := by dsimp only [p]; rw [nominalRobotParams_def]
  have hJ₁ : 0 < p.J₁ := by dsimp only [p]; rw [nominalRobotParams_def]; norm_num
  have hJ₂ : 0 < p.J₂ := by dsimp only [p]; rw [nominalRobotParams_def]; norm_num
  have hdet : p.l₂ + p.l₁ * cos (q 3) ≠ 0 := by
    simp only [p, q, nominalRobotParams_def, mkGenCoord_3, Real.cos_pi_div_three]; norm_num
  have hW : (constraintMatrix p q).mulVec dq = 0 := by
    rw [constraintMatrix_mulVec, fin2_eq_iff]
    refine ⟨?_, ?_⟩
    · simp [skidVelRear_def, q, dq]
    · simp only [skidVelFront_def, p, q, dq, nominalRobotParams_def, mkGenCoord_2, mkGenCoord_3,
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
    have hc : p.c = 234 / 1000 := by dsimp only [p]; rw [nominalRobotParams_def]
    have hd : p.d = 1 / 20 := by dsimp only [p]; rw [nominalRobotParams_def]
    rw [hq2, hdq0, hdq1, hc, hd, cos_zero, sin_zero]
    have h3 : 0 ≤ rollVel3 p q dq ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (1 / 20 : ℝ) ^ 2 * dq 2 ^ 2 := by positivity
    linarith
  obtain ⟨hunit, hsol, _⟩ :=
    uphillSimBlockMatrix_unique_solution p g φSlope q dq ddqa hv hJ₁ hJ₂ hdet
  let sol := (simBlockMatrix p q)⁻¹.mulVec (uphillSimBlockRhs p g φSlope q dq ddqa)
  exact ⟨hv, hm₀, hJ₁, hJ₂, hdet, hW, hT, hR, hunit,
    ⟨![sol 0, sol 1, sol 2], sol 3, ![sol 4, sol 5], hsol⟩⟩

end

end

end Papers.arxiv_2506_19112
