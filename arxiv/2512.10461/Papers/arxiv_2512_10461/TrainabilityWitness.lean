module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun
   Hou, "T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via
   Sampling Kaczmarz-Motzkin Method", arXiv:2512.10461 (v1), https://arxiv.org/abs/2512.10461v1,
   DOI: https://doi.org/10.1609/aaai.v40i17.38459. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10461.TSKMFramework
public import Papers.arxiv_2512_10461.Trainability

import Mathlib.NumberTheory.Real.Irrational

/-!
# Intended-Domain Joint Non-Vacuity Witnesses for T-SKM-Net (`arXiv:2512.10461v1`)

This module constructs concrete, non-degenerate intended-domain witnesses for the main theorems:

1. **Theorem 2 Mixed-Constraint & Orthonormal Nullspace Witness (`witnessEqMatrix`,
   `witnessEqRhs`, `witnessNullBasis`, `witnessIneqMatrix`, `witnessIneqRhs`,
   `witness_isOrthonormalNullspaceBasis`, `witness_tskm_bound`)**: a non-trivial mixed linear
   constraint system in $\mathbb{R}^2$ ($C z = d$, $A z \le b$) with an infeasible initial point
   $y_0 = (3, 4) \notin \mathcal{F}$, a nonempty feasible region $\mathcal{F}$, and an SVD
   orthonormal nullspace basis $N$ (`IsOrthonormalNullspaceBasis`), jointly satisfying all
   hypotheses of Theorem 2 (`tskm_expected_dist_le_sqrt_five_of_orthonormal`).
2. **Theorem 3 Parameterized Trainability Witness (`witnessProfile`, `witnessA`, `witnessB`,
   `witnessWStar`, `witness_regularityConditions`, `witness_mem_polyhedron`,
   `witness_trainability`)**: a non-constant, multi-dimensional parameterized linear inequality
   system $A(x) w \le b(x)$ with $x \in \mathbb{R}^2$, $w \in \mathbb{R}^2$, $A(x) = I_2$,
   $b(x) = (-\phi(x), -\sqrt{2}\,\phi(x))^\top$ where $\phi(x) = 2 + (1 + \|x\|^2)^{-1} \in (2, 3]$,
   and step size $\delta = 1/2$, jointly satisfying Assumptions 1–5 (`RegularityConditions`) and
   Theorem 3 (`skm_trainability_with_bound`).

## Main declarations

- `Papers.arxiv_2512_10461.witness_isOrthonormalNullspaceBasis`: joint inhabitation of
  `IsOrthonormalNullspaceBasis` (and `IsNullspaceBasis`).
- `Papers.arxiv_2512_10461.witness_tskm_bound`: direct instantiation of Theorem 2
  (`tskm_expected_dist_le_sqrt_five_of_orthonormal`).
- `Papers.arxiv_2512_10461.witnessProfile`: smooth globally bounded scalar profile $\phi(x)$.
- `Papers.arxiv_2512_10461.witnessA`, `Papers.arxiv_2512_10461.witnessB`,
  `Papers.arxiv_2512_10461.witnessWStar`: parameterized constraint system and common feasible
  point.
- `Papers.arxiv_2512_10461.witness_regularityConditions`: simultaneous inhabitation of
  `RegularityConditions`.
- `Papers.arxiv_2512_10461.witness_mem_polyhedron`: uniform feasibility of `witnessWStar`.
- `Papers.arxiv_2512_10461.witness_trainability`: direct instantiation of Theorem 3
  (`skm_trainability_with_bound`) on `(witnessA, witnessB, 1 / 2)`.

## Source correspondence

- `paper.tex`:
  - Section 4.1–4.3, Algorithm 1 and Theorem 2.
  - Section 4.3, Assumption 1 and Theorem 3.
- `appendix/appendix.tex`:
  - Appendix A.1.2, Theorem 2.
  - Appendix A.2.1, Assumptions 1–5 (`\label{assump:nondeg}`–`\label{assump:tie}`), Lemma 1, and
    Theorem 3.

## Formalization Notes

See `README.md#formalization-notes`. The Theorem 3 witness satisfies both literal Assumption 5
and its measure-zero locus repair (`HasNonDegenerateTieEvents`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Papers.arxiv_2512_10461

namespace Papers.arxiv_2512_10461

section TSKMWitness

/-- Equality constraint matrix $C = \begin{pmatrix} 1 & 0 \end{pmatrix}$ selecting $z_0 = 1$. -/
def witnessEqMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0

/-- Equality right-hand side $d = (1)^\top \in \mathbb{R}^1$. -/
noncomputable def witnessEqRhs : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- SVD orthonormal nullspace basis matrix $N = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ of $C$. -/
def witnessNullBasis : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0

/-- Inequality constraint matrix $A = \begin{pmatrix} 0 & 1 \end{pmatrix}$ requiring
$z_1 \le 2$. -/
def witnessIneqMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 1 then (1 : ℝ) else 0

/-- Inequality right-hand side $b = (2)^\top \in \mathbb{R}^1$. -/
noncomputable def witnessIneqRhs : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![2]

/-- Infeasible initial point $y_0 = (3, 4) \notin \mathcal{F}$. -/
noncomputable def witnessInitPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3, 4]

/-- Feasible point $z^* = (1, 0) \in \mathcal{F}$. -/
noncomputable def witnessFeasiblePoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- `witnessNullBasis` is an SVD orthonormal nullspace basis of `witnessEqMatrix`. -/
theorem witness_isOrthonormalNullspaceBasis :
    IsOrthonormalNullspaceBasis witnessEqMatrix witnessNullBasis where
  mul_eq_zero := by
    ext i k
    fin_cases i
    fin_cases k
    simp [witnessEqMatrix, witnessNullBasis, Matrix.mul_apply]
  ker_subset_range := by
    intro z hz
    refine ⟨fun _ ↦ z 1, ?_⟩
    ext i
    fin_cases i
    · have h0 : (witnessEqMatrix *ᵥ z) 0 = 0 := congrFun hz 0
      have hz0 : z 0 = 0 := by
        simpa [witnessEqMatrix, Matrix.mulVec, dotProduct] using h0
      simp [witnessNullBasis, Matrix.mulVec, dotProduct, hz0]
    · simp [witnessNullBasis, Matrix.mulVec, dotProduct]
  mulVec_injective := by
    intro w₁ w₂ h
    ext k
    fin_cases k
    simpa [witnessNullBasis, Matrix.mulVec, dotProduct] using congrFun h 1
  transpose_mul_self := by
    intro _
    ext i k
    fin_cases i
    fin_cases k
    simp [witnessNullBasis, Matrix.mul_apply]

/-- The mixed feasible region $\mathcal{F} = \{(1, z_1) : z_1 \le 2\}$ is nonempty. -/
theorem witness_feasibleRegion_nonempty :
    (feasibleRegion witnessIneqMatrix witnessIneqRhs witnessEqMatrix witnessEqRhs).Nonempty := by
  refine ⟨witnessFeasiblePoint, ?_, ?_⟩
  · intro i
    fin_cases i
    simp [inner_rowVec_eq_mulVec, witnessIneqMatrix, witnessIneqRhs, witnessFeasiblePoint,
      Matrix.mulVec, dotProduct]
  · intro i
    fin_cases i
    simp [inner_rowVec_eq_mulVec, witnessEqMatrix, witnessEqRhs, witnessFeasiblePoint,
      Matrix.mulVec, dotProduct]

/-- Joint non-vacuity check: Theorem 2 (`tskm_expected_dist_le_sqrt_five_of_orthonormal`) holds
directly on `(witnessIneqMatrix, witnessIneqRhs, witnessEqMatrix, witnessEqRhs, witnessNullBasis)`
at the infeasible initial point `witnessInitPoint`. -/
theorem witness_tskm_bound {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    (sample : Ω → ℕ → Finset (Fin 1)) (k : ℕ) :
    ∑ ω, P ω *
        dist (tskmIter witnessIneqMatrix witnessIneqRhs witnessEqMatrix witnessEqRhs
          witnessNullBasis 1 witnessInitPoint (sample ω) k) witnessInitPoint ≤
      Real.sqrt 5 *
        dist witnessInitPoint (Metric.nearestPointProj
          (feasibleRegion witnessIneqMatrix witnessIneqRhs witnessEqMatrix witnessEqRhs)
          witnessInitPoint) :=
  tskm_expected_dist_le_sqrt_five_of_orthonormal P hP_nonneg hP_sum
    witness_isOrthonormalNullspaceBasis witness_feasibleRegion_nonempty
    zero_lt_one one_lt_two witnessInitPoint sample k

end TSKMWitness

section IntendedDomainWitness

/-- Smooth, globally bounded positive scalar profile $\phi(x) = 2 + (1 + \|x\|^2)^{-1} \in (2, 3]$
on $\mathbb{R}^2$. -/
noncomputable def witnessProfile (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 + (1 + ‖x‖ ^ 2)⁻¹

/-- Constant non-degenerate $2 \times 2$ inequality matrix $A(x) = I_2$. -/
def witnessA (_x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  1

/-- Non-constant $x$-dependent right-hand side $b(x) = (-\phi(x), -\sqrt{2}\,\phi(x))^\top$ with
irrational ratio guaranteeing non-degeneracy of all tie events for all $k \in \mathbb{N}$. -/
noncomputable def witnessB (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-witnessProfile x, -Real.sqrt 2 * witnessProfile x]

/-- Universal feasible point $w^* = (-3, -5)$ lying in $\mathcal{C}(x) = \{w : A(x) w \le b(x)\}$
for every $x \in \mathbb{R}^2$. -/
noncomputable def witnessWStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-3, -5]

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem witnessProfile_gt_two (x : EuclideanSpace ℝ (Fin 2)) : 2 < witnessProfile x := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  simp only [witnessProfile]
  linarith [inv_pos.mpr hpos]

private theorem witnessProfile_le_three (x : EuclideanSpace ℝ (Fin 2)) : witnessProfile x ≤ 3 := by
  have hge : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hinv : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
  simp only [witnessProfile]
  linarith

private theorem hasFDerivAt_witnessProfile (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessProfile ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x ∧
      ‖(-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)‖ ≤ 1 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hne : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hinv_raw : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖ ^ 2)⁻¹)
      ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x := by
    refine ((hasFDerivAt_inv hne).comp x h1).congr_fderiv ?_
    ext1 v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    exact mul_comm _ _
  have hprof : HasFDerivAt witnessProfile
      ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
    hinv_raw.const_add 2
  have hnorm : ‖(-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply]
    have hinner : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    have h2x : 2 * ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
      have hsq : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg (‖x‖ - 1)
      have hle1 : 2 * ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith
      have hge1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      nlinarith
    have hval : ‖(-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℕ) • innerSL ℝ x v)‖ =
        ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * (2 * |⟪x, v⟫|) := by
      rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ 2),
        abs_mul, abs_of_pos two_pos]
    calc ‖(-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℕ) • innerSL ℝ x v)‖
        = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * (2 * |⟪x, v⟫|) := hval
      _ ≤ ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * (2 * (‖x‖ * ‖v‖)) := by gcongr
      _ = (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          exact (div_le_one (by positivity)).mpr h2x
      _ = ‖v‖ := one_mul _
  exact ⟨hprof, hnorm⟩

private theorem witness_rowVec_norm (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rowVec (witnessA x) i‖ = 1 := by
  have hsq : ‖rowVec (witnessA x) i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, rowVec_apply, witnessA, Real.norm_eq_abs, sq_abs]
    rcases fin2_cases i with rfl | rfl <;>
      simp [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hge0 : 0 ≤ ‖rowVec (witnessA x) i‖ := norm_nonneg _
  nlinarith [sq_eq_one_iff.mp hsq]

private theorem witnessA_mulVec (x w : EuclideanSpace ℝ (Fin 2)) :
    (witnessA x *ᵥ w.ofLp) 0 = w.ofLp 0 ∧ (witnessA x *ᵥ w.ofLp) 1 = w.ofLp 1 := by
  simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem witnessB_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (witnessB x).ofLp 0 = -witnessProfile x ∧
      (witnessB x).ofLp 1 = -Real.sqrt 2 * witnessProfile x := by
  simp [witnessB]

private theorem witness_iter_formula (ω : ℕ → Finset (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : ℕ, ∃ k₀ k₁ : ℕ,
      (paramSkmIter witnessA witnessB (1 / 2) ω k x).ofLp 0 =
        (1 - (1 / 2 : ℝ) ^ k₀) * (-witnessProfile x) ∧
      (paramSkmIter witnessA witnessB (1 / 2) ω k x).ofLp 1 =
        (1 - (1 / 2 : ℝ) ^ k₁) * (-Real.sqrt 2 * witnessProfile x) := by
  intro k
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨k₀, k₁, hk₀, hk₁⟩ := ih
    rw [paramSkmIter_succ, skmStep_def]
    split_ifs with hSk
    · set w := paramSkmIter witnessA witnessB (1 / 2) ω k x
      set iStar := argmaxResidual (witnessA x) (witnessB x) (ω k) hSk w
      have hmul := witnessA_mulVec x w
      have hB := witnessB_apply x
      have hr0 : constraintResidual (witnessA x) (witnessB x) w 0 =
          (1 / 2 : ℝ) ^ k₀ * witnessProfile x := by
        rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hk₀]
        ring
      have hr1 : constraintResidual (witnessA x) (witnessB x) w 1 =
          (1 / 2 : ℝ) ^ k₁ * (Real.sqrt 2 * witnessProfile x) := by
        rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2, hk₁]
        ring
      rcases fin2_cases iStar with hi | hi
      · refine ⟨k₀ + 1, k₁, ?_, ?_⟩
        · have hviol : constraintViolation (witnessA x) (witnessB x) w 0 =
              (1 / 2 : ℝ) ^ k₀ * witnessProfile x := by
            have hprof_pos : 0 < witnessProfile x := by linarith [witnessProfile_gt_two x]
            rw [constraintViolation_def, hr0, posPart_of_nonneg (by positivity)]
          rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, hviol, witness_rowVec_norm, witnessA, Matrix.one_apply_eq,
            hk₀]
          norm_num
          rw [pow_succ]
          ring
        · rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, witnessA, Matrix.one_apply_ne (by decide), hk₁]
          ring
      · refine ⟨k₀, k₁ + 1, ?_, ?_⟩
        · rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, witnessA, Matrix.one_apply_ne (by decide), hk₀]
          ring
        · have hviol : constraintViolation (witnessA x) (witnessB x) w 1 =
              (1 / 2 : ℝ) ^ k₁ * (Real.sqrt 2 * witnessProfile x) := by
            have hprof_pos : 0 < witnessProfile x := by linarith [witnessProfile_gt_two x]
            have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
            rw [constraintViolation_def, hr1, posPart_of_nonneg (by positivity)]
          rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, hviol, witness_rowVec_norm, witnessA, Matrix.one_apply_eq,
            hk₁]
          norm_num
          rw [pow_succ]
          ring
    · exact ⟨k₀, k₁, hk₀, hk₁⟩

private theorem witness_residual_pos (ω : ℕ → Finset (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    0 < constraintResidual (witnessA x) (witnessB x)
      (paramSkmIter witnessA witnessB (1 / 2) ω k x) i := by
  obtain ⟨k₀, k₁, hk₀, hk₁⟩ := witness_iter_formula ω x k
  have hprof_pos : 0 < witnessProfile x := by linarith [witnessProfile_gt_two x]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul := witnessA_mulVec x (paramSkmIter witnessA witnessB (1 / 2) ω k x)
  have hB := witnessB_apply x
  rcases fin2_cases i with rfl | rfl
  · rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hk₀]
    have : (1 - (1 / 2 : ℝ) ^ k₀) * -witnessProfile x - -witnessProfile x =
        (1 / 2 : ℝ) ^ k₀ * witnessProfile x := by ring
    linarith [show 0 < (1 / 2 : ℝ) ^ k₀ * witnessProfile x by positivity]
  · rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2, hk₁]
    have : (1 - (1 / 2 : ℝ) ^ k₁) * (-Real.sqrt 2 * witnessProfile x) -
        (-Real.sqrt 2 * witnessProfile x) =
        (1 / 2 : ℝ) ^ k₁ * (Real.sqrt 2 * witnessProfile x) := by ring
    linarith [show 0 < (1 / 2 : ℝ) ^ k₁ * (Real.sqrt 2 * witnessProfile x) by positivity]

private theorem witness_residual_ne (ω : ℕ → Finset (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) {i j : Fin 2} (hij : i ≠ j) :
    constraintResidual (witnessA x) (witnessB x)
        (paramSkmIter witnessA witnessB (1 / 2) ω k x) i ≠
      constraintResidual (witnessA x) (witnessB x)
        (paramSkmIter witnessA witnessB (1 / 2) ω k x) j := by
  obtain ⟨k₀, k₁, hk₀, hk₁⟩ := witness_iter_formula ω x k
  have hprof_ne : witnessProfile x ≠ 0 := by linarith [witnessProfile_gt_two x]
  have hmul := witnessA_mulVec x (paramSkmIter witnessA witnessB (1 / 2) ω k x)
  have hB := witnessB_apply x
  have hr0 : constraintResidual (witnessA x) (witnessB x)
      (paramSkmIter witnessA witnessB (1 / 2) ω k x) 0 =
      (1 / 2 : ℝ) ^ k₀ * witnessProfile x := by
    rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hk₀]
    ring
  have hr1 : constraintResidual (witnessA x) (witnessB x)
      (paramSkmIter witnessA witnessB (1 / 2) ω k x) 1 =
      (1 / 2 : ℝ) ^ k₁ * (Real.sqrt 2 * witnessProfile x) := by
    rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2, hk₁]
    ring
  have hneq : (1 / 2 : ℝ) ^ k₀ * witnessProfile x ≠
      (1 / 2 : ℝ) ^ k₁ * (Real.sqrt 2 * witnessProfile x) := by
    intro heq
    have hpow : (1 / 2 : ℝ) ^ k₀ = (1 / 2 : ℝ) ^ k₁ * Real.sqrt 2 := by
      apply mul_right_cancel₀ hprof_ne
      linarith
    have hrat : Real.sqrt 2 = ((2 : ℚ) ^ k₁ / (2 : ℚ) ^ k₀ : ℝ) := by
      have h2k0 : (2 : ℝ) ^ k₀ ≠ 0 := pow_ne_zero k₀ two_ne_zero
      have h2k1 : (2 : ℝ) ^ k₁ ≠ 0 := pow_ne_zero k₁ two_ne_zero
      simp only [one_div, inv_pow] at hpow
      push_cast
      field_simp [h2k0, h2k1]
      field_simp [h2k0, h2k1] at hpow
      linarith
    exact irrational_sqrt_two ⟨((2 : ℚ) ^ k₁ / (2 : ℚ) ^ k₀), by exact_mod_cast hrat.symm⟩
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · exact (hij rfl).elim
  · rw [hr0, hr1]; exact hneq
  · rw [hr0, hr1]; exact hneq.symm
  · exact (hij rfl).elim

/-- The concrete witness `(witnessA, witnessB, 1 / 2)` satisfies all five regularity conditions
(Assumptions 1–5) simultaneously with `c = 1`, `L_A = 1`, `L_b = 2`, `M = 10`. -/
theorem witness_regularityConditions :
    RegularityConditions witnessA witnessB (1 / 2) 1 1 2 10 where
  nondeg :=
    { c_pos := one_pos
      norm_rowVec_ge := fun i x ↦ (witness_rowVec_norm i x).ge }
  diff :=
    { L_A_pos := one_pos
      L_b_pos := two_pos
      differentiableAt_A := fun _ ↦ differentiableAt_const _
      norm_fderiv_A_le := fun x ↦ by
        have hf : HasFDerivAt witnessA (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
            x := hasFDerivAt_const (1 : Matrix (Fin 2) (Fin 2) ℝ) x
        rw [hf.fderiv, norm_zero]
        exact zero_le_one
      differentiableAt_b := fun x ↦ by
        have hprof := (hasFDerivAt_witnessProfile x).1
        have hb0 : HasFDerivAt (fun y ↦ -witnessProfile y) _ x := hprof.neg
        have hb1 : HasFDerivAt (fun y ↦ -Real.sqrt 2 * witnessProfile y) _ x :=
          hprof.const_mul (-Real.sqrt 2)
        rw [differentiableAt_euclidean]
        intro i
        rcases fin2_cases i with rfl | rfl
        · exact hb0.differentiableAt
        · exact hb1.differentiableAt
      norm_fderiv_b_le := fun x ↦ by
        obtain ⟨hprof, hnorm_prof⟩ := hasFDerivAt_witnessProfile x
        set g' := (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)
        have h0 : HasFDerivAt (fun y ↦ -witnessProfile y) (-g') x := hprof.neg
        have h1 : HasFDerivAt (fun y ↦ -Real.sqrt 2 * witnessProfile y)
            ((-Real.sqrt 2) • g') x := hprof.const_mul (-Real.sqrt 2)
        let b' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.pi ![-g', (-Real.sqrt 2) • g'])
        have hb_fderiv : HasFDerivAt witnessB b' x := by
          have hpi : HasFDerivAt (fun y ↦ ![-witnessProfile y, -Real.sqrt 2 * witnessProfile y])
              (ContinuousLinearMap.pi ![-g', (-Real.sqrt 2) • g']) x := by
            rw [hasFDerivAt_pi]
            intro i
            rcases fin2_cases i with rfl | rfl
            · simpa using h0
            · simpa using h1
          exact ((PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp x hpi
        rw [hb_fderiv.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
        have hsq : ‖b' v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
          have hbv : b' v = WithLp.toLp 2 ![-g' v, (-Real.sqrt 2) • g' v] := by
            ext i
            rcases fin2_cases i with rfl | rfl <;> simp [b']
          rw [hbv, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, neg_sq, smul_eq_mul, mul_pow, Real.sq_sqrt zero_le_two]
          have hgv : (g' v) ^ 2 ≤ ‖v‖ ^ 2 := by
            have h1 : |g' v| ≤ ‖g'‖ * ‖v‖ := g'.le_opNorm v
            have h2 : ‖g'‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_prof (norm_nonneg v)
            rw [one_mul] at h2
            nlinarith [abs_nonneg (g' v), sq_abs (g' v)]
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq }
  bound :=
    { M_pos := by norm_num
      norm_A_le := fun x ↦ by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        simp only [witnessA, Fin.sum_univ_two, Real.rpow_two, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
        norm_num
      norm_b_le := fun x ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [witnessB, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow,
          Real.sq_sqrt zero_le_two]
        have hprof_sq : witnessProfile x ^ 2 ≤ 9 := by
          have hlo := witnessProfile_gt_two x
          have hhi := witnessProfile_le_three x
          nlinarith
        linarith }
  step :=
    { delta_pos := by norm_num
      delta_lt_two := by norm_num }
  tie :=
    { not_identically_zero_tie := fun ω k i j hij U _ hU ↦ by
        obtain ⟨x, hx⟩ := hU
        exact ⟨x, hx, witness_residual_ne ω k x hij⟩
      not_identically_zero_boundary := fun ω k i U _ hU ↦ by
        obtain ⟨x, hx⟩ := hU
        exact ⟨x, hx, (witness_residual_pos ω k x i).ne'⟩
      volume_tie_locus_eq_zero := fun ω k i j hij ↦ by
        have hempty : {x : EuclideanSpace ℝ (Fin 2) |
            constraintResidual (witnessA x) (witnessB x)
                (paramSkmIter witnessA witnessB (1 / 2) ω k x) i =
              constraintResidual (witnessA x) (witnessB x)
                (paramSkmIter witnessA witnessB (1 / 2) ω k x) j} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x ↦ witness_residual_ne ω k x hij
        rw [hempty, measure_empty]
      volume_boundary_locus_eq_zero := fun ω k i ↦ by
        have hempty : {x : EuclideanSpace ℝ (Fin 2) |
            constraintResidual (witnessA x) (witnessB x)
              (paramSkmIter witnessA witnessB (1 / 2) ω k x) i = 0} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x ↦ (witness_residual_pos ω k x i).ne'
        rw [hempty, measure_empty] }

/-- Every system $A(x) w \le b(x)$ of the concrete witness is feasible at `witnessWStar`
simultaneously across all $x \in \mathbb{R}^2$. -/
theorem witness_mem_polyhedron (x : EuclideanSpace ℝ (Fin 2)) :
    witnessWStar ∈ polyhedron (witnessA x) (witnessB x) := by
  intro i
  rw [inner_rowVec_eq_mulVec]
  have hmul := witnessA_mulVec x witnessWStar
  have hB := witnessB_apply x
  have hw0 : witnessWStar.ofLp 0 = -3 := rfl
  have hw1 : witnessWStar.ofLp 1 = -5 := rfl
  have hle : witnessProfile x ≤ 3 := witnessProfile_le_three x
  have hsqrt : Real.sqrt 2 ≤ 5 / 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rcases fin2_cases i with rfl | rfl
  · rw [hmul.1, hB.1, hw0]; linarith
  · rw [hmul.2, hB.2, hw1]
    have hpos : 0 < witnessProfile x := by linarith [witnessProfile_gt_two x]
    nlinarith

/-- Joint non-vacuity check: Theorem 3 (`skm_trainability_with_bound`) holds directly on the
concrete multi-dimensional witness `(witnessA, witnessB, 1 / 2)` with uniform Lemma 1 bound
$B = 2 \|w^*\|$. -/
theorem witness_trainability
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sample : Ω → ℕ → Finset (Fin 2)) (K : ℕ) :
    let B := 2 * ‖witnessWStar‖
    let C := gradStepConst (1 / 2) 1 10 B 1 2
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      DifferentiableAt ℝ
          (fun x' ↦ ∫ ω, paramSkmIter witnessA witnessB (1 / 2) (sample ω) K x' ∂μ) x ∧
      (∫ ω, ‖fderiv ℝ (paramSkmIter witnessA witnessB (1 / 2) (sample ω) K) x‖ ^ 2 ∂μ ≤
        (↑K * C) ^ 2) ∧
      (∫ ω, fderiv ℝ (paramSkmIter witnessA witnessB (1 / 2) (sample ω) K) x ∂μ =
        fderiv ℝ (fun x' ↦ ∫ ω, paramSkmIter witnessA witnessB (1 / 2) (sample ω) K x' ∂μ) x) := by
  intro B C
  have hB : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ω : Ω, ∀ j < K,
      ‖paramSkmIter witnessA witnessB (1 / 2) (sample ω) j x‖ ≤ B := fun x ω j _ ↦
    norm_paramSkmIter_le_two_mul_of_mem_polyhedron witnessA witnessB (by norm_num) (by norm_num)
      (sample ω) j x (witness_mem_polyhedron x)
  filter_upwards [skm_trainability_with_bound μ witness_regularityConditions sample K hB] with x hx
  exact ⟨hx.1, hx.2.2.1, hx.2.2.2.2⟩

end IntendedDomainWitness

end Papers.arxiv_2512_10461
