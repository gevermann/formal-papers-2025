module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao,
   "Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and
   Log-Concavity", arXiv:2510.23332, https://arxiv.org/abs/2510.23332. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23332.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quadratic Form Representation and Positive Definiteness of $H_N$

This module formalizes Section 3.1 (and `Prop:quadratic`) of `arXiv:2510.23332v1`:

* **Proposition 3.1 (`Prop:quadratic`)**: exact quadratic form identity
  `truncatedReturn A B K P γ N x w = quadReturnForm A B K P γ N x (stackVec w)` and the
  corresponding equality in distribution.
* **Lemma 3.1 (`Lem:AhatK`)**: congruence identity
  $\gamma^{-1}(I - P^{-1/2} Q_K P^{-1/2}) = \hat{A}_K^\top \hat{A}_K$ and norm formula
  $\|\hat{A}_K\| = \bar{\lambda}$.
* **Theorem 3.1 (`The:posdef`)**: positive definiteness of $H_N$ under Assumption `\ref{Ass:phi}`,
  the literal eigenvalue upper bound $\max_i \gamma^i \|P\| (1 + \phi_i)$, a `Fin 2` counterexample
  to the literal lower bound $\min_i \gamma^i \|P\| (1 - \phi_i)$, and the repaired lower bound
  $\min_i \gamma^i \lambda_{\min}(P) (1 - \phi_i)$.

## Formalization Notes

* `Sec/main-results.tex:71` (`The:posdef` (ii)): the literal lower bound
  $\min_i \gamma^i \|P\| (1 - \phi_i)$ fails whenever $\|P\| > \lambda_{\min}(P)$ (`N = 2, n = 2`
  counterexample `the_posdef_lower_bound_disproof`, sharp repair `le_eigenvalues_blockH`).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_23332

section QuadraticForm

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- **Proposition 3.1 (`Prop:quadratic`, pointwise)**: for symmetric `P`, the truncated random
return $G_N^K(x)$ equals $S(Z) = Z^\top H_N Z + 2 L_N^\top Z + c$ for `Z = stackVec w`. -/
theorem truncatedReturn_eq_quadReturnForm (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) (γ : ℝ) (N : ℕ)
    (x : n → ℝ) (w : Fin N → n → ℝ) :
    truncatedReturn A B K P γ N x w = quadReturnForm A B K P γ N x (stackVec w) := by
  let A_K := closedLoopMat A B K
  let quadBlk : Fin N → Fin N → ℝ := fun i j ↦
    w i ⬝ᵥ (blockHBlock A B K P γ i j *ᵥ w j)
  have hQ_eq :
      stackVec w ⬝ᵥ (blockH A B K P γ N *ᵥ stackVec w) = ∑ i : Fin N, ∑ j : Fin N, quadBlk i j := by
    simp only [dotProduct, mulVec, blockH_apply, stackVec_apply, Fintype.sum_sigma,
      Finset.mul_sum, quadBlk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, quadBlk i j =
      (∑ i : Fin N, quadBlk i i) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ i < t), quadBlk i j) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ t < i), quadBlk i j) := by
    have hrow (i : Fin N) :
        (∑ j : Fin N, quadBlk i j) =
          quadBlk i i +
          (∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ i < t), quadBlk i j) +
          (∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ t < i), quadBlk i j) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)) (· = i)]
      have h1 : (Finset.univ.filter (fun t : Fin N ↦ t = i)) = {i} := by
        ext j; simp
      have h2 : (Finset.univ.filter (fun t : Fin N ↦ ¬ t = i)) =
          Finset.univ.filter (fun t : Fin N ↦ i < t) ∪
            Finset.univ.filter (fun t : Fin N ↦ t < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt.trans or_comm
      have hd3 : Disjoint (Finset.univ.filter (fun t : Fin N ↦ i < t))
          (Finset.univ.filter (fun t : Fin N ↦ t < i)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact (hj1.trans hj2).false
      rw [h1, h2, Finset.sum_singleton, Finset.sum_union hd3, add_assoc]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin N, quadBlk i i) =
      ∑ k : Fin N, γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ w k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [quadBlk, blockHBlock_diag, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsymm_off (i j : Fin N) (hij : i < j) : quadBlk i j = quadBlk j i := by
    dsimp [quadBlk]
    rw [blockHBlock_of_lt A B K P γ hij, blockHBlock_of_gt A B K P γ hij]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
    nth_rewrite 1 [← hP.eq]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
  have hupper_eq_lower :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ i < t), quadBlk i j) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ t < i), quadBlk i j) := by
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun t : Fin N ↦ i < t), quadBlk i j)
        = ∑ i : Fin N, ∑ j : Fin N, if i < j then quadBlk i j else 0 := by
            simp [Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ i : Fin N, if i < j then quadBlk i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i : Fin N, if i < j then quadBlk j i else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with h
            · exact hsymm_off i j h
            · rfl
      _ = ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (fun t : Fin N ↦ t < j), quadBlk j i := by
            simp [Finset.sum_filter]
  have hlower :
      (∑ k : Fin N, ∑ τ ∈ Finset.univ.filter (fun t : Fin N ↦ t < k), quadBlk k τ) =
      ∑ k : Fin N, γ ^ (k.1 + 1) *
        (w k ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter (fun t : Fin N ↦ t.1 < k.1) Finset.univ,
          A_K ^ (k.1 - τ.1) *ᵥ w τ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hflt : Finset.univ.filter (fun t : Fin N ↦ t < k) =
        Finset.filter (fun t : Fin N ↦ t.1 < k.1) Finset.univ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hflt, Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ' : τ < k := (Finset.mem_filter.mp hτ).2
    dsimp [quadBlk]
    rw [blockHBlock_of_gt A B K P γ hτ', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_mulVec]
  have hL_eq : 2 * (linearCoeff A B K P γ N x ⬝ᵥ stackVec w) =
      2 * ∑ k : Fin N, γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ (A_K ^ (k.1 + 1) *ᵥ x))) := by
    congr 1
    simp only [dotProduct, Fintype.sum_sigma, linearCoeff_apply, stackVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [A_K]
    ring
  rw [truncatedReturn_def, quadReturnForm_def, constCoeff_def, hQ_eq, hsplit, hdiag,
    hupper_eq_lower, hlower, hL_eq]
  ring

/-- `quadReturnForm` is continuous in `z`. -/
theorem continuous_quadReturnForm (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    Continuous (quadReturnForm A B K P γ N x) := by
  change Continuous fun z ↦ quadReturnForm A B K P γ N x z
  simp_rw [quadReturnForm_def, dotProduct, mulVec]
  fun_prop

/-- `quadReturnForm` is measurable in `z`. -/
theorem measurable_quadReturnForm (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    Measurable (quadReturnForm A B K P γ N x) :=
  (continuous_quadReturnForm A B K P γ N x).measurable

/-- `truncatedReturn` is measurable in `w`. -/
theorem measurable_truncatedReturn (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    Measurable (truncatedReturn A B K P γ N x) := by
  change Measurable fun w ↦ truncatedReturn A B K P γ N x w
  simp_rw [truncatedReturn_def, dotProduct, mulVec]
  fun_prop

omit [Fintype n] [DecidableEq n] [Fintype p] in
/-- `stackVec` is measurable. -/
theorem measurable_stackVec {N : ℕ} :
    Measurable (stackVec (n := n) (N := N)) := by
  change Measurable fun w : Fin N → n → ℝ ↦ stackVec w
  simp_rw [stackVec_def]
  rw [measurable_pi_iff]
  intro ⟨i, u⟩
  exact (measurable_pi_apply u).comp (measurable_pi_apply i)

/-- **Proposition 3.1 (`Prop:quadratic`, distribution)**: for any probability/measure `μ` on
noise sequences `w : Fin N → n → ℝ` and symmetric `P`, the pushforward law of
`truncatedReturn ... x` under `μ` equals the pushforward law of `quadReturnForm ... x` under
`μ.map stackVec`. -/
theorem map_truncatedReturn_eq_map_quadReturnForm (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) (γ : ℝ) (N : ℕ)
    (x : n → ℝ) (μ : Measure (Fin N → n → ℝ)) :
    μ.map (truncatedReturn A B K P γ N x) =
      (μ.map stackVec).map (quadReturnForm A B K P γ N x) := by
  rw [Measure.map_map (measurable_quadReturnForm A B K P γ N x) measurable_stackVec]
  refine congrArg (fun f ↦ μ.map f) ?_
  ext w
  exact truncatedReturn_eq_quadReturnForm A B K hP γ N x w

end QuadraticForm

section CfcSqrtHelpers

private lemma isSymm_cfcSqrt_inv {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (_hP : P.PosSemidef) : ((CFC.sqrt P)⁻¹).IsSymm := by
  have hs : (CFC.sqrt P).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.isSymm
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hs.eq]

/-- Squared Euclidean operator norm of the square root of a positive-definite matrix equals
`‖P‖`. -/
theorem l2_opNorm_cfcSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) : ‖CFC.sqrt P‖ ^ 2 = ‖P‖ := by
  have hs : (CFC.sqrt P).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have h1 : (CFC.sqrt P)ᴴ * CFC.sqrt P = P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs.eq,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have h2 := CStarRing.norm_star_mul_self (x := CFC.sqrt P)
  rw [Matrix.star_eq_conjTranspose, h1, ← sq] at h2
  exact h2.symm

private lemma cfcSqrt_mul_cfcSqrt_inv {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) : CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma cfcSqrt_inv_mul_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

end CfcSqrtHelpers

section LemmaAhatK

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- **Lemma 3.1 (`Lem:AhatK`, Part (i))**: for $P \succ 0$ solving the discounted Lyapunov equation
`\eqref{Eq:Lyapunov}` with $\gamma \ne 0$,
$\frac{1}{\gamma}(I - P^{-1/2} Q_K P^{-1/2}) = \hat{A}_K^\top \hat{A}_K$. -/
theorem scaledClosedLoopMat_transpose_mul_self (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hP : P.PosDef) (hsol : IsLyapunovSol A B K Q R γ P) (hγ : γ ≠ 0) :
    γ⁻¹ • (1 - (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹) =
      (scaledClosedLoopMat A B K P)ᵀ * scaledClosedLoopMat A B K P := by
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hir := cfcSqrt_inv_mul_cfcSqrt hP
  have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have hisymm : ((CFC.sqrt P)⁻¹)ᵀ = (CFC.sqrt P)⁻¹ := isSymm_cfcSqrt_inv hP.posSemidef
  have hconjP : (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹ = 1 := by
    calc (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹
        = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
            nth_rewrite 2 [← hsq]; rfl
      _ = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hir, cfcSqrt_mul_cfcSqrt_inv hP, Matrix.mul_one]
  have hPeq : P = closedLoopCost Q R K + γ • ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K) :=
    isLyapunovSol_iff.mp hsol
  have hstep : 1 - (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹ =
      γ • ((scaledClosedLoopMat A B K P)ᵀ * scaledClosedLoopMat A B K P) := by
    have hconjAK : (CFC.sqrt P)⁻¹ * ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K) *
        (CFC.sqrt P)⁻¹ = (scaledClosedLoopMat A B K P)ᵀ * scaledClosedLoopMat A B K P := by
      rw [scaledClosedLoopMat_def, Matrix.transpose_mul, Matrix.transpose_mul, hsymm, hisymm]
      nth_rewrite 2 [← hsq]
      simp only [Matrix.mul_assoc]
    calc 1 - (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹
        = (CFC.sqrt P)⁻¹ * (closedLoopCost Q R K +
            γ • ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K)) * (CFC.sqrt P)⁻¹ -
            (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹ := by
          rw [← hPeq, hconjP]
      _ = γ • ((CFC.sqrt P)⁻¹ * ((closedLoopMat A B K)ᵀ * P * closedLoopMat A B K) *
            (CFC.sqrt P)⁻¹) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          abel
      _ = γ • ((scaledClosedLoopMat A B K P)ᵀ * scaledClosedLoopMat A B K P) := by rw [hconjAK]
  rw [hstep, smul_smul, inv_mul_cancel₀ hγ, one_smul]

/-- The matrix $I - P^{-1/2} Q_K P^{-1/2}$ is positive semidefinite when $P \succ 0$ solves the
discounted Lyapunov equation with $\gamma > 0$. -/
theorem one_sub_conj_closedLoopCost_posSemidef (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hP : P.PosDef) (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ) :
    (1 - (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹).PosSemidef := by
  have h1 : 1 - (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹ =
      γ • ((scaledClosedLoopMat A B K P)ᵀ * scaledClosedLoopMat A B K P) := by
    have h0 := scaledClosedLoopMat_transpose_mul_self A B K Q R hP hsol hγ.ne'
    have := congrArg (γ • ·) h0
    simpa [smul_smul, mul_inv_cancel₀ hγ.ne'] using this
  rw [h1]
  refine Matrix.PosSemidef.smul ?_ hγ.le
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (scaledClosedLoopMat A B K P)

private lemma l2_opNorm_sq_eq_maxEigenvalue_transpose_mul_self [Nonempty n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.maxEigenvalue := by
  have hstar : ‖Mᴴ * M‖ = ‖M‖ * ‖M‖ := CStarRing.norm_star_mul_self
  rw [← (Matrix.posSemidef_conjTranspose_mul_self M).l2_opNorm_eq_maxEigenvalue, hstar, sq]

private lemma maxEigenvalue_congr [Nonempty n] {A B : Matrix n n ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma isHermitian_inv_sqrt_mul_closedLoopCost_inv_sqrt {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} (K : Matrix p n ℝ) {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosSemidef) :
    ((CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹).IsHermitian := by
  have hQK := isSymm_closedLoopCost K hQ hR
  have hisymm := isSymm_cfcSqrt_inv hP
  refine Matrix.isHermitian_iff_isSymm.mpr ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hisymm, hQK.eq, Matrix.mul_assoc]

/-- **Lemma 3.1 (`Lem:AhatK`, Part (ii))**: under `Q, R` symmetric, `P ≻ 0` solving the Lyapunov
equation `\eqref{Eq:Lyapunov}`, and `0 < γ`,
$\|\hat{A}_K\| = \bigl[\frac{1}{\gamma}(1 - \lambda_{\min}(P^{-1/2} Q_K P^{-1/2}))\bigr]^{1/2}
= \bar{\lambda}$. -/
theorem l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ) :
    ‖scaledClosedLoopMat A B K P‖ = spectralBoundBar Q R K P γ := by
  let M := (CFC.sqrt P)⁻¹ * closedLoopCost Q R K * (CFC.sqrt P)⁻¹
  have hM : M.IsHermitian := isHermitian_inv_sqrt_mul_closedLoopCost_inv_sqrt K hQ hR hP.posSemidef
  rw [spectralBoundBar_eq Q R K P γ hM]
  have h1 := scaledClosedLoopMat_transpose_mul_self A B K Q R hP hsol hγ.ne'
  have hsub_herm : (1 - M).IsHermitian := Matrix.isHermitian_one.sub hM
  have hsc_herm : (γ⁻¹ • (1 - M)).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using
      congrArg (γ⁻¹ • ·) hsub_herm.eq
  have hmax_eq :
      (Matrix.posSemidef_conjTranspose_mul_self
          (scaledClosedLoopMat A B K P)).isHermitian.maxEigenvalue =
        γ⁻¹ * (1 - hM.minEigenvalue) := by
    have hcongr_ev :
        (Matrix.posSemidef_conjTranspose_mul_self
            (scaledClosedLoopMat A B K P)).isHermitian.maxEigenvalue =
          hsc_herm.maxEigenvalue := by
      have heq : (scaledClosedLoopMat A B K P)ᴴ * scaledClosedLoopMat A B K P = γ⁻¹ • (1 - M) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h1.symm
      exact maxEigenvalue_congr heq _ hsc_herm
    rw [hcongr_ev]
    have hsmul : hsc_herm.maxEigenvalue = γ⁻¹ * hsub_herm.maxEigenvalue := by
      have hpsd_sub : (1 - M).PosSemidef :=
        one_sub_conj_closedLoopCost_posSemidef A B K Q R hP hsol hγ
      have hpsd_sc : (γ⁻¹ • (1 - M)).PosSemidef := hpsd_sub.smul (inv_nonneg.mpr hγ.le)
      rw [← hpsd_sc.l2_opNorm_eq_maxEigenvalue, ← hpsd_sub.l2_opNorm_eq_maxEigenvalue,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    have hone_sub : hsub_herm.maxEigenvalue = 1 - hM.minEigenvalue := by
      have hspec : ∀ x : n → ℝ, x ⬝ᵥ ((1 - M) *ᵥ x) ≤ (1 - hM.minEigenvalue) * (x ⬝ᵥ x) := by
        intro x
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        have hm := hM.minEigenvalue_mul_dotProduct_le x
        linarith
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk⟩ := hsub_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
        let x : n → ℝ := (hsub_herm.eigenvectorBasis k).ofLp
        have hx_norm : x ⬝ᵥ x = 1 := by
          have hn := hsub_herm.eigenvectorBasis.norm_eq_one k
          rw [EuclideanSpace.norm_eq] at hn
          have hsq : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
            have := congrArg (· ^ 2) hn
            rwa [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
          simpa [dotProduct, x, Real.norm_eq_abs, sq] using hsq
        have heig : (1 - M) *ᵥ x = hsub_herm.maxEigenvalue • x := by
          have hm := hsub_herm.mulVec_eigenvectorBasis k
          rwa [hk] at hm
        have hval : x ⬝ᵥ ((1 - M) *ᵥ x) = hsub_herm.maxEigenvalue := by
          rw [heig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
        simpa [hval, hx_norm] using hspec x
      · obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
        let x : n → ℝ := (hM.eigenvectorBasis k).ofLp
        have hx_norm : x ⬝ᵥ x = 1 := by
          have hn := hM.eigenvectorBasis.norm_eq_one k
          rw [EuclideanSpace.norm_eq] at hn
          have hsq : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
            have := congrArg (· ^ 2) hn
            rwa [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
          simpa [dotProduct, x, Real.norm_eq_abs, sq] using hsq
        have heig : M *ᵥ x = hM.minEigenvalue • x := by
          have hm := hM.mulVec_eigenvectorBasis k
          rwa [hk] at hm
        have hval : x ⬝ᵥ ((1 - M) *ᵥ x) = 1 - hM.minEigenvalue := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub, dotProduct_smul,
            smul_eq_mul, hx_norm, mul_one]
        have hle := hsub_herm.dotProduct_le_maxEigenvalue_mul x
        simpa [hval, hx_norm] using hle
    rw [hsmul, hone_sub]
  have hsq_eq : ‖scaledClosedLoopMat A B K P‖ ^ 2 = γ⁻¹ * (1 - hM.minEigenvalue) :=
    (l2_opNorm_sq_eq_maxEigenvalue_transpose_mul_self _).trans hmax_eq
  rw [← Real.sqrt_sq (norm_nonneg (scaledClosedLoopMat A B K P)), hsq_eq]

end LemmaAhatK

section TheoremPosDef

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- `(i, j)`-th $n \times n$ block of $\hat{H}_N = \Psi^{-1} H_N \Psi^{-1}$ (`\eqref{Eq:HASigma}`,
`\eqref{Eq:Hhatmatrix}`), where $\hat{A}_K = P^{1/2} A_K P^{-1/2}$. -/
def scaledBlockHBlock (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (i j : Fin N) : Matrix n n ℝ :=
  let Ahat := scaledClosedLoopMat A B K P
  if i = j then γ ^ (i.1 + 1) • (1 : Matrix n n ℝ)
  else if i < j then γ ^ (j.1 + 1) • (Ahat ^ (j.1 - i.1))ᵀ
  else γ ^ (i.1 + 1) • (Ahat ^ (i.1 - j.1))

/-- Full block matrix $\hat{H}_N$ (`\eqref{Eq:HASigma}`). -/
def scaledBlockH (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) :
    Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ :=
  Matrix.ofSigmaBlocks (scaledBlockHBlock A B K P γ (N := N))

@[simp]
lemma scaledBlockHBlock_diag (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} (i : Fin N) :
    scaledBlockHBlock A B K P γ i i = γ ^ (i.1 + 1) • (1 : Matrix n n ℝ) := by
  simp [scaledBlockHBlock]

lemma scaledBlockHBlock_of_lt (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} {i j : Fin N} (hij : i < j) :
    scaledBlockHBlock A B K P γ i j =
      γ ^ (j.1 + 1) • (scaledClosedLoopMat A B K P ^ (j.1 - i.1))ᵀ := by
  simp [scaledBlockHBlock, hij.ne, hij]

lemma scaledBlockHBlock_of_gt (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) {N : ℕ} {i j : Fin N} (hij : j < i) :
    scaledBlockHBlock A B K P γ i j =
      γ ^ (i.1 + 1) • (scaledClosedLoopMat A B K P ^ (i.1 - j.1)) := by
  simp [scaledBlockHBlock, hij.ne', hij.not_gt]

lemma isHermitian_scaledBlockH (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) :
    (scaledBlockH A B K P γ N).IsHermitian := by
  refine Matrix.isHermitian_iff_isSymm.mpr ?_
  have hblk : ∀ i j : Fin N,
      (scaledBlockHBlock A B K P γ i j)ᵀ = scaledBlockHBlock A B K P γ j i := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [scaledBlockHBlock_of_lt A B K P γ hij, scaledBlockHBlock_of_gt A B K P γ hij,
        Matrix.transpose_smul, Matrix.transpose_transpose]
    · rw [scaledBlockHBlock_diag, Matrix.transpose_smul, Matrix.transpose_one]
    · rw [scaledBlockHBlock_of_gt A B K P γ hij, scaledBlockHBlock_of_lt A B K P γ hij,
        Matrix.transpose_smul]
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.transpose_apply, scaledBlockH, Matrix.ofSigmaBlocks_apply]
  exact congrFun (congrFun (hblk j i) u) v

/-- Congruence identity $H_N = \Psi \hat{H}_N \Psi$ where $\Psi = \mathrm{diag}(P^{1/2})$. -/
theorem blockH_eq_blockDiag_cfcSqrt_congruence (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.PosDef) (γ : ℝ) (N : ℕ) :
    let Ψ := Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0)
    blockH A B K P γ N = Ψᵀ * scaledBlockH A B K P γ N * Ψ := by
  intro Ψ
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have hir := cfcSqrt_inv_mul_cfcSqrt hP
  have hil := cfcSqrt_mul_cfcSqrt_inv hP
  have hisymm : ((CFC.sqrt P)⁻¹)ᵀ = (CFC.sqrt P)⁻¹ := isSymm_cfcSqrt_inv hP.posSemidef
  have hΨT : Ψᵀ = Ψ := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [Ψ, Matrix.transpose_apply, Matrix.ofSigmaBlocks_apply]
    split_ifs with h1 h2 h2
    · exact congrFun (congrFun hsymm u) v
    · exact absurd h1 (Ne.symm h2)
    · exact absurd h2 (Ne.symm h1)
    · rfl
  rw [hΨT]
  ext ⟨i, u⟩ ⟨j, v⟩
  have hleft : ∀ b : Fin N, ∀ c : n,
      (Ψ * scaledBlockH A B K P γ N) ⟨i, u⟩ ⟨b, c⟩ =
        (CFC.sqrt P * scaledBlockHBlock A B K P γ i b) u c := by
    intro b c
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i
      (fun a _ ha ↦ Finset.sum_eq_zero fun x _ ↦ by
        simp [Ψ, Matrix.ofSigmaBlocks_apply, Ne.symm ha])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [Ψ, Matrix.ofSigmaBlocks_apply, scaledBlockH, Matrix.mul_apply]
  have hmul : (Ψ * scaledBlockH A B K P γ N * Ψ) ⟨i, u⟩ ⟨j, v⟩ =
      (CFC.sqrt P * scaledBlockHBlock A B K P γ i j * CFC.sqrt P) u v := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single j
      (fun b _ hb ↦ Finset.sum_eq_zero fun c _ ↦ by
        simp [Ψ, Matrix.ofSigmaBlocks_apply, hb])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    have hPsi_diag : ∀ c : n, Ψ ⟨j, c⟩ ⟨j, v⟩ = CFC.sqrt P c v := fun c ↦ by
      simp [Ψ, Matrix.ofSigmaBlocks_apply]
    refine (Finset.sum_congr rfl fun c _ ↦ by rw [hleft j c, hPsi_diag c]).trans ?_
    simp only [Matrix.mul_apply]
  rw [hmul, blockH_apply]
  refine congrFun (congrFun ?_ u) v
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [blockHBlock_of_lt A B K P γ hij, scaledBlockHBlock_of_lt A B K P γ hij,
      scaledClosedLoopMat_pow A B K hP, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hisymm, hsymm]
    symm
    calc CFC.sqrt P * ((CFC.sqrt P)⁻¹ * ((closedLoopMat A B K ^ (j.1 - i.1))ᵀ * CFC.sqrt P)) *
          CFC.sqrt P
        = (CFC.sqrt P * (CFC.sqrt P)⁻¹) * (closedLoopMat A B K ^ (j.1 - i.1))ᵀ *
            (CFC.sqrt P * CFC.sqrt P) := by simp only [Matrix.mul_assoc]
      _ = (closedLoopMat A B K ^ (j.1 - i.1))ᵀ * P := by rw [hil, Matrix.one_mul, hsq]
  · rw [blockHBlock_diag, scaledBlockHBlock_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hsq]
  · rw [blockHBlock_of_gt A B K P γ hij, scaledBlockHBlock_of_gt A B K P γ hij,
      scaledClosedLoopMat_pow A B K hP, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    symm
    calc CFC.sqrt P * (CFC.sqrt P * closedLoopMat A B K ^ (i.1 - j.1) * (CFC.sqrt P)⁻¹) *
          CFC.sqrt P
        = (CFC.sqrt P * CFC.sqrt P) * closedLoopMat A B K ^ (i.1 - j.1) *
            ((CFC.sqrt P)⁻¹ * CFC.sqrt P) := by simp only [Matrix.mul_assoc]
      _ = P * closedLoopMat A B K ^ (i.1 - j.1) := by rw [hsq, hir, Matrix.mul_one]

private lemma l2_opNorm_pow_le {M : Matrix n n ℝ} (k : ℕ) : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul (M ^ k) M).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

private lemma l2_opNorm_transpose_eq (M : Matrix n n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma offdiag_norm_sum_scaledBlockHBlock_le (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (P : Matrix n n ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, ‖scaledBlockHBlock A B K P γ i j‖ ≤
      γ ^ (i.1 + 1) * phiTerm ‖scaledClosedLoopMat A B K P‖ γ N i := by
  let lam := ‖scaledClosedLoopMat A B K P‖
  have hlam : 0 ≤ lam := norm_nonneg _
  have hsplit_erase : Finset.univ.erase i =
      Finset.univ.filter (fun j : Fin N ↦ j < i) ∪
        Finset.univ.filter (fun j : Fin N ↦ i < j) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j < i))
      (Finset.univ.filter (fun j : Fin N ↦ i < j)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (h1.trans h2).false
  rw [hsplit_erase, Finset.sum_union hdisj, phiTerm_def, mul_add]
  refine add_le_add ?_ ?_
  · have hsub :
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), ‖scaledBlockHBlock A B K P γ i j‖) ≤
          γ ^ (i.1 + 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), lam ^ (i.1 - j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      rw [scaledBlockHBlock_of_gt A B K P γ hji, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hγ _)]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_pow_le (i.1 - j.1)) (pow_nonneg hγ _)
    refine hsub.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ _))
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), lam ^ (i.1 - j.1)
        = ∑ k ∈ (Finset.univ.filter (fun j : Fin N ↦ j < i)).image (fun j : Fin N ↦ i.1 - j.1),
            lam ^ k := by
          rw [Finset.sum_image]
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : j₁.1 < i.1 := (Finset.mem_filter.mp hj₁).2
          have h2 : j₂.1 < i.1 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
      _ ≤ ∑ k ∈ Finset.Icc 1 (i.1 + 1), lam ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg hlam _)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hji : j.1 < i.1 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_Icc]
          omega
  · have hsup :
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), ‖scaledBlockHBlock A B K P γ i j‖) ≤
          γ ^ (i.1 + 1) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (γ * lam) ^ (j.1 - i.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [scaledBlockHBlock_of_lt A B K P γ hij, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hγ _), l2_opNorm_transpose_eq]
      have hpow_j : γ ^ (j.1 + 1) = γ ^ (i.1 + 1) * γ ^ (j.1 - i.1) := by
        rw [← pow_add]
        congr 1
        have : i.1 < j.1 := hij
        omega
      rw [hpow_j, mul_assoc, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (l2_opNorm_pow_le (j.1 - i.1)) (pow_nonneg hγ _))
        (pow_nonneg hγ _)
    refine hsup.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ _))
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (γ * lam) ^ (j.1 - i.1)
        = ∑ k ∈ (Finset.univ.filter (fun j : Fin N ↦ i < j)).image (fun j : Fin N ↦ j.1 - i.1),
            (γ * lam) ^ k := by
          rw [Finset.sum_image]
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : i.1 < j₁.1 := (Finset.mem_filter.mp hj₁).2
          have h2 : i.1 < j₂.1 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
      _ ≤ ∑ k ∈ Finset.Icc 1 (N - (i.1 + 1)), (γ * lam) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ ↦ pow_nonneg (mul_nonneg hγ hlam) _)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          have hjN : j.1 < N := j.2
          simp only [Finset.mem_Icc]
          omega

/-- Under `AssumptionPhi`, $\hat{H}_N$ is strictly block spectrally diagonally dominant. -/
theorem isBlockStrictSpectralDiagDominant_scaledBlockH [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ} (N : ℕ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ)
    (hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ N) :
    Matrix.IsBlockStrictSpectralDiagDominant (scaledBlockHBlock A B K P γ (N := N)) := by
  rw [Matrix.isBlockStrictSpectralDiagDominant_iff]
  intro i
  have hnorm_lam : ‖scaledClosedLoopMat A B K P‖ = spectralBoundBar Q R K P γ :=
    l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar A B K Q R hQ hR hP hsol hγ
  have hγpow_pos : 0 < γ ^ (i.1 + 1) := pow_pos hγ _
  have hdiag_mul :
      (γ ^ (i.1 + 1) • (1 : Matrix n n ℝ)) * ((γ ^ (i.1 + 1))⁻¹ • (1 : Matrix n n ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hγpow_pos.ne', one_smul]
  have hdiag_mul' :
      ((γ ^ (i.1 + 1))⁻¹ • (1 : Matrix n n ℝ)) * (γ ^ (i.1 + 1) • (1 : Matrix n n ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hγpow_pos.ne', one_smul]
  let udiag : (Matrix n n ℝ)ˣ :=
    ⟨γ ^ (i.1 + 1) • 1, (γ ^ (i.1 + 1))⁻¹ • 1, hdiag_mul, hdiag_mul'⟩
  have hdiag_unit : IsUnit (scaledBlockHBlock A B K P γ i i) := by
    rw [scaledBlockHBlock_diag]
    exact ⟨udiag, rfl⟩
  refine ⟨hdiag_unit, ?_⟩
  have hdiag_inv_eq : (scaledBlockHBlock A B K P γ i i)⁻¹ = (γ ^ (i.1 + 1))⁻¹ • 1 := by
    rw [scaledBlockHBlock_diag]
    exact Matrix.inv_eq_right_inv hdiag_mul
  have hone_norm : ‖(1 : Matrix n n ℝ)‖ = 1 :=
    (Matrix.PosDef.one (R := ℝ) (n := n)).posSemidef.l2_opNorm_eq_maxEigenvalue.trans
      Matrix.IsHermitian.maxEigenvalue_one
  have hdiag_inv : ‖(scaledBlockHBlock A B K P γ i i)⁻¹‖⁻¹ = γ ^ (i.1 + 1) := by
    rw [hdiag_inv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγpow_pos.le),
      hone_norm, mul_one, inv_inv]
  rw [hdiag_inv]
  rw [assumptionPhi_iff] at hphi
  calc ∑ j ∈ Finset.univ.erase i, ‖scaledBlockHBlock A B K P γ i j‖
      ≤ γ ^ (i.1 + 1) * phiTerm ‖scaledClosedLoopMat A B K P‖ γ N i :=
        offdiag_norm_sum_scaledBlockHBlock_le A B K P hγ.le N i
    _ = γ ^ (i.1 + 1) * phiTerm (spectralBoundBar Q R K P γ) γ N i := by rw [hnorm_lam]
    _ < γ ^ (i.1 + 1) * 1 := mul_lt_mul_of_pos_left (hphi i) hγpow_pos
    _ = γ ^ (i.1 + 1) := mul_one _

/-- **Theorem 3.1 (`The:posdef`, Part (i))**: under Assumption `\ref{Ass:phi}`, the block matrix
$H_N$ is positive definite for all `N : ℕ`. -/
theorem blockH_posDef_of_assumptionPhi [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ} (N : ℕ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ)
    (hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ N) :
    (blockH A B K P γ N).PosDef := by
  have hHhat_pd : (scaledBlockH A B K P γ N).PosDef := by
    refine (isBlockStrictSpectralDiagDominant_scaledBlockH A B K Q R N hQ hR hP hsol hγ hphi)
      |>.posDef_ofSigmaBlocks_of_posDef_diag (isHermitian_scaledBlockH A B K P γ N) fun i ↦ ?_
    rw [scaledBlockHBlock_diag]
    exact Matrix.PosDef.one.smul (pow_pos hγ _)
  let Ψ := Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0)
  let Ψinv := Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then (CFC.sqrt P)⁻¹ else 0)
  have hΨ_mul : Ψ * Ψinv = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [Ψ, Ψinv, Matrix.mul_apply, Fintype.sum_sigma, Matrix.ofSigmaBlocks_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hil := cfcSqrt_mul_cfcSqrt_inv hP
      have h0 : (CFC.sqrt P * (CFC.sqrt P)⁻¹) u v = (1 : Matrix n n ℝ) u v :=
        congrFun (congrFun hil u) v
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun c _ ↦ by
        simp [Ne.symm ha]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simpa [Matrix.mul_apply, Matrix.one_apply] using h0
    · simp only [Sigma.ext_iff, hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hia : a = i
      · subst hia; simp [hij]
      · simp [Ne.symm hia]
  have hΨ_mul' : Ψinv * Ψ = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp only [Ψ, Ψinv, Matrix.mul_apply, Fintype.sum_sigma, Matrix.ofSigmaBlocks_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hir := cfcSqrt_inv_mul_cfcSqrt hP
      have h0 : ((CFC.sqrt P)⁻¹ * CFC.sqrt P) u v = (1 : Matrix n n ℝ) u v :=
        congrFun (congrFun hir u) v
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun c _ ↦ by
        simp [Ne.symm ha]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simpa [Matrix.mul_apply, Matrix.one_apply] using h0
    · simp only [Sigma.ext_iff, hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hia : a = i
      · subst hia; simp [hij]
      · simp [Ne.symm hia]
  have hΨ_unit : IsUnit Ψ := ⟨⟨Ψ, Ψinv, hΨ_mul, hΨ_mul'⟩, rfl⟩
  rw [blockH_eq_blockDiag_cfcSqrt_congruence A B K hP γ N]
  have hcong :=
    Matrix.IsUnit.posDef_star_left_conjugate_iff hΨ_unit (x := scaledBlockH A B K P γ N)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hcong
  exact hcong.mpr hHhat_pd

private lemma eigenvalues_scaledBlockH_bounds [Nonempty n] {N : ℕ} (hN : 0 < N)
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ) (k : Σ _ : Fin N, n) :
    let hHhat := isHermitian_scaledBlockH A B K P γ N
    let φ := phiTerm (spectralBoundBar Q R K P γ) γ N
    (Finset.univ.inf' (by have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
                          exact Finset.univ_nonempty)
        fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 - φ i)) ≤
      hHhat.eigenvalues k ∧
      hHhat.eigenvalues k ≤
        Finset.univ.sup' (by have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
                             exact Finset.univ_nonempty)
          fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 + φ i) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro hHhat φ
  have hnorm_lam : ‖scaledClosedLoopMat A B K P‖ = spectralBoundBar Q R K P γ :=
    l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar A B K Q R hQ hR hP hsol hγ
  obtain ⟨i, hi⟩ := hHhat.exists_abs_eigenvalues_sub_le_of_diag_smul_one
    (c := fun j : Fin N ↦ γ ^ (j.1 + 1))
    (fun j ↦ scaledBlockHBlock_diag A B K P γ j) k
  have hoff := offdiag_norm_sum_scaledBlockHBlock_le A B K P hγ.le N i
  rw [hnorm_lam] at hoff
  have habs : |hHhat.eigenvalues k - γ ^ (i.1 + 1)| ≤ γ ^ (i.1 + 1) * φ i := hi.trans hoff
  rw [abs_le] at habs
  have hlow_i : γ ^ (i.1 + 1) * (1 - φ i) ≤ hHhat.eigenvalues k := by linarith
  have hupp_i : hHhat.eigenvalues k ≤ γ ^ (i.1 + 1) * (1 + φ i) := by linarith
  exact ⟨(Finset.inf'_le (fun j : Fin N ↦ γ ^ (j.1 + 1) * (1 - φ j)) (Finset.mem_univ i)).trans
      hlow_i,
    hupp_i.trans (Finset.le_sup' (fun j : Fin N ↦ γ ^ (j.1 + 1) * (1 + φ j)) (Finset.mem_univ i))⟩

private lemma minEigenvalue_conjTranspose_cfcSqrt_self [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) :
    (Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt P)).isHermitian.minEigenvalue =
      hP.isHermitian.minEigenvalue := by
  have hs : (CFC.sqrt P).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have h1 : (CFC.sqrt P)ᴴ * CFC.sqrt P = P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs.eq,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  exact Matrix.IsHermitian.minEigenvalue_congr h1 _ hP.isHermitian

/-- **Theorem 3.1 (`The:posdef`, Part (ii), literal upper bound)**: under
Assumption `\ref{Ass:phi}`, every eigenvalue of $H_N$ is at most
$\max_i \gamma^i \|P\| (1 + \phi_i)$. -/
theorem eigenvalues_blockH_le [Nonempty n] {N : ℕ} (hN : 0 < N)
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ)
    (hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ N)
    (k : Σ _ : Fin N, n) :
    let hH := isHermitian_blockH A B K hP.isHermitian.isSymm γ N
    let φ := phiTerm (spectralBoundBar Q R K P γ) γ N
    hH.eigenvalues k ≤
      Finset.univ.sup'
        (by have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
        fun i : Fin N ↦ γ ^ (i.1 + 1) * ‖P‖ * (1 + φ i) := by
  have hN_ne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : Nonempty (Σ _ : Fin N, n) := ⟨⟨⟨0, hN⟩, Classical.arbitrary n⟩⟩
  intro hH φ
  have hHhat_pd : (scaledBlockH A B K P γ N).PosDef := by
    refine (isBlockStrictSpectralDiagDominant_scaledBlockH A B K Q R N hQ hR hP hsol hγ hphi)
      |>.posDef_ofSigmaBlocks_of_posDef_diag (isHermitian_scaledBlockH A B K P γ N) fun i ↦ ?_
    rw [scaledBlockHBlock_diag]
    exact Matrix.PosDef.one.smul (pow_pos hγ _)
  let hHhat := isHermitian_scaledBlockH A B K P γ N
  obtain ⟨kmax, hkmax⟩ := hHhat.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hhat_max_le :
      hHhat.maxEigenvalue ≤
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 + φ i) := by
    rw [← hkmax]
    exact (eigenvalues_scaledBlockH_bounds hN A B K Q R hQ hR hP hsol hγ kmax).2
  have hcongr_le :=
    hHhat_pd.posSemidef.maxEigenvalue_blockDiag_const_congruence_le (α := Fin N) (CFC.sqrt P)
  have hcong_eq :
      blockH A B K P γ N =
        (Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0))ᴴ *
          scaledBlockH A B K P γ N *
          (Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact blockH_eq_blockDiag_cfcSqrt_congruence A B K hP γ N
  have hmax_H_eq :
      hH.maxEigenvalue =
        (hHhat_pd.posSemidef.conjTranspose_mul_mul_same
          (Matrix.ofSigmaBlocks
            (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0))).isHermitian.maxEigenvalue :=
    maxEigenvalue_congr hcong_eq _ _
  have hle_max : hH.eigenvalues k ≤ hH.maxEigenvalue := hH.eigenvalues_le_maxEigenvalue k
  have hprod_le :
      hHhat.maxEigenvalue * ‖CFC.sqrt P‖ ^ 2 ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 + φ i)) *
          ‖P‖ := by
    rw [l2_opNorm_cfcSqrt_sq hP]
    exact mul_le_mul_of_nonneg_right hhat_max_le (norm_nonneg P)
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 + φ i)) * ‖P‖ =
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ γ ^ (i.1 + 1) * ‖P‖ * (1 + φ i) := by
    let f : Fin N → ℝ := fun i ↦ γ ^ (i.1 + 1) * (1 + φ i)
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      have hi₀' : Finset.univ.sup' Finset.univ_nonempty f * ‖P‖ = f i₀ * ‖P‖ := by rw [hi₀]
      rw [hi₀']
      have hre : f i₀ * ‖P‖ = γ ^ (i₀.1 + 1) * ‖P‖ * (1 + φ i₀) := by dsimp [f]; ring
      rw [hre]
      exact Finset.le_sup' (fun i : Fin N ↦ γ ^ (i.1 + 1) * ‖P‖ * (1 + φ i)) (Finset.mem_univ i₀)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hle : f i ≤ Finset.univ.sup' Finset.univ_nonempty f :=
        Finset.le_sup' f (Finset.mem_univ i)
      calc γ ^ (i.1 + 1) * ‖P‖ * (1 + φ i) = f i * ‖P‖ := by dsimp [f]; ring
        _ ≤ Finset.univ.sup' Finset.univ_nonempty f * ‖P‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg P)
  exact (hle_max.trans_eq hmax_H_eq).trans (hcongr_le.trans (hprod_le.trans_eq hsup_eq))

/-- **Theorem 3.1 (`The:posdef`, Part (ii), sharp repaired lower bound)**: replacing $\|P\|$ by
$\lambda_{\min}(P)$ yields the sound eigenvalue lower bound
$\min_i \gamma^i \lambda_{\min}(P) (1 - \phi_i) \le \lambda(H_N)$. -/
theorem le_eigenvalues_blockH [Nonempty n] {N : ℕ} (hN : 0 < N)
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ)
    (hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ N)
    (k : Σ _ : Fin N, n) :
    let hH := isHermitian_blockH A B K hP.isHermitian.isSymm γ N
    let φ := phiTerm (spectralBoundBar Q R K P γ) γ N
    (Finset.univ.inf'
        (by have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
        fun i : Fin N ↦ γ ^ (i.1 + 1) * hP.isHermitian.minEigenvalue * (1 - φ i)) ≤
      hH.eigenvalues k := by
  have hN_ne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : Nonempty (Σ _ : Fin N, n) := ⟨⟨⟨0, hN⟩, Classical.arbitrary n⟩⟩
  intro hH φ
  have hHhat_pd : (scaledBlockH A B K P γ N).PosDef := by
    refine (isBlockStrictSpectralDiagDominant_scaledBlockH A B K Q R N hQ hR hP hsol hγ hphi)
      |>.posDef_ofSigmaBlocks_of_posDef_diag (isHermitian_scaledBlockH A B K P γ N) fun i ↦ ?_
    rw [scaledBlockHBlock_diag]
    exact Matrix.PosDef.one.smul (pow_pos hγ _)
  let hHhat := isHermitian_scaledBlockH A B K P γ N
  obtain ⟨kmin, hkmin⟩ := hHhat.isLeast_range_eigenvalues_minEigenvalue.1
  have hhat_min_ge :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 - φ i)) ≤
        hHhat.minEigenvalue := by
    rw [← hkmin]
    exact (eigenvalues_scaledBlockH_bounds hN A B K Q R hQ hR hP hsol hγ kmin).1
  have hcongr_ge :=
    hHhat_pd.posSemidef.minEigenvalue_mul_le_blockDiag_const_congruence (α := Fin N) (CFC.sqrt P)
  have hcong_eq :
      blockH A B K P γ N =
        (Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0))ᴴ *
          scaledBlockH A B K P γ N *
          (Matrix.ofSigmaBlocks (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact blockH_eq_blockDiag_cfcSqrt_congruence A B K hP γ N
  have hmin_H_eq :
      (hHhat_pd.posSemidef.conjTranspose_mul_mul_same
          (Matrix.ofSigmaBlocks
            (fun i j : Fin N ↦ if i = j then CFC.sqrt P else 0))).isHermitian.minEigenvalue =
        hH.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr hcong_eq.symm _ _
  have hmin_le : hH.minEigenvalue ≤ hH.eigenvalues k := hH.minEigenvalue_le_eigenvalues k
  have hPmin_nonneg : 0 ≤ hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos.le
  have hinf_eq :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 - φ i)) *
          hP.isHermitian.minEigenvalue =
        Finset.univ.inf' Finset.univ_nonempty
          fun i : Fin N ↦ γ ^ (i.1 + 1) * hP.isHermitian.minEigenvalue * (1 - φ i) := by
    let f : Fin N → ℝ := fun i ↦ γ ^ (i.1 + 1) * (1 - φ i)
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hle : Finset.univ.inf' Finset.univ_nonempty f ≤ f i :=
        Finset.inf'_le f (Finset.mem_univ i)
      calc Finset.univ.inf' Finset.univ_nonempty f * hP.isHermitian.minEigenvalue
          ≤ f i * hP.isHermitian.minEigenvalue := mul_le_mul_of_nonneg_right hle hPmin_nonneg
        _ = γ ^ (i.1 + 1) * hP.isHermitian.minEigenvalue * (1 - φ i) := by dsimp [f]; ring
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
      rw [hi₀]
      have hre : f i₀ * hP.isHermitian.minEigenvalue =
          γ ^ (i₀.1 + 1) * hP.isHermitian.minEigenvalue * (1 - φ i₀) := by dsimp [f]; ring
      rw [hre]
      exact Finset.inf'_le
        (fun i : Fin N ↦ γ ^ (i.1 + 1) * hP.isHermitian.minEigenvalue * (1 - φ i))
        (Finset.mem_univ i₀)
  rw [minEigenvalue_conjTranspose_cfcSqrt_self hP] at hcongr_ge
  rw [hmin_H_eq] at hcongr_ge
  calc (Finset.univ.inf' Finset.univ_nonempty
          fun i : Fin N ↦ γ ^ (i.1 + 1) * hP.isHermitian.minEigenvalue * (1 - φ i))
      = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ γ ^ (i.1 + 1) * (1 - φ i)) *
          hP.isHermitian.minEigenvalue := hinf_eq.symm
    _ ≤ hHhat.minEigenvalue * hP.isHermitian.minEigenvalue :=
        mul_le_mul_of_nonneg_right hhat_min_ge hPmin_nonneg
    _ ≤ hH.minEigenvalue := hcongr_ge
    _ ≤ hH.eigenvalues k := hmin_le

/-- **Case 1 Erratum Disproof (`Sec/main-results.tex:71`, `The:posdef` (ii))**: the paper's literal
lower bound $\min_{i=1,\dots,N} \gamma^i \|P\| (1 - \phi_i) \le \lambda_{\min}(H_N)$ fails when
$P$ has $\lambda_{\min}(P) < \|P\|$. Witness on $n = 2, p = 2, N = 2, A = B = K = 0,
Q = \mathrm{diag}(1, 4), R = I_2, \gamma = 1/2, P = \mathrm{diag}(1, 4)$ where all
standing and local hypotheses hold and $\lambda_{\min}(H_2) \le 1/4 < 1 \le
\min_i \gamma^i \|P\| (1 - \phi_i)$. -/
theorem the_posdef_lower_bound_disproof :
    ∃ (A B K Q R P : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      Q.PosDef ∧ R.PosDef ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ‖closedLoopMat A B K‖ < 1 ∧
      IsLyapunovSol A B K Q R γ P ∧ P.PosDef ∧
      AssumptionPhi (spectralBoundBar Q R K P γ) γ 2 ∧
      ∃ (hPs : P.IsSymm) (k : Σ _ : Fin 2, Fin 2),
        (isHermitian_blockH A B K hPs γ 2).eigenvalues k <
          Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin 2 ↦ γ ^ (i.1 + 1) * ‖P‖ *
              (1 - phiTerm (spectralBoundBar Q R K P γ) γ 2 i)) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  let K : Matrix (Fin 2) (Fin 2) ℝ := 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Q
  let γ : ℝ := 1 / 2
  have hQ_pos : Q.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hR_pos : R.PosDef := Matrix.PosDef.one
  have hAK_eq : closedLoopMat A B K = 0 := by
    rw [closedLoopMat_def]; ext i j; simp [A, B, K]
  have hAK_norm : ‖closedLoopMat A B K‖ < 1 := by rw [hAK_eq, norm_zero]; exact zero_lt_one
  have hsol : IsLyapunovSol A B K Q R γ P := by
    rw [isLyapunovSol_iff, closedLoopCost_def, hAK_eq]
    simp [K, P]
  have hP_pos : P.PosDef := hQ_pos
  have hP_symm : P.IsSymm := hP_pos.isHermitian.isSymm
  have hAhat_zero : scaledClosedLoopMat A B K P = 0 := by
    rw [scaledClosedLoopMat_def, hAK_eq, Matrix.mul_zero, Matrix.zero_mul]
  have hlam : spectralBoundBar Q R K P γ = 0 := by
    rw [← l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar A B K Q R
      hQ_pos.isHermitian.isSymm hR_pos.isHermitian.isSymm hP_pos hsol (by norm_num),
      hAhat_zero, norm_zero]
  have hphi_zero : ∀ i : Fin 2, phiTerm (spectralBoundBar Q R K P γ) γ 2 i = 0 := by
    intro i
    rw [hlam, phiTerm_def]
    simp only [mul_zero]
    rw [Finset.sum_eq_zero (fun j hj ↦ zero_pow (by
      have := (Finset.mem_Icc.mp hj).1; omega)),
      Finset.sum_eq_zero (fun j hj ↦ zero_pow (by
        have := (Finset.mem_Icc.mp hj).1; omega)), add_zero]
  have hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ 2 := by
    rw [assumptionPhi_iff]; intro i; rw [hphi_zero i]; exact zero_lt_one
  let hH := isHermitian_blockH A B K hP_symm γ 2
  obtain ⟨k, hk⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  refine ⟨A, B, K, Q, R, P, γ, hQ_pos, hR_pos, ⟨by norm_num, by norm_num⟩,
    hAK_norm, hsol, hP_pos, hphi, hP_symm, k, ?_⟩
  have hmin_le : hH.minEigenvalue ≤ 1 / 4 := by
    let i₀ : Σ _ : Fin 2, Fin 2 := ⟨1, 0⟩
    let v : (Σ _ : Fin 2, Fin 2) → ℝ := Pi.single i₀ 1
    have hv_dot : v ⬝ᵥ v = 1 := by
      simp [v, i₀, dotProduct, Pi.single_apply]
    have hv_quad : v ⬝ᵥ (blockH A B K P γ 2 *ᵥ v) = 1 / 4 := by
      simp [v, i₀, dotProduct, mulVec, blockH_apply, Fintype.sum_sigma, Fin.sum_univ_two,
        blockHBlock_def, γ, P, Q]
      norm_num
    simpa [hv_dot, hv_quad] using hH.minEigenvalue_mul_dotProduct_le v
  have hP_norm_ge : 4 ≤ ‖P‖ := by
    let e₁ : Fin 2 → ℝ := Pi.single 1 1
    have he₁_dot : e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct]
    have he₁_quad : e₁ ⬝ᵥ (P *ᵥ e₁) = 4 := by simp [e₁, dotProduct, mulVec, P, Q]
    have hle := hP_pos.isHermitian.dotProduct_le_maxEigenvalue_mul e₁
    rw [he₁_dot, he₁_quad, mul_one, ← hP_pos.posSemidef.l2_opNorm_eq_maxEigenvalue] at hle
    exact hle
  have hinf_ge : 1 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ γ ^ (i.1 + 1) * ‖P‖ *
        (1 - phiTerm (spectralBoundBar Q R K P γ) γ 2 i)) := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [hphi_zero i, sub_zero, mul_one]
    fin_cases i
    · dsimp [γ]; nlinarith
    · dsimp [γ]; nlinarith
  have hk' : (isHermitian_blockH A B K hP_symm γ 2).eigenvalues k ≤ 1 / 4 :=
    hk.symm ▸ hmin_le
  exact lt_of_le_of_lt hk' (lt_of_lt_of_le (by norm_num) hinf_ge)

end TheoremPosDef

end Papers.arxiv_2510_23332
