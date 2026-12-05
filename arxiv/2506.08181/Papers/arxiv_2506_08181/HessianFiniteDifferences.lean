module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.GradientFiniteDifferences

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Difference Hessian Approximations and Complexity Specialization

This module formalizes the gradient-based and function-value finite-difference Hessian
approximation schemes, their operator-norm residual bounds, their Step 1.1 step-size consequences,
and the explicit dimension-dependent iteration and evaluation complexity bounds for M-CRM with
exact gradients and finite-difference Hessians from Subsection 3.3.2 and Appendices C–D of
`arXiv:2506.08181v1` over `EuclideanSpace ℝ (Fin n)`, proved under standard Lean axioms:

- **Symmetrized gradient-difference Hessians**: `symmetrizeFDMatrix`, `forwardGradFDMatrix`,
  `backwardGradFDMatrix`, and `centralGradFDMatrix`, with operator-norm residual bounds
  `norm_hessResidual_forwardGradFD_le`, `norm_hessResidual_backwardGradFD_le`, and
  `norm_hessResidual_centralGradFD_le` (`‖E^H_j(x)‖ ≤ (√n L_j / 2) * h`) and unified Step 1.1
  step-size bound `norm_hessResidual_gradFD_step` with `κ̄_H = L * n ^ ((1 - 2 * β) / 2)`.
- **Dimension-scaling complexity for exact gradients and FD Hessians**: `gradFDConfig`,
  dimension- and `β`-independent base constant `gradFDBaseConst`, explicit `n ^ (3 * (1 - 2 * β) /
  4)` bound `deltaZero_le_of_gradFD` for `β ∈ [0, 1 / 2]`, and outer-iteration and
  `O(m * n ^ ((7 - 6 * β) / 4) * ε ^ (-3 / 2))` evaluation complexity `gradFD_MCRM_complexity`
  (including dimension independence at `β = 1 / 2`).
- **Symmetrized function-value Hessians**: `symFourPtFDMatrix` and `fwdFourPtFDMatrix`, with
  `norm_hessResidual_symFourPtFD_le` (`‖E^H_j(x)‖ ≤ (2 * n * L_j / 3) * h`),
  `norm_hessResidual_symFourPtFD_step`, and the sharp repaired bound
  `norm_hessResidual_fwdFourPtFD_le` (`‖E^H_j(x)‖ ≤ n * L_j * h`) and
  `norm_hessResidual_fwdFourPtFD_step` with `κ̄_H = L * n ^ (1 - β)`.

## Main declarations

- `Papers.arxiv_2506_08181.symmetrizeFDMatrix`,
  `Papers.arxiv_2506_08181.forwardGradFDMatrix`,
  `Papers.arxiv_2506_08181.backwardGradFDMatrix`,
  `Papers.arxiv_2506_08181.centralGradFDMatrix`
- `Papers.arxiv_2506_08181.norm_hessResidual_forwardGradFD_le`,
  `Papers.arxiv_2506_08181.norm_hessResidual_backwardGradFD_le`,
  `Papers.arxiv_2506_08181.norm_hessResidual_centralGradFD_le`,
  `Papers.arxiv_2506_08181.norm_hessResidual_gradFD_step`
- `Papers.arxiv_2506_08181.gradFDConfig`, `Papers.arxiv_2506_08181.gradFDBaseConst`,
  `Papers.arxiv_2506_08181.deltaZero_le_of_gradFD`,
  `Papers.arxiv_2506_08181.gradFD_MCRM_complexity`
- `Papers.arxiv_2506_08181.symFourPtFDMatrix`, `Papers.arxiv_2506_08181.fwdFourPtFDMatrix`,
  `Papers.arxiv_2506_08181.norm_hessResidual_symFourPtFD_le`,
  `Papers.arxiv_2506_08181.norm_hessResidual_symFourPtFD_step`,
  `Papers.arxiv_2506_08181.norm_hessResidual_fwdFourPtFD_le`,
  `Papers.arxiv_2506_08181.norm_hessResidual_fwdFourPtFD_step`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Subsection 3.3.2, lines 1135–1204, and Appendices C–D, lines 1543–1615):
- Lemma 3.12 (`\label{lem:2.3}`, lines 1139–1167 and 1543–1586): `symmetrizeFDMatrix`,
  `forwardGradFDMatrix`,
  `backwardGradFDMatrix`, `centralGradFDMatrix`, `norm_hessResidual_forwardGradFD_le`,
  `norm_hessResidual_backwardGradFD_le`, `norm_hessResidual_centralGradFD_le`,
  `norm_hessResidual_gradFD_step`.
- Remark 3.13 (`\label{rem2}`, lines 1170–1174): `gradFDConfig`, `gradFDBaseConst`,
  `deltaZero_le_of_gradFD`, `gradFD_MCRM_complexity`.
- Lemma 3.14 (`\label{lem:2.356457}`, lines 1180–1204 and
  1588–1615): `symFourPtFDMatrix`, `fwdFourPtFDMatrix`, `norm_hessResidual_symFourPtFD_le`,
  `norm_hessResidual_symFourPtFD_step`, `norm_hessResidual_fwdFourPtFD_le`,
  `norm_hessResidual_fwdFourPtFD_step`.

## Formalization Notes

See `README.md#formalization-notes` for:
1. Lemma 3.12 (`\label{eq:2.142}`, line 1153): `centralGradFDMatrix` uses `x - h e_k` in column `k`
   (matching Appendix C line 1569 rather than the printed `x - h e_1` in the final column).
2. Lemma 3.14 (`\label{eq:2.148990}`, lines 1190 and 1200): the forward 4-point stencil
   `fwdFourPtFDMatrix` satisfies the sharp bound `n * L_j * h`
   (`norm_hessResidual_fwdFourPtFD_le`) rather than `(2 * n * L_j / 3) * h`.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient Matrix ContDiff

section SymmetrizeAndOperatorHelpers

private theorem inner_single_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v.ofLp i := by
  simp [EuclideanSpace.inner_single_right]

private theorem norm_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

private theorem norm_toEuclideanCLM_le_of_entry_le {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hentry : ∀ i l : Fin n, |M i l| ≤ c) :
    ‖toEuclideanCLM M‖ ≤ (n : ℝ) * c := by
  have hcol : ∀ l : Fin n,
      ‖toEuclideanCLM M (EuclideanSpace.single l (1 : ℝ))‖ ≤ Real.sqrt n * c := by
    intro l
    refine norm_le_sqrt_dim_mul_of_abs_ofLp_le hc fun i ↦ ?_
    have heq : (toEuclideanCLM M (EuclideanSpace.single l (1 : ℝ))).ofLp i = M i l := by
      simp [toEuclideanCLM_apply]
    rw [heq]
    exact hentry i l
  have hsum :
      ∑ l : Fin n, ‖toEuclideanCLM M (EuclideanSpace.single l (1 : ℝ))‖ ^ 2 ≤
        ((n : ℝ) * c) ^ 2 := by
    calc
      ∑ l : Fin n, ‖toEuclideanCLM M (EuclideanSpace.single l (1 : ℝ))‖ ^ 2
          ≤ ∑ _l : Fin n, (Real.sqrt n * c) ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol l) 2
      _ = (n : ℝ) * (Real.sqrt n * c) ^ 2 := by simp
      _ = ((n : ℝ) * c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
  calc
    ‖toEuclideanCLM M‖
        ≤ Real.sqrt (∑ l : Fin n, ‖toEuclideanCLM M (EuclideanSpace.single l (1 : ℝ))‖ ^ 2) :=
          norm_op_le_sqrt_sum_norm_single_sq _
    _ ≤ Real.sqrt (((n : ℝ) * c) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (n : ℝ) * c := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) hc)

private theorem norm_symmetrize_sub_hessianOp_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖toEuclideanCLM ((1 / 2 : ℝ) • (A + A.transpose)) - hessianOp f x‖ ≤
      ‖toEuclideanCLM A - hessianOp f x‖ := by
  let T := toEuclideanCLM A - hessianOp f x
  have hsa := (isSelfAdjoint_hessianOp hf).adjoint_eq
  have hident :
      toEuclideanCLM ((1 / 2 : ℝ) • (A + A.transpose)) - hessianOp f x =
        (1 / 2 : ℝ) • (T + T.adjoint) := by
    rw [toEuclideanCLM_smul, toEuclideanCLM_add, toEuclideanCLM_transpose_eq_adjoint]
    simp only [T, map_sub, hsa]
    ext v i
    simp only [sub_apply, smul_apply, add_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hident, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hadj : ‖T.adjoint‖ = ‖T‖ := ContinuousLinearMap.adjoint.norm_map T
  linarith [norm_add_le T T.adjoint]

/-- Symmetrized continuous linear operator family `j ↦ toEuclideanCLM ((1 / 2) • (A j + (A j)ᵀ))`
associated with a family of `n × n` finite-difference matrices `A`. -/
noncomputable def symmetrizeFDMatrix {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  fun j ↦ toEuclideanCLM ((1 / 2 : ℝ) • (A j + (A j).transpose))

/-- Definitional unfolding of `symmetrizeFDMatrix`. -/
theorem symmetrizeFDMatrix_def {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    symmetrizeFDMatrix A =
      fun j ↦ toEuclideanCLM ((1 / 2 : ℝ) • (A j + (A j).transpose)) := by
  rfl

/-- Evaluation formula for `symmetrizeFDMatrix`. -/
@[simp, grind =]
theorem symmetrizeFDMatrix_apply {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (j : Fin m) :
    symmetrizeFDMatrix A j = toEuclideanCLM ((1 / 2 : ℝ) • (A j + (A j).transpose)) := by
  rfl

private theorem norm_hessResidual_symmetrize_le_of_col_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin m} {c : ℝ}
    (hf : ContDiffAt ℝ 2 (fun y ↦ F y j) x) (hc : 0 ≤ c)
    (hcol : ∀ k : Fin n,
      ‖(toEuclideanCLM (A j) - hessianOp (fun y ↦ F y j) x)
        (EuclideanSpace.single k (1 : ℝ))‖ ≤ c) :
    ‖hessResidual F (symmetrizeFDMatrix A) x j‖ ≤ Real.sqrt n * c := by
  rw [← norm_sub_hessianOp_eq_hessResidual, symmetrizeFDMatrix_apply]
  refine (norm_symmetrize_sub_hessianOp_le hf (A j)).trans ?_
  calc
    ‖toEuclideanCLM (A j) - hessianOp (fun y ↦ F y j) x‖
        ≤ Real.sqrt (∑ k : Fin n,
            ‖(toEuclideanCLM (A j) - hessianOp (fun y ↦ F y j) x)
              (EuclideanSpace.single k (1 : ℝ))‖ ^ 2) :=
          norm_op_le_sqrt_sum_norm_single_sq _
    _ ≤ Real.sqrt (∑ _k : Fin n, c ^ 2) :=
      Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol k) 2)
    _ = Real.sqrt n * c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hc]

private theorem norm_hessResidual_symmetrize_le_of_entry_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin m} {c : ℝ}
    (hf : ContDiffAt ℝ 2 (fun y ↦ F y j) x) (hc : 0 ≤ c)
    (hentry : ∀ i l : Fin n,
      |(A j - Optimization.hessianMatrix (fun y ↦ F y j) x) i l| ≤ c) :
    ‖hessResidual F (symmetrizeFDMatrix A) x j‖ ≤ (n : ℝ) * c := by
  rw [← norm_sub_hessianOp_eq_hessResidual, symmetrizeFDMatrix_apply]
  refine (norm_symmetrize_sub_hessianOp_le hf (A j)).trans ?_
  rw [← toEuclideanCLM_hessianMatrix hf, ← toEuclideanCLM_sub]
  exact norm_toEuclideanCLM_le_of_entry_le hc hentry

end SymmetrizeAndOperatorHelpers

section HessianGradientFiniteDifferences

/-- Forward gradient-difference matrix `A_j` whose `k`-th column is
`(∇ F_j(x + h e_k) - ∇ F_j(x)) / h`. -/
noncomputable def forwardGradFDMatrix {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
      gradient (fun y ↦ F y j) x).ofLp i) / h

/-- Definitional unfolding of `forwardGradFDMatrix`. -/
theorem forwardGradFDMatrix_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    forwardGradFDMatrix F h x j = Matrix.of fun i k ↦
      ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
        gradient (fun y ↦ F y j) x).ofLp i) / h := by
  rfl

/-- Entry evaluation of `forwardGradFDMatrix`. -/
@[simp, grind =]
theorem forwardGradFDMatrix_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i k : Fin n) :
    forwardGradFDMatrix F h x j i k =
      ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
        gradient (fun y ↦ F y j) x).ofLp i) / h := by
  rfl

/-- Backward gradient-difference matrix `A_j` whose `k`-th column is
`(∇ F_j(x) - ∇ F_j(x - h e_k)) / h`. -/
noncomputable def backwardGradFDMatrix {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    ((gradient (fun y ↦ F y j) x -
      gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single k (1 : ℝ))).ofLp i) / h

/-- Definitional unfolding of `backwardGradFDMatrix`. -/
theorem backwardGradFDMatrix_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    backwardGradFDMatrix F h x j = Matrix.of fun i k ↦
      ((gradient (fun y ↦ F y j) x -
        gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single k (1 : ℝ))).ofLp i) / h := by
  rfl

/-- Entry evaluation of `backwardGradFDMatrix`. -/
@[simp, grind =]
theorem backwardGradFDMatrix_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i k : Fin n) :
    backwardGradFDMatrix F h x j i k =
      ((gradient (fun y ↦ F y j) x -
        gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single k (1 : ℝ))).ofLp i) / h := by
  rfl

/-- Central gradient-difference matrix `A_j` whose `k`-th column is
`(∇ F_j(x + h e_k) - ∇ F_j(x - h e_k)) / (2 * h)`. -/
noncomputable def centralGradFDMatrix {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
      gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single k (1 : ℝ))).ofLp i) / (2 * h)

/-- Definitional unfolding of `centralGradFDMatrix`. -/
theorem centralGradFDMatrix_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    centralGradFDMatrix F h x j = Matrix.of fun i k ↦
      ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
        gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single k (1 : ℝ))).ofLp i) / (2 * h) := by
  rfl

/-- Entry evaluation of `centralGradFDMatrix`. -/
@[simp, grind =]
theorem centralGradFDMatrix_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i k : Fin n) :
    centralGradFDMatrix F h x j i k =
      ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
        gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single k (1 : ℝ))).ofLp i) / (2 * h) := by
  rfl

/-- Operator-norm residual bound for the symmetrized forward gradient-difference Hessian under
`HasLipschitzHessian F L_vec` and `0 < h`:
`‖hessResidual F (symmetrizeFDMatrix (forwardGradFDMatrix F h x)) x j‖ ≤`
`(Real.sqrt n * L_vec j / 2) * h`. -/
theorem norm_hessResidual_forwardGradFD_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖hessResidual F (symmetrizeFDMatrix (forwardGradFDMatrix F h x)) x j‖ ≤
      (Real.sqrt n * L_vec j / 2) * h := by
  have hc : 0 ≤ (L_vec j / 2) * h := by have := hF.nonneg j; positivity
  refine (norm_hessResidual_symmetrize_le_of_col_le (hF.contDiff j).contDiffAt hc fun k ↦ ?_
    ).trans_eq (by ring)
  let ek := EuclideanSpace.single k (1 : ℝ)
  have hvec :
      (toEuclideanCLM (forwardGradFDMatrix F h x j) - hessianOp (fun y ↦ F y j) x) ek =
        h⁻¹ • (gradient (fun y ↦ F y j) (x + h • ek) - gradient (fun y ↦ F y j) x -
          hessianOp (fun y ↦ F y j) x (h • ek)) := by
    ext i
    have hcol_eq : (toEuclideanCLM (forwardGradFDMatrix F h x j) ek).ofLp i =
        forwardGradFDMatrix F h x j i k := by simp [toEuclideanCLM_apply, ek]
    simp only [sub_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hcol_eq, forwardGradFDMatrix_apply, map_smul]
    field_simp [hh.ne']
    rfl
  rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hb := norm_grad_sub_hessianOp_le (hF.contDiff j) (hF.lipschitz j) x (x + h • ek)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hb
  calc
    h⁻¹ * ‖gradient (fun y ↦ F y j) (x + h • ek) - gradient (fun y ↦ F y j) x -
        hessianOp (fun y ↦ F y j) x (h • ek)‖
        ≤ h⁻¹ * ((L_vec j / 2) * h ^ 2) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
    _ = (L_vec j / 2) * h := by field_simp [hh.ne']

/-- Operator-norm residual bound for the symmetrized backward gradient-difference Hessian under
`HasLipschitzHessian F L_vec` and `0 < h`:
`‖hessResidual F (symmetrizeFDMatrix (backwardGradFDMatrix F h x)) x j‖ ≤`
`(Real.sqrt n * L_vec j / 2) * h`. -/
theorem norm_hessResidual_backwardGradFD_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖hessResidual F (symmetrizeFDMatrix (backwardGradFDMatrix F h x)) x j‖ ≤
      (Real.sqrt n * L_vec j / 2) * h := by
  have hc : 0 ≤ (L_vec j / 2) * h := by have := hF.nonneg j; positivity
  refine (norm_hessResidual_symmetrize_le_of_col_le (hF.contDiff j).contDiffAt hc fun k ↦ ?_
    ).trans_eq (by ring)
  let ek := EuclideanSpace.single k (1 : ℝ)
  have hvec :
      (toEuclideanCLM (backwardGradFDMatrix F h x j) - hessianOp (fun y ↦ F y j) x) ek =
        -(h⁻¹ • (gradient (fun y ↦ F y j) (x - h • ek) - gradient (fun y ↦ F y j) x -
          hessianOp (fun y ↦ F y j) x (-(h • ek)))) := by
    ext i
    have hcol_eq : (toEuclideanCLM (backwardGradFDMatrix F h x j) ek).ofLp i =
        backwardGradFDMatrix F h x j i k := by simp [toEuclideanCLM_apply, ek]
    simp only [sub_apply, WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol_eq, backwardGradFDMatrix_apply,
      map_neg, map_smul]
    field_simp [hh.ne']
    ring
  rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hb := norm_grad_sub_hessianOp_le (hF.contDiff j) (hF.lipschitz j) x (x - h • ek)
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one,
    mul_one] at hb
  calc
    h⁻¹ * ‖gradient (fun y ↦ F y j) (x - h • ek) - gradient (fun y ↦ F y j) x -
        hessianOp (fun y ↦ F y j) x (-(h • ek))‖
        ≤ h⁻¹ * ((L_vec j / 2) * h ^ 2) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
    _ = (L_vec j / 2) * h := by field_simp [hh.ne']

/-- Operator-norm residual bound for the symmetrized central gradient-difference Hessian under
`HasLipschitzHessian F L_vec` and `0 < h`:
`‖hessResidual F (symmetrizeFDMatrix (centralGradFDMatrix F h x)) x j‖ ≤`
`(Real.sqrt n * L_vec j / 2) * h`. -/
theorem norm_hessResidual_centralGradFD_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖hessResidual F (symmetrizeFDMatrix (centralGradFDMatrix F h x)) x j‖ ≤
      (Real.sqrt n * L_vec j / 2) * h := by
  have hc : 0 ≤ (L_vec j / 2) * h := by have := hF.nonneg j; positivity
  refine (norm_hessResidual_symmetrize_le_of_col_le (hF.contDiff j).contDiffAt hc fun k ↦ ?_
    ).trans_eq (by ring)
  let ek := EuclideanSpace.single k (1 : ℝ)
  let rp := gradient (fun y ↦ F y j) (x + h • ek) - gradient (fun y ↦ F y j) x -
    hessianOp (fun y ↦ F y j) x (h • ek)
  let rm := gradient (fun y ↦ F y j) (x - h • ek) - gradient (fun y ↦ F y j) x -
    hessianOp (fun y ↦ F y j) x (-(h • ek))
  have hvec :
      (toEuclideanCLM (centralGradFDMatrix F h x j) - hessianOp (fun y ↦ F y j) x) ek =
        (2 * h)⁻¹ • (rp - rm) := by
    ext i
    have hcol_eq : (toEuclideanCLM (centralGradFDMatrix F h x j) ek).ofLp i =
        centralGradFDMatrix F h x j i k := by simp [toEuclideanCLM_apply, ek]
    simp only [sub_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hcol_eq, centralGradFDMatrix_apply,
      rp, rm, map_neg, map_smul]
    have h2h : (2 * h : ℝ) ≠ 0 := by positivity
    field_simp [h2h]
    ring
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * h)⁻¹)]
  have hp := norm_grad_sub_hessianOp_le (hF.contDiff j) (hF.lipschitz j) x (x + h • ek)
  have hm := norm_grad_sub_hessianOp_le (hF.contDiff j) (hF.lipschitz j) x (x - h • ek)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hp
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one,
    mul_one] at hm
  have hsub_le : ‖rp - rm‖ ≤ L_vec j * h ^ 2 := by
    linarith [norm_sub_le rp rm]
  calc
    (2 * h)⁻¹ * ‖rp - rm‖ ≤ (2 * h)⁻¹ * (L_vec j * h ^ 2) :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = (L_vec j / 2) * h := by
      have h2h : (2 * h : ℝ) ≠ 0 := by positivity
      field_simp [h2h]

private theorem gradFD_hess_step_scale {n m : ℕ} [NeZero n] [NeZero m]
    {L_vec : Fin m → ℝ} {β α : ℝ} (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (j : Fin m)
    {r : ℝ} (hr : r ≤ (Real.sqrt n * L_vec j / 2) *
      (2 * ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)))) :
    r ≤ (maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
      ‖x_curr - x_prev‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLj_le : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
  calc
    r ≤ (Real.sqrt n * L_vec j / 2) *
          (2 * ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) := hr
    _ = L_vec j * (Real.sqrt n / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) *
          ‖x_curr - x_prev‖ := by ring
    _ = (L_vec j * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ := by rw [rpow_dim_step_ident hα i]; ring
    _ ≤ (maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ := by
        have := (zpow_pos (zero_lt_one.trans hα) ((i : ℤ) - 1)).le
        have := (Real.rpow_pos_of_pos hn_pos ((1 - 2 * β) / 2)).le
        gcongr

/-- Inner-step Hessian residual bounds for gradient-difference stencils under
`HasLipschitzHessian F L_vec`: taking
`h = 2 * ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))` with `0 ≤ β`, `1 < α`, and
`x_curr ≠ x_prev` ensures that all three symmetrized gradient-difference Hessians satisfy
`‖hessResidual F H x_curr j‖ ≤ κ_H / α ^ (i - 1) * ‖x_curr - x_prev‖` with
`κ_H = maxLipschitzConst L_vec * n ^ ((1 - 2 * β) / 2)`. -/
theorem norm_hessResidual_gradFD_step {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {β α : ℝ} (_hβ : 0 ≤ β) (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev) (j : Fin m) :
    let h := 2 * ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))
    let κ_H := maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)
    ‖hessResidual F (symmetrizeFDMatrix (forwardGradFDMatrix F h x_curr)) x_curr j‖ ≤
        κ_H / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ∧
      ‖hessResidual F (symmetrizeFDMatrix (backwardGradFDMatrix F h x_curr)) x_curr j‖ ≤
        κ_H / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ∧
      ‖hessResidual F (symmetrizeFDMatrix (centralGradFDMatrix F h x_curr)) x_curr j‖ ≤
        κ_H / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
  intro h κ_H
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hden_pos : 0 < (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β) (zpow_pos (zero_lt_one.trans hα) _)
  have hdx_pos : 0 < ‖x_curr - x_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh_pos : 0 < h := div_pos (by positivity) hden_pos
  exact ⟨gradFD_hess_step_scale hα i j (norm_hessResidual_forwardGradFD_le hF hh_pos x_curr j),
    gradFD_hess_step_scale hα i j (norm_hessResidual_backwardGradFD_le hF hh_pos x_curr j),
    gradFD_hess_step_scale hα i j (norm_hessResidual_centralGradFD_le hF hh_pos x_curr j)⟩

end HessianGradientFiniteDifferences

section GradFDComplexity

/-- Algorithm 1 configuration with exact gradients (`κGBar = 0`) and gradient-difference Hessian
error constant `κHBar = L * n ^ ((1 - 2 * β) / 2)`. -/
noncomputable def gradFDConfig {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    MCRMConfig n m where
  x₀ := x₀
  x₁ := x₁
  σ₁ := σ₁
  θ := θ
  α := α
  κGBar := 0
  κHBar := L * (n : ℝ) ^ ((1 - 2 * β) / 2)
  hσ₁ := hσ₁
  hθ := hθ
  hα := hα
  hκG := le_rfl
  hκH := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Definitional unfolding of `gradFDConfig`. -/
theorem gradFDConfig_def {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL =
      { x₀ := x₀, x₁ := x₁, σ₁ := σ₁, θ := θ, α := α,
        κGBar := 0, κHBar := L * (n : ℝ) ^ ((1 - 2 * β) / 2),
        hσ₁ := hσ₁, hθ := hθ, hα := hα, hκG := le_rfl,
        hκH := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg n) _) } := by
  rfl

/-- Initial auxiliary point of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_x₀ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).x₀ = x₀ := by
  rfl

/-- Starting iterate of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_x₁ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).x₁ = x₁ := by
  rfl

/-- Initial regularization parameter of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_σ₁ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).σ₁ = σ₁ := by
  rfl

/-- Subproblem tolerance of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_θ {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).θ = θ := by
  rfl

/-- Geometric scaling factor of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_α {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).α = α := by
  rfl

/-- Gradient error constant `κGBar = 0` of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_κGBar {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).κGBar = 0 := by
  rfl

/-- Hessian error constant `κHBar = L * n ^ ((1 - 2 * β) / 2)` of `gradFDConfig`. -/
@[simp, grind =]
theorem gradFDConfig_κHBar {n m : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (β σ₁ θ α L : ℝ) (hσ₁ : 0 < σ₁) (hθ : 0 ≤ θ) (hα : 1 < α) (hL : 0 ≤ L) :
    (gradFDConfig (m := m) x₀ x₁ β σ₁ θ α L hσ₁ hθ hα hL).κHBar =
      L * (n : ℝ) ^ ((1 - 2 * β) / 2) := by
  rfl

/-- Dimension- and `β`-independent base complexity constant for M-CRM with exact gradients and
gradient-difference Hessian approximations:
`((L + 2 * θ + (σ₁ + 2 * L * (1 + 3 * α) + 2 * L) * α) / 2) ^ (3 / 2 : ℝ)`. -/
noncomputable def gradFDBaseConst {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) : ℝ :=
  ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 3 * cfg.α) + 2 * L) * cfg.α) / 2 : ℝ) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `gradFDBaseConst`. -/
theorem gradFDBaseConst_def {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    gradFDBaseConst cfg L =
      ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 3 * cfg.α) + 2 * L) * cfg.α) / 2 : ℝ) ^
        (3 / 2 : ℝ) := by
  rfl

/-- Evaluation formula for `gradFDBaseConst`. -/
@[simp, grind =]
theorem gradFDBaseConst_apply {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    gradFDBaseConst cfg L =
      ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 3 * cfg.α) + 2 * L) * cfg.α) / 2 : ℝ) ^
        (3 / 2 : ℝ) := by
  rfl

/-- Nonnegativity `0 ≤ gradFDBaseConst cfg L` when `0 ≤ L`. -/
theorem gradFDBaseConst_nonneg {n m : ℕ} (cfg : MCRMConfig n m) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ gradFDBaseConst cfg L := by
  rw [gradFDBaseConst_def]
  have := cfg.hθ
  have := cfg.hσ₁
  have := cfg.hα
  positivity

/-- Explicit dimension-scaling upper bound on `deltaZero` when gradients are exact (`κGBar = 0`)
and Hessians use gradient differences (`κHBar = L * n ^ ((1 - 2 * β) / 2)`): for `n, m ≥ 1` and
`β ∈ [0, 1 / 2]`, `deltaZero cfg L ≤ gradFDBaseConst cfg L * n ^ (3 * (1 - 2 * β) / 4)`. -/
theorem deltaZero_le_of_gradFD {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {cfg : MCRMConfig n m} {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hG0 : cfg.κGBar = 0)
    (hH_beta : cfg.κHBar = maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) :
    let L := maxLipschitzConst L_vec
    deltaZero cfg L ≤ gradFDBaseConst cfg L * (n : ℝ) ^ (3 * (1 - 2 * β) / 4) := by
  intro L
  have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
  let E : ℝ := (n : ℝ) ^ ((1 - 2 * β) / 2)
  have hE_ge1 : 1 ≤ E := Real.one_le_rpow hn_ge1 (by linarith [hβ.2])
  have hE_nn : 0 ≤ E := zero_le_one.trans hE_ge1
  let b0 : ℝ := (L + 2 * cfg.θ + (cfg.σ₁ + 2 * L * (1 + 3 * cfg.α) + 2 * L) * cfg.α) / 2
  have hb0_nn : 0 ≤ b0 := by
    have := cfg.hθ
    have := cfg.hσ₁
    have := cfg.hα
    positivity
  let a0 : ℝ := (L + 2 * cfg.θ + (sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar) * cfg.α) / 2
  have ha0_nn : 0 ≤ a0 := by
    have := (sigmaMax_pos cfg hL_nn).le
    have := cfg.hθ
    have := cfg.hα
    have := cfg.hκG
    have := cfg.hκH
    positivity
  have ha0_le : a0 ≤ b0 * E := by
    have hident :
        b0 * E - a0 = ((L + 2 * cfg.θ + (cfg.σ₁ + 2 * L) * cfg.α) / 2) * (E - 1) := by
      dsimp only [a0, b0, E]
      rw [sigmaMax_apply, hG0, hH_beta]
      ring
    have hcoef_nn : 0 ≤ (L + 2 * cfg.θ + (cfg.σ₁ + 2 * L) * cfg.α) / 2 := by
      have := cfg.hθ
      have := cfg.hσ₁
      have := cfg.hα
      positivity
    linarith [mul_nonneg hcoef_nn (sub_nonneg.mpr hE_ge1)]
  rw [deltaZero_apply, gradFDBaseConst_apply]
  calc
    a0 ^ (3 / 2 : ℝ) ≤ (b0 * E) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ha0_nn ha0_le (by norm_num)
    _ = b0 ^ (3 / 2 : ℝ) * E ^ (3 / 2 : ℝ) := Real.mul_rpow hb0_nn hE_nn
    _ = b0 ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 * (1 - 2 * β) / 4) := by
      congr 1
      dsimp only [E]
      rw [← Real.rpow_mul hn_pos.le]
      congr 1
      ring

/-- Outer-iteration and function/gradient evaluation complexity of M-CRM with exact gradients
(`κGBar = 0`) and gradient-difference Hessians (`κHBar = L * n ^ ((1 - 2 * β) / 2)`): for
`β ∈ [0, 1 / 2]` and `ε > 0`, an `ε`-approximate Pareto critical point is reached within
`O(n ^ (3 * (1 - 2 * β) / 4) * ε ^ (-3 / 2))` outer iterations, the `(n + 2) * m`-weighted
evaluation count satisfies the logarithmic bound, the leading complexity product scales as at most
`3 * gradFDBaseConst cfg L * Δ₁ * m * n ^ ((7 - 6 * β) / 4) * ε ^ (-3 / 2)`, and at `β = 1 / 2`
both `κHBar = L` and `n ^ (3 * (1 - 2 * β) / 4) = 1` are independent of `n`. -/
theorem gradFD_MCRM_complexity {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hG0 : cfg.κGBar = 0)
    (hH_beta : cfg.κHBar = maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2))
    {ε : ℝ} (hε : 0 < ε) :
    let L := maxLipschitzConst L_vec
    let T_act := max 2 (1 + ⌈deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))⌉₊)
    let T_bound := max 2 (1 + ⌈gradFDBaseConst cfg L * deltaOne F F_star cfg *
      (n : ℝ) ^ (3 * (1 - 2 * β) / 4) * ε ^ (-(3 / 2 : ℝ))⌉₊)
    T_act ≤ T_bound ∧
      (∃ t ∈ Finset.Icc 2 T_bound, IsApproxParetoCritical F ε (tr.x t)) ∧
      (((n : ℝ) + 2) * (m : ℝ)) * ∑ t ∈ Finset.Icc 1 T_act, ((tr.iAcc t : ℝ) + 1) ≤
        (((n : ℝ) + 2) * (m : ℝ)) *
          (2 * (T_act : ℝ) + Real.logb cfg.α (sigmaMax cfg L) - Real.logb cfg.α cfg.σ₁) ∧
      (((n : ℝ) + 2) * (m : ℝ)) *
          (deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))) ≤
        3 * gradFDBaseConst cfg L * deltaOne F F_star cfg * (m : ℝ) *
          (n : ℝ) ^ ((7 - 6 * β) / 4) * ε ^ (-(3 / 2 : ℝ)) ∧
      (β = 1 / 2 → cfg.κHBar = L ∧ (n : ℝ) ^ (3 * (1 - 2 * β) / 4) = 1) := by
  intro L T_act T_bound
  have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
  have hd0 : deltaZero cfg L ≤ gradFDBaseConst cfg L * (n : ℝ) ^ (3 * (1 - 2 * β) / 4) :=
    deltaZero_le_of_gradFD hF hβ hG0 hH_beta
  have hd1_nn : 0 ≤ deltaOne F F_star cfg := deltaOne_nonneg hB cfg
  have heps_nn : 0 ≤ ε ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hε.le _
  have hprod_le :
      deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)) ≤
        gradFDBaseConst cfg L * deltaOne F F_star cfg *
          (n : ℝ) ^ (3 * (1 - 2 * β) / 4) * ε ^ (-(3 / 2 : ℝ)) := by
    calc
      deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))
          ≤ (gradFDBaseConst cfg L * (n : ℝ) ^ (3 * (1 - 2 * β) / 4)) *
              deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd0 hd1_nn) heps_nn
      _ = gradFDBaseConst cfg L * deltaOne F F_star cfg *
            (n : ℝ) ^ (3 * (1 - 2 * β) / 4) * ε ^ (-(3 / 2 : ℝ)) := by ring
  have hT_le : T_act ≤ T_bound :=
    max_le_max le_rfl (Nat.add_le_add_left (Nat.ceil_mono hprod_le) 1)
  refine ⟨hT_le, ?_, ?_, ?_, fun hβ_half ↦ ?_⟩
  · obtain ⟨t, ht_mem, hcrit⟩ := exists_approxParetoCritical_of_MCRMTrace hF hB tr hε
    exact ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht_mem).1,
      (Finset.mem_Icc.mp ht_mem).2.trans hT_le⟩, hcrit⟩
  · exact evalCount_le_logb hF tr (by positivity : 0 ≤ ((n : ℝ) + 2) * (m : ℝ)) T_act
  · have hn2_le : ((n : ℝ) + 2) * (m : ℝ) ≤ 3 * (n : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    have hprod_nn : 0 ≤ deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (deltaZero_nonneg cfg hL_nn) hd1_nn) heps_nn
    have hexp_mul :
        (n : ℝ) * (n : ℝ) ^ (3 * (1 - 2 * β) / 4) = (n : ℝ) ^ ((7 - 6 * β) / 4) := by
      rw [show (7 - 6 * β) / 4 = 1 + 3 * (1 - 2 * β) / 4 by ring,
        Real.rpow_add hn_pos, Real.rpow_one]
    calc
      (((n : ℝ) + 2) * (m : ℝ)) *
          (deltaZero cfg L * deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ)))
          ≤ (3 * (n : ℝ) * (m : ℝ)) *
              (gradFDBaseConst cfg L * deltaOne F F_star cfg *
                (n : ℝ) ^ (3 * (1 - 2 * β) / 4) * ε ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hn2_le hprod_le hprod_nn (by positivity)
      _ = 3 * gradFDBaseConst cfg L * deltaOne F F_star cfg * (m : ℝ) *
            ((n : ℝ) * (n : ℝ) ^ (3 * (1 - 2 * β) / 4)) * ε ^ (-(3 / 2 : ℝ)) := by ring
      _ = 3 * gradFDBaseConst cfg L * deltaOne F F_star cfg * (m : ℝ) *
            (n : ℝ) ^ ((7 - 6 * β) / 4) * ε ^ (-(3 / 2 : ℝ)) := by rw [hexp_mul]
  · refine ⟨?_, ?_⟩
    · rw [hH_beta, hβ_half, show (1 - 2 * (1 / 2 : ℝ)) / 2 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    · rw [hβ_half, show 3 * (1 - 2 * (1 / 2 : ℝ)) / 4 = 0 by norm_num, Real.rpow_zero]

end GradFDComplexity

section HessianFunctionFiniteDifferences

/-- Symmetric 4-point function-value finite-difference matrix `A_j` with entries
`(F_j(x + h(e_i + e_l)) - F_j(x + h(e_i - e_l)) - F_j(x + h(e_l - e_i)) +`
`F_j(x - h(e_i + e_l))) / (4 * h ^ 2)`. -/
noncomputable def symFourPtFDMatrix {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l ↦
    let ei := EuclideanSpace.single i (1 : ℝ)
    let el := EuclideanSpace.single l (1 : ℝ)
    (F (x + h • (ei + el)) j - F (x + h • (ei - el)) j -
      F (x + h • (el - ei)) j + F (x - h • (ei + el)) j) / (4 * h ^ 2)

/-- Definitional unfolding of `symFourPtFDMatrix`. -/
theorem symFourPtFDMatrix_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    symFourPtFDMatrix F h x j = Matrix.of fun i l ↦
      let ei := EuclideanSpace.single i (1 : ℝ)
      let el := EuclideanSpace.single l (1 : ℝ)
      (F (x + h • (ei + el)) j - F (x + h • (ei - el)) j -
        F (x + h • (el - ei)) j + F (x - h • (ei + el)) j) / (4 * h ^ 2) := by
  rfl

/-- Entry evaluation of `symFourPtFDMatrix`. -/
@[simp, grind =]
theorem symFourPtFDMatrix_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i l : Fin n) :
    symFourPtFDMatrix F h x j i l =
      (F (x + h • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single l (1 : ℝ))) j -
        F (x + h • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single l (1 : ℝ))) j -
        F (x + h • (EuclideanSpace.single l (1 : ℝ) - EuclideanSpace.single i (1 : ℝ))) j +
        F (x - h • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single l (1 : ℝ))) j) /
        (4 * h ^ 2) := by
  rfl

/-- Forward 4-point function-value finite-difference matrix `A_j` with entries
`(F_j(x + h(e_i + e_l)) - F_j(x + h e_i) - F_j(x + h e_l) + F_j(x)) / h ^ 2`. -/
noncomputable def fwdFourPtFDMatrix {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l ↦
    let ei := EuclideanSpace.single i (1 : ℝ)
    let el := EuclideanSpace.single l (1 : ℝ)
    (F (x + h • (ei + el)) j - F (x + h • ei) j - F (x + h • el) j + F x j) / h ^ 2

/-- Definitional unfolding of `fwdFourPtFDMatrix`. -/
theorem fwdFourPtFDMatrix_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    fwdFourPtFDMatrix F h x j = Matrix.of fun i l ↦
      let ei := EuclideanSpace.single i (1 : ℝ)
      let el := EuclideanSpace.single l (1 : ℝ)
      (F (x + h • (ei + el)) j - F (x + h • ei) j - F (x + h • el) j + F x j) / h ^ 2 := by
  rfl

/-- Entry evaluation of `fwdFourPtFDMatrix`. -/
@[simp, grind =]
theorem fwdFourPtFDMatrix_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i l : Fin n) :
    fwdFourPtFDMatrix F h x j i l =
      (F (x + h • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single l (1 : ℝ))) j -
        F (x + h • EuclideanSpace.single i (1 : ℝ)) j -
        F (x + h • EuclideanSpace.single l (1 : ℝ)) j + F x j) / h ^ 2 := by
  rfl

private theorem sum_norm_cubed_basis_le_sixteen {n : ℕ} (i l : Fin n) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    let el := EuclideanSpace.single l (1 : ℝ)
    2 * ‖ei + el‖ ^ 3 + 2 * ‖ei - el‖ ^ 3 ≤ 16 := by
  intro ei el
  by_cases hil : i = l
  · subst hil
    have hsub : ei - el = 0 := sub_self ei
    have hadd : ei + el = (2 : ℝ) • ei := (two_smul ℝ ei).symm
    rw [hsub, norm_zero, hadd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      norm_single_one]
    norm_num
  · have horth : ⟪ei, el⟫_ℝ = 0 := by
      simp [ei, el, EuclideanSpace.inner_single_right, hil]
    have hadd_sq : ‖ei + el‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, norm_single_one, norm_single_one, horth]
      norm_num
    have hsub_sq : ‖ei - el‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, norm_single_one, norm_single_one, horth]
      norm_num
    have hadd_le : ‖ei + el‖ ≤ 2 := by nlinarith [norm_nonneg (ei + el)]
    have hsub_le : ‖ei - el‖ ≤ 2 := by nlinarith [norm_nonneg (ei - el)]
    have hc1 : ‖ei + el‖ ^ 3 ≤ 4 := by
      calc ‖ei + el‖ ^ 3 = ‖ei + el‖ ^ 2 * ‖ei + el‖ := by ring
        _ = 2 * ‖ei + el‖ := by rw [hadd_sq]
        _ ≤ 2 * 2 := by linarith
        _ = 4 := by norm_num
    have hc2 : ‖ei - el‖ ^ 3 ≤ 4 := by
      calc ‖ei - el‖ ^ 3 = ‖ei - el‖ ^ 2 * ‖ei - el‖ := by ring
        _ = 2 * ‖ei - el‖ := by rw [hsub_sq]
        _ ≤ 2 * 2 := by linarith
        _ = 4 := by norm_num
    linarith

private theorem hessianMatrix_entry_eq_inner_hessianOp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (i l : Fin n) :
    Optimization.hessianMatrix f x i l =
      ⟪hessianOp f x (EuclideanSpace.single l (1 : ℝ)),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  rw [← toEuclideanCLM_hessianMatrix hf, inner_single_right]
  simp [toEuclideanCLM_apply]

/-- Operator-norm residual bound for the symmetrized symmetric 4-point function-value Hessian
under `HasLipschitzHessian F L_vec` and `0 < h`:
`‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x)) x j‖ ≤`
`(2 * n * L_vec j / 3) * h`. -/
theorem norm_hessResidual_symFourPtFD_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x)) x j‖ ≤
      (2 * (n : ℝ) * L_vec j / 3) * h := by
  have hf_at : ContDiffAt ℝ 2 (fun y ↦ F y j) x := (hF.contDiff j).contDiffAt
  have hc : 0 ≤ (2 * L_vec j / 3) * h := by have := hF.nonneg j; positivity
  refine (norm_hessResidual_symmetrize_le_of_entry_le hf_at hc fun i l ↦ ?_).trans_eq (by ring)
  let ei := EuclideanSpace.single i (1 : ℝ)
  let el := EuclideanSpace.single l (1 : ℝ)
  let g := gradient (fun y ↦ F y j) x
  let H := hessianOp (fun y ↦ F y j) x
  have hsa : ∀ u v, ⟪H u, v⟫_ℝ = ⟪H v, u⟫_ℝ := by
    intro u v
    have hs := isSelfAdjoint_hessianOp hf_at
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hs
    exact (hs u v).trans (real_inner_comm _ _)
  have r1 := abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x (x + h • (ei + el))
  have r2 := abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x (x + h • (ei - el))
  have r3 := abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x (x + h • (el - ei))
  have r4 := abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x (x - h • (ei + el))
  rw [add_sub_cancel_left] at r1 r2 r3
  rw [sub_sub_cancel_left] at r4
  have hpol :
      (1 / 2 : ℝ) * ⟪H (h • (ei + el)), h • (ei + el)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪H (h • (ei - el)), h • (ei - el)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪H (h • (el - ei)), h • (el - ei)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪H (-(h • (ei + el))), -(h • (ei + el))⟫_ℝ =
        4 * h ^ 2 * ⟪H el, ei⟫_ℝ := by
    simp only [map_neg, map_smul, map_add, map_sub, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right]
    have hsym : ⟪H ei, el⟫_ℝ = ⟪H el, ei⟫_ℝ := hsa ei el
    linarith [show h * (h * ⟪H ei, el⟫_ℝ) = h ^ 2 * ⟪H el, ei⟫_ℝ from by rw [hsym]; ring,
      show h * (h * ⟪H el, ei⟫_ℝ) = h ^ 2 * ⟪H el, ei⟫_ℝ from by ring]
  have hlin :
      ⟪g, h • (ei + el)⟫_ℝ - ⟪g, h • (ei - el)⟫_ℝ - ⟪g, h • (el - ei)⟫_ℝ +
          ⟪g, -(h • (ei + el))⟫_ℝ = 0 := by
    simp only [inner_neg_right, inner_smul_right, inner_add_right, inner_sub_right]
    ring
  let d1 := F (x + h • (ei + el)) j - F x j - ⟪g, h • (ei + el)⟫_ℝ -
    (1 / 2 : ℝ) * ⟪H (h • (ei + el)), h • (ei + el)⟫_ℝ
  let d2 := F (x + h • (ei - el)) j - F x j - ⟪g, h • (ei - el)⟫_ℝ -
    (1 / 2 : ℝ) * ⟪H (h • (ei - el)), h • (ei - el)⟫_ℝ
  let d3 := F (x + h • (el - ei)) j - F x j - ⟪g, h • (el - ei)⟫_ℝ -
    (1 / 2 : ℝ) * ⟪H (h • (el - ei)), h • (el - ei)⟫_ℝ
  let d4 := F (x - h • (ei + el)) j - F x j - ⟪g, -(h • (ei + el))⟫_ℝ -
    (1 / 2 : ℝ) * ⟪H (-(h • (ei + el))), -(h • (ei + el))⟫_ℝ
  have hcomb :
      F (x + h • (ei + el)) j - F (x + h • (ei - el)) j - F (x + h • (el - ei)) j +
          F (x - h • (ei + el)) j - 4 * h ^ 2 * ⟪H el, ei⟫_ℝ =
        d1 - d2 - d3 + d4 := by
    dsimp only [d1, d2, d3, d4]
    linarith [hpol, hlin]
  have hnorm3 :
      ‖h • (ei + el)‖ ^ 3 + ‖h • (ei - el)‖ ^ 3 + ‖h • (el - ei)‖ ^ 3 +
          ‖-(h • (ei + el))‖ ^ 3 ≤ 16 * h ^ 3 := by
    have hrev : ‖el - ei‖ = ‖ei - el‖ := norm_sub_rev el ei
    simp only [norm_neg, norm_smul, Real.norm_of_nonneg hh.le, mul_pow, hrev]
    have h16 := sum_norm_cubed_basis_le_sixteen i l
    dsimp only at h16
    nlinarith [pow_pos hh 3]
  have habs_comb : |d1 - d2 - d3 + d4| ≤ (8 * L_vec j / 3) * h ^ 3 := by
    have ht1 := abs_add_le (d1 - d2 - d3) d4
    have ht2 := abs_sub (d1 - d2) d3
    have ht3 := abs_sub d1 d2
    have hsum_r : |d1| + |d2| + |d3| + |d4| ≤
        (L_vec j / 6) * (‖h • (ei + el)‖ ^ 3 + ‖h • (ei - el)‖ ^ 3 +
          ‖h • (el - ei)‖ ^ 3 + ‖-(h • (ei + el))‖ ^ 3) := by
      linarith [r1, r2, r3, r4]
    have hmul_L := mul_le_mul_of_nonneg_left hnorm3
      (div_nonneg (hF.nonneg j) (by norm_num : (0 : ℝ) ≤ 6))
    linarith
  have hentry_eq :
      (symFourPtFDMatrix F h x j - Optimization.hessianMatrix (fun y ↦ F y j) x) i l =
        (d1 - d2 - d3 + d4) / (4 * h ^ 2) := by
    rw [Matrix.sub_apply, symFourPtFDMatrix_apply, hessianMatrix_entry_eq_inner_hessianOp hf_at]
    have h4h : (4 * h ^ 2 : ℝ) ≠ 0 := by positivity
    change (F (x + h • (ei + el)) j - F (x + h • (ei - el)) j - F (x + h • (el - ei)) j +
        F (x - h • (ei + el)) j) / (4 * h ^ 2) - ⟪H el, ei⟫_ℝ = _
    rw [← hcomb]
    field_simp [h4h]
  rw [hentry_eq, abs_div, abs_of_pos (by positivity : 0 < 4 * h ^ 2),
    div_le_iff₀ (by positivity)]
  linarith [show (2 * L_vec j / 3) * h * (4 * h ^ 2) = (8 * L_vec j / 3) * h ^ 3 from by ring]

/-- Inner-step Hessian residual bound for `symFourPtFDMatrix` under
`HasLipschitzHessian F L_vec`: taking
`h = 3 * ‖x_curr - x_prev‖ / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1))` with `0 ≤ β`, `1 < α`, and
`x_curr ≠ x_prev` yields
`‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x_curr)) x_curr j‖ ≤`
`(maxLipschitzConst L_vec * n ^ (1 - β)) / α ^ (i - 1) * ‖x_curr - x_prev‖`. -/
theorem norm_hessResidual_symFourPtFD_step {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {β α : ℝ} (_hβ : 0 ≤ β) (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev) (j : Fin m) :
    let h := 3 * ‖x_curr - x_prev‖ / (2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1))
    ‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x_curr)) x_curr j‖ ≤
      (maxLipschitzConst L_vec * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) *
        ‖x_curr - x_prev‖ := by
  intro h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα_pow : 0 < α ^ ((i : ℤ) - 1) := zpow_pos (zero_lt_one.trans hα) _
  have hden_pos : 0 < 2 * (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) :=
    mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hn_pos β)) hα_pow
  have hdx_pos : 0 < ‖x_curr - x_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh_pos : 0 < h := div_pos (by positivity) hden_pos
  have hrpow_div : (n : ℝ) / (n : ℝ) ^ β = (n : ℝ) ^ (1 - β) := by
    rw [Real.rpow_sub hn_pos 1 β, Real.rpow_one]
  have hLj_le : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
  calc
    ‖hessResidual F (symmetrizeFDMatrix (symFourPtFDMatrix F h x_curr)) x_curr j‖
        ≤ (2 * (n : ℝ) * L_vec j / 3) * h :=
          norm_hessResidual_symFourPtFD_le hF hh_pos x_curr j
    _ = L_vec j * ((n : ℝ) / (n : ℝ) ^ β) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
        simp only [h]
        field_simp [hα_pow.ne', (Real.rpow_pos_of_pos hn_pos β).ne']
    _ = (L_vec j * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
        rw [hrpow_div]
    _ ≤ (maxLipschitzConst L_vec * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ := by
        have := hα_pow.le
        have := (Real.rpow_pos_of_pos hn_pos (1 - β)).le
        gcongr

/-- Sharp operator-norm residual bound for the symmetrized forward 4-point function-value Hessian
under `HasLipschitzHessian F L_vec` and `0 < h`:
`‖hessResidual F (symmetrizeFDMatrix (fwdFourPtFDMatrix F h x)) x j‖ ≤ n * L_vec j * h`. -/
theorem norm_hessResidual_fwdFourPtFD_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖hessResidual F (symmetrizeFDMatrix (fwdFourPtFDMatrix F h x)) x j‖ ≤
      (n : ℝ) * L_vec j * h := by
  have hf_at : ContDiffAt ℝ 2 (fun y ↦ F y j) x := (hF.contDiff j).contDiffAt
  have hc : 0 ≤ L_vec j * h := mul_nonneg (hF.nonneg j) hh.le
  refine (norm_hessResidual_symmetrize_le_of_entry_le hf_at hc fun i l ↦ ?_).trans_eq (by ring)
  let ei := EuclideanSpace.single i (1 : ℝ)
  let el := EuclideanSpace.single l (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ F y j
  have hdiff : Differentiable ℝ f := (hF.contDiff j).differentiable (by norm_num)
  let ψ : ℝ → ℝ := fun s ↦
    f (x + s • (h • ei) + h • el) - f (x + s • (h • ei)) - s * (h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ)
  let dψ : ℝ → ℝ := fun s ↦
    ⟪gradient f (x + s • (h • ei) + h • el) - gradient f (x + s • (h • ei)) -
      hessianOp f x (h • el), h • ei⟫_ℝ
  have hderiv : ∀ s : ℝ, HasDerivAt ψ (dψ s) s := by
    intro s
    have hp0 : HasDerivAt (fun t : ℝ ↦ x + t • (h • ei)) (h • ei) s := by
      have h0 : HasDerivAt (fun t : ℝ ↦ t • (h • ei)) ((1 : ℝ) • (h • ei)) s :=
        (hasDerivAt_id' s).smul_const (h • ei)
      simpa only [one_smul] using h0.const_add x
    have hp1 : HasDerivAt (fun t : ℝ ↦ x + t • (h • ei) + h • el) (h • ei) s :=
      hp0.add_const (h • el)
    have hd1 : HasDerivAt (fun t : ℝ ↦ f (x + t • (h • ei) + h • el))
        ⟪gradient f (x + s • (h • ei) + h • el), h • ei⟫_ℝ s := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hdiff (x + s • (h • ei) + h • el)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hp1
    have hd2 : HasDerivAt (fun t : ℝ ↦ f (x + t • (h • ei)))
        ⟪gradient f (x + s • (h • ei)), h • ei⟫_ℝ s := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hdiff (x + s • (h • ei))).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hp0
    have hd3 : HasDerivAt (fun t : ℝ ↦ t * (h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ))
        (h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const _
    have hinner_h : ⟪hessianOp f x (h • el), h • ei⟫_ℝ = h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ := by
      rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    convert (hd1.sub hd2).sub hd3 using 1
    simp only [dψ, inner_sub_left, hinner_h]
  have hcont_grad : Continuous (gradient f) := by
    let toDualInv :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    have heq : gradient f = toDualInv ∘ fderiv ℝ f := rfl
    rw [heq]
    exact toDualInv.continuous.comp ((hF.contDiff j).continuous_fderiv (by norm_num))
  have hcont_dψ : Continuous dψ := by
    refine Continuous.inner ?_ continuous_const
    exact ((hcont_grad.comp ((continuous_const.add
      (continuous_id.smul continuous_const)).add continuous_const)).sub
      (hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const)))).sub
      continuous_const
  have hftc : ψ 1 - ψ 0 = ∫ s in (0 : ℝ)..1, dψ s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hcont_dψ.intervalIntegrable 0 1)).symm
  have hψ_diff :
      ψ 1 - ψ 0 =
        F (x + h • (ei + el)) j - F (x + h • ei) j - F (x + h • el) j + F x j -
          h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ := by
    have hadd_smul : x + h • ei + h • el = x + h • (ei + el) := by
      rw [smul_add, add_assoc]
    simp only [ψ, f, one_smul, one_mul, zero_smul, add_zero, zero_mul]
    rw [hadd_smul]
    ring
  have hdψ_abs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |dψ s| ≤ (L_vec j / 2) * h ^ 3 + (L_vec j * h ^ 3) * s := by
    intro s hs
    let z := x + s • (h • ei)
    have hsplit_v :
        gradient f (z + h • el) - gradient f z - hessianOp f x (h • el) =
          (gradient f (z + h • el) - gradient f z - hessianOp f z (h • el)) +
            (hessianOp f z - hessianOp f x) (h • el) := by
      simp only [sub_apply]
      abel
    have hb1 := norm_grad_sub_hessianOp_le (hF.contDiff j) (hF.lipschitz j) z (z + h • el)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hb1
    have hb2 : ‖(hessianOp f z - hessianOp f x) (h • el)‖ ≤ L_vec j * h ^ 2 * s := by
      have hop := ContinuousLinearMap.le_opNorm (hessianOp f z - hessianOp f x) (h • el)
      have hlip := hF.lipschitz j z x
      have hz : ‖z - x‖ = s * h := by
        rw [show z - x = s • (h • ei) from add_sub_cancel_left _ _, norm_smul, norm_smul,
          Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hh.le, norm_single_one, mul_one]
      have hel : ‖h • el‖ = h := by
        rw [norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one]
      rw [hz] at hlip
      rw [hel] at hop
      calc
        ‖(hessianOp f z - hessianOp f x) (h • el)‖
            ≤ (L_vec j * (s * h)) * h := hop.trans (mul_le_mul_of_nonneg_right hlip hh.le)
        _ = L_vec j * h ^ 2 * s := by ring
    have hcs := abs_real_inner_le_norm
      (gradient f (z + h • el) - gradient f z - hessianOp f x (h • el)) (h • ei)
    have hei : ‖h • ei‖ = h := by
      rw [norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one]
    have htri := norm_add_le (gradient f (z + h • el) - gradient f z - hessianOp f z (h • el))
      ((hessianOp f z - hessianOp f x) (h • el))
    rw [← hsplit_v] at htri
    rw [hei] at hcs
    calc
      |dψ s| ≤ ((L_vec j / 2) * h ^ 2 + L_vec j * h ^ 2 * s) * h :=
        hcs.trans (mul_le_mul_of_nonneg_right (htri.trans (add_le_add hb1 hb2)) hh.le)
      _ = (L_vec j / 2) * h ^ 3 + (L_vec j * h ^ 3) * s := by ring
  have habs_num :
      |F (x + h • (ei + el)) j - F (x + h • ei) j - F (x + h • el) j + F x j -
          h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ| ≤ L_vec j * h ^ 3 := by
    rw [← hψ_diff, hftc]
    calc
      |∫ s in (0 : ℝ)..1, dψ s| ≤ ∫ s in (0 : ℝ)..1, |dψ s| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, ((L_vec j / 2) * h ^ 3 + (L_vec j * h ^ 3) * s) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hcont_dψ.abs.intervalIntegrable 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1) hdψ_abs
      _ = L_vec j * h ^ 3 := by
        rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
            (Continuous.intervalIntegrable (by fun_prop) 0 1),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul (μ := MeasureTheory.volume)
            (L_vec j * h ^ 3) (fun s : ℝ ↦ s), integral_id]
        ring
  have hentry_eq :
      (fwdFourPtFDMatrix F h x j - Optimization.hessianMatrix f x) i l =
        (F (x + h • (ei + el)) j - F (x + h • ei) j - F (x + h • el) j + F x j -
          h ^ 2 * ⟪hessianOp f x el, ei⟫_ℝ) / h ^ 2 := by
    rw [Matrix.sub_apply, fwdFourPtFDMatrix_apply, hessianMatrix_entry_eq_inner_hessianOp hf_at]
    have hh2 : (h ^ 2 : ℝ) ≠ 0 := by positivity
    change (F (x + h • (ei + el)) j - F (x + h • ei) j - F (x + h • el) j + F x j) / h ^ 2 -
        ⟪hessianOp f x el, ei⟫_ℝ = _
    field_simp [hh2]
  rw [hentry_eq, abs_div, abs_of_pos (by positivity : 0 < h ^ 2), div_le_iff₀ (by positivity)]
  linarith [show L_vec j * h * h ^ 2 = L_vec j * h ^ 3 from by ring]

/-- Inner-step Hessian residual bound for `fwdFourPtFDMatrix` under
`HasLipschitzHessian F L_vec`: taking
`h = ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))` with `0 ≤ β`, `1 < α`, and
`x_curr ≠ x_prev` yields
`‖hessResidual F (symmetrizeFDMatrix (fwdFourPtFDMatrix F h x_curr)) x_curr j‖ ≤`
`(maxLipschitzConst L_vec * n ^ (1 - β)) / α ^ (i - 1) * ‖x_curr - x_prev‖`. -/
theorem norm_hessResidual_fwdFourPtFD_step {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {β α : ℝ} (_hβ : 0 ≤ β) (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev) (j : Fin m) :
    let h := ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))
    ‖hessResidual F (symmetrizeFDMatrix (fwdFourPtFDMatrix F h x_curr)) x_curr j‖ ≤
      (maxLipschitzConst L_vec * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) *
        ‖x_curr - x_prev‖ := by
  intro h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα_pow : 0 < α ^ ((i : ℤ) - 1) := zpow_pos (zero_lt_one.trans hα) _
  have hden_pos : 0 < (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β) hα_pow
  have hdx_pos : 0 < ‖x_curr - x_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh_pos : 0 < h := div_pos hdx_pos hden_pos
  have hrpow_div : (n : ℝ) / (n : ℝ) ^ β = (n : ℝ) ^ (1 - β) := by
    rw [Real.rpow_sub hn_pos 1 β, Real.rpow_one]
  have hLj_le : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
  calc
    ‖hessResidual F (symmetrizeFDMatrix (fwdFourPtFDMatrix F h x_curr)) x_curr j‖
        ≤ (n : ℝ) * L_vec j * h := norm_hessResidual_fwdFourPtFD_le hF hh_pos x_curr j
    _ = L_vec j * ((n : ℝ) / (n : ℝ) ^ β) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
        simp only [h]
        field_simp [hα_pow.ne', (Real.rpow_pos_of_pos hn_pos β).ne']
    _ = (L_vec j * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ := by
        rw [hrpow_div]
    _ ≤ (maxLipschitzConst L_vec * (n : ℝ) ^ (1 - β)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ := by
        have := hα_pow.le
        have := (Real.rpow_pos_of_pos hn_pos (1 - β)).le
        gcongr

end HessianFunctionFiniteDifferences

end Papers.arxiv_2506_08181
