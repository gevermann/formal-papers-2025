module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_23024.Errata
public import Papers.arxiv_2506_23024.PDETheory

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# PDE Collocation Non-Vacuity Witnesses and Counterexamples for Errata 5 and 6

Provides concrete non-degenerate witnesses for the repaired PDE collocation theorems in
`PDETheory.lean` together with compiling counterexamples on canonical carriers for Notes 5 and 6
of `arXiv:2506.23024v1` (Appendix D.2):
1. `N = 2` non-degenerate linear ODE collocation witnesses for `bwler_pde_formal_nodalSurrogate`
   and `cor_fd_pde_repaired` (`witnessOp`, `witnessSurrogate`, `witness_opBias_pos`,
   `witness_bwler_pde_bound`, `witness_cor_fd_pde_bound`);
2. Note 5 counterexample (`not_bwler_pde_formal_unrepaired`): disproving the unrepaired bias term
   `M_u * Λ_N * ε_op(N)` in Theorem D.8 (Eq. (9)), which omits the collocation-matrix inversion
   factor `‖ATilde⁻¹‖`;
3. Note 6 counterexample (`opBias_cglFornberg_deriv_quadratic_lower_bound`,
   `not_opBias_cglFornberg_isBigO_inv`): showing that on degree-`N` unit-ball polynomials,
   `opBias N (∂_x) (cglFornbergSurrogate N 1 1 ...)` grows at least as `N^2 / 2` for all `N ≥ 2`,
   disproving the paper's claim `ε_op(N) = O(N^{-(k+1-d)})` in Corollary D.9.

## Source correspondence

* `sections/appendix/theory/pde.tex` (`arXiv:2506.23024v1`,
  Appendix D.2): Definition D.6, Definition D.7, Theorem D.8 / Eq. (9) (Note 5), Corollary D.9
  (Note 6).
-/

public section

namespace Papers.arxiv_2506_23024

open Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial

/-! ### Section 1: Concrete Non-Degenerate `N = 2` Linear ODE Collocation Witnesses -/

section PDEWitnesses

/-- First-order linear ODE operator `L u = u + u'` on `[-1, 1]`. -/
def witnessOp : LinearDiffOp 1 where coeff _ _ := 1

/-- Definitional formula for `witnessOp`. -/
theorem witnessOp_def : witnessOp = ⟨fun _ _ ↦ 1⟩ := by rfl

/-- Explicit pointwise action `witnessOp.apply u x = u x + deriv u x`. -/
theorem witnessOp_apply (u : ℝ → ℝ) (x : ℝ) : witnessOp.apply u x = u x + deriv u x := by
  rw [LinearDiffOp.apply_def, Fin.sum_univ_two]
  simp [witnessOp, iteratedDeriv_zero, iteratedDeriv_one]

/-- Three-point first-derivative FD matrix on the `N = 2` CGL grid `{1, 0, -1}`. -/
noncomputable def witnessDiffMatrix : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 1 / 2 | 1, 1 => 0 | 1, 2 => -1 / 2
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -1

/-- Three-point nodal finite-difference surrogate for `witnessOp` on the `N = 2` CGL grid. -/
noncomputable def witnessSurrogate : (ℝ → ℝ) → ℝ → ℝ :=
  nodalDiffSurrogate 2 1 witnessOp witnessDiffMatrix

/-- Definitional formula for `witnessSurrogate`. -/
theorem witnessSurrogate_def :
    witnessSurrogate = nodalDiffSurrogate 2 1 witnessOp witnessDiffMatrix := by rfl

private lemma posDef_transpose_mul_self_of_det_ne_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hdet : A.det ≠ 0) : (Aᵀ * A).PosDef := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
    calc x = (A⁻¹ * A) *ᵥ x := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x A⁻¹ A).symm
      _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [hxy]
      _ = (A⁻¹ * A) *ᵥ y := Matrix.mulVec_mulVec y A⁻¹ A
      _ = y := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A hinj

private lemma norm_cexp_bernsteinEllipse_two_le {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse 2) :
    ‖Complex.exp z‖ ≤ Real.exp (5 / 4) := by
  rw [Complex.bernsteinEllipse_def] at hz; rcases hz with ⟨w, ⟨hw1, hw2⟩, rfl⟩
  have hw_pos : 0 < ‖w‖ := lt_trans (by norm_num) hw1
  have h2 : ‖Complex.joukowsky w‖ ≤ (‖w‖ + ‖w‖⁻¹) / 2 := by
    rw [Complex.joukowsky_def, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans_eq (by rw [norm_inv])) (by norm_num)
  have h3 : (‖w‖ + ‖w‖⁻¹) / 2 ≤ 5 / 4 := by
    have hdiff : 5 / 4 - (‖w‖ + ‖w‖⁻¹) / 2 = (2 - ‖w‖) * (2 * ‖w‖ - 1) / (4 * ‖w‖) := by
      field_simp [hw_pos.ne']; ring
    norm_num at hw1
    have hnum : 0 ≤ (2 - ‖w‖) * (2 * ‖w‖ - 1) / (4 * ‖w‖) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (h2.trans h3))

/-- Determinant of the `N = 2` witness collocation matrix equals `1`. -/
theorem witness_collocation_det : (pdeCollocationMatrix 2 witnessSurrogate).det = 1 := by
  have hM : pdeCollocationMatrix 2 witnessSurrogate = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 1 / 2 | 1, 1 => 1 | 1, 2 => -1 / 2
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 := by
    ext i j; rw [pdeCollocationMatrix_apply, witnessSurrogate_def, nodalDiffSurrogate_node,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [witnessOp, witnessDiffMatrix, Matrix.one_apply,
      Matrix.mulVec, dotProduct, barycentricBasis_node]; norm_num
  rw [hM, Matrix.det_fin_three]; norm_num

/-- Positive definiteness of `ATildeᵀ * ATilde` for `witnessSurrogate`. -/
theorem witness_posDef :
    ((pdeCollocationMatrix 2 witnessSurrogate)ᵀ *
      pdeCollocationMatrix 2 witnessSurrogate).PosDef :=
  posDef_transpose_mul_self_of_det_ne_zero (by rw [witness_collocation_det]; norm_num)

/-- Non-degeneracy: `0 < opBias 2 witnessOp.apply witnessSurrogate` (witnessed by `x^2` at `1`). -/
theorem witness_opBias_pos : 0 < opBias 2 witnessOp.apply witnessSurrogate := by
  have hBdd : BddAbove (opBiasSet 2 witnessOp.apply witnessSurrogate) :=
    opBiasSet_bddAbove_of_linearDiffOp 2 witnessOp (fun _ ↦ continuousOn_const)
      witnessSurrogate (nodalDiffSurrogate_barycentricEval 2 1 witnessOp witnessDiffMatrix)
      (continuousOn_nodalDiffSurrogate_barycentricBasis 2 1 witnessOp
        (fun _ ↦ continuousOn_const) witnessDiffMatrix)
  let p : ℝ[X] := Polynomial.X ^ 2
  have hcgl0 : cglNode 2 0 = 1 := cglNode_zero 2
  have hcgl1 : cglNode 2 1 = 0 := by rw [cglNode_def]; simp [Real.cos_pi_div_two]
  have hcgl2 : cglNode 2 2 = -1 := cglNode_last (N := 2) (by omega)
  have hL : witnessOp.apply (fun y ↦ p.eval y) 1 = 3 := by
    rw [witnessOp_apply]; have hd : deriv (fun y : ℝ ↦ y ^ 2) 1 = 2 := by simp
    dsimp [p]; simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, hd]; norm_num
  have hLT : witnessSurrogate (fun y ↦ p.eval y) 1 = 2 := by
    rw [← hcgl0, witnessSurrogate_def, nodalDiffSurrogate_node, Fin.sum_univ_two]
    simp only [witnessOp, one_mul, p, Polynomial.eval_pow, Polynomial.eval_X, Matrix.mulVec,
      dotProduct, witnessDiffMatrix, Matrix.one_apply]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hcgl0, hcgl1, hcgl2]; norm_num
  exact zero_lt_one.trans_le (le_csSup hBdd ⟨p, by
      dsimp [p]; rw [Polynomial.degree_X_pow]; exact le_rfl,
    fun x hx ↦ by dsimp [p]; simp only [Polynomial.eval_pow, Polynomial.eval_X, abs_pow]
                  exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx),
    1, ⟨by norm_num, by norm_num⟩, by rw [hL, hLT]; norm_num⟩)

/-- Concrete non-degenerate `N = 2` instantiation of `bwler_pde_formal_nodalSurrogate` on
`L u = u + u' = 2 exp(x)` with analytic extension `Complex.exp` on `Complex.bernsteinEllipse 2`. -/
theorem witness_bwler_pde_bound (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let ATilde := pdeCollocationMatrix 2 witnessSurrogate
    let bTilde := collocationRHS 2 (fun y ↦ 2 * Real.exp y); let θHat := ATilde⁻¹ *ᵥ bTilde
    let η := (2 + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
    let θt := leastSquaresGD (2 + 1) ATilde bTilde η 0 t
    let E₀ := 4 * Real.exp (5 / 4) * (2 : ℝ) ^ (-(2 : ℤ)) / ((2 : ℝ) - 1)
    |Real.exp x - barycentricEval 2 θt x| ≤ E₀ + lebesgueConstant 2 * ‖ATilde⁻¹‖ *
      Real.sqrt (2 + 1 : ℝ) * (pdeDerivInterpBound witnessOp 2 2 (Real.exp (5 / 4)) +
        opBias 2 witnessOp.apply witnessSurrogate * (Real.exp (5 / 4) + E₀)) +
      lebesgueConstant 2 * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) :=
  bwler_pde_formal_nodalSurrogate (N := 2) (d := 1) (by omega) witnessOp
    (fun _ ↦ continuousOn_const) witnessDiffMatrix (by norm_num : (1 : ℝ) < 2)
    Complex.differentiable_exp.differentiableOn
    (fun y _ ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun _ hz ↦ norm_cexp_bernsteinEllipse_two_le hz)
    (u := Real.exp) (g := fun y ↦ 2 * Real.exp y)
    (fun y _ ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_re])
    (fun i ↦ by rw [witnessOp_apply, Real.deriv_exp]; ring) witness_posDef t hx

private lemma fornberg_two_point_deriv {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) (c : Fin 2) :
    NumericalAnalysis.fornbergDiffMatrix y 1 c 0 = (y 0 - y 1)⁻¹ ∧
      NumericalAnalysis.fornbergDiffMatrix y 1 c 1 = -(y 0 - y 1)⁻¹ := by
  have hinj : Function.Injective y := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hy | exact absurd hab.symm hy
  have hlin : (NumericalAnalysis.fornbergDiffMatrix y 1 *ᵥ y) c = 1 := by
    have he := NumericalAnalysis.fornbergDiffMatrix_mulVec_eval hinj (k := 1) Polynomial.X
      (by simp) c
    simpa [Polynomial.derivative_X] using he
  have hconst : (NumericalAnalysis.fornbergDiffMatrix y 1 *ᵥ fun _ ↦ (1 : ℝ)) c = 0 := by
    have he := NumericalAnalysis.fornbergDiffMatrix_mulVec_eval hinj (k := 1) (1 : ℝ[X])
      (by simp) c
    simpa using he
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one] at hlin hconst
  have h1 : NumericalAnalysis.fornbergDiffMatrix y 1 c 1 =
      -NumericalAnalysis.fornbergDiffMatrix y 1 c 0 := by linarith
  have h0' : NumericalAnalysis.fornbergDiffMatrix y 1 c 0 = (y 0 - y 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [h1] at hlin; linarith)
  exact ⟨h0', by rw [h1, h0']⟩

/-- Concrete non-degenerate `N = 2, d = 1, k = 1` instantiation of `cor_fd_pde_repaired` for
`cglFornbergSurrogate` on `witnessOp` (`L u = u + u' = 2 exp(x)`). -/
theorem witness_cor_fd_pde_bound (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let ATilde :=
      pdeCollocationMatrix 2 (cglFornbergSurrogate 2 1 1 (by omega) (by omega) witnessOp)
    let bTilde := collocationRHS 2 (fun y ↦ 2 * Real.exp y); let θHat := ATilde⁻¹ *ᵥ bTilde
    let η := (2 + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
    let θt := leastSquaresGD (2 + 1) ATilde bTilde η 0 t
    |Real.exp x - barycentricEval 2 θt x| ≤ 4 * Real.exp (5 / 4) * (2 : ℝ) ^ (-(2 : ℤ)) / (2 - 1) +
      lebesgueConstant 2 * ‖ATilde⁻¹‖ * Real.sqrt (2 + 1 : ℝ) *
        (cglFornbergTruncConst witnessOp 1 2 (Real.exp (5 / 4)) * (2 : ℝ) ^ (-(1 : ℤ))) +
      lebesgueConstant 2 * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
  have hcgl0 : cglNode 2 0 = 1 := cglNode_zero 2
  have hcgl1 : cglNode 2 1 = 0 := by rw [cglNode_def]; simp [Real.cos_pi_div_two]
  have hcgl2 : cglNode 2 2 = -1 := cglNode_last (N := 2) (by omega)
  have hA : pdeCollocationMatrix 2 (cglFornbergSurrogate 2 1 1 (by omega) (by omega) witnessOp) =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => -1
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 := by
    have h01 : (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 0) 0 = 1 ∧
        (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 0) 1 = 0 := by
      simp [cglLocalStencil_def, hcgl0, hcgl1]
    have h12 : (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 1) 0 = 0 ∧
        (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 1) 1 = -1 := by
      simp [cglLocalStencil_def, hcgl1, hcgl2]
    have h22 : (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 2) 0 = 0 ∧
        (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 2) 1 = -1 := by
      simp [cglLocalStencil_def, hcgl1, hcgl2]
    have hf0 := fornberg_two_point_deriv (y := cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 0)
      (by rw [h01.1, h01.2]; norm_num) (cglLocalCenter 2 2 (by omega) (by omega) 0)
    have hf1 := fornberg_two_point_deriv (y := cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 1)
      (by rw [h12.1, h12.2]; norm_num) (cglLocalCenter 2 2 (by omega) (by omega) 1)
    have hf2 := fornberg_two_point_deriv (y := cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 2)
      (by rw [h22.1, h22.2]; norm_num) (cglLocalCenter 2 2 (by omega) (by omega) 2)
    rw [h01.1, h01.2] at hf0; rw [h12.1, h12.2] at hf1; rw [h22.1, h22.2] at hf2
    ext i j
    rw [pdeCollocationMatrix_apply, cglFornbergSurrogate_def, nodalDiffSurrogate_node,
      Fin.sum_univ_two]
    simp only [witnessOp, one_mul, cglFornbergMatrix_def, Fin.val_zero, Fin.val_one,
      localFornbergMatrix_mulVec]
    have hzero : (NumericalAnalysis.fornbergDiffMatrix
        (cglNode 2 ∘ cglLocalStencil 2 1 (by omega) i) 0 *ᵥ
          fun r ↦ barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 1 (by omega) i r)))
        (cglLocalCenter 2 1 (by omega) (by omega) i) = if i = j then 1 else 0 := by
      rw [NumericalAnalysis.fornbergDiffMatrix_zero
          ((injective_cglNode 2).comp (injective_cglLocalStencil 2 1 (by omega) i)),
        Matrix.one_mulVec, cglLocalStencil_center, barycentricBasis_node]
      simp [eq_comm]
    rw [hzero]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      add_zero, Fin.succ_zero_eq_one]
    fin_cases i
    · change (if (0 : Fin 3) = j then (1 : ℝ) else 0) +
        (NumericalAnalysis.fornbergDiffMatrix (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 0) 1
            (cglLocalCenter 2 2 (by omega) (by omega) 0) 0 *
            barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 2 (by omega) 0 0)) +
          NumericalAnalysis.fornbergDiffMatrix (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 0) 1
            (cglLocalCenter 2 2 (by omega) (by omega) 0) 1 *
            barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 2 (by omega) 0 1))) = _
      rw [hf0.1, hf0.2]
      fin_cases j <;> simp [cglLocalStencil_def, barycentricBasis_node, -cglNode_zero]; norm_num
    · change (if (1 : Fin 3) = j then (1 : ℝ) else 0) +
        (NumericalAnalysis.fornbergDiffMatrix (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 1) 1
            (cglLocalCenter 2 2 (by omega) (by omega) 1) 0 *
            barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 2 (by omega) 1 0)) +
          NumericalAnalysis.fornbergDiffMatrix (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 1) 1
            (cglLocalCenter 2 2 (by omega) (by omega) 1) 1 *
            barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 2 (by omega) 1 1))) = _
      rw [hf1.1, hf1.2]
      fin_cases j <;> simp [cglLocalStencil_def, barycentricBasis_node, -cglNode_zero]; norm_num
    · change (if (2 : Fin 3) = j then (1 : ℝ) else 0) +
        (NumericalAnalysis.fornbergDiffMatrix (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 2) 1
            (cglLocalCenter 2 2 (by omega) (by omega) 2) 0 *
            barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 2 (by omega) 2 0)) +
          NumericalAnalysis.fornbergDiffMatrix (cglNode 2 ∘ cglLocalStencil 2 2 (by omega) 2) 1
            (cglLocalCenter 2 2 (by omega) (by omega) 2) 1 *
            barycentricBasis 2 j (cglNode 2 (cglLocalStencil 2 2 (by omega) 2 1))) = _
      rw [hf2.1, hf2.2]
      fin_cases j <;> simp [cglLocalStencil_def, barycentricBasis_node, -cglNode_zero]
  have hPD : ((pdeCollocationMatrix 2 (cglFornbergSurrogate 2 1 1 (by omega) (by omega)
      witnessOp))ᵀ * pdeCollocationMatrix 2 (cglFornbergSurrogate 2 1 1 (by omega) (by omega)
        witnessOp)).PosDef :=
    posDef_transpose_mul_self_of_det_ne_zero (by rw [hA, Matrix.det_fin_three]; norm_num)
  exact cor_fd_pde_repaired (N := 2) (d := 1) (k := 1) (by omega) (by omega) (by omega) witnessOp
    (fun _ ↦ continuousOn_const) (by norm_num : (1 : ℝ) < 2)
    Complex.differentiable_exp.differentiableOn
    (fun y _ ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun _ hz ↦ norm_cexp_bernsteinEllipse_two_le hz)
    (u := Real.exp) (g := fun y ↦ 2 * Real.exp y)
    (fun y _ ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_re])
    (fun i ↦ by rw [witnessOp_apply, Real.deriv_exp]; ring) hPD t hx

end PDEWitnesses

/-! ### Section 2: Counterexample to Unrepaired Theorem D.8 (Note 5) -/

section Erratum5Counterexample

/-- First-order ODE operator `L u = (1 / 10) u + (1 / 10) u'` for the Note 5 counterexample. -/
noncomputable def erratum5Op : LinearDiffOp 1 where coeff _ _ := 1 / 10

/-- Surrogate operator `LTilde u = (1 / 20) u + (1 / 10) u'` for the Note 5 counterexample. -/
noncomputable def erratum5SurrogateOp : LinearDiffOp 1 where
  coeff
    | ⟨0, _⟩, _ => 1 / 20
    | ⟨1, _⟩, _ => 1 / 10

/-- **Disproof of unrepaired Theorem D.8 (Eq. (9), Note 5)**:
for `N = 1`, `d = 1`, `L u = (1/10) u + (1/10) u'`, `LTilde u = (1/20) u + (1/10) u'`,
`u(x) = 1` (`F(z) = 1`, `ρ = 100`, `M_u = 1`), and `g(x) = 1/10`, all standing hypotheses of
Theorem D.8 hold (including `(ATildeᵀ * ATilde).PosDef` and exact agreement between
the paper's step size `1 / λ_max(ATildeᵀ ATilde)` and the optimal scaled step size
`(N + 1) / (2 λ_max(ATildeᵀ ATilde))`), with `opBias 1 L LTilde = 1 / 20`, yet for sufficiently
large `t`, `|u 1 - u_1^{(t)}(1)|` strictly exceeds the paper's unrepaired bound
`2 M_u / (ρ^N - 1) + M_u * Λ_N * ε_op(N) + Λ_N * ‖θ*‖₂ * exp(-t / κ²(ATilde))`. -/
theorem not_bwler_pde_formal_unrepaired :
    let ATilde := pdeCollocationMatrix 1 erratum5SurrogateOp.apply
    let bTilde := collocationRHS 1 (fun _ ↦ (1 / 10 : ℝ))
    let θHat := ATilde⁻¹ *ᵥ bTilde
    let η := 1 / (ATildeᵀ * ATilde).lambdaMax
    let u : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 1 / 10
    (1 : ℝ) < 100 ∧ DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (Complex.bernsteinEllipse 100) ∧
      (∀ z ∈ Complex.bernsteinEllipse 100, ‖(1 : ℂ)‖ ≤ (1 : ℝ)) ∧
      (∀ i : Fin 2, erratum5Op.apply u (cglNode 1 i) = g (cglNode 1 i)) ∧
      (ATildeᵀ * ATilde).PosDef ∧
      η = (1 + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax) ∧
      opBias 1 erratum5Op.apply erratum5SurrogateOp.apply = 1 / 20 ∧
      ∃ t : ℕ, 2 * (1 : ℝ) / ((100 : ℝ) ^ (1 : ℕ) - 1) +
          (1 : ℝ) * lebesgueConstant 1 * opBias 1 erratum5Op.apply erratum5SurrogateOp.apply +
          lebesgueConstant 1 * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) <
        |u 1 - barycentricEval 1 (leastSquaresGD 2 ATilde bTilde η 0 t) 1| := by
  let ATilde := pdeCollocationMatrix 1 erratum5SurrogateOp.apply
  let bTilde := collocationRHS 1 (fun _ ↦ (1 / 10 : ℝ))
  let θHat := ATilde⁻¹ *ᵥ bTilde
  let η := 1 / (ATildeᵀ * ATilde).lambdaMax
  let u : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 1 / 10
  have hd0 : ∀ x, deriv (barycentricBasis 1 0) x = 1 / 2 := fun x ↦ by
    rw [show barycentricBasis 1 0 = fun y : ℝ ↦ (1 + y) / 2 from funext barycentricBasis_one_zero]
    exact (((hasDerivAt_id x).const_add (1 : ℝ)).div_const (2 : ℝ)).deriv
  have hd1 : ∀ x, deriv (barycentricBasis 1 1) x = -1 / 2 := fun x ↦ by
    rw [show barycentricBasis 1 1 = fun y : ℝ ↦ (1 - y) / 2 from funext barycentricBasis_one_one]
    exact (((hasDerivAt_id x).const_sub (1 : ℝ)).div_const (2 : ℝ)).deriv
  have hA : ATilde = Matrix.of ![![1 / 10, -1 / 20], ![1 / 20, 0]] := by
    ext i j; dsimp [ATilde]
    rw [LinearDiffOp.apply_def, Fin.sum_univ_two]
    simp only [erratum5SurrogateOp, Fin.val_zero, Fin.val_one, iteratedDeriv_zero,
      iteratedDeriv_one]
    fin_cases i <;> fin_cases j <;>
      simp [barycentricBasis_node, -cglNode_zero, hd0, hd1] <;> norm_num
  have hPD : (ATildeᵀ * ATilde).PosDef :=
    posDef_transpose_mul_self_of_det_ne_zero (by rw [hA, Matrix.det_fin_two]; norm_num)
  have hMul : ATilde *ᵥ ![2, 2] = bTilde := by
    ext i; rw [hA]; fin_cases i <;>
      simp [bTilde, collocationRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hθHat : θHat = ![2, 2] := by
    have hunit : IsUnit ATilde.det :=
      isUnit_iff_ne_zero.mpr (by rw [hA, Matrix.det_fin_two]; norm_num)
    dsimp [θHat]; rw [← hMul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ATilde hunit,
      Matrix.one_mulVec]
  have hop_diff : ∀ (v : ℝ → ℝ) (x : ℝ),
      erratum5Op.apply v x - erratum5SurrogateOp.apply v x = (1 / 20 : ℝ) * v x := fun v x ↦ by
    rw [LinearDiffOp.apply_def, LinearDiffOp.apply_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [erratum5Op, erratum5SurrogateOp, Fin.val_zero, Fin.val_one, iteratedDeriv_zero,
      iteratedDeriv_one]; ring
  have hop_eq : opBias 1 erratum5Op.apply erratum5SurrogateOp.apply = 1 / 20 := by
    rw [opBias_def]; refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (by norm_num)
      rintro _ ⟨v, _, hv, x, hx, rfl⟩
      rw [hop_diff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      exact (mul_le_mul_of_nonneg_left (hv x hx) (by norm_num)).trans_eq (mul_one _)
    · have hBdd : BddAbove (opBiasSet 1 erratum5Op.apply erratum5SurrogateOp.apply) := by
        refine ⟨1 / 20, ?_⟩; rintro _ ⟨v, _, hv, x, hx, rfl⟩
        rw [hop_diff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
        exact (mul_le_mul_of_nonneg_left (hv x hx) (by norm_num)).trans_eq (mul_one _)
      exact le_csSup hBdd ⟨(1 : ℝ[X]), by simp, fun x _ ↦ by simp, 0, ⟨by norm_num, by norm_num⟩,
        by rw [hop_diff]; simp⟩
  have heta : η = (1 + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax) := by dsimp [η]; ring
  have hκ_pos : 0 < pdeCondSq ATilde := by
    linarith [one_le_pdeCondSq (by omega) hPD]
  have hθ_nn : 0 ≤ ‖WithLp.toLp 2 θHat‖ := norm_nonneg _
  let A_sum : ℝ := 2 * ‖WithLp.toLp 2 θHat‖
  obtain ⟨t, ht⟩ := exists_nat_gt ((4 * A_sum + 1) * pdeCondSq ATilde)
  have hu_gt : 4 * A_sum + 1 < (t : ℝ) / pdeCondSq ATilde := (lt_div_iff₀ hκ_pos).mpr ht
  have hexp_le : Real.exp (-(t : ℝ) / pdeCondSq ATilde) ≤ 1 / ((t : ℝ) / pdeCondSq ATilde + 1) := by
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith [show 0 ≤ A_sum by dsimp [A_sum]; positivity])
      (Real.add_one_le_exp ((t : ℝ) / pdeCondSq ATilde))
  have hprod_lt : A_sum * Real.exp (-(t : ℝ) / pdeCondSq ATilde) < 1 / 4 := by
    have hA_nn : 0 ≤ A_sum := by dsimp [A_sum]; positivity
    have hden_pos : 0 < (t : ℝ) / pdeCondSq ATilde + 1 := by linarith
    refine (mul_le_mul_of_nonneg_left hexp_le hA_nn).trans_lt ?_
    rw [mul_one_div, div_lt_iff₀ hden_pos]; linarith
  have hopt := leastSquaresGD_norm_sub_le_optimal (m := 2) (p := 2) (by omega) (by omega) ATilde
    hPD bTilde 0 θHat (by rw [hθHat, hMul]) t
  have heta2 : η = ((2 : ℕ) : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax) := by
    rw [heta]; norm_num
  have hgd_dist : ‖WithLp.toLp 2 (leastSquaresGD 2 ATilde bTilde η 0 t - θHat)‖ ≤
      Real.exp (-(t : ℝ) / pdeCondSq ATilde) * ‖WithLp.toLp 2 θHat‖ := by
    rw [heta2, pdeCondSq_def, ← show ‖WithLp.toLp 2 ((0 : Fin 2 → ℝ) - θHat)‖ =
      ‖WithLp.toLp 2 θHat‖ by rw [zero_sub, WithLp.toLp_neg, norm_neg]]
    exact hopt.1.trans hopt.2
  have hbary_hat : barycentricEval 1 θHat 1 = 2 := by
    rw [← cglNode_zero 1, barycentricEval_node, hθHat]; simp
  have hbary_dist : |barycentricEval 1 (leastSquaresGD 2 ATilde bTilde η 0 t) 1 - 2| ≤
      ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
    rw [← hbary_hat]
    have h1 := abs_barycentricEval_sub_le 1 (leastSquaresGD 2 ATilde bTilde η 0 t) θHat (x := 1)
      ⟨by norm_num, by norm_num⟩
    rw [lebesgueConstant_one, one_mul] at h1
    exact h1.trans (hgd_dist.trans_eq (mul_comm _ _))
  refine ⟨by norm_num, differentiableOn_const 1, fun _ _ ↦ by simp, fun i ↦ ?_, hPD, heta, hop_eq,
    t, ?_⟩
  · rw [LinearDiffOp.apply_def, Fin.sum_univ_two]
    simp [erratum5Op, iteratedDeriv_zero, iteratedDeriv_one]
  · change 2 * (1 : ℝ) / ((100 : ℝ) ^ (1 : ℕ) - 1) +
        (1 : ℝ) * lebesgueConstant 1 * opBias 1 erratum5Op.apply erratum5SurrogateOp.apply +
        lebesgueConstant 1 * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) <
      |u 1 - barycentricEval 1 (leastSquaresGD 2 ATilde bTilde η 0 t) 1|
    rw [lebesgueConstant_one, hop_eq, one_mul, one_mul]
    have htri := abs_sub_le (u 1) (barycentricEval 1 (leastSquaresGD 2 ATilde bTilde η 0 t) 1) 2
    rw [show u 1 = 1 from rfl, show |(1 : ℝ) - 2| = 1 by norm_num] at htri
    dsimp [A_sum] at hprod_lt
    linarith

end Erratum5Counterexample

/-! ### Section 3: Counterexample to `ε_op(N) = O(N^{-(k+1-d)})` in Corollary D.9 (Note 6) -/

section Erratum6Counterexample

/-- First-derivative operator `L u = u'` (`d = 1`). -/
def derivOp : LinearDiffOp 1 where
  coeff
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, _ => 1

/-- Pointwise action `derivOp.apply u x = deriv u x`. -/
theorem derivOp_apply (u : ℝ → ℝ) (x : ℝ) : derivOp.apply u x = deriv u x := by
  rw [LinearDiffOp.apply_def, Fin.sum_univ_two]
  simp [derivOp, iteratedDeriv_zero, iteratedDeriv_one]

private lemma one_sub_cos_pi_div_ge {N : ℕ} (hN : 2 ≤ N) :
    4 / (N : ℝ) ^ 2 ≤ 1 - Real.cos (Real.pi / (N : ℝ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [Nat.cast_ofNat, Real.cos_pi_div_two]; norm_num
  · have hN_ge : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
    have hN_pos : (0 : ℝ) < N := by linarith
    set θ : ℝ := Real.pi / (2 * (N : ℝ))
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_le : θ ≤ 2 / 3 := by
      dsimp [θ]; rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
    have hsin_gt : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube hθ_pos
    have hsin_ge : Real.sqrt 2 / (N : ℝ) ≤ Real.sin θ := by
      have hsq2 : Real.sqrt 2 ≤ 142 / 100 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have hθ_lo : (314 / 200 : ℝ) / (N : ℝ) ≤ θ := by
        dsimp [θ]; rw [div_le_div_iff₀ hN_pos (by positivity)]; nlinarith
      have hfac : (1 - θ ^ 2 / 6) * θ = θ - θ ^ 3 / 6 := by ring
      have h1sub : (92 / 100 : ℝ) ≤ 1 - θ ^ 2 / 6 := by nlinarith
      have hprod : (142 / 100 : ℝ) / (N : ℝ) ≤ (1 - θ ^ 2 / 6) * θ := by
        have hmul := mul_le_mul h1sub hθ_lo (by positivity) (by linarith)
        have hc : (142 / 100 : ℝ) / (N : ℝ) ≤ (92 / 100 : ℝ) * ((314 / 200 : ℝ) / (N : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
        exact hc.trans hmul
      have hsqrt_le : Real.sqrt 2 / (N : ℝ) ≤ (142 / 100 : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hsq2 hN_pos.le
      linarith
    have hcos_sub : 1 - Real.cos (Real.pi / (N : ℝ)) = 2 * Real.sin θ ^ 2 := by
      have h2 : Real.pi / (N : ℝ) = 2 * θ := by dsimp [θ]; ring
      rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcos_sub]
    have hsq : (Real.sqrt 2 / (N : ℝ)) ^ 2 ≤ Real.sin θ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    have h4 : 4 / (N : ℝ) ^ 2 = 2 * (2 / (N : ℝ) ^ 2) := by ring
    linarith

/-- **Quadratic lower bound on `opBias` for the `k = 1` Fornberg CGL surrogate of `∂_x`
(Erratum 6)**: for every `N ≥ 2`, testing `v = T_N` at `x = 1` gives
`N^2 / 2 ≤ opBias N derivOp.apply (cglFornbergSurrogate N 1 1 _ _ derivOp)`. -/
theorem opBias_cglFornberg_deriv_quadratic_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 2 ≤ opBias N derivOp.apply
      (cglFornbergSurrogate N 1 1 (by omega) (by omega) derivOp) := by
  have hBdd : BddAbove (opBiasSet N derivOp.apply
      (cglFornbergSurrogate N 1 1 (by omega) (by omega) derivOp)) :=
    opBiasSet_bddAbove_of_linearDiffOp N derivOp
      (fun α ↦ by fin_cases α <;> exact continuousOn_const) _
      (nodalDiffSurrogate_barycentricEval N 1 derivOp _)
      (continuousOn_nodalDiffSurrogate_barycentricBasis N 1 derivOp
        (fun α ↦ by fin_cases α <;> exact continuousOn_const) _)
  let p : ℝ[X] := Polynomial.Chebyshev.T ℝ N
  have hp_deg : p.degree ≤ N := by
    dsimp [p]; rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  have hp_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 := fun x hx ↦ by
    dsimp [p]; rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hL1 : derivOp.apply (fun y ↦ p.eval y) 1 = (N : ℝ) ^ 2 := by
    rw [derivOp_apply]; dsimp [p]
    rw [(Polynomial.hasDerivAt (Polynomial.Chebyshev.T ℝ N) 1).deriv]
    simpa using Polynomial.Chebyshev.deriv_eval_T_one N
  have hy0 : (cglNode N ∘ cglLocalStencil N 2 (by omega) 0) 0 = 1 := by
    simp [cglLocalStencil_def, cglNode_zero]
  have hy1 : (cglNode N ∘ cglLocalStencil N 2 (by omega) 0) 1 = Real.cos (Real.pi / (N : ℝ)) := by
    simp [cglLocalStencil_def, cglNode_def]
  have hpiN_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hpiN_lt : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast hN)
  have hcos_lt : Real.cos (Real.pi / (N : ℝ)) < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpiN_pos.le, by linarith [Real.pi_pos]⟩ hpiN_pos
  have hf := fornberg_two_point_deriv (y := cglNode N ∘ cglLocalStencil N 2 (by omega) 0)
    (by rw [hy0, hy1]; linarith) (cglLocalCenter N 2 (by omega) (by omega) 0)
  rw [hy0, hy1] at hf
  have hp_cgl0 : p.eval 1 = 1 := by dsimp [p]; exact Polynomial.Chebyshev.T_eval_one ℝ N
  have hp_cgl1 : p.eval (Real.cos (Real.pi / (N : ℝ))) = -1 := by
    dsimp [p]; rw [Polynomial.Chebyshev.T_real_cos]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Int.cast_natCast, mul_div_cancel₀ Real.pi hN_ne, Real.cos_pi]
  have hLT1 : cglFornbergSurrogate N 1 1 (by omega) (by omega) derivOp (fun y ↦ p.eval y) 1 =
      2 / (1 - Real.cos (Real.pi / (N : ℝ))) := by
    conv_lhs => rw [← cglNode_zero N]
    rw [cglFornbergSurrogate_def, nodalDiffSurrogate_node, Fin.sum_univ_two]
    simp only [derivOp, zero_mul, zero_add, one_mul, cglFornbergMatrix_def, Fin.val_one]
    rw [localFornbergMatrix_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      add_zero, Fin.succ_zero_eq_one]
    change NumericalAnalysis.fornbergDiffMatrix (cglNode N ∘ cglLocalStencil N 2 (by omega) 0) 1
        (cglLocalCenter N 2 (by omega) (by omega) 0) 0 *
        p.eval ((cglNode N ∘ cglLocalStencil N 2 (by omega) 0) 0) +
      NumericalAnalysis.fornbergDiffMatrix (cglNode N ∘ cglLocalStencil N 2 (by omega) 0) 1
        (cglLocalCenter N 2 (by omega) (by omega) 0) 1 *
        p.eval ((cglNode N ∘ cglLocalStencil N 2 (by omega) 0) 1) = _
    rw [hf.1, hf.2, hy0, hy1, hp_cgl0, hp_cgl1]; ring
  have hden_ge : 4 / (N : ℝ) ^ 2 ≤ 1 - Real.cos (Real.pi / (N : ℝ)) := one_sub_cos_pi_div_ge hN
  have hLT1_le : 2 / (1 - Real.cos (Real.pi / (N : ℝ))) ≤ (N : ℝ) ^ 2 / 2 := by
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    have h1 : 2 / (1 - Real.cos (Real.pi / (N : ℝ))) ≤ 2 / (4 / (N : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    exact h1.trans_eq (by field_simp [hN2_pos.ne']; ring)
  have hN2_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  have hdiff_ge : (N : ℝ) ^ 2 / 2 ≤
      |derivOp.apply (fun y ↦ p.eval y) 1 -
        cglFornbergSurrogate N 1 1 (by omega) (by omega) derivOp (fun y ↦ p.eval y) 1| := by
    rw [hL1, hLT1, abs_of_nonneg (by linarith)]; linarith
  exact hdiff_ge.trans (le_csSup hBdd ⟨p, hp_deg, hp_bnd, 1, ⟨by norm_num, by norm_num⟩, rfl⟩)

/-- **Disproof of `ε_op(N) = O(N^{-(k+1-d)})` in Corollary D.9 (Note 6)**: for `d = 1, k = 1`,
no constant `C > 0` bounds `opBias N derivOp.apply (cglFornbergSurrogate N 1 1 ...)` by
`C * N⁻¹` for all `N ≥ 2`. -/
theorem not_opBias_cglFornberg_isBigO_inv :
    ¬ ∃ C > 0, ∀ (N : ℕ) (hN : 2 ≤ N),
      opBias N derivOp.apply (cglFornbergSurrogate N 1 1 (by omega) (by omega) derivOp) ≤
        C * (N : ℝ) ^ (-(1 : ℤ)) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 * C) 2)
  have hN2 : 2 ≤ N := by
    have h2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
    exact_mod_cast h2.le
  have hC2 : 2 * C < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have hlo := opBias_cglFornberg_deriv_quadratic_lower_bound hN2
  have hhi := hbd N hN2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  rw [zpow_neg_one] at hhi
  have h1 : (N : ℝ) ^ 2 / 2 ≤ C * (N : ℝ)⁻¹ := hlo.trans hhi
  have h2 : (N : ℝ) ^ 3 / 2 ≤ C := by
    have hm := mul_le_mul_of_nonneg_right h1 hN_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one] at hm
    nlinarith
  nlinarith

end Erratum6Counterexample

end Papers.arxiv_2506_23024
