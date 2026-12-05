module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import Papers.arxiv_2510_21952.AlgebraicIdentities
public import PaperLib.Optimization.Convex.Tikhonov.MatrixRidgeOptimality
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Basic.Real.Star

/-!
# Matrix OMM Fréchet Derivatives and Higher-Order Gradient Norms

This module formalizes the Fréchet derivative formulas for the matrix orbital minimization method
(OMM) objectives, the sequential nesting connection to Sanger's rule and its non-conservativity,
and the higher-order gradient norm analysis in Appendix D (including exact-idempotence collapse).
The operator sequential and Sanger surrogate gradients are formalized separately in
`Papers.«arxiv-2510.21952».SurrogateGradients`.

All declarations live in `namespace Papers.«arxiv-2510.21952»` under standard Lean axioms.

## Main declarations

* `ommGrad`, `ommGrad_one`, `hasFDerivAt_ommObj`, `hasFDerivAt_ommObj_inner`,
  `hasFDerivAt_ommObj_one`: matrix OMM-`p` gradient formula and Fréchet derivative with respect to
  the Frobenius pairing `Optimization.frobeniusDualCLM`.
* `hasFDerivAt_ommObj_one_updateCol`, `hasFDerivAt_ommObj_one_prefixCols_updateCol`,
  `ommGrad_one_eq_neg_two_sanger_add`: columnwise gradient via `Matrix.updateCol` and
  `Matrix.prefixCols` for sequential nesting and symmetrized Sanger decomposition.
* `sangerTupleField`, `not_exists_potential_sangerTupleField`,
  `not_exists_contDiff_potential_sangerTupleField`: non-conservativity of Sanger's vector field
  via failure of second-derivative symmetry.
* `sum_idempotent_mul_eq`, `ommGrad_collapse_of_one_sub_idempotent`: exact idempotence
  `R^2 = R` for `R = I_d - V V^T` forces `R V = 0` and collapses `ommGrad p A V` to
  `ommGrad 1 A V`.
* `ommGrad_nearIdempotent_decomp`, `ommGrad_norm_sq_nearIdempotent`, `exists_ommGrad_norm_sq_gt`,
  `exists_ommGrad_norm_sq_lt`: near-idempotent gradient decomposition (`V^T V = (1 - \varepsilon)
  I`) and witnesses showing both strict increase and strict decrease of `‖ommGrad 2 A V‖^2` vs
  `‖ommGrad 1 A V‖^2`.

## Source correspondence

Formalizes `neurips_2025.tex` (`arXiv:2510.21952v1`), Section
2.2.3 (`eq:omm_seq_grad`) and Appendix D.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset PaperLib
open scoped InnerProductSpace

/-! ### 1. Matrix OMM-p Fréchet Derivatives and Sanger Connection -/

section MatrixGrad

/-- The gradient matrix `\nabla_V \mathcal{L}_{\mathrm{omm}}^{(p)}(V)` of the matrix OMM-`p`
objective with respect to `V`, given by
`-2 (\sum_{i=0}^{2p-1} R^i A R^{2p-1-i}) V` where `R = I_d - V V^T`. -/
def ommGrad {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  let R := (1 : Matrix ι ι ℝ) - V * Vᵀ
  (-2 : ℝ) • ((∑ i ∈ Finset.range (2 * p), R ^ i * A * R ^ (2 * p - 1 - i)) * V)

/-- Definitional unfolding for `ommGrad`. -/
theorem ommGrad_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommGrad p A V =
      let R := (1 : Matrix ι ι ℝ) - V * Vᵀ
      (-2 : ℝ) • ((∑ i ∈ Finset.range (2 * p), R ^ i * A * R ^ (2 * p - 1 - i)) * V) :=
  (rfl)

/-- Base `p = 1` specialization of `ommGrad`:
`\nabla_V \mathcal{L}_{\mathrm{omm}}^{(1)}(V) = -2 (R A + A R) V`. -/
theorem ommGrad_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommGrad 1 A V =
      let R := (1 : Matrix ι ι ℝ) - V * Vᵀ
      (-2 : ℝ) • ((R * A + A * R) * V) := by
  rw [ommGrad_def]
  simp only [mul_one]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

section FrobeniusPaired

open scoped Matrix.Norms.Frobenius

section MatrixDeriv

private lemma matrixMulBilin (l m n : Type*) [Fintype l] [Fintype m] [Fintype n] :
    IsBoundedBilinearMap ℝ (fun p : Matrix l m ℝ × Matrix m n ℝ ↦ p.1 * p.2) where
  add_left := Matrix.add_mul
  smul_left c A B := Matrix.smul_mul c A B
  add_right := Matrix.mul_add
  smul_right c A B := Matrix.mul_smul A c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩

private lemma isBoundedLinearMap_transpose (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsBoundedLinearMap ℝ (Matrix.transpose : Matrix ι κ ℝ → Matrix κ ι ℝ) :=
  IsLinearMap.with_bound ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 1 fun A ↦ by
    rw [one_mul, Matrix.frobenius_norm_transpose]

private lemma isBoundedLinearMap_traceMul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsBoundedLinearMap ℝ (fun M : Matrix ι ι ℝ ↦ (M * A).trace) := by
  have hlin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ ↦ (M * A).trace) :=
    { map_add := fun M₁ M₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul := fun c M ↦ by simp [Matrix.smul_mul, Matrix.trace_smul] }
  refine hlin.with_bound ‖A‖ fun M ↦ ?_
  have hinner : (M * A).trace = ⟪Aᵀ, M⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    change (M * A).trace = ((Aᵀ)ᵀ * M).trace
    rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
  rw [Real.norm_eq_abs, hinner]
  calc
    |⟪Aᵀ, M⟫_ℝ| ≤ ‖Aᵀ‖ * ‖M‖ := abs_real_inner_le_norm Aᵀ M
    _ = ‖A‖ * ‖M‖ := by rw [Matrix.frobenius_norm_transpose]

private theorem hasFDerivAt_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι κ ℝ) :
    HasFDerivAt (fun X : Matrix ι κ ℝ ↦ X * Xᵀ)
      (((matrixMulBilin ι κ ι).deriv (V, Vᵀ)).comp
        ((IsBoundedLinearMap.id (𝕜 := ℝ) (E := Matrix ι κ ℝ)).toContinuousLinearMap.prod
          (isBoundedLinearMap_transpose ι κ).toContinuousLinearMap)) V := by
  have hcomp := ((matrixMulBilin ι κ ι).hasFDerivAt (V, Vᵀ)).comp V
    ((hasFDerivAt_id V).prodMk (isBoundedLinearMap_transpose ι κ).hasFDerivAt)
  have hfun : (fun p : Matrix ι κ ℝ × Matrix κ ι ℝ ↦ p.1 * p.2) ∘
      (fun x : Matrix ι κ ℝ ↦ (id x, xᵀ)) = fun X : Matrix ι κ ℝ ↦ X * Xᵀ := rfl
  rwa [hfun] at hcomp

private lemma matrix_transpose_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (n : ℕ) :
    (R ^ n)ᵀ = Rᵀ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ, Matrix.transpose_mul, ih]

private lemma sum_pow_symm_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R A : Matrix ι ι ℝ} (hR : Rᵀ = R) (hA : Aᵀ = A) (n : ℕ) :
    (∑ i ∈ Finset.range n, R ^ i * A * R ^ (n - 1 - i))ᵀ =
      ∑ i ∈ Finset.range n, R ^ i * A * R ^ (n - 1 - i) := by
  rw [Matrix.transpose_sum]
  calc
    ∑ i ∈ Finset.range n, (R ^ i * A * R ^ (n - 1 - i))ᵀ
      = ∑ i ∈ Finset.range n, R ^ (n - 1 - i) * A * R ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_mul, Matrix.transpose_mul, matrix_transpose_pow,
          matrix_transpose_pow, hR, hA, Matrix.mul_assoc]
    _ = ∑ i ∈ Finset.range n, R ^ i * A * R ^ (n - 1 - i) := by
        rw [← Finset.sum_range_reflect (fun i ↦ R ^ i * A * R ^ (n - 1 - i)) n]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [show n - 1 - (n - 1 - i) = i by omega]

open scoped RightActions in
/-- Fréchet derivative of the matrix OMM-`p` objective `\mathcal{L}_{\mathrm{omm}}^{(p)}` for
a symmetric matrix `A` with respect to the Frobenius norm and `Optimization.frobeniusDualCLM`. -/
theorem hasFDerivAt_ommObj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (p : ℕ) (V : Matrix ι κ ℝ) :
    HasFDerivAt (fun X : Matrix ι κ ℝ ↦ ommObj p A X)
      (Optimization.frobeniusDualCLM (ommGrad p A V)) V := by
  let R : Matrix ι ι ℝ := 1 - V * Vᵀ
  have hR_deriv :=
    ((hasFDerivAt_const (1 : Matrix ι ι ℝ) V).sub (hasFDerivAt_mul_transpose V)).congr_fderiv
      (zero_sub _)
  have hpow := hR_deriv.pow' (2 * p)
  have htr :=
    (((isBoundedLinearMap_traceMul A).hasFDerivAt (x := R ^ (2 * p))).comp V hpow).sub_const
      A.trace
  have hfun : (fun X : Matrix ι κ ℝ ↦ ommObj p A X) =
      (fun M : Matrix ι ι ℝ ↦ (M * A).trace) ∘
        (((fun _ : Matrix ι κ ℝ ↦ (1 : Matrix ι ι ℝ)) - fun X ↦ X * Xᵀ) ^ (2 * p)) -
        fun _ ↦ A.trace := by
    ext X
    exact ommObj_def p A X
  rw [hfun]
  refine htr.congr_fderiv ?_
  ext H
  have hmul_deriv :
      ((matrixMulBilin ι κ ι).deriv (V, Vᵀ)).comp
        ((IsBoundedLinearMap.id (𝕜 := ℝ) (E := Matrix ι κ ℝ)).toContinuousLinearMap.prod
          (isBoundedLinearMap_transpose ι κ).toContinuousLinearMap) H = V * Hᵀ + H * Vᵀ := rfl
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    FunLike.coe_smul, Pi.smul_apply, neg_apply, hmul_deriv]
  change ((∑ i ∈ Finset.range (2 * p),
      R ^ ((2 * p).pred - i) •> (-(V * Hᵀ + H * Vᵀ)) <• R ^ i) * A).trace =
    Optimization.frobeniusDualCLM (ommGrad p A V) H
  have hmul_sum :
      ((∑ i ∈ Finset.range (2 * p),
          R ^ ((2 * p).pred - i) •> (-(V * Hᵀ + H * Vᵀ)) <• R ^ i) * A).trace =
        (∑ i ∈ Finset.range (2 * p),
          R ^ ((2 * p).pred - i) * -(V * Hᵀ + H * Vᵀ) * R ^ i * A).trace := by
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (R ^ ((2 * p).pred - i) * (-(V * Hᵀ + H * Vᵀ)) * R ^ i) * A = _
    rfl
  rw [hmul_sum]
  let S : Matrix ι ι ℝ := ∑ i ∈ Finset.range (2 * p), R ^ i * A * R ^ (2 * p - 1 - i)
  have hR_symm : Rᵀ = R := by
    simp [R, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hS_symm : Sᵀ = S := sum_pow_symm_transpose hR_symm hA (2 * p)
  have hterm (i : ℕ) :
      (R ^ ((2 * p).pred - i) * -(V * Hᵀ + H * Vᵀ) * R ^ i * A).trace =
        -((V * Hᵀ + H * Vᵀ) * (R ^ i * A * R ^ (2 * p - 1 - i))).trace := by
    rw [Nat.pred_eq_sub_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc
      (R ^ (2 * p - 1 - i) * (V * Hᵀ + H * Vᵀ) * R ^ i * A).trace
        = (R ^ (2 * p - 1 - i) * ((V * Hᵀ + H * Vᵀ) * R ^ i * A)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((V * Hᵀ + H * Vᵀ) * R ^ i * A * R ^ (2 * p - 1 - i)).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((V * Hᵀ + H * Vᵀ) * (R ^ i * A * R ^ (2 * p - 1 - i))).trace := by
          simp only [Matrix.mul_assoc]
  rw [Matrix.trace_sum]
  simp_rw [hterm, Finset.sum_neg_distrib, ← Matrix.trace_sum, ← Matrix.mul_sum]
  change -((V * Hᵀ + H * Vᵀ) * S).trace = Optimization.frobeniusDualCLM (ommGrad p A V) H
  rw [Matrix.add_mul, Matrix.trace_add]
  have h1' : (V * Hᵀ * S).trace = ((S * V)ᵀ * H).trace := by
    calc
      (V * Hᵀ * S).trace = (Hᵀ * (S * V)).trace := by
        rw [Matrix.mul_assoc V Hᵀ S, Matrix.trace_mul_comm V (Hᵀ * S), Matrix.mul_assoc]
      _ = ((Hᵀ * (S * V))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((S * V)ᵀ * H).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have h2' : (H * Vᵀ * S).trace = ((S * V)ᵀ * H).trace := by
    rw [Matrix.mul_assoc H Vᵀ S, Matrix.trace_mul_comm H (Vᵀ * S),
      Matrix.transpose_mul, hS_symm]
  rw [h1', h2', Optimization.frobeniusDualCLM_apply,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, ommGrad_def, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change -(((S * V)ᵀ * H).trace + ((S * V)ᵀ * H).trace) = (-2 : ℝ) * ((S * V)ᵀ * H).trace
  ring

/-- Frobenius inner-product form of `hasFDerivAt_ommObj` under `Matrix.Norms.Frobenius`. -/
theorem hasFDerivAt_ommObj_inner {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (p : ℕ) (V : Matrix ι κ ℝ) :
    ∃ f' : Matrix ι κ ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun X : Matrix ι κ ℝ ↦ ommObj p A X) f' V ∧
        ∀ H : Matrix ι κ ℝ, f' H = ⟪ommGrad p A V, H⟫_ℝ :=
  ⟨Optimization.frobeniusDualCLM (ommGrad p A V), hasFDerivAt_ommObj hA p V,
    fun H ↦ Optimization.frobeniusDualCLM_apply (ommGrad p A V) H⟩

/-- Base `p = 1` specialization of `hasFDerivAt_ommObj`. -/
theorem hasFDerivAt_ommObj_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (V : Matrix ι κ ℝ) :
    HasFDerivAt (fun X : Matrix ι κ ℝ ↦ ommObj 1 A X)
      (Optimization.frobeniusDualCLM (ommGrad 1 A V)) V :=
  hasFDerivAt_ommObj hA 1 V

private lemma isBoundedLinearMap_colEmbed (ι : Type*) [Fintype ι] {k : ℕ} (i : Fin k) :
    IsBoundedLinearMap ℝ
      (fun x : EuclideanSpace ℝ ι ↦
        (Matrix.of fun r (j : Fin k) ↦ if j = i then x.ofLp r else 0)) := by
  have hlin : IsLinearMap ℝ
      (fun x : EuclideanSpace ℝ ι ↦
        (Matrix.of fun r (j : Fin k) ↦ if j = i then x.ofLp r else 0)) :=
    { map_add := fun x y ↦ by
        ext r j; simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]; split_ifs <;> simp
      map_smul := fun c x ↦ by
        ext r j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply]
        split_ifs <;> simp }
  refine hlin.with_bound 1 fun x ↦ ?_
  rw [one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    PiLp.norm_sq_eq_of_L2]
  simp only [Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  refine le_of_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sq]
  calc
    ∑ j : Fin k, (if j = i then x.ofLp r else 0) * (if j = i then x.ofLp r else 0)
      = ∑ j : Fin k, if j = i then x.ofLp r * x.ofLp r else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
    _ = x.ofLp r * x.ofLp r := by simp

/-- Fréchet derivative of `\mathcal{L}_{\mathrm{omm}}^{(1)}` with respect to the `i`-th column
of `V` (`eq:omm_seq_grad`), yielding `-2 ((I_d - V V^T) A v_i + A (I_d - V V^T) v_i)`. -/
theorem hasFDerivAt_ommObj_one_updateCol {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (V : Matrix ι (Fin k) ℝ) (i : Fin k) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ommObj 1 A (V.updateCol i x.ofLp))
      (innerSL ℝ (WithLp.toLp 2 ((-2 : ℝ) •
        (((1 : Matrix ι ι ℝ) - V * Vᵀ) *ᵥ (A *ᵥ fun r ↦ V r i) +
          A *ᵥ (((1 : Matrix ι ι ℝ) - V * Vᵀ) *ᵥ fun r ↦ V r i)))))
      (WithLp.toLp 2 (fun r ↦ V r i)) := by
  let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun r ↦ V r i)
  let colCLM := (isBoundedLinearMap_colEmbed ι i).toContinuousLinearMap
  have hcol_y (y : EuclideanSpace ℝ ι) :
      colCLM y = Matrix.of (fun r (j : Fin k) ↦ if j = i then y.ofLp r else 0) := rfl
  have hV : V.updateCol i x₀.ofLp = V := Matrix.updateCol_eq_self V i
  have hlin (y : EuclideanSpace ℝ ι) : V.updateCol i (x₀ + y).ofLp = V + colCLM y := by
    ext r j
    simp only [Matrix.updateCol_apply, Matrix.add_apply, PiLp.add_apply, hcol_y y, Matrix.of_apply]
    split_ifs with hji
    · subst hji; rfl
    · simp
  have hdual (y : EuclideanSpace ℝ ι) :
      Optimization.frobeniusDualCLM (ommGrad 1 A V) (colCLM y) =
        innerSL ℝ (WithLp.toLp 2 ((-2 : ℝ) •
          (((1 : Matrix ι ι ℝ) - V * Vᵀ) *ᵥ (A *ᵥ fun r ↦ V r i) +
            A *ᵥ (((1 : Matrix ι ι ℝ) - V * Vᵀ) *ᵥ fun r ↦ V r i)))) y := by
    rw [Optimization.frobeniusDualCLM_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, coe_innerSL_apply]
    dsimp only
    have htr : ((ommGrad 1 A V)ᵀ * colCLM y).trace =
        ∑ r : ι, ommGrad 1 A V r i * y.ofLp r := by
      rw [hcol_y y]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp
    rw [htr, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ommGrad_one]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, RCLike.inner_apply, conj_trivial,
      mul_comm (y.ofLp r)]
    congr 2
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1 <;>
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have h1_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_ommObj_one hA V)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq :
      (fun h : EuclideanSpace ℝ ι ↦
          ommObj 1 A (V.updateCol i (x₀ + h).ofLp) - ommObj 1 A (V.updateCol i x₀.ofLp) -
            (innerSL ℝ (WithLp.toLp 2 ((-2 : ℝ) •
              (((1 : Matrix ι ι ℝ) - V * Vᵀ) *ᵥ (A *ᵥ fun r ↦ V r i) +
                A *ᵥ (((1 : Matrix ι ι ℝ) - V * Vᵀ) *ᵥ fun r ↦ V r i))))) h) =
        fun h : EuclideanSpace ℝ ι ↦
          ommObj 1 A (V + colCLM h) - ommObj 1 A V -
            Optimization.frobeniusDualCLM (ommGrad 1 A V) (colCLM h) := by
    funext h
    rw [hlin h, hV, hdual h]
  rw [heq]
  have hbound : (fun y : EuclideanSpace ℝ ι ↦ colCLM y) =O[nhds 0] (fun y ↦ y) :=
    Asymptotics.isBigO_iff.mpr ⟨‖colCLM‖, Filter.Eventually.of_forall fun y ↦ colCLM.le_opNorm y⟩
  have htend := colCLM.continuous.tendsto 0
  rw [map_zero] at htend
  exact (h1_o.comp_tendsto htend).trans_isBigO hbound

/-- Sequential-nesting form of `hasFDerivAt_ommObj_one_updateCol` applied to
`V.prefixCols i.2` (`V_{1:i+1}`) at its last column (`eq:omm_seq_grad`). -/
theorem hasFDerivAt_ommObj_one_prefixCols_updateCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Matrix ι ι ℝ} (hA : A.IsSymm) (V : Matrix ι (Fin k) ℝ) (i : Fin k) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦
        ommObj 1 A ((V.prefixCols i.2).updateCol (Fin.last i.1) x.ofLp))
      (innerSL ℝ (WithLp.toLp 2 ((-2 : ℝ) •
        (((1 : Matrix ι ι ℝ) -
            V.prefixCols i.2 * (V.prefixCols i.2)ᵀ) *ᵥ
            (A *ᵥ fun r ↦ V r i) +
          A *ᵥ (((1 : Matrix ι ι ℝ) -
            V.prefixCols i.2 * (V.prefixCols i.2)ᵀ) *ᵥ
            fun r ↦ V r i)))))
      (WithLp.toLp 2 (fun r ↦ V r i)) := by
  have hlast : (fun r ↦ V.prefixCols i.2 r (Fin.last i.1)) = fun r ↦ V r i := by
    ext r
    simp [Matrix.prefixCols_apply, show Fin.castLE i.2 (Fin.last i.1) = i from Fin.ext rfl]
  have h := hasFDerivAt_ommObj_one_updateCol hA (V.prefixCols i.2) (Fin.last i.1)
  simpa only [hlast] using h

end MatrixDeriv

/-- Decomposition of the OMM-1 gradient in terms of Sanger's vector field:
`\nabla_V \mathcal{L}_{\mathrm{omm}}^{(1)}(V)` equals
`-2 (\text{sangerField}(A, V) + A (I_d - V V^T) V)`. -/
theorem ommGrad_one_eq_neg_two_sanger_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommGrad 1 A V = (-2 : ℝ) • (sangerField A V + A * ((1 - V * Vᵀ) * V)) := by
  rw [ommGrad_one]
  dsimp only
  simp only [sangerField_def, Matrix.add_mul, Matrix.mul_assoc]

/-- The matrix Sanger vector field formed columnwise from the nested prefixes `V_{1:i}`, whose
`i`-th column is `(I_d - V_{1:i} V_{1:i}^T) A v_i`. -/
def sangerTupleField {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) : Matrix ι (Fin k) ℝ :=
  Matrix.of fun r i ↦ sangerField A (V.prefixCols i.2) r (Fin.last i.1)

/-- Definitional unfolding for `sangerTupleField`. -/
theorem sangerTupleField_def {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) :
    sangerTupleField A V =
      Matrix.of fun r i ↦ sangerField A (V.prefixCols i.2) r (Fin.last i.1) :=
  (rfl)

@[simp]
theorem sangerTupleField_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) (r : ι) (i : Fin k) :
    sangerTupleField A V r i = sangerField A (V.prefixCols i.2) r (Fin.last i.1) :=
  (rfl)

section NonConservative

private lemma isBoundedLinearMap_prefixCols {ι : Type*} [Fintype ι] {k : ℕ}
    (m : ℕ) (hm : m ≤ k) :
    IsBoundedLinearMap ℝ (fun V : Matrix ι (Fin k) ℝ ↦ V.prefixCols hm) := by
  have hlin : IsLinearMap ℝ (fun V : Matrix ι (Fin k) ℝ ↦ V.prefixCols hm) :=
    { map_add := fun _ _ ↦ by ext r j; simp [Matrix.prefixCols_apply]
      map_smul := fun _ _ ↦ by ext r j; simp [Matrix.prefixCols_apply] }
  refine hlin.with_bound 1 fun V ↦ ?_
  rw [one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg V) ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [Matrix.prefixCols_apply, ← sq]
  have himg : ∑ j ∈ Finset.univ, V r (Fin.castLE hm j) ^ 2 =
      ∑ c ∈ Finset.univ.image (Fin.castLE hm), V r c ^ 2 :=
    (Finset.sum_image (f := fun c : Fin k ↦ V r c ^ 2)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)).symm
  rw [himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun c ↦ sq_nonneg (V r c)

private lemma isBoundedLinearMap_matrixCol {ι : Type*} [Fintype ι] {k m : ℕ}
    (i : Fin k) (c : Fin m) :
    IsBoundedLinearMap ℝ
      (fun M : Matrix ι (Fin m) ℝ ↦
        (Matrix.of fun r (j : Fin k) ↦ if j = i then M r c else 0)) := by
  have hlin : IsLinearMap ℝ
      (fun M : Matrix ι (Fin m) ℝ ↦
        (Matrix.of fun r (j : Fin k) ↦ if j = i then M r c else 0)) :=
    { map_add := fun _ _ ↦ by
        ext r j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul := fun _ _ ↦ by
        ext r j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
  refine hlin.with_bound 1 fun M ↦ ?_
  rw [one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg M) ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [Matrix.of_apply]
  calc
    ∑ j : Fin k, (if j = i then M r c else 0) * (if j = i then M r c else 0)
      = ∑ j : Fin k, if j = i then M r c * M r c else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
    _ = M r c * M r c := by simp
    _ ≤ ∑ d : Fin m, M r d * M r d :=
        Finset.single_le_sum (fun d _ ↦ mul_self_nonneg (M r d)) (Finset.mem_univ c)

private lemma differentiable_sangerField {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) :
    Differentiable ℝ (fun V : Matrix ι κ ℝ ↦ sangerField A V) := by
  intro V
  have h1 : DifferentiableAt ℝ (fun V : Matrix ι κ ℝ ↦ (1 : Matrix ι ι ℝ) - V * Vᵀ) V :=
    (differentiableAt_const (1 : Matrix ι ι ℝ)).sub (hasFDerivAt_mul_transpose V).differentiableAt
  have hmul1 := ((matrixMulBilin ι ι ι).hasFDerivAt
    (((1 : Matrix ι ι ℝ) - V * Vᵀ), A)).differentiableAt.comp V
    (h1.prodMk (differentiableAt_const A))
  have hfun1 : (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) ∘
      (fun V : Matrix ι κ ℝ ↦ ((1 : Matrix ι ι ℝ) - V * Vᵀ, A)) =
      fun V : Matrix ι κ ℝ ↦ ((1 : Matrix ι ι ℝ) - V * Vᵀ) * A := rfl
  rw [hfun1] at hmul1
  have hmul2 := ((matrixMulBilin ι ι κ).differentiableAt
    ((((1 : Matrix ι ι ℝ) - V * Vᵀ) * A), V)).comp V
    (f := fun V : Matrix ι κ ℝ ↦ (((1 : Matrix ι ι ℝ) - V * Vᵀ) * A, V))
    (hmul1.prodMk differentiableAt_id)
  have hfun2 : (fun p : Matrix ι ι ℝ × Matrix ι κ ℝ ↦ p.1 * p.2) ∘
      (fun V : Matrix ι κ ℝ ↦ (((1 : Matrix ι ι ℝ) - V * Vᵀ) * A, V)) =
      fun V : Matrix ι κ ℝ ↦ sangerField A V := by
    ext W r j
    simp [sangerField_def]
  rwa [hfun2] at hmul2

private lemma differentiable_sangerTupleField {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Matrix ι ι ℝ) :
    Differentiable ℝ (fun V : Matrix ι (Fin k) ℝ ↦ sangerTupleField A V) := by
  have heq : (fun V : Matrix ι (Fin k) ℝ ↦ sangerTupleField A V) =
      ∑ i : Fin k, fun V ↦
        Matrix.of fun r (j : Fin k) ↦
          if j = i then sangerField A (V.prefixCols i.2) r (Fin.last i.1) else 0 := by
    ext V r j
    simp only [sangerTupleField_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.of_apply,
      eq_comm (a := j)]
    simp
  rw [heq]
  refine Differentiable.sum fun i _ ↦ ?_
  intro V
  exact (isBoundedLinearMap_matrixCol (ι := ι) i (Fin.last i.1)).differentiableAt.comp V
    ((differentiable_sangerField A (V.prefixCols i.2)).comp V
      (isBoundedLinearMap_prefixCols (ι := ι) (i.1 + 1) i.2).differentiableAt)

private lemma hasDerivAt_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f' : E → E →L[ℝ] ℝ} {x : E} (hf' : DifferentiableAt ℝ f' x) (v w : E) :
    HasDerivAt (fun t : ℝ ↦ f' (x + t • v) w) ((fderiv ℝ f' x) v w) 0 := by
  let evalW : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have h1 : HasFDerivAt (fun y : E ↦ evalW (f' y)) (evalW.comp (fderiv ℝ f' x)) x :=
    evalW.hasFDerivAt.comp x hf'.hasFDerivAt
  have h1' : HasFDerivAt (fun y : E ↦ evalW (f' y))
      (evalW.comp (fderiv ℝ f' x)) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using h1
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact h1'.comp_hasDerivAt 0 hline

private lemma eval_sanger_deriv_01 (t : ℝ) :
    ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • Matrix.of ![![0, 1], ![0, 0]]),
      Matrix.of ![![0, 0], ![1, 0]]⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one]
  simp [sangerTupleField_apply, sangerField_def, Matrix.mul_apply]

private lemma eval_sanger_deriv_10 (t : ℝ) :
    ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • Matrix.of ![![0, 0], ![1, 0]]),
      Matrix.of ![![0, 1], ![0, 0]]⟫_ℝ = -t := by
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • Matrix.of ![![0, 0], ![1, 0]]
  have htr : ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) V,
      Matrix.of ![![0, 1], ![0, 0]]⟫_ℝ =
      sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) V 0 1 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hval : sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) V 0 1 =
      sangerField (1 : Matrix (Fin 2) (Fin 2) ℝ) V 0 1 := by
    rw [sangerTupleField_apply, sangerField_def, sangerField_def, Matrix.mul_one, Matrix.mul_one]
    have hp : V.prefixCols (1 : Fin 2).2 = V := by
      ext r j
      fin_cases j <;> simp [Matrix.prefixCols_apply]
    rw [hp]
    rfl
  rw [htr, hval, sangerField_def, Matrix.mul_one]
  simp only [V, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Non-conservativity of Sanger's vector field (`Gemp et al. 2021, Prop. K.2`): for `A = I_2`
in dimension `2 × 2`, no differentiable potential `\Phi` can have Fréchet derivative equal to
the Frobenius pairing against `sangerTupleField 1 V` everywhere, as its second derivative at
`V = I_2` fails symmetry. -/
theorem not_exists_potential_sangerTupleField :
    ¬ ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      ∀ V, HasFDerivAt Φ
        (Optimization.frobeniusDualCLM (sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) V)) V := by
  rintro ⟨Φ, hΦ⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  let dualOf (G : Matrix (Fin 2) (Fin 2) ℝ) :=
    (IsLinearMap.with_bound
      ({ map_add := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
         map_smul := fun c H ↦ by simp [Matrix.trace_smul] } :
        IsLinearMap ℝ (fun H : Matrix (Fin 2) (Fin 2) ℝ ↦ (Gᵀ * H).trace))
      ‖G‖ fun H ↦ by
        have hinner : (Gᵀ * H).trace = ⟪G, H⟫_ℝ := by
          rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
            Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [Real.norm_eq_abs, hinner]
        exact abs_real_inner_le_norm G H).toContinuousLinearMap
  have hdual_eq (G H : Matrix (Fin 2) (Fin 2) ℝ) : dualOf G H = ⟪G, H⟫_ℝ := by
    change (Gᵀ * H).trace = ⟪G, H⟫_ℝ
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hΦ' : ∀ V, HasFDerivAt Φ (dualOf (sangerTupleField A V)) V := fun V ↦ by
    refine (hΦ V).congr_fderiv ?_
    ext H
    exact (Optimization.frobeniusDualCLM_apply _ H).trans (hdual_eq _ H).symm
  have hdual_blinear : IsBoundedLinearMap ℝ dualOf := by
    have hlin : IsLinearMap ℝ dualOf :=
      { map_add := fun G₁ G₂ ↦ by
          ext H
          change ((G₁ + G₂)ᵀ * H).trace = (G₁ᵀ * H).trace + (G₂ᵀ * H).trace
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
        map_smul := fun c G ↦ by
          ext H
          change ((c • G)ᵀ * H).trace = c * (Gᵀ * H).trace
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] }
    refine hlin.with_bound 1 fun G ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun H ↦ ?_
    rw [hdual_eq, Real.norm_eq_abs]
    exact abs_real_inner_le_norm G H
  let f' := fun V : Matrix (Fin 2) (Fin 2) ℝ ↦ dualOf (sangerTupleField A V)
  have hf'_diff : DifferentiableAt ℝ f' V₀ :=
    hdual_blinear.differentiableAt.comp V₀ (differentiable_sangerTupleField A V₀)
  have hsymm : (fderiv ℝ f' V₀) E₀₁ E₁₀ = (fderiv ℝ f' V₀) E₁₀ E₀₁ :=
    second_derivative_symmetric hΦ' hf'_diff.hasFDerivAt E₀₁ E₁₀
  have h01 := hasDerivAt_fderiv_eval hf'_diff E₀₁ E₁₀
  have h10 := hasDerivAt_fderiv_eval hf'_diff E₁₀ E₀₁
  have h01' : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((fderiv ℝ f' V₀) E₀₁ E₁₀) 0 := by
    refine h01.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    change 0 = dualOf (sangerTupleField A (V₀ + t • E₀₁)) E₁₀
    rw [hdual_eq]
    exact (eval_sanger_deriv_01 t).symm
  have h10' : HasDerivAt (fun t : ℝ ↦ -t) ((fderiv ℝ f' V₀) E₁₀ E₀₁) 0 := by
    refine h10.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    change -t = dualOf (sangerTupleField A (V₀ + t • E₁₀)) E₀₁
    rw [hdual_eq]
    exact (eval_sanger_deriv_10 t).symm
  have hd01 : (fderiv ℝ f' V₀) E₀₁ E₁₀ = 0 := h01'.unique (hasDerivAt_const 0 0)
  have hd10 : (fderiv ℝ f' V₀) E₁₀ E₀₁ = -1 := h10'.unique (hasDerivAt_id 0).neg
  linarith

/-- Non-conservativity of Sanger's vector field stated via the `Matrix.Norms.Frobenius` inner
product `⟪sangerTupleField 1 V, H⟫_ℝ` and `ContDiffAt.isSymmSndFDerivAt`. -/
theorem not_exists_contDiff_potential_sangerTupleField :
    ¬ ∃ (Φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (f' : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ),
      ContDiff ℝ 2 Φ ∧ (∀ V, HasFDerivAt Φ (f' V) V) ∧
        ∀ V H, f' V H = ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) V, H⟫_ℝ := by
  rintro ⟨Φ, f', hC2, hΦ, hf'⟩
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  have hsymm := (hC2.contDiffAt (x := V₀)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hsymm_eq : (fderiv ℝ (fderiv ℝ Φ) V₀) E₀₁ E₁₀ =
      (fderiv ℝ (fderiv ℝ Φ) V₀) E₁₀ E₀₁ := hsymm.eq E₀₁ E₁₀
  have hf''_diff : DifferentiableAt ℝ (fderiv ℝ Φ) V₀ :=
    ((hC2.contDiffAt (x := V₀)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h01 := hasDerivAt_fderiv_eval hf''_diff E₀₁ E₁₀
  have h10 := hasDerivAt_fderiv_eval hf''_diff E₁₀ E₀₁
  have h01' : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((fderiv ℝ (fderiv ℝ Φ) V₀) E₀₁ E₁₀) 0 := by
    refine h01.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have ht1 : (fderiv ℝ Φ (V₀ + t • E₀₁)) E₁₀ =
        ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) (V₀ + t • E₀₁), E₁₀⟫_ℝ := by
      have hfd_pt : fderiv ℝ Φ (V₀ + t • E₀₁) = f' (V₀ + t • E₀₁) := (hΦ _).fderiv
      calc (fderiv ℝ Φ (V₀ + t • E₀₁)) E₁₀
          = f' (V₀ + t • E₀₁) E₁₀ := congrArg (fun g ↦ g E₁₀) hfd_pt
        _ = ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) (V₀ + t • E₀₁), E₁₀⟫_ℝ :=
            hf' _ E₁₀
    exact (ht1.trans (eval_sanger_deriv_01 t)).symm
  have h10' : HasDerivAt (fun t : ℝ ↦ -t) ((fderiv ℝ (fderiv ℝ Φ) V₀) E₁₀ E₀₁) 0 := by
    refine h10.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have ht1 : (fderiv ℝ Φ (V₀ + t • E₁₀)) E₀₁ =
        ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) (V₀ + t • E₁₀), E₀₁⟫_ℝ := by
      have hfd_pt : fderiv ℝ Φ (V₀ + t • E₁₀) = f' (V₀ + t • E₁₀) := (hΦ _).fderiv
      calc (fderiv ℝ Φ (V₀ + t • E₁₀)) E₀₁
          = f' (V₀ + t • E₁₀) E₀₁ := congrArg (fun g ↦ g E₀₁) hfd_pt
        _ = ⟪sangerTupleField (1 : Matrix (Fin 2) (Fin 2) ℝ) (V₀ + t • E₁₀), E₀₁⟫_ℝ :=
            hf' _ E₀₁
    exact (ht1.trans (eval_sanger_deriv_10 t)).symm
  have hd01 : (fderiv ℝ (fderiv ℝ Φ) V₀) E₀₁ E₁₀ = 0 := h01'.unique (hasDerivAt_const 0 0)
  have hd10 : (fderiv ℝ (fderiv ℝ Φ) V₀) E₁₀ E₀₁ = -1 := h10'.unique (hasDerivAt_id 0).neg
  linarith

end NonConservative

end FrobeniusPaired

end MatrixGrad

/-! ### 2. Appendix D: Higher-Order Gradient Norm Analysis and Idempotence Collapse -/

section AppendixD

open scoped Matrix.Norms.Frobenius

private lemma idempotent_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R * R = R) : ∀ {m : ℕ}, 1 ≤ m → R ^ m = R
  | 0, hm => by omega
  | 1, _ => pow_one R
  | m + 2, _ => by
    rw [pow_succ, idempotent_pow hR (by omega), hR]

/-- Abstract idempotent reduction for the matrix derivative sum (Appendix D): whenever `R^2 = R`
and `1 \le p`, `\sum_{i=0}^{2p-1} R^i A R^{2p-1-i} = R A + A R + (2p - 2) R A R`. -/
theorem sum_idempotent_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R * R = R) (A : Matrix ι ι ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.range (2 * p), R ^ i * A * R ^ (2 * p - 1 - i) =
      R * A + A * R + ((2 * p - 2 : ℕ) : ℝ) • (R * A * R) := by
  have h2p : 2 ≤ 2 * p := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h2p
  rw [hm]
  simp_rw [show ∀ j : ℕ, m + 2 - 1 - j = m + 1 - j from fun j ↦ by omega]
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
    idempotent_pow hR (by omega : 1 ≤ m + 1), Finset.sum_range_succ]
  have hmid : ∑ x ∈ Finset.range m, R ^ (x + 1) * A * R ^ (m + 1 - (x + 1)) =
      (m : ℝ) • (R * A * R) := by
    have heq : ∀ x ∈ Finset.range m, R ^ (x + 1) * A * R ^ (m + 1 - (x + 1)) = R * A * R := by
      intro x hx
      have hx_lt : x < m := Finset.mem_range.mp hx
      rw [idempotent_pow hR (by omega : 1 ≤ x + 1),
        idempotent_pow hR (by omega : 1 ≤ m + 1 - (x + 1))]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul ℝ]
  have hlast_term : R ^ (m + 1) * A * R ^ (m + 1 - (m + 1)) = R * A := by
    rw [Nat.sub_self, pow_zero, mul_one, idempotent_pow hR (by omega : 1 ≤ m + 1)]
  rw [hmid, hlast_term, show m + 2 - 2 = m by omega]
  ac_rfl

/-- If `R = I_d - V V^T` is genuinely idempotent (`R^2 = R`), then `R V = 0` and
`R A R V = 0`, so `ommGrad p A V = ommGrad 1 A V` and `‖ommGrad p A V‖^2 = ‖ommGrad 1 A V‖^2`
for all `p \ge 1`. -/
theorem ommGrad_collapse_of_one_sub_idempotent {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι ι ℝ) {V : Matrix ι κ ℝ}
    (hR : ((1 : Matrix ι ι ℝ) - V * Vᵀ) * ((1 : Matrix ι ι ℝ) - V * Vᵀ) =
      (1 : Matrix ι ι ℝ) - V * Vᵀ)
    {p : ℕ} (hp : 1 ≤ p) :
    let R := (1 : Matrix ι ι ℝ) - V * Vᵀ
    R * V = 0 ∧ R * A * R * V = 0 ∧ ommGrad p A V = ommGrad 1 A V ∧
      ‖ommGrad p A V‖ ^ 2 = ‖ommGrad 1 A V‖ ^ 2 := by
  intro R
  have hVV : V * Vᵀ = 1 - R := by simp [R]
  have hR_symm : Rᵀ = R := by
    simp [R, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hgram : (R * V) * (R * V)ᵀ = 0 := by
    calc
      (R * V) * (R * V)ᵀ = R * (V * Vᵀ) * Rᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R * (1 - R) * R := by rw [hVV, hR_symm]
      _ = (R - R * R) * R := by rw [Matrix.mul_sub R 1 R, Matrix.mul_one]
      _ = 0 := by rw [hR, sub_self, Matrix.zero_mul]
  have hRV : R * V = 0 := by
    ext r j
    have hdiag : ((R * V) * (R * V)ᵀ) r r = 0 := by rw [hgram]; rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hdiag
    have hsq : ∑ c : κ, ((R * V) r c) ^ 2 = 0 := by
      simp only [sq, Matrix.mul_apply]
      exact hdiag
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      sq_nonneg ((R * V) r c)).mp hsq j (Finset.mem_univ j))
  have hRARV : R * A * R * V = 0 := by
    rw [Matrix.mul_assoc (R * A) R V, hRV, Matrix.mul_zero]
  have hgrad : ommGrad p A V = ommGrad 1 A V := by
    rw [ommGrad_def, ommGrad_one]
    dsimp only
    rw [sum_idempotent_mul_eq hR A hp]
    have hRARV' : (1 - V * Vᵀ) * A * (1 - V * Vᵀ) * V = 0 := hRARV
    simp only [Matrix.add_mul, Matrix.smul_mul, hRARV', smul_zero, add_zero]
  exact ⟨hRV, hRARV, hgrad, by rw [hgrad]⟩

private lemma nearIdempotent_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℝ) (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hPQ_sum : P + Q = 1) (ε : ℝ) (m : ℕ) :
    (ε • P + Q) ^ m = (ε ^ m) • P + Q := by
  induction m with
  | zero => simpa using hPQ_sum.symm
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hP, hQ, hPQ, hQP, smul_zero, add_zero, zero_add, smul_smul]
    rw [← pow_succ']

/-- Exact gradient decomposition in the near-idempotent regime `V^T V = (1 - \varepsilon) I_k`
(`1 - \varepsilon \ne 0`), setting `P = (1 - \varepsilon)^{-1} V V^T` and `Q = I_d - P`. -/
theorem ommGrad_nearIdempotent_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) {ε : ℝ} (hε : ε ≠ 1)
    (hV : Vᵀ * V = (1 - ε) • (1 : Matrix κ κ ℝ)) {p : ℕ} (hp : 1 ≤ p) :
    let P : Matrix ι ι ℝ := (1 - ε)⁻¹ • (V * Vᵀ)
    let Q : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - P
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
      ommGrad p A V = (-2 : ℝ) •
        (((2 * p : ℝ) * ε ^ (2 * p - 1)) • (P * A * V) +
          (∑ i ∈ Finset.range (2 * p), ε ^ i) • (Q * A * V)) := by
  intro P Q
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hPP : P * P = P := by
    calc
      P * P = ((1 - ε)⁻¹ * (1 - ε)⁻¹) • (V * (Vᵀ * V) * Vᵀ) := by
        simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = ((1 - ε)⁻¹ * (1 - ε)⁻¹ * (1 - ε)) • (V * Vᵀ) := by
        rw [hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
      _ = P := by rw [inv_mul_cancel_right₀ h1ε]
  have hQQ : Q * Q = Q := by
    calc
      Q * Q = (1 - P) * (1 - P) := rfl
      _ = 1 - P - P + P * P := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
        abel
      _ = Q := by rw [hPP]; dsimp only [Q]; abel
  have hPQ : P * Q = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hPV : P * V = V := by
    calc
      P * V = (1 - ε)⁻¹ • (V * (Vᵀ * V)) := by simp only [P, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((1 - ε)⁻¹ * (1 - ε)) • V := by rw [hV, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      _ = V := by rw [inv_mul_cancel₀ h1ε, one_smul]
  have hQV : Q * V = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
  have hR_eq : (1 : Matrix ι ι ℝ) - V * Vᵀ = ε • P + Q := by
    have hVV : V * Vᵀ = (1 - ε) • P := by
      simp only [P, smul_smul, mul_inv_cancel₀ h1ε, one_smul]
    rw [hVV]; simp only [Q, sub_smul, one_smul]; abel
  have hPQ_sum : P + Q = 1 := by simp [Q]
  have hgrad : ommGrad p A V = (-2 : ℝ) •
      (((2 * p : ℝ) * ε ^ (2 * p - 1)) • (P * A * V) +
        (∑ i ∈ Finset.range (2 * p), ε ^ i) • (Q * A * V)) := by
    rw [ommGrad_def]
    simp only [hR_eq]
    congr 1
    rw [Matrix.sum_mul]
    have hterm (i : ℕ) (hi : i ∈ Finset.range (2 * p)) :
        ((ε • P + Q) ^ i * A * (ε • P + Q) ^ (2 * p - 1 - i)) * V =
          (ε ^ (2 * p - 1)) • (P * A * V) + (ε ^ (2 * p - 1 - i)) • (Q * A * V) := by
      have hi_lt : i < 2 * p := Finset.mem_range.mp hi
      rw [nearIdempotent_pow P Q hPP hQQ hPQ hQP hPQ_sum ε i,
        nearIdempotent_pow P Q hPP hQQ hPQ hQP hPQ_sum ε (2 * p - 1 - i)]
      have hRV : (ε ^ (2 * p - 1 - i) • P + Q) * V = ε ^ (2 * p - 1 - i) • V := by
        rw [Matrix.add_mul, Matrix.smul_mul, hPV, hQV, add_zero]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hRV]
      simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
        Matrix.mul_assoc]
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    congr 1
    · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, Nat.cast_ofNat]
    · rw [← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_range_reflect (fun i ↦ ε ^ i) (2 * p)]
  exact ⟨hPP, hQQ, hPQ, hQP, hgrad⟩

/-- Orthogonal Frobenius norm-squared decomposition in the near-idempotent regime
`V^T V = (1 - \varepsilon) I_k` (`1 - \varepsilon \ne 0`, `p \ge 1`). -/
theorem ommGrad_norm_sq_nearIdempotent {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) {ε : ℝ} (hε : ε ≠ 1)
    (hV : Vᵀ * V = (1 - ε) • (1 : Matrix κ κ ℝ)) {p : ℕ} (hp : 1 ≤ p) :
    let P : Matrix ι ι ℝ := (1 - ε)⁻¹ • (V * Vᵀ)
    let Q : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - P
    ‖ommGrad p A V‖ ^ 2 =
      4 * ((2 * p : ℝ) * ε ^ (2 * p - 1)) ^ 2 * ‖P * A * V‖ ^ 2 +
        4 * (∑ i ∈ Finset.range (2 * p), ε ^ i) ^ 2 * ‖Q * A * V‖ ^ 2 := by
  intro P Q
  obtain ⟨_, _, hPQ, _, hdecomp⟩ := ommGrad_nearIdempotent_decomp A V hε hV hp
  have hP_symm : Pᵀ = P := by
    simp [P, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have horth : ⟪P * A * V, Q * A * V⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    change ((P * A * V)ᵀ * (Q * A * V)).trace = 0
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP_symm]
    simp only [Matrix.mul_assoc]
    calc
      (Vᵀ * (Aᵀ * (P * (Q * (A * V))))).trace
        = (Vᵀ * (Aᵀ * ((P * Q) * (A * V)))).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
  rw [hdecomp, norm_smul, Real.norm_eq_abs, mul_pow, show |(-2 : ℝ)| ^ 2 = 4 by norm_num]
  have hinner :
      ⟪((2 * p : ℝ) * ε ^ (2 * p - 1)) • (P * A * V),
        (∑ i ∈ Finset.range (2 * p), ε ^ i) • (Q * A * V)⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
      real_inner_comm, horth]
    simp
  have hsum_sq :
      ‖((2 * p : ℝ) * ε ^ (2 * p - 1)) • (P * A * V) +
          (∑ i ∈ Finset.range (2 * p), ε ^ i) • (Q * A * V)‖ ^ 2 =
        ((2 * p : ℝ) * ε ^ (2 * p - 1)) ^ 2 * ‖P * A * V‖ ^ 2 +
          (∑ i ∈ Finset.range (2 * p), ε ^ i) ^ 2 * ‖Q * A * V‖ ^ 2 := by
    rw [norm_add_sq_real, hinner, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  rw [hsum_sq]
  ring

private lemma posSemidef_vecMulVec_one_three :
    (Matrix.vecMulVec ![1, 3] ![1, 3] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : ∑ i : Fin 2, z i * ∑ j : Fin 2, (![1, 3] i * ![1, 3] j) * z j =
        (z 0 + 3 * z 1) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    linarith [sq_nonneg (z 0 + 3 * z 1)]

/-- Witness with PSD `A` where `‖ommGrad 1 A V‖^2 < ‖ommGrad 2 A V‖^2`. -/
theorem exists_ommGrad_norm_sq_gt :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosSemidef ∧ ‖ommGrad 1 A V‖ ^ 2 < ‖ommGrad 2 A V‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 3] ![1, 3]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![9 / 10], ![0]]
  refine ⟨A, V, posSemidef_vecMulVec_one_three, ?_⟩
  have hV : Vᵀ * V = (1 - (19 / 100 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply]
    norm_num
  have h1 := ommGrad_norm_sq_nearIdempotent A V (by norm_num) hV (p := 1) le_rfl
  have h2 := ommGrad_norm_sq_nearIdempotent A V (by norm_num) hV (p := 2) (by decide)
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 - (19 / 100 : ℝ))⁻¹ • (V * Vᵀ)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) - P
  have hP_norm : ‖P * A * V‖ ^ 2 = 81 / 100 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [P, A, V, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    norm_num
  have hQ_norm : ‖Q * A * V‖ ^ 2 = 729 / 100 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q, P, A, V, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    norm_num
  rw [h1, h2, hP_norm, hQ_norm]
  norm_num [Finset.sum_range_succ, Finset.sum_range_one]

/-- Witness with PSD `A` where `‖ommGrad 2 A V‖^2 < ‖ommGrad 1 A V‖^2`. -/
theorem exists_ommGrad_norm_sq_lt :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosSemidef ∧ ‖ommGrad 2 A V‖ ^ 2 < ‖ommGrad 1 A V‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![9 / 10], ![0]]
  refine ⟨A, V, Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num), ?_⟩
  have hV : Vᵀ * V = (1 - (19 / 100 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply]
    norm_num
  have h1 := ommGrad_norm_sq_nearIdempotent A V (by norm_num) hV (p := 1) le_rfl
  have h2 := ommGrad_norm_sq_nearIdempotent A V (by norm_num) hV (p := 2) (by decide)
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 - (19 / 100 : ℝ))⁻¹ • (V * Vᵀ)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) - P
  have hP_norm : ‖P * A * V‖ ^ 2 = 81 / 100 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [P, A, V, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul]
    norm_num
  have hQ_norm : ‖Q * A * V‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q, P, A, V, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    norm_num
  rw [h1, h2, hP_norm, hQ_norm]
  norm_num [Finset.sum_range_succ, Finset.sum_range_one]

end AppendixD

end Papers.arxiv_2510_21952
