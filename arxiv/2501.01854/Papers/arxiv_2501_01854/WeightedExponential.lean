module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On extending the class of
   convex functions", arXiv:2501.01854v1, https://arxiv.org/abs/2501.01854v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01854.HessianConvexity
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Convexity Characterization of Weighted Exponential Forms (`Theorem 6`)

This module formalizes Section 3, Theorem 6 of `arXiv:2501.01854`, which characterizes when the
weighted exponential form $f(p) = p^\top W e^p = \sum_{i, j} W_{i,j} p_i e^{p_j}$ is convex over
the positive orthant $\mathbb{R}_+^n$ for a symmetric entrywise nonnegative matrix $W$:

* **Definition and diagonal collapse**: `Papers.«arxiv-2501.01854».weightedExp` and
  `Papers.«arxiv-2501.01854».weightedExp_eq_sum_diag` ($p^\top W e^p = \sum_i W_{i,i} p_i e^{p_i}$
  when $W$ is diagonal).
* **Exact Hessian and exponential congruence**: `Papers.«arxiv-2501.01854».weightedExpHessian`,
  `Papers.«arxiv-2501.01854».weightedExpMiddle`,
  `Papers.«arxiv-2501.01854».weightedExpHessian_eq_diagonal_mul_middle`, and exact directional
  first and second derivatives along lines $p + t v$.
* **Sufficiency**: `Papers.«arxiv-2501.01854».convexOn_Ioi_mul_exp` ($t \mapsto t e^t$ is convex on
  $(0, \infty)$ via its second derivative $(t + 2) e^t > 0$) and
  `Papers.«arxiv-2501.01854».convexOn_weightedExp_of_isDiag`.
* **Necessity and full equivalence (`Theorem 6`)**: `2 × 2` principal minor determinant formula
  `Papers.«arxiv-2501.01854».det_weightedExpMiddleMinor2x2_logShift`, negative Hessian saddle
  direction at $p = 2 \log M \, e_i + \mathbf{1}$ for large $M$,
  `Papers.«arxiv-2501.01854».isDiag_of_convexOn_weightedExp`, and
  `Papers.«arxiv-2501.01854».convexOn_weightedExp_iff`.

## Source correspondence

Corresponds to `conference_101719.tex`, Section 3, Theorem 6
(lines 298–331).
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2501_01854

/-! ### 1. Weighted Exponential Form and Diagonal Reduction -/

section WeightedExpDef

variable {ι : Type*} [Fintype ι]

/-- The weighted exponential function `p ↦ pᵀ W e^p = ∑ i, ∑ j, W i j * p i * Real.exp (p j)`
studied in Section 3, Theorem 6 of `arXiv:2501.01854`. -/
noncomputable def weightedExp (W : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, W i j * p i * Real.exp (p j)

/-- Definitional expansion of `weightedExp`. -/
theorem weightedExp_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedExp W p = ∑ i : ι, ∑ j : ι, W i j * p i * Real.exp (p j) := rfl

/-- Evaluation lemma for `weightedExp`. -/
@[simp, grind =]
theorem weightedExp_apply (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedExp W p = ∑ i : ι, ∑ j : ι, W i j * p i * Real.exp (p j) := rfl

private lemma continuous_finset_sum_fun {κ α : Type*} [TopologicalSpace α]
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hrew : (fun a ↦ ∑ k ∈ insert i s, f k a) = fun a ↦ f i a + ∑ k ∈ s, f k a := by
      ext a; exact Finset.sum_insert hi
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Continuity of `weightedExp W` on `ι → ℝ`. -/
theorem continuous_weightedExp (W : Matrix ι ι ℝ) : Continuous (weightedExp W) := by
  unfold weightedExp
  refine continuous_finset_sum_fun Finset.univ _ fun i _ ↦ ?_
  refine continuous_finset_sum_fun Finset.univ _ fun j _ ↦ ?_
  exact (continuous_const.mul (continuous_apply i)).mul
    (Real.continuous_exp.comp (continuous_apply j))

/-- When `W` is diagonal, `weightedExp W p` collapses to the separable sum
`∑ i, W i i * (p i * Real.exp (p i))`. -/
theorem weightedExp_eq_sum_diag {W : Matrix ι ι ℝ} (hW : W.IsDiag) (p : ι → ℝ) :
    weightedExp W p = ∑ i : ι, W i i * (p i * Real.exp (p i)) := by
  classical
  rw [weightedExp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hW hji.symm]
    ring
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end WeightedExpDef

/-! ### 2. Exact Hessian Matrix, Congruence Factorization, and Directional Derivatives -/

section WeightedExpHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact Hessian matrix `∇²(pᵀ W e^p) = W D_{e^p} + D_{e^p} Wᵀ + D_{Wᵀ p} D_{e^p}`. -/
noncomputable def weightedExpHessian (W : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  W * diagonal (fun i ↦ Real.exp (p i)) +
    diagonal (fun i ↦ Real.exp (p i)) * Wᵀ +
    diagonal (Wᵀ *ᵥ p) * diagonal (fun i ↦ Real.exp (p i))

/-- Definitional expansion of `weightedExpHessian`. -/
theorem weightedExpHessian_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedExpHessian W p =
      W * diagonal (fun i ↦ Real.exp (p i)) +
        diagonal (fun i ↦ Real.exp (p i)) * Wᵀ +
        diagonal (Wᵀ *ᵥ p) * diagonal (fun i ↦ Real.exp (p i)) := rfl

/-- For symmetric `W`, `weightedExpHessian W p` equals
`D_{e^p} W + W D_{e^p} + D_{W p} D_{e^p}` (Eq. (27) of `arXiv:2501.01854`). -/
theorem weightedExpHessian_of_isSymm {W : Matrix ι ι ℝ} (hW : W.IsSymm) (p : ι → ℝ) :
    weightedExpHessian W p =
      diagonal (fun i ↦ Real.exp (p i)) * W +
        W * diagonal (fun i ↦ Real.exp (p i)) +
        diagonal (W *ᵥ p) * diagonal (fun i ↦ Real.exp (p i)) := by
  rw [weightedExpHessian_def, hW.eq, add_comm (W * diagonal fun i ↦ Real.exp (p i))]

/-- The exponential congruence middle factor
`D_{e^{p/2}} W D_{e^{-p/2}} + D_{e^{-p/2}} Wᵀ D_{e^{p/2}} + D_{Wᵀ p}`. -/
noncomputable def weightedExpMiddle (W : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ Real.exp (p i / 2)) * W * diagonal (fun i ↦ Real.exp (-(p i / 2))) +
    diagonal (fun i ↦ Real.exp (-(p i / 2))) * Wᵀ * diagonal (fun i ↦ Real.exp (p i / 2)) +
    diagonal (Wᵀ *ᵥ p)

/-- Definitional expansion of `weightedExpMiddle`. -/
theorem weightedExpMiddle_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedExpMiddle W p =
      diagonal (fun i ↦ Real.exp (p i / 2)) * W * diagonal (fun i ↦ Real.exp (-(p i / 2))) +
        diagonal (fun i ↦ Real.exp (-(p i / 2))) * Wᵀ * diagonal (fun i ↦ Real.exp (p i / 2)) +
        diagonal (Wᵀ *ᵥ p) := rfl

/-- Entrywise evaluation of `weightedExpMiddle W p`. -/
theorem weightedExpMiddle_apply (W : Matrix ι ι ℝ) (p : ι → ℝ) (u v : ι) :
    weightedExpMiddle W p u v =
      Real.exp (p u / 2) * W u v * Real.exp (-(p v / 2)) +
        Real.exp (-(p u / 2)) * W v u * Real.exp (p v / 2) +
        if u = v then (Wᵀ *ᵥ p) u else 0 := by
  simp [weightedExpMiddle_def, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Symmetric diagonal congruence factorization of `weightedExpHessian W p` when `W` is symmetric:
`H(p) = D_{e^{p/2}} · weightedExpMiddle W p · D_{e^{p/2}}` (Eq. (27) of `arXiv:2501.01854`). -/
theorem weightedExpHessian_eq_diagonal_mul_middle {W : Matrix ι ι ℝ} (hW : W.IsSymm) (p : ι → ℝ) :
    weightedExpHessian W p =
      diagonal (fun i ↦ Real.exp (p i / 2)) * weightedExpMiddle W p *
        diagonal (fun i ↦ Real.exp (p i / 2)) := by
  ext u v
  simp only [weightedExpHessian_of_isSymm hW, weightedExpMiddle_def, hW.eq, Matrix.add_apply,
    Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  have h1 : Real.exp (p u / 2) * (Real.exp (p u / 2) * W u v * Real.exp (-(p v / 2))) *
      Real.exp (p v / 2) = Real.exp (p u) * W u v := by
    calc Real.exp (p u / 2) * (Real.exp (p u / 2) * W u v * Real.exp (-(p v / 2))) *
            Real.exp (p v / 2)
        = (Real.exp (p u / 2) * Real.exp (p u / 2)) * W u v *
            (Real.exp (-(p v / 2)) * Real.exp (p v / 2)) := by ring
      _ = Real.exp (p u / 2 + p u / 2) * W u v * Real.exp (-(p v / 2) + p v / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (p u) * W u v := by
          rw [add_halves, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : Real.exp (p u / 2) * (Real.exp (-(p u / 2)) * W u v * Real.exp (p v / 2)) *
      Real.exp (p v / 2) = W u v * Real.exp (p v) := by
    calc Real.exp (p u / 2) * (Real.exp (-(p u / 2)) * W u v * Real.exp (p v / 2)) *
            Real.exp (p v / 2)
        = (Real.exp (p u / 2) * Real.exp (-(p u / 2))) * W u v *
            (Real.exp (p v / 2) * Real.exp (p v / 2)) := by ring
      _ = Real.exp (p u / 2 + -(p u / 2)) * W u v * Real.exp (p v / 2 + p v / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = W u v * Real.exp (p v) := by
          rw [add_neg_cancel, add_halves, Real.exp_zero, one_mul]
  have h3 : Real.exp (p u / 2) * (if u = v then (W *ᵥ p) u else 0) * Real.exp (p v / 2) =
      if u = v then (W *ᵥ p) u * Real.exp (p v) else 0 := by
    split_ifs with huv
    · subst huv
      calc Real.exp (p u / 2) * (W *ᵥ p) u * Real.exp (p u / 2)
          = (W *ᵥ p) u * (Real.exp (p u / 2) * Real.exp (p u / 2)) := by ring
        _ = (W *ᵥ p) u * Real.exp (p u / 2 + p u / 2) := by rw [← Real.exp_add]
        _ = (W *ᵥ p) u * Real.exp (p u) := by rw [add_halves]
    · ring
  rw [mul_add, mul_add, add_mul, add_mul, h1, h2, h3]

/-- Quadratic-form expansion of `weightedExpHessian W p`. -/
theorem dotProduct_mulVec_weightedExpHessian (W : Matrix ι ι ℝ) (p v : ι → ℝ) :
    v ⬝ᵥ (weightedExpHessian W p *ᵥ v) =
      ∑ i : ι, ∑ j : ι, W i j * (2 * v i * v j + p i * v j ^ 2) * Real.exp (p j) := by
  rw [dotProduct_mulVec_eq_sum]
  have hentry : ∀ i j : ι, weightedExpHessian W p i j * v i * v j =
      W i j * Real.exp (p j) * v i * v j + Real.exp (p i) * W j i * v i * v j +
        (if i = j then (Wᵀ *ᵥ p) i * Real.exp (p j) * v i * v j else 0) := by
    intro i j
    simp only [weightedExpHessian_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    split_ifs <;> ring
  simp_rw [hentry, Finset.sum_add_distrib]
  have hs2 : (∑ i : ι, ∑ j : ι, Real.exp (p i) * W j i * v i * v j) =
      ∑ i : ι, ∑ j : ι, W i j * (v i * v j) * Real.exp (p j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hs3 :
      (∑ i : ι, ∑ j : ι, if i = j then (Wᵀ *ᵥ p) i * Real.exp (p j) * v i * v j else 0) =
      ∑ i : ι, ∑ j : ι, W i j * (p i * v j ^ 2) * Real.exp (p j) := by
    have hdiag :
        (∑ i : ι, ∑ j : ι,
          if i = j then (Wᵀ *ᵥ p) i * Real.exp (p j) * v i * v j else 0) =
        ∑ j : ι, (Wᵀ *ᵥ p) j * Real.exp (p j) * v j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hdiag, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Directional first derivative of `s ↦ weightedExp W (p + s • v)` at `t`. -/
noncomputable def weightedExpLineDeriv {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℝ) (p v : κ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : κ, ∑ j : κ, W i j * (v i + (p i + t * v i) * v j) * Real.exp (p j + t * v j)

/-- Along any line `s ↦ p + s • v`, `weightedExp W` has directional derivative
`weightedExpLineDeriv W p v t`. -/
theorem hasDerivAt_weightedExp_line {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℝ) (p v : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weightedExp W (p + s • v)) (weightedExpLineDeriv W p v t) t := by
  have heq : (fun s : ℝ ↦ weightedExp W (p + s • v)) =
      fun s ↦ ∑ i : κ, ∑ j : κ, W i j * (p i + s * v i) * Real.exp (p j + s * v j) := by
    ext s; simp
  rw [heq, weightedExpLineDeriv]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlin_i : HasDerivAt (fun s : ℝ ↦ p i + s * v i) (v i) t := by
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (p i)
  have hlin_j : HasDerivAt (fun s : ℝ ↦ p j + s * v j) (v j) t := by
    simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (p j)
  have hprod : HasDerivAt (fun s : ℝ ↦ W i j * ((p i + s * v i) * Real.exp (p j + s * v j)))
      (W i j * (v i * Real.exp (p j + t * v j) +
        (p i + t * v i) * (Real.exp (p j + t * v j) * v j))) t :=
    (hlin_i.mul hlin_j.exp).const_mul (W i j)
  have hfun : (fun s : ℝ ↦ W i j * ((p i + s * v i) * Real.exp (p j + s * v j))) =
      fun s : ℝ ↦ W i j * (p i + s * v i) * Real.exp (p j + s * v j) := by
    ext s; ring
  rw [hfun] at hprod
  exact hprod.congr_deriv (by ring)

/-- Along any line `s ↦ p + s • v`, the second derivative of `weightedExp W` at `t` equals the
Hessian quadratic form `v ⬝ᵥ (weightedExpHessian W (p + t • v) *ᵥ v)`. -/
theorem hasDerivAt_weightedExpLineDeriv (W : Matrix ι ι ℝ) (p v : ι → ℝ) (t : ℝ) :
    HasDerivAt (weightedExpLineDeriv W p v)
      (v ⬝ᵥ (weightedExpHessian W (p + t • v) *ᵥ v)) t := by
  rw [dotProduct_mulVec_weightedExpHessian]
  unfold weightedExpLineDeriv
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlin_i : HasDerivAt (fun s : ℝ ↦ v i + (p i + s * v i) * v j) (v i * v j) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (p i + s * v i) * v j) (v i * v j) t := by
      simpa using (((hasDerivAt_id t).mul_const (v i)).const_add (p i)).mul_const (v j)
    simpa using h1.const_add (v i)
  have hlin_j : HasDerivAt (fun s : ℝ ↦ p j + s * v j) (v j) t := by
    simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (p j)
  have hprod : HasDerivAt
      (fun s : ℝ ↦ W i j * ((v i + (p i + s * v i) * v j) * Real.exp (p j + s * v j)))
      (W i j * ((v i * v j) * Real.exp (p j + t * v j) +
        (v i + (p i + t * v i) * v j) * (Real.exp (p j + t * v j) * v j))) t :=
    (hlin_i.mul hlin_j.exp).const_mul (W i j)
  have hfun : (fun s : ℝ ↦ W i j * ((v i + (p i + s * v i) * v j) * Real.exp (p j + s * v j))) =
      fun s : ℝ ↦ W i j * (v i + (p i + s * v i) * v j) * Real.exp (p j + s * v j) := by
    ext s; ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- At `t = 0`, the directional second derivative of `weightedExp W` along `v` at `p` equals
`v ⬝ᵥ (weightedExpHessian W p *ᵥ v)`. -/
theorem hasDerivAt_weightedExpLineDeriv_zero (W : Matrix ι ι ℝ) (p v : ι → ℝ) :
    HasDerivAt (weightedExpLineDeriv W p v) (v ⬝ᵥ (weightedExpHessian W p *ᵥ v)) 0 := by
  simpa using hasDerivAt_weightedExpLineDeriv W p v 0

end WeightedExpHessian

/-! ### 3. Theorem 6 Sufficiency: Diagonal Entrywise Nonnegative Matrices -/

section Sufficiency

private lemma deriv2_mul_exp (t : ℝ) :
    deriv^[2] (fun s : ℝ ↦ s * Real.exp s) t = (t + 2) * Real.exp t := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.exp u) ((s + 1) * Real.exp s) s :=
    fun s ↦ ((hasDerivAt_id s).mul (Real.hasDerivAt_exp s)).congr_deriv (by simp; ring)
  have hd1_eq : deriv (fun u : ℝ ↦ u * Real.exp u) = fun s ↦ (s + 1) * Real.exp s := by
    ext s; exact (hd1 s).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s + 1) * Real.exp s) ((t + 2) * Real.exp t) t :=
    (((hasDerivAt_id t).add_const (1 : ℝ)).mul (Real.hasDerivAt_exp t)).congr_deriv (by simp; ring)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd1_eq, hd2.deriv]

/-- The univariate function `t ↦ t * Real.exp t` is convex on `(0, ∞)` since its second
derivative `(t + 2) * Real.exp t` is strictly positive for `t > 0`. -/
theorem convexOn_Ioi_mul_exp : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.exp t) := by
  have hd1_eq : deriv (fun u : ℝ ↦ u * Real.exp u) = fun s ↦ (s + 1) * Real.exp s := by
    ext s
    exact (((hasDerivAt_id s).mul (Real.hasDerivAt_exp s)).congr_deriv (by simp; ring)).deriv
  have hcont : ContinuousOn (fun t : ℝ ↦ t * Real.exp t) (Ioi 0) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  refine convexOn_of_deriv2_nonneg (convex_Ioi (0 : ℝ)) hcont
    (fun t _ ↦
      ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ ?_) (fun t ht ↦ ?_)
  · rw [hd1_eq]
    exact (((hasDerivAt_id t).add_const (1 : ℝ)).mul
      (Real.hasDerivAt_exp t)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at ht
    have ht0 : 0 < t := ht
    rw [deriv2_mul_exp]
    positivity

/-- The univariate function `t ↦ t * Real.exp t` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_mul_exp : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t * Real.exp t) := by
  have hd1_eq : deriv (fun u : ℝ ↦ u * Real.exp u) = fun s ↦ (s + 1) * Real.exp s := by
    ext s
    exact (((hasDerivAt_id s).mul (Real.hasDerivAt_exp s)).congr_deriv (by simp; ring)).deriv
  have hcont : ContinuousOn (fun t : ℝ ↦ t * Real.exp t) (Ici 0) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  refine convexOn_of_deriv2_nonneg (convex_Ici (0 : ℝ)) hcont
    (fun t _ ↦
      ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ ?_) (fun t ht ↦ ?_)
  · rw [hd1_eq]
    exact (((hasDerivAt_id t).add_const (1 : ℝ)).mul
      (Real.hasDerivAt_exp t)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    rw [deriv2_mul_exp]
    positivity

private lemma convex_positiveOrthant {ι : Type*} :
    Convex ℝ (Optimization.positiveOrthant ι) := by
  have heq : Optimization.positiveOrthant ι = Set.pi Set.univ fun _ : ι ↦ Ioi (0 : ℝ) := by
    ext x; simp [Optimization.positiveOrthant_def]
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Ioi (0 : ℝ)

private lemma isOpen_positiveOrthant {ι : Type*} [Finite ι] :
    IsOpen (Optimization.positiveOrthant ι) := by
  have heq : Optimization.positiveOrthant ι = Set.pi Set.univ fun _ : ι ↦ Ioi (0 : ℝ) := by
    ext x; simp [Optimization.positiveOrthant_def]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- **Theorem 6 (Sufficiency)**: if `W` is diagonal and entrywise nonnegative, then
`weightedExp W` is convex on `Optimization.positiveOrthant ι`. -/
theorem convexOn_weightedExp_of_isDiag {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}
    (hdiag : W.IsDiag) (hnonneg : W.IsEntrywiseNonneg) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedExp W) := by
  have hfun : weightedExp W = fun p : ι → ℝ ↦ ∑ i : ι, W i i * (p i * Real.exp (p i)) := by
    ext p; exact weightedExp_eq_sum_diag hdiag p
  rw [hfun]
  refine ⟨convex_positiveOrthant, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm := convexOn_Ioi_mul_exp.2 (hx i) (hy i) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hterm ⊢
  nlinarith [hnonneg i i]

/-- **Theorem 6 (Sufficiency on closed nonnegative orthant)**: if `W` is diagonal and entrywise
nonnegative, then `weightedExp W` is convex on `{p : ι → ℝ | ∀ i, 0 ≤ p i}`. -/
theorem convexOn_weightedExp_nonnegOrthant_of_isDiag {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}
    (hdiag : W.IsDiag) (hnonneg : W.IsEntrywiseNonneg) :
    ConvexOn ℝ {p : ι → ℝ | ∀ i, 0 ≤ p i} (weightedExp W) := by
  have hconv_set : Convex ℝ {p : ι → ℝ | ∀ i, 0 ≤ p i} := by
    have heq : {p : ι → ℝ | ∀ i, 0 ≤ p i} = Set.pi Set.univ fun _ : ι ↦ Ici (0 : ℝ) := by
      ext x; simp [Pi.le_def]
    rw [heq]
    exact convex_pi fun _ _ ↦ convex_Ici (0 : ℝ)
  have hfun : weightedExp W = fun p : ι → ℝ ↦ ∑ i : ι, W i i * (p i * Real.exp (p i)) := by
    ext p; exact weightedExp_eq_sum_diag hdiag p
  rw [hfun]
  refine ⟨hconv_set, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm := convexOn_Ici_mul_exp.2 (hx i) (hy i) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hterm ⊢
  nlinarith [hnonneg i i]

end Sufficiency

/-! ### 4. Theorem 6 Necessity and Full Characterization -/

section NecessityAndMain

private noncomputable def logShiftPoint {ι : Type*} [DecidableEq ι] (i : ι) (M : ℝ) : ι → ℝ :=
  (Pi.single i (2 * Real.log M) : ι → ℝ) + 1

private lemma exp_half_mul_neg_half (x : ℝ) : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

section MinorAndSaddle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `2 × 2` principal submatrix on indices `(i, j)` of `weightedExpMiddle W p`. -/
noncomputable def weightedExpMiddleMinor2x2 (W : Matrix ι ι ℝ) (p : ι → ℝ)
    (i j : ι) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![weightedExpMiddle W p i i, weightedExpMiddle W p i j],
    ![weightedExpMiddle W p j i, weightedExpMiddle W p j j]]

/-- Definitional expansion of `weightedExpMiddleMinor2x2`. -/
theorem weightedExpMiddleMinor2x2_def (W : Matrix ι ι ℝ) (p : ι → ℝ) (i j : ι) :
    weightedExpMiddleMinor2x2 W p i j =
      Matrix.of ![![weightedExpMiddle W p i i, weightedExpMiddle W p i j],
        ![weightedExpMiddle W p j i, weightedExpMiddle W p j j]] := rfl

private lemma transpose_mulVec_logShift {W : Matrix ι ι ℝ} (hW : W.IsSymm) (i k : ι) (M : ℝ) :
    (Wᵀ *ᵥ logShiftPoint i M) k = 2 * W i k * Real.log M + ∑ r : ι, W k r := by
  simp only [Matrix.mulVec, dotProduct, hW.eq, logShiftPoint, Pi.add_apply, Pi.one_apply]
  have hsum : (∑ r : ι, W k r * ((Pi.single i (2 * Real.log M) : ι → ℝ) r + 1)) =
      (∑ r : ι, W k r * (Pi.single i (2 * Real.log M) : ι → ℝ) r) + ∑ r : ι, W k r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsum, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    have hsym : W k i = W i k := hW.apply i k
    rw [hsym]
    ring
  · intro r _ hri; simp [Pi.single_eq_of_ne hri]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma weightedExpMiddle_logShift_ii {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (i : ι) (M : ℝ) :
    weightedExpMiddle W (logShiftPoint i M) i i =
      W i i * (2 + 2 * Real.log M) + ∑ r : ι, W i r := by
  rw [weightedExpMiddle_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    transpose_mulVec_logShift hW i i M]
  have hp := exp_half_mul_neg_half (logShiftPoint i M i)
  linear_combination 2 * W i i * hp

private lemma weightedExpMiddle_logShift_jj {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (i j : ι) (M : ℝ) :
    weightedExpMiddle W (logShiftPoint i M) j j =
      2 * W j j + 2 * W i j * Real.log M + ∑ r : ι, W j r := by
  rw [weightedExpMiddle_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    transpose_mulVec_logShift hW i j M]
  have hp := exp_half_mul_neg_half (logShiftPoint i M j)
  linear_combination 2 * W j j * hp

private lemma weightedExpMiddle_logShift_ij {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    {i j : ι} (hij : i ≠ j) {M : ℝ} (hM : 0 < M) :
    weightedExpMiddle W (logShiftPoint i M) i j = (M + M⁻¹) * W i j := by
  rw [weightedExpMiddle_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_zero]
  have hpi : logShiftPoint i M i = 2 * Real.log M + 1 := by simp [logShiftPoint]
  have hpj : logShiftPoint i M j = 1 := by simp [logShiftPoint, Pi.single_eq_of_ne hij.symm]
  have hsym : W j i = W i j := hW.apply i j
  rw [hpi, hpj, hsym]
  have ha1 : (2 * Real.log M + 1) / 2 = Real.log M + 1 / 2 := by ring
  have ha2 : -(Real.log M + 1 / 2) = -Real.log M + -(1 / 2) := by ring
  rw [ha1, ha2, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log M), Real.exp_log hM]
  have he : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (M + M⁻¹) * W i j * he

private lemma weightedExpMiddle_logShift_ji {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    {i j : ι} (hij : i ≠ j) {M : ℝ} (hM : 0 < M) :
    weightedExpMiddle W (logShiftPoint i M) j i = (M + M⁻¹) * W i j := by
  rw [← weightedExpMiddle_logShift_ij hW hij hM, weightedExpMiddle_apply, weightedExpMiddle_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm)]
  ring

/-- Exact determinant formula for the `(i, j)` `2 × 2` principal submatrix of
`weightedExpMiddle W p` at `p = Pi.single i (2 * Real.log M) + 1` (Eqs. (28)–(29) of
`arXiv:2501.01854`). -/
theorem det_weightedExpMiddleMinor2x2_logShift {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    {i j : ι} (hij : i ≠ j) {M : ℝ} (hM : 0 < M) :
    (weightedExpMiddleMinor2x2 W ((Pi.single i (2 * Real.log M) : ι → ℝ) + 1) i j).det =
      (W i i * (2 + 2 * Real.log M) + ∑ r : ι, W i r) *
        (2 * W j j + 2 * W i j * Real.log M + ∑ r : ι, W j r) -
      ((M + M⁻¹) * W i j) ^ 2 := by
  change (weightedExpMiddleMinor2x2 W (logShiftPoint i M) i j).det = _
  rw [weightedExpMiddleMinor2x2_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [weightedExpMiddle_logShift_ii hW i M, weightedExpMiddle_logShift_jj hW i j M,
    weightedExpMiddle_logShift_ij hW hij hM, weightedExpMiddle_logShift_ji hW hij hM]
  ring

/-- Quadratic form of `weightedExpHessian W p` along the saddle direction
`v = exp(-p_i / 2) e_i - exp(-p_j / 2) e_j` at `p = Pi.single i (2 * Real.log M) + 1`. -/
theorem dotProduct_mulVec_weightedExpHessian_saddle {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) {i j : ι} (hij : i ≠ j) {M : ℝ} (hM : 0 < M) :
    let p : ι → ℝ := (Pi.single i (2 * Real.log M) : ι → ℝ) + 1
    let v : ι → ℝ := Real.exp (-p i / 2) • Pi.single i 1 - Real.exp (-p j / 2) • Pi.single j 1
    v ⬝ᵥ (weightedExpHessian W p *ᵥ v) =
      (2 * W i i + 2 * W j j + ∑ r : ι, W i r + ∑ r : ι, W j r) +
        (2 * W i i + 2 * W i j) * Real.log M - 2 * W i j * (M + M⁻¹) := by
  intro p v
  have hvec : v ᵥ* diagonal (fun k ↦ Real.exp (p k / 2)) =
      diagonal (fun k ↦ Real.exp (p k / 2)) *ᵥ v := by
    ext k
    simp [vecMul_diagonal, mulVec_diagonal, mul_comm]
  have hquad : v ⬝ᵥ (weightedExpHessian W p *ᵥ v) =
      (diagonal (fun k ↦ Real.exp (p k / 2)) *ᵥ v) ⬝ᵥ
        (weightedExpMiddle W p *ᵥ (diagonal (fun k ↦ Real.exp (p k / 2)) *ᵥ v)) := by
    rw [weightedExpHessian_eq_diagonal_mul_middle hW, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, hvec]
  have hDv : diagonal (fun k ↦ Real.exp (p k / 2)) *ᵥ v = Pi.single i 1 - Pi.single j 1 := by
    ext k
    simp only [v, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · rw [hki, Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_one, mul_zero, sub_zero,
        ← Real.exp_add]
      have h0 : p i / 2 + -p i / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
      ring
    · by_cases hkj : k = j
      · rw [hkj, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, mul_zero, mul_one, zero_sub,
          mul_neg, ← Real.exp_add]
        have h0 : p j / 2 + -p j / 2 = 0 := by ring
        rw [h0, Real.exp_zero]
        ring
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [hquad, hDv]
  have hbasis : (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
      (weightedExpMiddle W p *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) =
      weightedExpMiddle W p i i - weightedExpMiddle W p i j -
        weightedExpMiddle W p j i + weightedExpMiddle W p j j := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one, col_apply,
      single_dotProduct, one_mul]
    ring
  rw [hbasis]
  have hp : p = logShiftPoint i M := rfl
  rw [hp, weightedExpMiddle_logShift_ii hW i M, weightedExpMiddle_logShift_jj hW i j M,
    weightedExpMiddle_logShift_ij hW hij hM, weightedExpMiddle_logShift_ji hW hij hM]
  ring

end MinorAndSaddle

variable {ι : Type*} [Fintype ι]

/-- **Theorem 6 (Necessity)**: if `W` is symmetric, entrywise nonnegative, and `weightedExp W` is
convex on `Optimization.positiveOrthant ι`, then `W` must be diagonal. -/
theorem isDiag_of_convexOn_weightedExp {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (hnonneg : W.IsEntrywiseNonneg)
    (hconv : ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedExp W)) :
    W.IsDiag := by
  classical
  by_contra hnotdiag
  have hex : ∃ i j : ι, i ≠ j ∧ W i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnotdiag fun i j hij ↦ hall i j hij
  obtain ⟨i, j, hij, hWij_ne⟩ := hex
  have hWij_pos : 0 < W i j := lt_of_le_of_ne (hnonneg i j) (Ne.symm hWij_ne)
  let c0 : ℝ := 2 * W i i + 2 * W j j + ∑ r : ι, W i r + ∑ r : ι, W j r
  let c1 : ℝ := 2 * W i i + 2 * W i j
  let t : ℝ := max 2 ((|c0| + 2 * |c1| + 1) / (2 * W i j) + 1)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  let M : ℝ := t ^ 2
  have hM1 : 1 < M := one_lt_pow₀ ht1 two_ne_zero
  have hM0 : 0 < M := by linarith
  let p : ι → ℝ := (Pi.single i (2 * Real.log M) : ι → ℝ) + 1
  let v : ι → ℝ := Real.exp (-p i / 2) • Pi.single i 1 - Real.exp (-p j / 2) • Pi.single j 1
  have hp_mem : p ∈ Optimization.positiveOrthant ι := by
    intro k
    have hlogM : 0 < Real.log M := Real.log_pos hM1
    by_cases hki : k = i
    · rw [hki]
      simp only [p, Pi.add_apply, Pi.single_eq_same, Pi.one_apply]
      linarith
    · simp [p, Pi.single_eq_of_ne hki]
  have hsaddle := dotProduct_mulVec_weightedExpHessian_saddle hW hij hM0
  dsimp only at hsaddle
  have hlog_bound : Real.log M ≤ 2 * t := by
    have hlp : Real.log M = 2 * Real.log t := by simp [M, Real.log_pow]
    have hlt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    linarith
  have hc1_bound : c1 * Real.log M ≤ 2 * |c1| * t := by
    calc c1 * Real.log M ≤ |c1| * Real.log M :=
          mul_le_mul_of_nonneg_right (le_abs_self c1) (Real.log_pos hM1).le
      _ ≤ |c1| * (2 * t) := mul_le_mul_of_nonneg_left hlog_bound (abs_nonneg c1)
      _ = 2 * |c1| * t := by ring
  have hc0_bound : c0 ≤ |c0| * t := by
    calc c0 ≤ |c0| := le_abs_self c0
      _ = |c0| * 1 := (mul_one _).symm
      _ ≤ |c0| * t := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg c0)
  have ht_large : (|c0| + 2 * |c1| + 1) / (2 * W i j) < t := by
    have hle : (|c0| + 2 * |c1| + 1) / (2 * W i j) + 1 ≤ t := le_max_right _ _
    linarith
  have hdom : |c0| * t + 2 * |c1| * t < 2 * W i j * M := by
    have h1 : |c0| + 2 * |c1| + 1 < t * (2 * W i j) :=
      (div_lt_iff₀ (show 0 < 2 * W i j by positivity)).mp ht_large
    have h2 : (|c0| + 2 * |c1| + 1) * t < ((2 * W i j) * t) * t := by
      have h1' : |c0| + 2 * |c1| + 1 < (2 * W i j) * t := by linarith
      exact mul_lt_mul_of_pos_right h1' ht0
    have h3 : |c0| * t + 2 * |c1| * t < (|c0| + 2 * |c1| + 1) * t := by nlinarith
    have h4 : ((2 * W i j) * t) * t = 2 * W i j * M := by dsimp only [M]; ring
    linarith
  have hinv_pos : 0 < 2 * W i j * M⁻¹ := by positivity
  have hquad_neg : v ⬝ᵥ (weightedExpHessian W p *ᵥ v) < 0 := by
    have hrew : v ⬝ᵥ (weightedExpHessian W p *ᵥ v) =
        c0 + c1 * Real.log M - 2 * W i j * M - 2 * W i j * M⁻¹ := by
      rw [hsaddle]; dsimp only [c0, c1]; ring
    linarith
  exact not_convexOn_of_hessianQuadForm_neg isOpen_positiveOrthant
    (weightedExpHessian W) hp_mem v
    (Eventually.of_forall (hasDerivAt_weightedExp_line W p v))
    (hasDerivAt_weightedExpLineDeriv_zero W p v)
    hquad_neg hconv

/-- **Theorem 6 (`arXiv:2501.01854`, Section 3)**: for a symmetric entrywise nonnegative matrix
`W : Matrix ι ι ℝ`, the weighted exponential function `p ↦ pᵀ W e^p` is convex over the positive
orthant `Optimization.positiveOrthant ι` if and only if `W` is a diagonal matrix. -/
theorem convexOn_weightedExp_iff {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (hnonneg : W.IsEntrywiseNonneg) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedExp W) ↔ W.IsDiag :=
  ⟨isDiag_of_convexOn_weightedExp hW hnonneg,
    fun hdiag ↦ convexOn_weightedExp_of_isDiag hdiag hnonneg⟩

end NecessityAndMain

end Papers.arxiv_2501_01854
