module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, "Degradation-based Energy
   Management for Microgrids in the Presence of Energy Storage Elements", arXiv:2503.09028 (v1),
   https://arxiv.org/abs/2503.09028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries, Power-Flow Operators, Norms, Convexity, and Scaled ADMM

Foundational definitions and textbook inequalities used throughout the formalization of
Satish Vedula, *Degradation-based Energy Management for Microgrids in the Presence of Energy
Storage Elements* (`arXiv:2503.09028v1`):

- Two-dimensional skew-symmetric rotation `skewJ` / `skewJVec`, `dq`-frame active and reactive
  power maps, and reference current inversion (with sign analysis of the reactive-power term).
- Graph Laplacian weight matrix `laplacianWeightMatrix` on `SimpleGraph.lapMatrix` and its
  symmetry and row/column stochasticity properties.
- Finite-dimensional `p`-norm equivalences and Young's inequality for products.
- First-order characterizations of `μ`-strong convexity, `L`-smoothness (Baillon-Haddad
  co-coercivity), the Nesterov interpolation inequality, and the two-sided gradient bound.
- Exact equivalence between the unscaled and scaled ADMM formulations on
  `PaperLib.Optimization.ADMM.Basic`.

## Main declarations

- `Papers.«arxiv-2503.09028».skewJ`, `Papers.«arxiv-2503.09028».skewJVec`: the 2x2 skew-symmetric
  matrix `J = [[0, 1], [-1, 0]]` and its action on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2503.09028».activePower`, `Papers.«arxiv-2503.09028».reactivePower`,
  `Papers.«arxiv-2503.09028».refCurrent`, `Papers.«arxiv-2503.09028».paperRefCurrent`:
  `dq`-frame power maps and reference current formulas.
- `Papers.«arxiv-2503.09028».laplacianWeightMatrix`: graph Laplacian weight matrix
  `W = I - τ⁻¹ L`.
- `Papers.«arxiv-2503.09028».lpNorm`, `Papers.«arxiv-2503.09028».lpNorm_le_of_le`,
  `Papers.«arxiv-2503.09028».lpNorm_le_rpow_mul`,
  `Papers.«arxiv-2503.09028».norm_chain_inf_two_one`: vector `p`-norm equivalence inequalities.
- `Papers.«arxiv-2503.09028».strongConvex_inner_sub_grad_ge`,
  `Papers.«arxiv-2503.09028».smooth_cocoercive_of_convexOn`,
  `Papers.«arxiv-2503.09028».strongConvex_smooth_grad_bounds`,
  `Papers.«arxiv-2503.09028».nesterov_strongConvex_smooth_inner`: optimization review identities.
- `Papers.«arxiv-2503.09028».scaled_admm_quadratic_identity`,
  `Papers.«arxiv-2503.09028».isAdmmXMin_iff_scaled`,
  `Papers.«arxiv-2503.09028».isAdmmZMin_iff_scaled`,
  `Papers.«arxiv-2503.09028».admmDualUpdate_scaled`: equivalence of unscaled and scaled ADMM.

## Source correspondence

From `chapter1.tex` (`arXiv:2503.09028v1`):
- Lines 166-168: `skewJ`, `skewJVec`.
- Lines 174-178: `laplacianWeightMatrix` and symmetry / row-sum properties.
- Lines 179-208: `lpNorm`, `lpNorm_le_of_le`, `lpNorm_le_rpow_mul`, `norm_chain_inf_two_one`,
  `young_inequality_product`.
- Lines 216-237 (Definitions 1-4): `strongConvex_inner_sub_grad_ge`,
  `smooth_cocoercive_of_convexOn`, `strongConvex_smooth_grad_bounds`.
- Lines 273-303 (`\label{ADMM}`, `\label{Augmented Lagrangian}`, `\label{ADMM Iterations}`,
  `\label{Scaled ADMM Iteration}`): `scaled_admm_quadratic_identity`, `isAdmmXMin_iff_scaled`,
  `isAdmmZMin_iff_scaled`, `admmDualUpdate_scaled`.

From `chapter4.tex` (lines 140-168) and `chapter6.tex`
(lines 46-53): `activePower`, `reactivePower`, `refCurrent`, `controllableLoadMatrix`,
`controllableLoadMatrix_mulVec_refCurrent`.
-/

public section

namespace Papers.arxiv_2503_09028

open Real Set Finset Matrix
open scoped RealInnerProductSpace BigOperators

/-! ### Skew-symmetric `dq`-frame matrix and power maps -/

/-- The 2x2 skew-symmetric matrix `J = [[0, 1], [-1, 0]]` used in `dq`-frame power dynamics. -/
def skewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem skewJ_def :
    skewJ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

@[simp]
theorem skewJ_apply_00 : skewJ 0 0 = 0 := by simp [skewJ]

@[simp]
theorem skewJ_apply_01 : skewJ 0 1 = 1 := by simp [skewJ]

@[simp]
theorem skewJ_apply_10 : skewJ 1 0 = -1 := by simp [skewJ]

@[simp]
theorem skewJ_apply_11 : skewJ 1 1 = 0 := by simp [skewJ]

/-- `J` is skew-symmetric: `Jᵀ = -J`. -/
@[simp]
theorem skewJ_transpose : skewJᵀ = -skewJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ]

/-- `J² = -I₂`. -/
@[simp]
theorem skewJ_mul_self : skewJ * skewJ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, skewJ]

/-- Action of `skewJ` on `EuclideanSpace ℝ (Fin 2)`: `(x₀, x₁) ↦ (x₁, -x₀)`. -/
def skewJVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (skewJ.mulVec x.ofLp)

theorem skewJVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    skewJVec x = WithLp.toLp 2 (skewJ.mulVec x.ofLp) := by rfl

@[simp]
theorem skewJVec_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (skewJVec x).ofLp 0 = x.ofLp 1 := by
  simp [skewJVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem skewJVec_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (skewJVec x).ofLp 1 = -x.ofLp 0 := by
  simp [skewJVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem skewJVec_zero : skewJVec 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem skewJVec_neg (x : EuclideanSpace ℝ (Fin 2)) : skewJVec (-x) = -skewJVec x := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem skewJVec_add (x y : EuclideanSpace ℝ (Fin 2)) :
    skewJVec (x + y) = skewJVec x + skewJVec y := by
  ext i
  fin_cases i <;> simp [add_comm]

@[simp]
theorem skewJVec_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    skewJVec (x - y) = skewJVec x - skewJVec y := by
  ext i
  fin_cases i <;> simp [sub_eq_add_neg]

@[simp]
theorem skewJVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    skewJVec (c • x) = c • skewJVec x := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem skewJVec_skewJVec (x : EuclideanSpace ℝ (Fin 2)) :
    skewJVec (skewJVec x) = -x := by
  ext i
  fin_cases i <;> simp

/-- Skew-symmetry of `skewJVec` with respect to the Euclidean inner product. -/
theorem inner_skewJVec_right (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, skewJVec y⟫ = -⟪skewJVec x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    skewJVec_apply_zero, skewJVec_apply_one]
  ring

/-- Orthogonality `⟪x, J x⟫ = 0`. -/
@[simp]
theorem inner_skewJVec_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, skewJVec x⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    skewJVec_apply_zero, skewJVec_apply_one]
  ring

/-- `⟪J x, x⟫ = 0`. -/
@[simp]
theorem inner_self_skewJVec (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪skewJVec x, x⟫ = 0 := by
  rw [real_inner_comm, inner_skewJVec_self]

/-- `skewJVec` is an isometry: `‖J x‖ = ‖x‖`. -/
@[simp]
theorem norm_skewJVec (x : EuclideanSpace ℝ (Fin 2)) :
    ‖skewJVec x‖ = ‖x‖ := by
  have hsq : ‖skewJVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      skewJVec_apply_zero, skewJVec_apply_one]
    ring
  nlinarith [norm_nonneg (skewJVec x), norm_nonneg x]

/-- Pythagorean identity `⟪v, x⟫² + ⟪v, J x⟫² = ‖v‖² ‖x‖²` in `ℝ²`. -/
theorem inner_sq_add_inner_skewJVec_sq (v x : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, x⟫ ^ 2 + ⟪v, skewJVec x⟫ ^ 2 = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
    skewJVec_apply_zero, skewJVec_apply_one]
  ring

/-- `skewJVec` as a continuous linear map on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skewJCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := skewJVec
      map_add' := skewJVec_add
      map_smul' := fun c x ↦ by simp }

@[simp]
theorem skewJCLM_apply (x : EuclideanSpace ℝ (Fin 2)) : skewJCLM x = skewJVec x := by rfl

/-- Differentiating `t ↦ J x(t)` yields `J x'(t)`. -/
theorem hasDerivAt_skewJVec {x x' : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) :
    HasDerivAt (fun s ↦ skewJVec (x s)) (skewJVec (x' t)) t := by
  have h := skewJCLM.hasFDerivAt.comp_hasDerivAt t hx
  simpa [Function.comp_def, skewJCLM_apply] using h

/-- Active power `p = vᵀ i` in `dq` coordinates. -/
noncomputable def activePower (v i : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪v, i⟫

theorem activePower_def (v i : EuclideanSpace ℝ (Fin 2)) :
    activePower v i = ⟪v, i⟫ := by rfl

/-- Reactive power `q = vᵀ J i` in `dq` coordinates. -/
noncomputable def reactivePower (v i : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪v, skewJVec i⟫

theorem reactivePower_def (v i : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v i = ⟪v, skewJVec i⟫ := by rfl

/-- Corrected `dq`-frame reference current `(p / ‖v‖²) v - (q / ‖v‖²) J v` inverting
`(activePower v, reactivePower v)`. -/
noncomputable def refCurrent (v : EuclideanSpace ℝ (Fin 2)) (p q : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (p / ‖v‖ ^ 2) • v - (q / ‖v‖ ^ 2) • skewJVec v

theorem refCurrent_def (v : EuclideanSpace ℝ (Fin 2)) (p q : ℝ) :
    refCurrent v p q = (p / ‖v‖ ^ 2) • v - (q / ‖v‖ ^ 2) • skewJVec v := by rfl

/-- The reference current formula as written with `+J` in `chapter6.tex` line 47. -/
noncomputable def paperRefCurrent (v : EuclideanSpace ℝ (Fin 2)) (p q : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (p / ‖v‖ ^ 2) • v + (q / ‖v‖ ^ 2) • skewJVec v

theorem paperRefCurrent_def (v : EuclideanSpace ℝ (Fin 2)) (p q : ℝ) :
    paperRefCurrent v p q = (p / ‖v‖ ^ 2) • v + (q / ‖v‖ ^ 2) • skewJVec v := by rfl

/-- For `v ≠ 0`, `activePower v (refCurrent v p q) = p`. -/
@[simp]
theorem activePower_refCurrent {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (p q : ℝ) :
    activePower v (refCurrent v p q) = p := by
  have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [activePower_def, refCurrent_def, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_skewJVec_self, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
  field_simp

/-- For `v ≠ 0`, `reactivePower v (refCurrent v p q) = q`. -/
@[simp]
theorem reactivePower_refCurrent {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (p q : ℝ) :
    reactivePower v (refCurrent v p q) = q := by
  have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [reactivePower_def, refCurrent_def, skewJVec_sub, skewJVec_smul, skewJVec_smul,
    skewJVec_skewJVec, inner_sub_right, inner_smul_right, inner_smul_right, inner_skewJVec_self,
    mul_zero, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq]
  field_simp

/-- With the `+J` sign in `chapter6.tex` line 47, `reactivePower v (paperRefCurrent v p q) = -q`. -/
theorem reactivePower_paperRefCurrent {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (p q : ℝ) :
    reactivePower v (paperRefCurrent v p q) = -q := by
  have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [reactivePower_def, paperRefCurrent_def, skewJVec_add, skewJVec_smul, skewJVec_smul,
    skewJVec_skewJVec, inner_add_right, inner_smul_right, inner_smul_right, inner_skewJVec_self,
    mul_zero, zero_add, inner_neg_right, real_inner_self_eq_norm_sq]
  field_simp

/-- Counterexample showing `paperRefCurrent` yields reactive power `-q ≠ q` whenever `q ≠ 0`. -/
theorem paperRefCurrent_reactivePower_ne :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    v ≠ 0 ∧ reactivePower v (paperRefCurrent v 0 1) = -1 ∧
      reactivePower v (paperRefCurrent v 0 1) ≠ 1 := by
  dsimp only
  have hv : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    norm_num at h0
  have hq := reactivePower_paperRefCurrent hv 0 1
  exact ⟨hv, hq, by linarith⟩

/-- Power-to-current matrix `[[v_d, v_q], [-v_q, v_d]]` from `chapter4.tex` line 147. -/
def controllableLoadMatrix (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then v.ofLp 0
    else if i = 0 ∧ j = 1 then v.ofLp 1
    else if i = 1 ∧ j = 0 then -v.ofLp 1
    else v.ofLp 0

theorem controllableLoadMatrix_def (v : EuclideanSpace ℝ (Fin 2)) :
    controllableLoadMatrix v = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then v.ofLp 0
      else if i = 0 ∧ j = 1 then v.ofLp 1
      else if i = 1 ∧ j = 0 then -v.ofLp 1
      else v.ofLp 0 := by rfl

/-- Algebraic inversion of the controllable-load `dq` power relation (`chapter4.tex` lines 146-168).
-/
theorem controllableLoadMatrix_mulVec_refCurrent {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (p q : ℝ) :
    (controllableLoadMatrix v).mulVec (refCurrent v p q).ofLp = ![p, q] := by
  have hp := activePower_refCurrent hv p q
  have hq := reactivePower_refCurrent hv p q
  rw [activePower_def, EuclideanSpace.inner_eq_star_dotProduct] at hp
  rw [reactivePower_def, EuclideanSpace.inner_eq_star_dotProduct] at hq
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, controllableLoadMatrix, Matrix.of_apply,
      Fin.isValue, true_and, Fin.zero_eta, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero]
    simpa [dotProduct, Fin.sum_univ_two, star_trivial, mul_comm] using hp
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, controllableLoadMatrix, Matrix.of_apply,
      Fin.isValue, Fin.mk_one, one_ne_zero, false_and, ↓reduceIte, true_and, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial, skewJVec_apply_zero,
      skewJVec_apply_one] at hq
    linarith

/-! ### Graph Laplacian weight matrix (`chapter1.tex` lines 174-178) -/

/-- Laplacian-based weight matrix `W = I - τ⁻¹ L` of a finite simple graph `G`. -/
noncomputable def laplacianWeightMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - τ⁻¹ • G.lapMatrix ℝ

theorem laplacianWeightMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    laplacianWeightMatrix G τ = (1 : Matrix V V ℝ) - τ⁻¹ • G.lapMatrix ℝ := by rfl

/-- The Laplacian-based weight matrix `W = I - τ⁻¹ L` is symmetric. -/
theorem laplacianWeightMatrix_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    (laplacianWeightMatrix G τ).IsSymm := by
  rw [laplacianWeightMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, G.isSymm_lapMatrix (R := ℝ)]

/-- Every row of `W = I - τ⁻¹ L` sums to `1`. -/
theorem laplacianWeightMatrix_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (i : V) :
    ∑ j : V, laplacianWeightMatrix G τ i j = 1 := by
  have hL : ∑ j : V, G.lapMatrix ℝ i j = 0 := by
    have hmul : (G.lapMatrix ℝ *ᵥ (1 : V → ℝ)) i = 0 := by
      rw [G.lapMatrix_mulVec_one_eq_zero (R := ℝ)]
      rfl
    simpa [Matrix.mulVec, dotProduct] using hmul
  simp only [laplacianWeightMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hL, mul_zero, sub_zero]
  simp

/-- Every column of `W = I - τ⁻¹ L` sums to `1`. -/
theorem laplacianWeightMatrix_col_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (j : V) :
    ∑ i : V, laplacianWeightMatrix G τ i j = 1 := by
  have hsym := laplacianWeightMatrix_isSymm G τ
  have hrow := laplacianWeightMatrix_row_sum G τ j
  have heq : ∀ i : V, laplacianWeightMatrix G τ i j = laplacianWeightMatrix G τ j i := fun i ↦ by
    have h := congr_fun (congr_fun hsym j) i
    simpa [Matrix.transpose_apply] using h
  simp_rw [heq]
  exact hrow

/-- If `τ > 0` and every vertex degree is at most `τ`, then `W = I - τ⁻¹ L` has nonnegative
entries (hence is doubly stochastic). -/
theorem laplacianWeightMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ} (hτ : 0 < τ)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ τ) (i j : V) :
    0 ≤ laplacianWeightMatrix G τ i j := by
  rw [laplacianWeightMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hdiag : G.lapMatrix ℝ i i = (G.degree i : ℝ) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    rw [Matrix.one_apply_eq, hdiag]
    have hdiv : τ⁻¹ * (G.degree i : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hτ, mul_one]
      exact hdeg i
    linarith
  · have hoff : G.lapMatrix ℝ i j = -(if G.Adj i j then (1 : ℝ) else 0) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij]
    rw [Matrix.one_apply_ne hij, hoff]
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte, mul_neg, mul_one, zero_sub, neg_neg]
      exact inv_nonneg.mpr hτ.le
    · simp [hadj]

/-! ### Vector `p`-norm equivalences and Young's inequality (`chapter1.tex` lines 179-208) -/

/-- The finite-dimensional `p`-norm `(∑ᵢ |xᵢ|^p)^(1/p)` on `Fin n → ℝ`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

theorem lpNorm_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNorm p x = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by rfl

theorem lpNorm_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpNorm p x := by
  rw [lpNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- `‖x‖_p ≤ ‖x‖_r` for `0 < r ≤ p` (`chapter1.tex` line 183, left inequality). -/
theorem lpNorm_le_of_le {n : ℕ} {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) (x : Fin n → ℝ) :
    lpNorm p x ≤ lpNorm r x := by
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  by_cases h0 : lpNorm r x = 0
  · have hsum0 : ∑ i : Fin n, |x i| ^ r = 0 := by
      rw [lpNorm_def] at h0
      have hnonneg : 0 ≤ ∑ i : Fin n, |x i| ^ r :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      by_contra hne
      have hpos : 0 < ∑ i : Fin n, |x i| ^ r := lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos (1 / r)) h0
    have hxi : ∀ i : Fin n, x i = 0 := fun i ↦ by
      have hi0 : |x i| ^ r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          Real.rpow_nonneg (abs_nonneg _) _).mp hsum0 i (Finset.mem_univ i)
      by_contra hxne
      exact ne_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr hxne) r) hi0
    have hp0 : lpNorm p x = 0 := by
      rw [lpNorm_def]
      simp only [hxi, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
      exact Real.zero_rpow (one_div_ne_zero hp.ne')
    rw [hp0, h0]
  · have hrpos : 0 < lpNorm r x := lt_of_le_of_ne (lpNorm_nonneg r x) (Ne.symm h0)
    have hterm : ∀ i : Fin n, (|x i| / lpNorm r x) ^ p ≤ (|x i| / lpNorm r x) ^ r := fun i ↦ by
      by_cases hxi : x i = 0
      · simp [hxi, Real.zero_rpow hp.ne', Real.zero_rpow hr.ne']
      · have hpos_i : 0 < |x i| / lpNorm r x := div_pos (abs_pos.mpr hxi) hrpos
        have hle1 : |x i| / lpNorm r x ≤ 1 := by
          rw [div_le_one hrpos, lpNorm_def]
          have h1 : |x i| ^ r ≤ ∑ j : Fin n, |x j| ^ r :=
            Finset.single_le_sum (f := fun j ↦ |x j| ^ r)
              (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1
            (one_div_nonneg.mpr hr.le)
          rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one] at h2
        exact Real.rpow_le_rpow_of_exponent_ge hpos_i hle1 hrp
    have hsum_le : ∑ i : Fin n, (|x i| / lpNorm r x) ^ p ≤ 1 := by
      calc ∑ i : Fin n, (|x i| / lpNorm r x) ^ p
          ≤ ∑ i : Fin n, (|x i| / lpNorm r x) ^ r := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin n, |x i| ^ r) / (lpNorm r x) ^ r := by
            simp_rw [Real.div_rpow (abs_nonneg _) hrpos.le, ← Finset.sum_div]
        _ = 1 := by
            have hpow : (lpNorm r x) ^ r = ∑ i : Fin n, |x i| ^ r := by
              rw [lpNorm_def, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦
                Real.rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel hr.ne', Real.rpow_one]
            rw [← hpow, div_self (Real.rpow_pos_of_pos hrpos r).ne']
    have hdiv_le : ∑ i : Fin n, |x i| ^ p ≤ (lpNorm r x) ^ p := by
      have hrew : ∑ i : Fin n, (|x i| / lpNorm r x) ^ p =
          (∑ i : Fin n, |x i| ^ p) / (lpNorm r x) ^ p := by
        simp_rw [Real.div_rpow (abs_nonneg _) hrpos.le, ← Finset.sum_div]
      rw [hrew, div_le_one (Real.rpow_pos_of_pos hrpos p)] at hsum_le
      exact hsum_le
    rw [lpNorm_def]
    calc (∑ i : Fin n, |x i| ^ p) ^ (1 / p)
        ≤ ((lpNorm r x) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hdiv_le (one_div_nonneg.mpr hp.le)
      _ = lpNorm r x := by
          rw [← Real.rpow_mul hrpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- `‖x‖_r ≤ n^(1/r - 1/p) ‖x‖_p` for `0 < r ≤ p` (`chapter1.tex` line 183, right inequality). -/
theorem lpNorm_le_rpow_mul {n : ℕ} {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) (x : Fin n → ℝ) :
    lpNorm r x ≤ (n : ℝ) ^ (1 / r - 1 / p) * lpNorm p x := by
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  rcases eq_or_lt_of_le hrp with rfl | hlt
  · simp [sub_self]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [lpNorm_def, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
      rw [Real.zero_rpow (one_div_ne_zero hr.ne'), Real.zero_rpow (one_div_ne_zero hp.ne'),
        mul_zero]
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpr_pos : 0 < p - r := sub_pos.mpr hlt
      have hconj : Real.HolderConjugate (p / r) (p / (p - r)) := by
        refine ⟨?_, div_pos hp hr, div_pos hp hpr_pos⟩
        rw [inv_one]
        field_simp [hp.ne', hr.ne', hpr_pos.ne']
        ring
      have hhol := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n))
        (fun i ↦ |x i| ^ r) (fun _ ↦ (1 : ℝ)) hconj
      have hnonneg_x : ∀ i : Fin n, |(|x i| ^ r)| = |x i| ^ r :=
        fun i ↦ abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      have hpow_simp : ∀ i : Fin n, (|x i| ^ r) ^ (p / r) = |x i| ^ p := fun i ↦ by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ p hr.ne']
      simp only [mul_one, hnonneg_x, hpow_simp, abs_one, Real.one_rpow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div_div] at hhol
      have hcard : ((n : ℝ) ^ ((p - r) / p)) ^ (1 / r) = (n : ℝ) ^ (1 / r - 1 / p) := by
        rw [← Real.rpow_mul hnR.le]
        congr 1
        field_simp
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, |x i| ^ r :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hprod_nonneg : 0 ≤ (∑ i : Fin n, |x i| ^ p) ^ (r / p) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
      have hstep := Real.rpow_le_rpow hsum_nonneg hhol (one_div_nonneg.mpr hr.le)
      rw [Real.mul_rpow hprod_nonneg (Real.rpow_nonneg hnR.le _), hcard,
        ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hstep
      have hexp : r / p * (1 / r) = 1 / p := by field_simp
      rw [hexp, mul_comm] at hstep
      simpa [lpNorm_def] using hstep

/-- Standard chain `‖x‖_∞ ≤ ‖x‖₂ ≤ ‖x‖₁ ≤ √n ‖x‖₂ ≤ n ‖x‖_∞` (`chapter1.tex` line 187). -/
theorem norm_chain_inf_two_one {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ≤ lpNorm 2 x ∧ lpNorm 2 x ≤ lpNorm 1 x ∧
      lpNorm 1 x ≤ Real.sqrt n * lpNorm 2 x ∧
      Real.sqrt n * lpNorm 2 x ≤ (n : ℝ) * ‖x‖ := by
  have h1 : ‖x‖ ≤ lpNorm 2 x := by
    rw [pi_norm_le_iff_of_nonneg (lpNorm_nonneg 2 x)]
    intro i
    rw [Real.norm_eq_abs, lpNorm_def]
    have hle : |x i| ^ (2 : ℝ) ≤ ∑ j : Fin n, |x j| ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ |x j| ^ (2 : ℝ))
        (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rwa [← Real.rpow_mul (abs_nonneg _), hexp, Real.rpow_one] at hpow
  have h2 : lpNorm 2 x ≤ lpNorm 1 x := lpNorm_le_of_le (by norm_num) (by norm_num) x
  have h3 : lpNorm 1 x ≤ Real.sqrt n * lpNorm 2 x := by
    have h := lpNorm_le_rpow_mul (r := 1) (p := 2) (by norm_num) (by norm_num) x
    have hsqrt : (n : ℝ) ^ (1 / (1 : ℝ) - 1 / 2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rwa [hsqrt] at h
  have h4 : Real.sqrt n * lpNorm 2 x ≤ (n : ℝ) * ‖x‖ := by
    have h2inf : lpNorm 2 x ≤ Real.sqrt n * ‖x‖ := by
      rw [lpNorm_def]
      have hsum : ∑ i : Fin n, |x i| ^ (2 : ℝ) ≤ (n : ℝ) * ‖x‖ ^ (2 : ℝ) := by
        calc ∑ i : Fin n, |x i| ^ (2 : ℝ)
            ≤ ∑ _i : Fin n, ‖x‖ ^ (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
              simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          _ = (n : ℝ) * ‖x‖ ^ (2 : ℝ) := by simp
      have hpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg (norm_nonneg x) _),
        ← Real.rpow_mul (norm_nonneg x), hexp, Real.rpow_one] at hpow
      simpa [Real.sqrt_eq_rpow] using hpow
    calc Real.sqrt n * lpNorm 2 x
        ≤ Real.sqrt n * (Real.sqrt n * ‖x‖) :=
          mul_le_mul_of_nonneg_left h2inf (Real.sqrt_nonneg _)
      _ = (Real.sqrt n * Real.sqrt n) * ‖x‖ := by ring
      _ = (n : ℝ) * ‖x‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact ⟨h1, h2, h3, h4⟩

/-- Young's inequality for products (`chapter1.tex` line 207). -/
theorem young_inequality_product {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    a * b ≤ a ^ p / p + b ^ q / q := by
  have hconj : Real.HolderConjugate p q := by
    refine ⟨?_, by linarith, by linarith⟩
    simpa [one_div] using hpq
  exact Real.young_inequality_of_nonneg ha hb hconj

/-! ### Optimization Review: Strong Convexity and `L`-Smoothness (`chapter1.tex` lines 216-237) -/

section OptimizationReview

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient monotonicity for `μ`-strongly convex differentiable functions
(`chapter1.tex` line 223). -/
theorem strongConvex_inner_sub_grad_ge {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
  have h1 := hf.add_inner_add_half_le_of_hasFDerivAt (hg x) y
  have h2 := hf.add_inner_add_half_le_of_hasFDerivAt (hg y) x
  have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hinner : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  rw [hnorm] at h1
  linarith

private lemma cocoercive_of_quad_upper_and_lower {M : ℝ} {φ : E → ℝ} {gφ : E → E}
    (hM : 0 < M)
    (hlow : ∀ u v : E, φ u + ⟪gφ u, v - u⟫ ≤ φ v)
    (hup : ∀ u v : E, φ v ≤ φ u + ⟪gφ u, v - u⟫ + M / 2 * ‖v - u‖ ^ 2)
    (x y : E) :
    (1 / M) * ‖gφ x - gφ y‖ ^ 2 ≤ ⟪gφ x - gφ y, x - y⟫ := by
  have hstep : ∀ a b : E, ‖gφ b - gφ a‖ ^ 2 ≤ 2 * M * (φ b - φ a - ⟪gφ a, b - a⟫) := fun a b ↦ by
    let d : E := gφ b - gφ a
    let z : E := b - M⁻¹ • d
    have h1 : φ a + ⟪gφ a, z - a⟫ ≤ φ z := hlow a z
    have h2 : φ z ≤ φ b + ⟪gφ b, z - b⟫ + M / 2 * ‖z - b‖ ^ 2 := hup b z
    have hzb : z - b = -(M⁻¹ • d) := by simp [z]
    have hza : z - a = (b - a) - M⁻¹ • d := by simp [z]; abel
    have hnormz : ‖z - b‖ ^ 2 = M⁻¹ ^ 2 * ‖d‖ ^ 2 := by
      rw [hzb, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_pow]
    have hlin : ⟪gφ b, z - b⟫ - ⟪gφ a, z - a⟫ = -⟪gφ a, b - a⟫ - M⁻¹ * ‖d‖ ^ 2 := by
      rw [hzb, hza, inner_neg_right, inner_sub_right, inner_smul_right, inner_smul_right]
      have hsub : ⟪gφ b, d⟫ - ⟪gφ a, d⟫ = ‖d‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      linear_combination -M⁻¹ * hsub
    have hcomb : (M⁻¹ - M / 2 * M⁻¹ ^ 2) * ‖d‖ ^ 2 ≤ φ b - φ a - ⟪gφ a, b - a⟫ := by
      rw [hnormz] at h2
      linarith
    have hcoef : M⁻¹ - M / 2 * M⁻¹ ^ 2 = (2 * M)⁻¹ := by
      field_simp [hM.ne']
      ring
    rw [hcoef] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : (0 : ℝ) ≤ 2 * M)
    rw [← mul_assoc, mul_inv_cancel₀ (by linarith : 2 * M ≠ 0), one_mul] at hmul
    exact hmul
  have h1 := hstep x y
  have h2 := hstep y x
  rw [norm_sub_rev (gφ y) (gφ x)] at h1
  have hinner : -(⟪gφ x, y - x⟫ + ⟪gφ y, x - y⟫) = ⟪gφ x - gφ y, x - y⟫ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have hcomb : 2 * ‖gφ x - gφ y‖ ^ 2 ≤ 2 * M * ⟪gφ x - gφ y, x - y⟫ := by nlinarith
  have hdiv : ‖gφ x - gφ y‖ ^ 2 / M ≤ ⟪gφ x - gφ y, x - y⟫ := by
    rw [div_le_iff₀ hM]
    linarith
  simpa [one_div, inv_mul_eq_div] using hdiv

/-- Baillon-Haddad co-coercivity for convex `L`-smooth functions (`chapter1.tex` line 229). -/
theorem smooth_cocoercive_of_convexOn {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x y : E) :
    (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ :=
  cocoercive_of_quad_upper_and_lower hL
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v)
    (fun u v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq u v) x y

/-- Two-sided gradient inequality for `μ`-strongly convex and `L`-smooth functions
(`chapter1.tex` line 235, Definition 4). -/
theorem strongConvex_smooth_grad_bounds {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ‖g x - g y‖ * ‖x - y‖ ∧
      ‖g x - g y‖ * ‖x - y‖ ≤ L * ‖x - y‖ ^ 2 := by
  constructor
  · calc μ * ‖x - y‖ ^ 2
        ≤ ⟪g x - g y, x - y⟫ :=
          strongConvex_inner_sub_grad_ge hconv hsmooth.hasFDerivAt x y
      _ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm (g x - g y) (x - y)
  · calc ‖g x - g y‖ * ‖x - y‖
        ≤ (L * ‖x - y‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hsmooth.lipschitz x y) (norm_nonneg _)
      _ = L * ‖x - y‖ ^ 2 := by ring

/-- Nesterov's interpolation inequality for `μ`-strongly convex (`0 < μ`) and `L`-smooth functions:
`(μ L / (μ + L)) ‖x - y‖² + (1 / (μ + L)) ‖g x - g y‖² ≤ ⟪g x - g y, x - y⟫`. -/
theorem nesterov_strongConvex_smooth_inner {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hconv : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    (μ * L / (μ + L)) * ‖x - y‖ ^ 2 + (1 / (μ + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫ := by
  have hsum_pos : 0 < μ + L := by linarith
  let ψ : E → ℝ := fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2
  let gψ : E → E := fun z ↦ g z - μ • z
  have hnorm_id : ∀ u v : E,
      (μ / 2) * ‖v‖ ^ 2 = (μ / 2) * ‖u‖ ^ 2 + ⟪μ • u, v - u⟫ + (μ / 2) * ‖v - u‖ ^ 2 :=
    fun u v ↦ by
      have h : ‖v‖ ^ 2 = ‖u + (v - u)‖ ^ 2 := by rw [add_sub_cancel]
      rw [h, norm_add_sq_real, inner_smul_left]
      simp only [conj_trivial]
      ring
  have hψ_low : ∀ u v : E, ψ u + ⟪gψ u, v - u⟫ ≤ ψ v := fun u v ↦ by
    have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v
    have hnid := hnorm_id u v
    dsimp only [ψ, gψ]
    rw [inner_sub_left]
    linarith
  have hψ_up : ∀ u v : E, ψ v ≤ ψ u + ⟪gψ u, v - u⟫ + (L - μ) / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    have hup := hsmooth.apply_le_add_inner_add_div_norm_sq u v
    have hnid := hnorm_id u v
    dsimp only [ψ, gψ]
    rw [inner_sub_left]
    linarith
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · have hψ_eq : ∀ u v : E, ψ v = ψ u + ⟪gψ u, v - u⟫ := fun u v ↦ by
      have h1 := hψ_low u v
      have h2 := hψ_up u v
      simp only [sub_self, zero_div, zero_mul, add_zero] at h2
      linarith
    have hgeq : g x - g y = μ • (x - y) := by
      let d : E := gψ x - gψ y
      have h1 := hψ_eq x (y + d)
      have h2 := hψ_eq y (y + d)
      have h3 := hψ_eq x y
      have hd0 : ‖d‖ ^ 2 = 0 := by
        have hlin1 : ⟪gψ x, y + d - x⟫ = ⟪gψ x, y - x⟫ + ⟪gψ x, d⟫ := by
          rw [show y + d - x = (y - x) + d by abel, inner_add_right]
        have hlin2 : ⟪gψ y, y + d - y⟫ = ⟪gψ y, d⟫ := by
          rw [show y + d - y = d by abel]
        have hsub : ⟪gψ x, d⟫ - ⟪gψ y, d⟫ = ‖d‖ ^ 2 := by
          rw [← inner_sub_left, real_inner_self_eq_norm_sq]
        linarith
      have hzero : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hd0)
      have hdiff : (g x - g y) - μ • (x - y) = d := by
        simp [d, gψ, smul_sub]
        abel
      exact sub_eq_zero.mp (hdiff.trans hzero)
    rw [hgeq, inner_smul_left, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    have hLHS : (μ * μ / (μ + μ)) * ‖x - y‖ ^ 2 + (1 / (μ + μ)) * (μ * ‖x - y‖) ^ 2 =
        μ * ‖x - y‖ ^ 2 := by
      field_simp
    linarith
  · have hc := cocoercive_of_quad_upper_and_lower (sub_pos.mpr hlt) hψ_low hψ_up x y
    have hdiff : gψ x - gψ y = (g x - g y) - μ • (x - y) := by
      simp [gψ, smul_sub]
      abel
    have hnsq : ‖gψ x - gψ y‖ ^ 2 =
        ‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫ + μ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, inner_smul_right]
      ring
    have hin : ⟪gψ x - gψ y, x - y⟫ = ⟪g x - g y, x - y⟫ - μ * ‖x - y‖ ^ 2 := by
      rw [hdiff, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
    rw [hnsq, hin] at hc
    have hLm : 0 < L - μ := sub_pos.mpr hlt
    have hmul : ‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫ + μ ^ 2 * ‖x - y‖ ^ 2 ≤
        (L - μ) * (⟪g x - g y, x - y⟫ - μ * ‖x - y‖ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hc hLm.le
      rw [← mul_assoc, mul_one_div_cancel hLm.ne', one_mul] at h2
      exact h2
    have hlin : μ * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤ (μ + L) * ⟪g x - g y, x - y⟫ := by
      nlinarith
    have hdiv := (div_le_iff₀ hsum_pos).2 (by linarith :
      μ * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ * (μ + L))
    have hrew : (μ * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) / (μ + L) =
        (μ * L / (μ + L)) * ‖x - y‖ ^ 2 + (1 / (μ + L)) * ‖g x - g y‖ ^ 2 := by
      field_simp
    rwa [hrew] at hdiv

end OptimizationReview

/-! ### Equivalence of Unscaled and Scaled ADMM (`chapter1.tex` lines 273-303) -/

section ScaledADMM

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Completing-the-square identity relating unscaled and scaled ADMM penalty terms
(`chapter1.tex` line 295): `⟪λ, r⟫ + (ρ/2) ‖r‖² = (ρ/2) ‖r + ρ⁻¹ λ‖² - (ρ/2) ‖ρ⁻¹ λ‖²`. -/
theorem scaled_admm_quadratic_identity {ρ : ℝ} (hρ : ρ ≠ 0) (lam r : H₃) :
    ⟪lam, r⟫ + (ρ / 2) * ‖r‖ ^ 2 =
      (ρ / 2) * ‖r + ρ⁻¹ • lam‖ ^ 2 - (ρ / 2) * ‖ρ⁻¹ • lam‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- Equivalence of the unscaled ADMM `x`-update (`ADMM.IsAdmmXMin`) and the scaled `x`-update
(`chapter1.tex` line 298) with `u = ρ⁻¹ • lam`. -/
theorem isAdmmXMin_iff_scaled {f : H₁ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} (hρ : ρ ≠ 0) (z : H₂) (lam : H₃) (x : H₁) :
    ADMM.IsAdmmXMin f A B c ρ z lam x ↔
      ∀ y : H₁,
        f x + (ρ / 2) * ‖A x + B z - c + ρ⁻¹ • lam‖ ^ 2 ≤
          f y + (ρ / 2) * ‖A y + B z - c + ρ⁻¹ • lam‖ ^ 2 := by
  rw [ADMM.isAdmmXMin_iff]
  constructor <;> intro h y
  · have hy := h y
    have h1 := scaled_admm_quadratic_identity hρ lam (A x + B z - c)
    have h2 := scaled_admm_quadratic_identity hρ lam (A y + B z - c)
    have hlinx : ⟪lam, A x + B z - c⟫ = ⟪lam, A x⟫ + ⟪lam, B z - c⟫ := by
      rw [show A x + B z - c = A x + (B z - c) by abel, inner_add_right]
    have hliny : ⟪lam, A y + B z - c⟫ = ⟪lam, A y⟫ + ⟪lam, B z - c⟫ := by
      rw [show A y + B z - c = A y + (B z - c) by abel, inner_add_right]
    linarith
  · have hy := h y
    have h1 := scaled_admm_quadratic_identity hρ lam (A x + B z - c)
    have h2 := scaled_admm_quadratic_identity hρ lam (A y + B z - c)
    have hlinx : ⟪lam, A x + B z - c⟫ = ⟪lam, A x⟫ + ⟪lam, B z - c⟫ := by
      rw [show A x + B z - c = A x + (B z - c) by abel, inner_add_right]
    have hliny : ⟪lam, A y + B z - c⟫ = ⟪lam, A y⟫ + ⟪lam, B z - c⟫ := by
      rw [show A y + B z - c = A y + (B z - c) by abel, inner_add_right]
    linarith

/-- Equivalence of the unscaled ADMM `z`-update (`ADMM.IsAdmmZMin`) and the scaled `z`-update
(`chapter1.tex` line 299) with `u = ρ⁻¹ • lam`. -/
theorem isAdmmZMin_iff_scaled {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : H₁) (lam : H₃) (z : H₂) :
    ADMM.IsAdmmZMin g A B c ρ x lam z ↔
      ∀ w : H₂,
        g z + (((ρ / 2) * ‖A x + B z - c + ρ⁻¹ • lam‖ ^ 2 : ℝ) : EReal) ≤
          g w + (((ρ / 2) * ‖A x + B w - c + ρ⁻¹ • lam‖ ^ 2 : ℝ) : EReal) := by
  rw [ADMM.isAdmmZMin_iff]
  let const : ℝ := (ρ / 2) * ‖ρ⁻¹ • lam‖ ^ 2 + ⟪lam, A x - c⟫
  have hshift : ∀ w : H₂,
      ((ρ / 2) * ‖A x + B w - c + ρ⁻¹ • lam‖ ^ 2 : ℝ) =
        (⟪lam, B w⟫ + (ρ / 2) * ‖A x + B w - c‖ ^ 2) + const := fun w ↦ by
    have h := scaled_admm_quadratic_identity hρ lam (A x + B w - c)
    have hlin : ⟪lam, A x + B w - c⟫ = ⟪lam, B w⟫ + ⟪lam, A x - c⟫ := by
      rw [show A x + B w - c = B w + (A x - c) by abel, inner_add_right]
    dsimp only [const]
    linarith
  have hunshift : ∀ w : H₂,
      (⟪lam, B w⟫ + (ρ / 2) * ‖A x + B w - c‖ ^ 2 : ℝ) =
        ((ρ / 2) * ‖A x + B w - c + ρ⁻¹ • lam‖ ^ 2 : ℝ) + (-const) := fun w ↦ by
    linarith [hshift w]
  constructor <;> intro h w
  · have hw := h w
    rw [hshift z, hshift w, EReal.coe_add _ const, EReal.coe_add _ const, ← add_assoc, ← add_assoc]
    exact add_le_add_left hw (const : EReal)
  · have hw := h w
    rw [hunshift z, hunshift w, EReal.coe_add _ (-const), EReal.coe_add _ (-const),
      ← add_assoc, ← add_assoc]
    exact add_le_add_left hw ((-const : ℝ) : EReal)

/-- Scaled dual update `u^{t+1} = u^t + A x^{t+1} + B z^{t+1} - c` (`chapter1.tex` line 300)
equals `ρ⁻¹ • ADMM.admmDualUpdate A B c ρ x z (ρ • u)`. -/
theorem admmDualUpdate_scaled {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : H₁) (z : H₂) (u : H₃) :
    ρ⁻¹ • ADMM.admmDualUpdate A B c ρ x z (ρ • u) = u + (A x + B z - c) := by
  rw [ADMM.admmDualUpdate_def, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul,
    one_smul]

end ScaledADMM

end Papers.arxiv_2503_09028
