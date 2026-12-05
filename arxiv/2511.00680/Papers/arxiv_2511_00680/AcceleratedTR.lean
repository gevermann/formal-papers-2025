module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import PaperLib.Optimization.TrustRegion.CubicProximal
public import Papers.arxiv_2511_00680.LocalDetection

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Accelerated Trust-Region Method with Local Detection (Variant I)

Formalization of Algorithm 1 (`alg.accelerated utr`), the estimating sequence construction and
properties from Section 3.1–3.2 and Appendix A.1, and the global iteration and `(TR_+)` oracle
complexity theorems (`thm.convergence outer loop`, `coro.function value complexity`,
`thm.total complexity newton`) of Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
*Accelerating Trust-Region Methods: An Attempt to Balance Global and Local Efficiency*
(`main_arxiv.tex`, `arXiv:2511.00680`), on
`EuclideanSpace ℝ (Fin n)` for arbitrary `n : ℕ`.

## Main declarations

- **Algorithm 1 sequences & state machine**: `Papers.arxiv_2511_00680.atrA`,
  `Papers.arxiv_2511_00680.atrCumA`, `Papers.arxiv_2511_00680.atrY`,
  `Papers.arxiv_2511_00680.atrRadius`, `Papers.arxiv_2511_00680.atrPhiZero`,
  `Papers.arxiv_2511_00680.atrPhi`, `Papers.arxiv_2511_00680.atrPhiConst`,
  `Papers.arxiv_2511_00680.atrGradSum`, `Papers.arxiv_2511_00680.ATRState`,
  `Papers.arxiv_2511_00680.atrInit`, `Papers.arxiv_2511_00680.atrStep`,
  `Papers.arxiv_2511_00680.atrRun`.
- **Uniform convexity & estimating sequence properties**:
  `Papers.arxiv_2511_00680.IsUniformlyConvex`,
  `Papers.arxiv_2511_00680.lem_magnitude_a_and_A`,
  `Papers.arxiv_2511_00680.lem_property_of_phi`.
- **Ratio pass & estimating sequence invariant**:
  `Papers.arxiv_2511_00680.lem_ratio_pass_nonzero_of_kkt`,
  `Papers.arxiv_2511_00680.lem_ratio_pass_nonzero`,
  `Papers.arxiv_2511_00680.atrRun_step_ratio_of_not_terminated`,
  `Papers.arxiv_2511_00680.lem_estimate_sequence`,
  `Papers.arxiv_2511_00680.atrRun_estimate_sequence`.
- **Global convergence & oracle complexity**:
  `Papers.arxiv_2511_00680.thm_convergence_outer_loop`,
  `Papers.arxiv_2511_00680.coro_function_value_complexity`,
  `Papers.arxiv_2511_00680.atrRun_terminated_stat`,
  `Papers.arxiv_2511_00680.thm_total_complexity_newton`,
  `Papers.arxiv_2511_00680.thm_total_complexity_newton_half`.

## Source correspondence

- `main_arxiv.tex` (Section 3.1–3.2, Appendix A.1):
  - `\label{alg.accelerated utr}`,
    `\label{line.update-v}`: `ATRState`, `atrInit`, `atrStep`, `atrRun`, `atrY`, `atrRadius`.
  - `\label{eq.update a and A}`, `\label{eq.phi recursive}`:
    `atrA`, `atrCumA`, `atrPhiZero`, `atrPhi`, `atrPhiConst`, `atrGradSum`.
  - `\label{lem.magnitude a and A}`, `\label{eq.magnitude a and A}`: `lem_magnitude_a_and_A`.
  - `\label{eq.uniformly convex of p}`, `\label{eq.phi_k phi_low}`:
    `IsUniformlyConvex`, `lem_property_of_phi`.
  - `\label{lem.ratio pass nonzero}`, `\label{eq.output of alg2}`: `lem_ratio_pass_nonzero`,
    `lem_ratio_pass_nonzero_of_kkt`.
  - `\label{lem.estimate sequence}`, `\label{eq.estimating sequence relation}`:
    `lem_estimate_sequence`, `atrRun_estimate_sequence`.
  - `\label{thm.convergence outer loop}`: `thm_convergence_outer_loop`.
  - `\label{coro.function value complexity}`: `coro_function_value_complexity`.
  - `\label{thm.total complexity newton}`, `\label{eq.total complexity newton}`:
    `thm_total_complexity_newton`, `thm_total_complexity_newton_half`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Optimization Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Sequences, Extrapolation, and Estimating Sequence Functions -/

section SequencesAndPhi

variable {n : ℕ}

/-- Weight sequence `a_k = (k + 1) * (k + 2) / 2` in Algorithm 1. -/
noncomputable def atrA (k : ℕ) : ℝ := ((k + 1 : ℝ) * (k + 2)) / 2

lemma atrA_def (k : ℕ) : atrA k = ((k + 1 : ℝ) * (k + 2)) / 2 := rfl
lemma atrA_pos (k : ℕ) : 0 < atrA k := by rw [atrA_def]; positivity
lemma atrA_nonneg (k : ℕ) : 0 ≤ atrA k := (atrA_pos k).le

/-- Cumulative weight `A_k = k * (k + 1) * (k + 2) / 6`. -/
noncomputable def atrCumA (k : ℕ) : ℝ := ((k : ℝ) * (k + 1) * (k + 2)) / 6

lemma atrCumA_def (k : ℕ) : atrCumA k = ((k : ℝ) * (k + 1) * (k + 2)) / 6 := rfl
@[simp, grind =] lemma atrCumA_zero : atrCumA 0 = 0 := by simp [atrCumA_def]
lemma atrCumA_nonneg (k : ℕ) : 0 ≤ atrCumA k := by rw [atrCumA_def]; positivity
lemma atrCumA_pos {k : ℕ} (hk : 1 ≤ k) : 0 < atrCumA k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [atrCumA_def]; positivity
lemma atrCumA_succ (k : ℕ) : atrCumA (k + 1) = atrCumA k + atrA k := by
  rw [atrCumA_def, atrCumA_def, atrA_def]; push_cast; ring
lemma atrCumA_ge_cube (k : ℕ) : (k : ℝ) ^ 3 / 6 ≤ atrCumA k := by
  rw [atrCumA_def]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Ratio lower bound `A_{k+1} / a_k ^ (3 / 2) ≥ √2 / 3`. -/
theorem lem_magnitude_a_and_A (k : ℕ) :
    Real.sqrt 2 / 3 ≤ atrCumA (k + 1) / (atrA k) ^ ((3 : ℝ) / 2) := by
  have hAk1 : atrCumA (k + 1) = ((k + 1 : ℝ) * (k + 2) * (k + 3)) / 6 := by
    rw [atrCumA_def]; push_cast; ring
  have ha_pos : 0 < atrA k := atrA_pos k
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  have hrpow : (atrA k) ^ ((3 : ℝ) / 2) = atrA k * Real.sqrt (atrA k) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrt_a : Real.sqrt (atrA k) = Real.sqrt ((k + 1 : ℝ) * (k + 2)) / Real.sqrt 2 := by
    rw [atrA_def, Real.sqrt_div (by positivity)]
  have hprod : Real.sqrt ((k + 1 : ℝ) * (k + 2)) ≤ (k + 3 : ℝ) := by
    have hsq : (Real.sqrt ((k + 1 : ℝ) * (k + 2))) ^ 2 ≤ (k + 3 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg ((k + 1 : ℝ) * (k + 2))]
  have hsqrt_prod_pos : 0 < Real.sqrt ((k + 1 : ℝ) * (k + 2)) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hratio : atrCumA (k + 1) / (atrA k) ^ ((3 : ℝ) / 2) =
      Real.sqrt 2 * (k + 3 : ℝ) / (3 * Real.sqrt ((k + 1 : ℝ) * (k + 2))) := by
    rw [hrpow, hsqrt_a, hAk1, atrA_def]
    field_simp [hsqrt2_pos.ne', hsqrt_prod_pos.ne']
    ring
  rw [hratio, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- Extrapolation point `y_k = (k / (k + 3)) • x + (3 / (k + 3)) • v` in Algorithm 1. -/
noncomputable def atrY (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ((k : ℝ) / (k + 3)) • x + ((3 : ℝ) / (k + 3)) • v

lemma atrY_def (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    atrY x v k = ((k : ℝ) / (k + 3)) • x + ((3 : ℝ) / (k + 3)) • v := rfl
@[simp, grind =] lemma atrY_zero (x v : EuclideanSpace ℝ (Fin n)) : atrY x v 0 = v := by
  simp [atrY_def]
@[simp, grind =] lemma atrY_diag (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : atrY x x k = x := by
  rw [atrY_def, ← add_smul]
  have h : (k : ℝ) / (k + 3) + 3 / (k + 3) = 1 := by
    have hk : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hk]
  rw [h, one_smul]
lemma atrY_eq_cumA (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    atrY x v k = (atrCumA k / atrCumA (k + 1)) • x + (atrA k / atrCumA (k + 1)) • v := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [atrY_def, atrCumA_def, atrCumA_def, atrA_def]
  push_cast
  congr 2 <;> field_simp [hk1, hk2, hk3] <;> ring

/-- Trust-region radius `r_k = (1 / √(2 * M)) * ‖∇ f y‖ ^ (1 / 2)` in Algorithm 1. -/
noncomputable def atrRadius (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)

lemma atrRadius_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    atrRadius f M y = (1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2) := rfl
lemma atrRadius_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ atrRadius f M y := by rw [atrRadius_def]; positivity
@[simp, grind =] lemma atrRadius_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} (M : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y = 0) : atrRadius f M y = 0 := by
  simp [atrRadius_def, hg]
lemma atrRadius_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 < M)
    {y : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) : 0 < atrRadius f M y := by
  have hgn : 0 < ‖∇ f y‖ := norm_pos_iff.mpr hg
  rw [atrRadius_def]; positivity
lemma M_mul_atrRadius_eq_rbMuHi (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ} (hM : 0 < M)
    (y : EuclideanSpace ℝ (Fin n)) : M * atrRadius f M y = rbMuHi f M y :=
  rbMuHi_eq_M_mul_radius f hM y
lemma two_mul_rbMuHi_mul_atrRadius (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ} (hM : 0 < M)
    (y : EuclideanSpace ℝ (Fin n)) : 2 * rbMuHi f M y * atrRadius f M y = ‖∇ f y‖ := by
  rw [rbMuHi_eq_sqrt, atrRadius_def, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (2 * M) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc 2 * (Real.sqrt (2 * M) / 2 * Real.sqrt ‖∇ f y‖) *
        (1 / Real.sqrt (2 * M) * Real.sqrt ‖∇ f y‖)
      = (Real.sqrt (2 * M) / Real.sqrt (2 * M)) * (Real.sqrt ‖∇ f y‖ * Real.sqrt ‖∇ f y‖) := by
          ring
    _ = 1 * ‖∇ f y‖ := by rw [div_self hs, Real.mul_self_sqrt (norm_nonneg _)]
    _ = ‖∇ f y‖ := one_mul _

/-- Initial estimating function `φ₀(x) = 8 * M * ‖x - x₀‖ ^ 3`. -/
noncomputable def atrPhiZero (M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  8 * M * ‖x - x₀‖ ^ 3

lemma atrPhiZero_def (M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    atrPhiZero M x₀ x = 8 * M * ‖x - x₀‖ ^ 3 := rfl

/-- Linear gradient sum `s_k = ∑_{i < k} a_i • ∇ f (xNext i)` along Algorithm 1. -/
noncomputable def atrGradSum (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | k + 1 => atrGradSum f xNext k + atrA k • ∇ f (xNext k)

@[simp, grind =] lemma atrGradSum_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : ℕ → EuclideanSpace ℝ (Fin n)) : atrGradSum f xNext 0 = 0 := rfl
@[simp, grind =] lemma atrGradSum_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    atrGradSum f xNext (k + 1) = atrGradSum f xNext k + atrA k • ∇ f (xNext k) := rfl

/-- Affine constant term `c_k = ∑_{i < k} a_i * (f (xNext i) - ⟪∇ f (xNext i), xNext i⟫)`
in the recursive estimating function `φ_k`. -/
noncomputable def atrPhiConst (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ
  | 0 => 0
  | k + 1 => atrPhiConst f xNext k +
      atrA k * (f (xNext k) - ⟪∇ f (xNext k), xNext k⟫_ℝ)

@[simp, grind =] lemma atrPhiConst_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : ℕ → EuclideanSpace ℝ (Fin n)) : atrPhiConst f xNext 0 = 0 := rfl
@[simp, grind =] lemma atrPhiConst_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    atrPhiConst f xNext (k + 1) = atrPhiConst f xNext k +
      atrA k * (f (xNext k) - ⟪∇ f (xNext k), xNext k⟫_ℝ) := rfl

/-- Estimating sequence `φ_k` generated recursively from `φ₀(x) = 8 M ‖x - x₀‖^3` and
`φ_{k+1}(x) = φ_k(x) + a_k (f(x_{k+1}) + ⟪∇ f(x_{k+1}), x - x_{k+1}⟫)`. -/
noncomputable def atrPhi (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (xNext : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => atrPhiZero M x₀
  | k + 1 => fun x ↦ atrPhi f M x₀ xNext k x +
      atrA k * (f (xNext k) + ⟪∇ f (xNext k), x - xNext k⟫_ℝ)

@[simp, grind =] lemma atrPhi_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (xNext : ℕ → EuclideanSpace ℝ (Fin n)) :
    atrPhi f M x₀ xNext 0 x = atrPhiZero M x₀ x := rfl
@[simp, grind =] lemma atrPhi_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (xNext : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    atrPhi f M x₀ xNext (k + 1) x = atrPhi f M x₀ xNext k x +
      atrA k * (f (xNext k) + ⟪∇ f (xNext k), x - xNext k⟫_ℝ) := rfl

lemma atrPhi_eq_cubicLinear (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (xNext : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    atrPhi f M x₀ xNext k x =
      8 * M * ‖x - x₀‖ ^ 3 + atrPhiConst f xNext k + ⟪atrGradSum f xNext k, x⟫_ℝ := by
  induction k with
  | zero => simp [atrPhiZero_def]
  | succ k ih =>
    rw [atrPhi_succ, ih, atrPhiConst_succ, atrGradSum_succ, inner_add_left,
      real_inner_smul_left, inner_sub_right]
    ring

/-- Uniform convexity of degree `p ≥ 2` with constant `q > 0`:
`d` is differentiable and `d x + ⟪∇ d x, y - x⟫ + (q / p) * ‖y - x‖ ^ p ≤ d y` for all `x, y`. -/
def IsUniformlyConvex (d : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ) : Prop :=
  Differentiable ℝ d ∧ 2 ≤ p ∧ 0 < q ∧
    ∀ x y : EuclideanSpace ℝ (Fin n),
      d x + ⟪∇ d x, y - x⟫_ℝ + (q / p) * ‖y - x‖ ^ p ≤ d y

lemma isUniformlyConvex_def (d : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ) :
    IsUniformlyConvex d p q =
      (Differentiable ℝ d ∧ 2 ≤ p ∧ 0 < q ∧
        ∀ x y, d x + ⟪∇ d x, y - x⟫_ℝ + (q / p) * ‖y - x‖ ^ p ≤ d y) := rfl

@[simp, grind =]
lemma isUniformlyConvex_iff (d : EuclideanSpace ℝ (Fin n) → ℝ) (p q : ℝ) :
    IsUniformlyConvex d p q ↔
      Differentiable ℝ d ∧ 2 ≤ p ∧ 0 < q ∧
        ∀ x y, d x + ⟪∇ d x, y - x⟫_ℝ + (q / p) * ‖y - x‖ ^ p ≤ d y := Iff.rfl

private lemma hasGradientAt_atrPhi (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (xNext : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (atrPhi f M x₀ xNext k)
      ((24 * M * ‖x - x₀‖) • (x - x₀) + atrGradSum f xNext k) x := by
  have hfun : atrPhi f M x₀ xNext k = fun z ↦
      8 * M * ‖z - x₀‖ ^ 3 + atrPhiConst f xNext k + ⟪atrGradSum f xNext k, z⟫_ℝ :=
    funext (atrPhi_eq_cubicLinear f M x₀ xNext k)
  rw [hfun]
  have h1 := (Optimization.hasFDerivAt_mul_norm_sub_cube M x₀ x).add_const (atrPhiConst f xNext k)
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪atrGradSum f xNext k, z⟫_ℝ)
      (innerSL ℝ (atrGradSum f xNext k)) x :=
    (innerSL ℝ (atrGradSum f xNext k)).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add hlin).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]

/-- **Properties of the estimating sequence `φ_k`**: for `0 < M`, `φ_k` is uniformly convex of
degree `3` with
constant `12 * M`, `v_k = cubicLinearMinimizer M x₀ (atrGradSum f xNext k)` is its unique
global minimizer, and `φ_k(v_k) + 4 * M * ‖x - v_k‖ ^ 3 ≤ φ_k(x)` for all `x`. -/
theorem lem_property_of_phi (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ} (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin n)) (xNext : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let v_k := Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xNext k)
    IsUniformlyConvex (atrPhi f M x₀ xNext k) 3 (12 * M) ∧
      IsMinOn (atrPhi f M x₀ xNext k) Set.univ v_k ∧
      (∀ w, IsMinOn (atrPhi f M x₀ xNext k) Set.univ w → w = v_k) ∧
      (∀ x, atrPhi f M x₀ xNext k v_k + 4 * M * ‖x - v_k‖ ^ 3 ≤ atrPhi f M x₀ xNext k x) := by
  intro v_k
  have hfun : atrPhi f M x₀ xNext k = fun z ↦
      8 * M * ‖z - x₀‖ ^ 3 + atrPhiConst f xNext k + ⟪atrGradSum f xNext k, z⟫_ℝ :=
    funext (atrPhi_eq_cubicLinear f M x₀ xNext k)
  refine ⟨⟨fun x ↦ (hasGradientAt_atrPhi f M x₀ xNext k x).differentiableAt,
      by norm_num, by positivity, fun x y ↦ ?_⟩, ?_, fun w hw ↦ ?_, fun x ↦ ?_⟩
  · rw [(hasGradientAt_atrPhi f M x₀ xNext k x).gradient,
      atrPhi_eq_cubicLinear, atrPhi_eq_cubicLinear]
    have huc := Optimization.mul_norm_sub_cube_uniform_convex hM.le x₀ x y
    have hlin : ⟪atrGradSum f xNext k, y - x⟫_ℝ =
        ⟪atrGradSum f xNext k, y⟫_ℝ - ⟪atrGradSum f xNext k, x⟫_ℝ := inner_sub_right _ y x
    have hrpow : (‖y - x‖ : ℝ) ^ (3 : ℝ) = ‖y - x‖ ^ (3 : ℕ) := Real.rpow_natCast _ 3
    have hcoef : (12 * M / 3 : ℝ) = 4 * M := by ring
    rw [hrpow, hcoef, inner_add_left, hlin]
    linarith
  · rw [hfun]; exact Optimization.cubicLinearMinimizer_isMinOn hM _ x₀ _
  · rw [hfun] at hw; exact Optimization.cubicLinearMinimizer_unique hM hw
  · rw [atrPhi_eq_cubicLinear, atrPhi_eq_cubicLinear]
    exact Optimization.cubicLinearMinimizer_add_quad_le hM _ x₀ _ x

end SequencesAndPhi

/-! ### Section 2: Algorithm 1 (`atrStep`, `atrRun`) and First-Order Convexity -/

section AlgorithmOne

variable {n : ℕ}

/-- State of Algorithm 1 (`alg.accelerated utr`) in dimension `n`. -/
@[ext] structure ATRState (n : ℕ) where
  /-- Current primal iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current estimating-sequence minimizer `v_k`. -/
  v : EuclideanSpace ℝ (Fin n)
  /-- Accumulated gradient sum `s_k`. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Outer iteration index `k`. -/
  k : ℕ
  /-- Early termination flag (`true` once Local Detection outputs `ET = true`). -/
  terminated : Bool
  /-- Total `(TR_+)` and Newton linear-system oracle calls executed so far. -/
  oracleCalls : ℕ

/-- Initial state of Algorithm 1 at `x₀` (`v₀ = x₀`, `s₀ = 0`, `k = 0`). -/
def atrInit (x₀ : EuclideanSpace ℝ (Fin n)) : ATRState n := ⟨x₀, x₀, 0, 0, false, 0⟩

lemma atrInit_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    atrInit x₀ = ⟨x₀, x₀, 0, 0, false, 0⟩ := rfl

/-- Single outer iteration of Algorithm 1:
computes `y_k`, `(σ_k, r_k)`, solves `(d_k, λ_k) = trPlusPair f y_k σ_k r_k`, invokes
`localDetection` when `λ_k = 0`, and either terminates early (`ET = true`) or updates
`s_{k+1}`, `v_{k+1}`, `k + 1`. Acts as the identity once `st.terminated = true`. -/
noncomputable def atrStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (st : ATRState n) : ATRState n := by
  classical
  exact if st.terminated then st else
    let y := atrY st.x st.v st.k
    let σ := rbMuHi f M y
    let r := atrRadius f M y
    let p := trPlusPair f y σ r
    if p.2 = 0 then
      let ld := localDetection f M κH y σ p.1 epsG
      if ld.et then
        ⟨ld.point, st.v, st.s, st.k, true, st.oracleCalls + 1 + ld.oracleCalls⟩
      else
        let xNext := ld.point
        let sNext := st.s + atrA st.k • ∇ f xNext
        let vNext := Optimization.cubicLinearMinimizer M x₀ sNext
        ⟨xNext, vNext, sNext, st.k + 1, false, st.oracleCalls + 1 + ld.oracleCalls⟩
    else
      let xNext := y + p.1
      let sNext := st.s + atrA st.k • ∇ f xNext
      let vNext := Optimization.cubicLinearMinimizer M x₀ sNext
      ⟨xNext, vNext, sNext, st.k + 1, false, st.oracleCalls + 1⟩

lemma atrStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (st : ATRState n) : atrStep f M κH epsG x₀ st = by
      classical
      exact if st.terminated then st else
        let y := atrY st.x st.v st.k
        let σ := rbMuHi f M y
        let r := atrRadius f M y
        let p := trPlusPair f y σ r
        if p.2 = 0 then
          let ld := localDetection f M κH y σ p.1 epsG
          if ld.et then
            ⟨ld.point, st.v, st.s, st.k, true, st.oracleCalls + 1 + ld.oracleCalls⟩
          else
            let xNext := ld.point
            let sNext := st.s + atrA st.k • ∇ f xNext
            let vNext := Optimization.cubicLinearMinimizer M x₀ sNext
            ⟨xNext, vNext, sNext, st.k + 1, false, st.oracleCalls + 1 + ld.oracleCalls⟩
        else
          let xNext := y + p.1
          let sNext := st.s + atrA st.k • ∇ f xNext
          let vNext := Optimization.cubicLinearMinimizer M x₀ sNext
          ⟨xNext, vNext, sNext, st.k + 1, false, st.oracleCalls + 1⟩ := rfl

@[simp, grind =] lemma atrStep_of_terminated (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {st : ATRState n} (ht : st.terminated = true) :
    atrStep f M κH epsG x₀ st = st := by classical rw [atrStep_def]; simp [ht]

lemma atrStep_of_not_terminated_lam_eq_zero_et_true {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M κH epsG : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) {st : ATRState n}
    (hnt : st.terminated = false)
    (hlam : (trPlusPair f (atrY st.x st.v st.k)
      (rbMuHi f M (atrY st.x st.v st.k)) (atrRadius f M (atrY st.x st.v st.k))).2 = 0)
    (het : (localDetection f M κH (atrY st.x st.v st.k) (rbMuHi f M (atrY st.x st.v st.k))
      (trPlusPair f (atrY st.x st.v st.k) (rbMuHi f M (atrY st.x st.v st.k))
        (atrRadius f M (atrY st.x st.v st.k))).1 epsG).et = true) :
    let y := atrY st.x st.v st.k
    let p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    let ld := localDetection f M κH y (rbMuHi f M y) p.1 epsG
    atrStep f M κH epsG x₀ st =
      ⟨ld.point, st.v, st.s, st.k, true, st.oracleCalls + 1 + ld.oracleCalls⟩ := by
  classical
  simp only [atrStep_def, hnt, Bool.false_eq_true, ↓reduceIte, hlam, het]

lemma atrStep_of_not_terminated_lam_eq_zero_et_false {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M κH epsG : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) {st : ATRState n}
    (hnt : st.terminated = false)
    (hlam : (trPlusPair f (atrY st.x st.v st.k)
      (rbMuHi f M (atrY st.x st.v st.k)) (atrRadius f M (atrY st.x st.v st.k))).2 = 0)
    (het : (localDetection f M κH (atrY st.x st.v st.k) (rbMuHi f M (atrY st.x st.v st.k))
      (trPlusPair f (atrY st.x st.v st.k) (rbMuHi f M (atrY st.x st.v st.k))
        (atrRadius f M (atrY st.x st.v st.k))).1 epsG).et = false) :
    let y := atrY st.x st.v st.k
    let p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    let ld := localDetection f M κH y (rbMuHi f M y) p.1 epsG
    let sNext := st.s + atrA st.k • ∇ f ld.point
    atrStep f M κH epsG x₀ st =
      ⟨ld.point, Optimization.cubicLinearMinimizer M x₀ sNext, sNext, st.k + 1, false,
        st.oracleCalls + 1 + ld.oracleCalls⟩ := by
  classical
  simp only [atrStep_def, hnt, Bool.false_eq_true, ↓reduceIte, hlam, het]

lemma atrStep_of_not_terminated_lam_ne_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M κH epsG : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) {st : ATRState n}
    (hnt : st.terminated = false)
    (hlam : (trPlusPair f (atrY st.x st.v st.k)
      (rbMuHi f M (atrY st.x st.v st.k)) (atrRadius f M (atrY st.x st.v st.k))).2 ≠ 0) :
    let y := atrY st.x st.v st.k
    let p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    let xNext := y + p.1
    let sNext := st.s + atrA st.k • ∇ f xNext
    atrStep f M κH epsG x₀ st =
      ⟨xNext, Optimization.cubicLinearMinimizer M x₀ sNext, sNext, st.k + 1, false,
        st.oracleCalls + 1⟩ := by
  classical
  simp only [atrStep_def, hnt, Bool.false_eq_true, ↓reduceIte, hlam]

/-- `k`-iteration runner of Algorithm 1 initialized at `atrInit x₀`. -/
noncomputable def atrRun (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → ATRState n
  | 0 => atrInit x₀
  | k + 1 => atrStep f M κH epsG x₀ (atrRun f M κH epsG x₀ k)

@[simp, grind =] lemma atrRun_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : atrRun f M κH epsG x₀ 0 = atrInit x₀ := rfl
@[simp, grind =] lemma atrRun_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    atrRun f M κH epsG x₀ (k + 1) = atrStep f M κH epsG x₀ (atrRun f M κH epsG x₀ k) := rfl

lemma atrRun_not_terminated_prev {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hnt : (atrRun f M κH epsG x₀ (k + 1)).terminated = false) :
    (atrRun f M κH epsG x₀ k).terminated = false := by
  by_contra ht
  have htrue : (atrRun f M κH epsG x₀ k).terminated = true := Bool.eq_true_of_not_eq_false ht
  rw [atrRun_succ, atrStep_of_terminated _ _ _ _ _ htrue, htrue] at hnt
  simp at hnt

lemma atrRun_not_terminated_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {j k : ℕ} (hjk : j ≤ k)
    (hnt : (atrRun f M κH epsG x₀ k).terminated = false) :
    (atrRun f M κH epsG x₀ j).terminated = false := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact hnt
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hnt
    · exact ih (Nat.lt_succ_iff.mp hlt) (atrRun_not_terminated_prev hnt)

lemma atrRun_state_invariants (f : EuclideanSpace ℝ (Fin n) → ℝ) (M κH epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (atrRun f M κH epsG x₀ k).terminated = false →
      (atrRun f M κH epsG x₀ k).k = k ∧
      (atrRun f M κH epsG x₀ k).s =
        atrGradSum f (fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x) k ∧
      (atrRun f M κH epsG x₀ k).v =
        Optimization.cubicLinearMinimizer M x₀ (atrRun f M κH epsG x₀ k).s := by
  induction k with
  | zero =>
    intro _
    simp [atrInit_def, Optimization.cubicLinearMinimizer_zero_right]
  | succ k ih =>
    intro hnt
    have hprev := atrRun_not_terminated_prev hnt
    obtain ⟨hk_eq, hs_eq, _⟩ := ih hprev
    set st := atrRun f M κH epsG x₀ k
    set y := atrY st.x st.v st.k
    set p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    have hgrad_step : atrGradSum f (fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x) (k + 1) =
        st.s + atrA st.k • ∇ f (atrRun f M κH epsG x₀ (k + 1)).x := by
      rw [atrGradSum_succ, ← hs_eq, ← hk_eq]
    by_cases hp : p.2 = 0
    · set ld := localDetection f M κH y (rbMuHi f M y) p.1 epsG
      by_cases hld : ld.et = true
      · rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hprev hp hld] at hnt
        simp at hnt
      · have hld_f : ld.et = false := Bool.eq_false_iff.mpr hld
        have hstep := atrStep_of_not_terminated_lam_eq_zero_et_false x₀ hprev hp hld_f
        have hrun_eq : atrRun f M κH epsG x₀ (k + 1) =
            ⟨ld.point, Optimization.cubicLinearMinimizer M x₀ (st.s + atrA st.k • ∇ f ld.point),
              st.s + atrA st.k • ∇ f ld.point, st.k + 1, false,
              st.oracleCalls + 1 + ld.oracleCalls⟩ := by rw [atrRun_succ, hstep]
        have hx_next : (atrRun f M κH epsG x₀ (k + 1)).x = ld.point := by rw [hrun_eq]
        rw [hgrad_step, hx_next, hrun_eq]
        exact ⟨by simp [hk_eq], rfl, rfl⟩
    · have hstep := atrStep_of_not_terminated_lam_ne_zero (κH := κH) (epsG := epsG) x₀ hprev hp
      have hrun_eq : atrRun f M κH epsG x₀ (k + 1) =
          ⟨y + p.1, Optimization.cubicLinearMinimizer M x₀ (st.s + atrA st.k • ∇ f (y + p.1)),
            st.s + atrA st.k • ∇ f (y + p.1), st.k + 1, false, st.oracleCalls + 1⟩ := by
        rw [atrRun_succ, hstep]
      have hx_next : (atrRun f M κH epsG x₀ (k + 1)).x = y + p.1 := by rw [hrun_eq]
      rw [hgrad_step, hx_next, hrun_eq]
      exact ⟨by simp [hk_eq], rfl, rfl⟩

private lemma hasDerivAt_line_grad_aux {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (x₀ d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + s • d)) ⟪∇ f (x₀ + t • d), d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
  have hgrad : HasFDerivAt f (innerSL ℝ (∇ f (x₀ + t • d))) (x₀ + t • d) :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hf_cd.differentiable (by decide) (x₀ + t • d)).hasGradientAt
  simpa [Function.comp_def, innerSL_apply_apply] using hgrad.comp_hasDerivAt t hline

/-- First-order convexity inequality `f x + ⟪∇ f x, y - x⟫_ℝ ≤ f y` for `C^2` convex functions on
`Set.univ`. -/
lemma convexOn_first_order_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪∇ f x, y - x⟫_ℝ ≤ f y := by
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ ht.1]
    linarith
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (𝓝[>] 0) (𝓝 ⟪∇ f x, y - x⟫_ℝ) := by
    have hs := (hasDerivAt_line_grad_aux hf_cd x (y - x) 0).tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hs
  linarith [le_of_tendsto htend hslope]

end AlgorithmOne

/-! ### Section 3: Ratio Pass (`λ_k > 0`) and Estimating Sequence Invariant -/

section RatioAndEstimating

variable {n : ℕ}

/-- **Nonzero-multiplier ratio pass for general KKT pairs**: when `f` is convex on `Set.univ`
and `C^2`, `0 < M`, `∇ f y ≠ 0`,
and `(d, lam)` satisfies `IsTRPlusKKT` at `(y, rbMuHi f M y, atrRadius f M y)` with `0 < lam`,
letting `μ = rbMuHi f M y + lam`, we have `d = -resolventCLM (gradHessian f y) μ (∇ f y)`,
`(gradHessian f y + μ • id) d = -∇ f y`, and `M * ‖d‖ ≤ μ ≤ 2 * M * ‖d‖`. -/
theorem lem_ratio_pass_nonzero_of_kkt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M : ℝ} (hM : 0 < M)
    {y d : EuclideanSpace ℝ (Fin n)} (hg : ∇ f y ≠ 0) {lam : ℝ}
    (hKKT : IsTRPlusKKT f y (rbMuHi f M y) (atrRadius f M y) d lam) (hlam : 0 < lam) :
    let μ := rbMuHi f M y + lam
    d = -resolventCLM (gradHessian f y) μ (∇ f y) ∧
      (gradHessian f y + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d = -∇ f y ∧
      M * ‖d‖ ≤ μ ∧ μ ≤ 2 * M * ‖d‖ := by
  intro μ
  have hH := Optimization.isPositive_gradHessian_of_convexOn hf_conv hf_cd y
  have hσ_nn : 0 ≤ rbMuHi f M y := rbMuHi_nonneg f M y
  have hμ_pos : 0 < μ := add_pos_of_nonneg_of_pos hσ_nn hlam
  have hstat := hKKT.stationarity_add
  have hd_eq : d = -resolventCLM (gradHessian f y) μ (∇ f y) := by
    have hs := congrArg (resolventCLM (gradHessian f y) μ) hstat
    rwa [resolventCLM_apply_shifted hH hμ_pos d, map_neg] at hs
  have hd_norm : ‖d‖ = atrRadius f M y := hKKT.norm_eq_of_pos hlam
  have hd_pos : 0 < ‖d‖ := hd_norm ▸ atrRadius_pos hM hg
  have hlo : M * ‖d‖ ≤ μ := by
    rw [hd_norm, M_mul_atrRadius_eq_rbMuHi f hM y]
    linarith
  have hmul_le : μ * ‖d‖ ≤ ‖∇ f y‖ := by
    have h1 := Optimization.mul_norm_le_norm_shifted hH μ d
    rw [hstat, norm_neg] at h1
    exact h1
  have hhi : μ ≤ 2 * M * ‖d‖ := by
    have hdiv := (le_div_iff₀ hd_pos).mpr hmul_le
    refine hdiv.trans_eq ?_
    rw [← two_mul_rbMuHi_mul_atrRadius f hM y, hd_norm, ← M_mul_atrRadius_eq_rbMuHi f hM y]
    have hr_ne : atrRadius f M y ≠ 0 := (hd_norm ▸ hd_pos).ne'
    field_simp [hr_ne]
  exact ⟨hd_eq, hstat, hlo, hhi⟩

/-- **Nonzero-multiplier ratio pass on `trPlusPair`**: when `f` is convex on `Set.univ` and
`C^2`, `0 < M`, and
`0 < (trPlusPair f y (rbMuHi f M y) (atrRadius f M y)).2`, automatically `∇ f y ≠ 0` and
`(d, μ)` satisfies `d = -resolventCLM (gradHessian f y) μ (∇ f y)`,
`(gradHessian f y + μ • id) d = -∇ f y`, and `M * ‖d‖ ≤ μ ≤ 2 * M * ‖d‖`. -/
theorem lem_ratio_pass_nonzero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) {M : ℝ} (hM : 0 < M)
    (y : EuclideanSpace ℝ (Fin n))
    (hlam : 0 < (trPlusPair f y (rbMuHi f M y) (atrRadius f M y)).2) :
    let p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    let μ := rbMuHi f M y + p.2
    ∇ f y ≠ 0 ∧ p.1 = -resolventCLM (gradHessian f y) μ (∇ f y) ∧
      (gradHessian f y + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p.1 = -∇ f y ∧
      M * ‖p.1‖ ≤ μ ∧ μ ≤ 2 * M * ‖p.1‖ := by
  intro p μ
  have hg : ∇ f y ≠ 0 := fun hg0 ↦ by
    have hr0 : atrRadius f M y = 0 := atrRadius_of_grad_eq_zero M hg0
    have hp0 : p.2 = 0 := by dsimp only [p]; rw [hr0, trPlusPair_zero]
    linarith
  have hKKT := trPlusPair_isTRPlusKKT hf_conv hf_cd y (rbMuHi_nonneg f M y)
    (Or.inl (atrRadius_pos hM hg))
  exact ⟨hg, lem_ratio_pass_nonzero_of_kkt hf_conv hf_cd hM hg hKKT hlam⟩

/-- Under `HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `HasBoundedHessian f κH`, and
`0 < epsG`, every non-terminated iteration of `atrRun` satisfies `\eqref{eq.output of alg2}`. -/
theorem atrRun_step_ratio_of_not_terminated {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) (heps : 0 < epsG) (x₀ : EuclideanSpace ℝ (Fin n)) {i : ℕ}
    (hnt : (atrRun f M κH epsG x₀ (i + 1)).terminated = false) :
    let st := atrRun f M κH epsG x₀ i
    let st' := atrRun f M κH epsG x₀ (i + 1)
    let y := atrY st.x st.v i
    ∃ μ : ℝ,
      (gradHessian f y + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (st'.x - y) = -∇ f y ∧
      M * ‖st'.x - y‖ ≤ μ ∧ μ ≤ 2 * M * ‖st'.x - y‖ := by
  have hM := hf.M_pos
  have hprev := atrRun_not_terminated_prev hnt
  have hk := (atrRun_state_invariants f M κH epsG x₀ i hprev).1
  set st := atrRun f M κH epsG x₀ i
  set y := atrY st.x st.v st.k
  set p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
  have hr_or : 0 < atrRadius f M y ∨ (atrRadius f M y = 0 ∧ ∇ f y = 0) := by
    by_cases hg : ∇ f y = 0
    · exact Or.inr ⟨atrRadius_of_grad_eq_zero M hg, hg⟩
    · exact Or.inl (atrRadius_pos hM hg)
  have hKKT := trPlusPair_isTRPlusKKT hf_conv hf.contDiff y (rbMuHi_nonneg f M y) hr_or
  by_cases hp0 : p.2 = 0
  · set ld := localDetection f M κH y (rbMuHi f M y) p.1 epsG
    have hld_false : ld.et = false := by
      by_contra hld_t
      have hld_true : ld.et = true := Bool.eq_true_of_not_eq_false hld_t
      rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hprev hp0 hld_true] at hnt
      simp at hnt
    have hstep := atrStep_of_not_terminated_lam_eq_zero_et_false x₀ hprev hp0 hld_false
    have hx_eq : (atrRun f M κH epsG x₀ (i + 1)).x = ld.point := by
      rw [atrRun_succ, hstep]
    have hKKT0 : IsTRPlusKKT f y (rbMuHi f M y)
        ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) p.1 0 := by
      rw [← hp0]; exact hKKT
    obtain ⟨hpt, _, hupd, _, hlo, hhi⟩ :=
      lem_rboutput_localDetection hf_conv hf.contDiff hM hκH heps hKKT0 hld_false
    have hy_i : atrY st.x st.v i = y := by dsimp only [y]; rw [hk]
    refine ⟨ld.mu, ?_⟩
    rw [hy_i, hx_eq, hpt, add_sub_cancel_left]
    exact ⟨hupd, hlo, hhi⟩
  · have hp_pos : 0 < p.2 := lt_of_le_of_ne hKKT.lam_nonneg (Ne.symm hp0)
    obtain ⟨_, _, hupd, hlo, hhi⟩ := lem_ratio_pass_nonzero hf_conv hf.contDiff hM y hp_pos
    have hx_eq : (atrRun f M κH epsG x₀ (i + 1)).x = y + p.1 := by
      rw [atrRun_succ, atrStep_of_not_terminated_lam_ne_zero x₀ hprev hp0]
    have hy_i : atrY st.x st.v i = y := by dsimp only [y]; rw [hk]
    refine ⟨rbMuHi f M y + p.2, ?_⟩
    rw [hy_i, hx_eq, add_sub_cancel_left]
    exact ⟨hupd, hlo, hhi⟩

private lemma lem_estimate_sequence_step {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {x₀ x_k : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (ih1 : atrCumA k * f x_k ≤
      atrPhi f M x₀ xSeq k (Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)))
    (ih2 : ∀ x, atrPhi f M x₀ xSeq k x ≤ atrCumA k * f x + atrPhiZero M x₀ x)
    (hstep : ∃ μ : ℝ,
      (gradHessian f (atrY x_k
          (Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)) k) +
          μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (xSeq k - atrY x_k
          (Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)) k) =
        -∇ f (atrY x_k
          (Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)) k) ∧
      M * ‖xSeq k - atrY x_k
          (Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)) k‖ ≤ μ ∧
      μ ≤ 2 * M * ‖xSeq k - atrY x_k
          (Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)) k‖) :
    let vNext := Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq (k + 1))
    atrCumA (k + 1) * f (xSeq k) ≤ atrPhi f M x₀ xSeq (k + 1) vNext ∧
      ∀ x, atrPhi f M x₀ xSeq (k + 1) x ≤ atrCumA (k + 1) * f x + atrPhiZero M x₀ x := by
  have hM := hf.M_pos
  set v_k := Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq k)
  set xNext := xSeq k
  set y_k := atrY x_k v_k k
  have hupper : ∀ x, atrPhi f M x₀ xSeq (k + 1) x ≤
      atrCumA (k + 1) * f x + atrPhiZero M x₀ x := fun x ↦ by
    rw [atrPhi_succ, atrCumA_succ, add_mul]
    have hconv := mul_le_mul_of_nonneg_left
      (convexOn_first_order_le hf_conv hf.contDiff xNext x) (atrA_nonneg k)
    linarith [ih2 x]
  refine ⟨?_, hupper⟩
  set vNext := Optimization.cubicLinearMinimizer M x₀ (atrGradSum f xSeq (k + 1))
  suffices hall : ∀ x, atrCumA (k + 1) * f xNext ≤ atrPhi f M x₀ xSeq (k + 1) x from hall vNext
  intro x
  have hphi_lb := (lem_property_of_phi f hM x₀ xSeq k).2.2.2 x
  have hconv_xk := mul_le_mul_of_nonneg_left
    (convexOn_first_order_le hf_conv hf.contDiff xNext x_k) (atrCumA_nonneg k)
  have hstep1 : atrCumA k * (f xNext + ⟪∇ f xNext, x_k - xNext⟫_ℝ) + 4 * M * ‖x - v_k‖ ^ 3 +
      atrA k * (f xNext + ⟪∇ f xNext, x - xNext⟫_ℝ) ≤ atrPhi f M x₀ xSeq (k + 1) x := by
    rw [atrPhi_succ]; linarith
  have hlin_comb : atrCumA (k + 1) • (y_k - xNext) =
      atrCumA k • (x_k - xNext) + atrA k • (v_k - xNext) := by
    have hAk1_pos : atrCumA (k + 1) ≠ 0 := (atrCumA_pos (Nat.succ_pos k)).ne'
    have hy_eq := atrY_eq_cumA x_k v_k k
    have hy_mul : atrCumA (k + 1) • y_k = atrCumA k • x_k + atrA k • v_k := by
      calc atrCumA (k + 1) • y_k
          = atrCumA (k + 1) • ((atrCumA k / atrCumA (k + 1)) • x_k +
              (atrA k / atrCumA (k + 1)) • v_k) := by rw [← hy_eq]
        _ = (atrCumA (k + 1) * (atrCumA k / atrCumA (k + 1))) • x_k +
              (atrCumA (k + 1) * (atrA k / atrCumA (k + 1))) • v_k := by
            rw [smul_add, smul_smul, smul_smul]
        _ = atrCumA k • x_k + atrA k • v_k := by
            rw [mul_div_cancel₀ _ hAk1_pos, mul_div_cancel₀ _ hAk1_pos]
    calc atrCumA (k + 1) • (y_k - xNext)
        = atrCumA (k + 1) • y_k - (atrCumA k + atrA k) • xNext := by
          rw [smul_sub, atrCumA_succ]
      _ = (atrCumA k • x_k + atrA k • v_k) - (atrCumA k • xNext + atrA k • xNext) := by
          rw [hy_mul, add_smul]
      _ = atrCumA k • (x_k - xNext) + atrA k • (v_k - xNext) := by module
  have hrearrange : atrCumA k * (f xNext + ⟪∇ f xNext, x_k - xNext⟫_ℝ) + 4 * M * ‖x - v_k‖ ^ 3 +
      atrA k * (f xNext + ⟪∇ f xNext, x - xNext⟫_ℝ) =
      atrCumA (k + 1) * f xNext + atrCumA (k + 1) * ⟪∇ f xNext, y_k - xNext⟫_ℝ +
        (4 * M * ‖x - v_k‖ ^ 3 + ⟪atrA k • ∇ f xNext, x - v_k⟫_ℝ) := by
    have hsplit : x - xNext = (x - v_k) + (v_k - xNext) := by abel
    rw [hsplit, inner_add_right, atrCumA_succ]
    have hcomb_in : atrCumA (k + 1) * ⟪∇ f xNext, y_k - xNext⟫_ℝ =
        atrCumA k * ⟪∇ f xNext, x_k - xNext⟫_ℝ + atrA k * ⟪∇ f xNext, v_k - xNext⟫_ℝ := by
      calc atrCumA (k + 1) * ⟪∇ f xNext, y_k - xNext⟫_ℝ
          = ⟪∇ f xNext, atrCumA (k + 1) • (y_k - xNext)⟫_ℝ := (real_inner_smul_right _ _ _).symm
        _ = ⟪∇ f xNext, atrCumA k • (x_k - xNext) + atrA k • (v_k - xNext)⟫_ℝ := by rw [hlin_comb]
        _ = atrCumA k * ⟪∇ f xNext, x_k - xNext⟫_ℝ + atrA k * ⟪∇ f xNext, v_k - xNext⟫_ℝ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [atrCumA_succ] at hcomb_in
    rw [hcomb_in, real_inner_smul_left]
    ring
  have hcub := Optimization.neg_rpow_div_le_four_mul_norm_cube_add_inner hM
    (atrA k • ∇ f xNext) (x - v_k)
  have hsmul_rpow : ‖atrA k • ∇ f xNext‖ ^ ((3 : ℝ) / 2) =
      (atrA k) ^ ((3 : ℝ) / 2) * ‖∇ f xNext‖ ^ ((3 : ℝ) / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (atrA_nonneg k),
      Real.mul_rpow (atrA_nonneg k) (norm_nonneg _)]
  have hmag := lem_magnitude_a_and_A k
  have hAk1_pos : 0 < atrCumA (k + 1) := atrCumA_pos (Nat.succ_pos k)
  have ha_rpow_le : (atrA k) ^ ((3 : ℝ) / 2) ≤ (3 / Real.sqrt 2) * atrCumA (k + 1) := by
    have ha_pos := Real.rpow_pos_of_pos (atrA_pos k) ((3 : ℝ) / 2)
    have hmul := mul_le_mul_of_nonneg_left hmag ha_pos.le
    rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
    have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    refine le_of_mul_le_mul_left ?_ hs2_pos
    calc Real.sqrt 2 * (atrA k) ^ ((3 : ℝ) / 2)
        = 3 * ((atrA k) ^ ((3 : ℝ) / 2) * (Real.sqrt 2 / 3)) := by ring
      _ ≤ 3 * atrCumA (k + 1) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = Real.sqrt 2 * ((3 / Real.sqrt 2) * atrCumA (k + 1)) := by
          field_simp [hs2_pos.ne']
  have hcoef_le : (atrA k) ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M)) ≤
      atrCumA (k + 1) * ((Real.sqrt 6 / 6) / Real.sqrt M) := by
    have h1 := div_le_div_of_nonneg_right ha_rpow_le (by positivity : 0 ≤ 3 * Real.sqrt (3 * M))
    refine h1.trans_eq ?_
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    have hs3M : Real.sqrt (3 * M) = Real.sqrt 3 * Real.sqrt M := Real.sqrt_mul (by norm_num) M
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hs6, hs3M]
    field_simp [hs2, hs3, hsM]
    nlinarith [h2_sq, h3_sq]
  have hcub_scaled : -(atrCumA (k + 1) * ((Real.sqrt 6 / 6) *
      (‖∇ f xNext‖ ^ ((3 : ℝ) / 2) / Real.sqrt M))) ≤
      4 * M * ‖x - v_k‖ ^ 3 + ⟪atrA k • ∇ f xNext, x - v_k⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_right hcoef_le
      (Real.rpow_nonneg (norm_nonneg (∇ f xNext)) ((3 : ℝ) / 2))
    rw [hsmul_rpow] at hcub
    linarith [show ((atrA k) ^ ((3 : ℝ) / 2) * ‖∇ f xNext‖ ^ ((3 : ℝ) / 2)) /
        (3 * Real.sqrt (3 * M)) =
        ((atrA k) ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M))) * ‖∇ f xNext‖ ^ ((3 : ℝ) / 2) by
      ring,
      show atrCumA (k + 1) * ((Real.sqrt 6 / 6) * (‖∇ f xNext‖ ^ ((3 : ℝ) / 2) / Real.sqrt M)) =
        (atrCumA (k + 1) * ((Real.sqrt 6 / 6) / Real.sqrt M)) * ‖∇ f xNext‖ ^ ((3 : ℝ) / 2) by
      ring]
  obtain ⟨μ, hupd, hμ_lo, hμ_hi⟩ := hstep
  have hinner_ge := inner_grad_neg_step_ge_rpow hf hupd hμ_lo hμ_hi
  have hadd_cancel : y_k + (xNext - y_k) = xNext := add_sub_cancel y_k xNext
  have hneg_step : -(xNext - y_k) = y_k - xNext := neg_sub xNext y_k
  rw [hadd_cancel, hneg_step] at hinner_ge
  have hdesc : 0 ≤ atrCumA (k + 1) * ⟪∇ f xNext, y_k - xNext⟫_ℝ -
      atrCumA (k + 1) * ((Real.sqrt 6 / 6) * (‖∇ f xNext‖ ^ ((3 : ℝ) / 2) / Real.sqrt M)) := by
    have hsub : 0 ≤ ⟪∇ f xNext, y_k - xNext⟫_ℝ -
        (Real.sqrt 6 / 6) * (‖∇ f xNext‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) := sub_nonneg.mpr hinner_ge
    nlinarith [mul_nonneg hAk1_pos.le hsub]
  linarith [hstep1, hrearrange, hcub_scaled, hdesc]

/-- **Estimating sequence invariant**: under `HasLipschitzHessian f M` and
`ConvexOn ℝ Set.univ f`, if each non-terminated iteration `i < k` of `atrRun` satisfies
`\eqref{eq.output of alg2}`, then at step `k` (with `xSeq i = (atrRun ... (i + 1)).x`),
`A_k * f x_k ≤ φ_k(v_k) ≤ φ_k(x) ≤ A_k * f x + φ₀(x)` for all `x`. -/
theorem lem_estimate_sequence {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hnt : (atrRun f M κH epsG x₀ k).terminated = false)
    (hsteps : ∀ i < k,
      let st := atrRun f M κH epsG x₀ i
      let st' := atrRun f M κH epsG x₀ (i + 1)
      let y := atrY st.x st.v i
      ∃ μ : ℝ,
        (gradHessian f y + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (st'.x - y) = -∇ f y ∧
        M * ‖st'.x - y‖ ≤ μ ∧ μ ≤ 2 * M * ‖st'.x - y‖) :
    let st := atrRun f M κH epsG x₀ k
    let xSeq := fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x
    atrCumA k * f st.x ≤ atrPhi f M x₀ xSeq k st.v ∧
      ∀ x, atrPhi f M x₀ xSeq k st.v ≤ atrPhi f M x₀ xSeq k x ∧
        atrPhi f M x₀ xSeq k x ≤ atrCumA k * f x + atrPhiZero M x₀ x := by
  have hM := hf.M_pos
  have hmain : ∀ m ≤ k,
      let st := atrRun f M κH epsG x₀ m
      let xSeq := fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x
      atrCumA m * f st.x ≤ atrPhi f M x₀ xSeq m st.v ∧
        ∀ x, atrPhi f M x₀ xSeq m x ≤ atrCumA m * f x + atrPhiZero M x₀ x := by
    intro m hm
    induction m with
    | zero =>
      simp only [atrRun_zero, atrInit_def, atrCumA_zero, zero_mul, atrPhi_zero, zero_add]
      refine ⟨?_, fun x ↦ le_rfl⟩
      rw [atrPhiZero_def, sub_self, norm_zero, zero_pow (by norm_num), mul_zero]
    | succ m ih =>
      have hmk : m ≤ k := Nat.le_of_succ_le hm
      obtain ⟨ih1, ih2⟩ := ih hmk
      have hm_nt := atrRun_not_terminated_le hmk hnt
      have hinv := atrRun_state_invariants f M κH epsG x₀ m hm_nt
      have hm1_nt := atrRun_not_terminated_le hm hnt
      have hinv1 := atrRun_state_invariants f M κH epsG x₀ (m + 1) hm1_nt
      have hstep_m := hsteps m hm
      dsimp only at hstep_m
      rw [hinv.2.2, hinv.2.1] at ih1 hstep_m
      have hstep_res := lem_estimate_sequence_step hf hf_conv ih1 ih2 hstep_m
      refine ⟨?_, hstep_res.2⟩
      simpa only [hinv1.2.2, hinv1.2.1] using hstep_res.1
  obtain ⟨h1, h2⟩ := hmain k le_rfl
  refine ⟨h1, fun x ↦ ⟨?_, h2 x⟩⟩
  have hinv := atrRun_state_invariants f M κH epsG x₀ k hnt
  rw [hinv.2.2, hinv.2.1]
  exact isMinOn_univ_iff.mp
    (lem_property_of_phi f hM x₀ (fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x) k).2.1 x

/-- Estimating sequence invariant for `atrRun` under `HasLipschitzHessian f M`,
`ConvexOn ℝ Set.univ f`, `HasBoundedHessian f κH`, and `0 < epsG`. -/
theorem atrRun_estimate_sequence {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) (heps : 0 < epsG) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hnt : (atrRun f M κH epsG x₀ k).terminated = false) :
    let st := atrRun f M κH epsG x₀ k
    let xSeq := fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x
    atrCumA k * f st.x ≤ atrPhi f M x₀ xSeq k st.v ∧
      ∀ x, atrPhi f M x₀ xSeq k st.v ≤ atrPhi f M x₀ xSeq k x ∧
        atrPhi f M x₀ xSeq k x ≤ atrCumA k * f x + atrPhiZero M x₀ x :=
  lem_estimate_sequence hf hf_conv x₀ hnt fun _ hi ↦
    atrRun_step_ratio_of_not_terminated hf hf_conv hκH heps x₀
      (atrRun_not_terminated_le hi hnt)

end RatioAndEstimating

/-! ### Section 4: Global Convergence and Total Oracle Complexity -/

section GlobalConvergenceAndComplexity

variable {n : ℕ}

/-- **Global convergence rate**: under
`HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, and `IsSolvable f xStar`, if every
non-terminated step `i < k` satisfies `\eqref{eq.output of alg2}` and `1 ≤ k`, then
`0 ≤ f x_k - f xStar` and
`f x_k - f xStar ≤ 48 * M * ‖x₀ - xStar‖ ^ 3 / (k * (k + 1) * (k + 2))`. -/
theorem thm_convergence_outer_loop {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k)
    (hnt : (atrRun f M κH epsG x₀ k).terminated = false)
    (hsteps : ∀ i < k,
      let st := atrRun f M κH epsG x₀ i
      let st' := atrRun f M κH epsG x₀ (i + 1)
      let y := atrY st.x st.v i
      ∃ μ : ℝ,
        (gradHessian f y + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (st'.x - y) = -∇ f y ∧
        M * ‖st'.x - y‖ ≤ μ ∧ μ ≤ 2 * M * ‖st'.x - y‖) :
    0 ≤ f (atrRun f M κH epsG x₀ k).x - f xStar ∧
      f (atrRun f M κH epsG x₀ k).x - f xStar ≤
        48 * M * ‖x₀ - xStar‖ ^ 3 / ((k : ℝ) * (k + 1) * (k + 2)) := by
  refine ⟨sub_nonneg.mpr (hsolv.le _), ?_⟩
  obtain ⟨h1, h2⟩ := lem_estimate_sequence hf hf_conv x₀ hnt hsteps
  obtain ⟨_, h2b⟩ := h2 xStar
  have hAk_pos : 0 < atrCumA k := atrCumA_pos hk
  have hAk_mul : atrCumA k * (f (atrRun f M κH epsG x₀ k).x - f xStar) ≤
      atrPhiZero M x₀ xStar := by
    linarith
  have hdiv : f (atrRun f M κH epsG x₀ k).x - f xStar ≤ atrPhiZero M x₀ xStar / atrCumA k :=
    (le_div_iff₀' hAk_pos).mpr hAk_mul
  refine hdiv.trans_eq ?_
  rw [atrPhiZero_def, atrCumA_def, norm_sub_rev xStar x₀]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk0, hk1, hk2]
  ring

/-- Global function-value bound for `atrRun` discharging the ratio condition from
`HasBoundedHessian f κH` and `0 < epsG`. -/
theorem atrRun_fun_sub_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (hκH : HasBoundedHessian f κH) (heps : 0 < epsG) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (hnt : (atrRun f M κH epsG x₀ k).terminated = false) :
    0 ≤ f (atrRun f M κH epsG x₀ k).x - f xStar ∧
      f (atrRun f M κH epsG x₀ k).x - f xStar ≤
        48 * M * ‖x₀ - xStar‖ ^ 3 / ((k : ℝ) * (k + 1) * (k + 2)) :=
  thm_convergence_outer_loop hf hf_conv hsolv x₀ hk hnt fun _ hi ↦
    atrRun_step_ratio_of_not_terminated hf hf_conv hκH heps x₀
      (atrRun_not_terminated_le hi hnt)

/-- **Function-value iteration complexity**: under
`HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, and `IsSolvable f xStar`, for `0 < epsF`,
running `K := Nat.ceil ((48 * M * ‖x₀ - xStar‖ ^ 3 / epsF) ^ (1 / 3)) + 1` iterations (so
`K ≤ 48 ^ (1 / 3) * M ^ (1 / 3) * ‖x₀ - xStar‖ / epsF ^ (1 / 3) + 2`) produces a nonnegative
gap `epsF`-function-value solution whenever `atrRun ... K` has not early-terminated. -/
theorem coro_function_value_complexity {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsF epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hepsF : 0 < epsF) :
    let D₀ := ‖x₀ - xStar‖
    let K := Nat.ceil ((48 * M * D₀ ^ 3 / epsF) ^ ((1 : ℝ) / 3)) + 1
    1 ≤ K ∧
      (K : ℝ) ≤ (48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) * D₀ / epsF ^ ((1 : ℝ) / 3) + 2 ∧
      ((atrRun f M κH epsG x₀ K).terminated = false →
        (∀ i < K,
          let st := atrRun f M κH epsG x₀ i
          let st' := atrRun f M κH epsG x₀ (i + 1)
          let y := atrY st.x st.v i
          ∃ μ : ℝ,
            (gradHessian f y + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
              (st'.x - y) = -∇ f y ∧
            M * ‖st'.x - y‖ ≤ μ ∧ μ ≤ 2 * M * ‖st'.x - y‖) →
        0 ≤ f (atrRun f M κH epsG x₀ K).x - f xStar ∧
          IsEpsFunSol f (f xStar) epsF (atrRun f M κH epsG x₀ K).x) := by
  intro D₀ K
  have hM := hf.M_pos
  have hD₀ : 0 ≤ D₀ := norm_nonneg _
  have harg_nn : 0 ≤ 48 * M * D₀ ^ 3 / epsF := by positivity
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hK_ub : (K : ℝ) ≤
      (48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) * D₀ / epsF ^ ((1 : ℝ) / 3) + 2 := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg harg_nn ((1 : ℝ) / 3))
    have hrpow_eq : (48 * M * D₀ ^ 3 / epsF) ^ ((1 : ℝ) / 3) =
        (48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) * D₀ / epsF ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow (by positivity) hepsF.le]
      have h1 : (48 * M * D₀ ^ 3) ^ ((1 : ℝ) / 3) =
          (48 * M) ^ ((1 : ℝ) / 3) * (D₀ ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow (by positivity) (by positivity)
      have h2 : (48 * M) ^ ((1 : ℝ) / 3) = (48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow (by positivity) hM.le
      have h3 : (D₀ ^ 3) ^ ((1 : ℝ) / 3) = D₀ := by
        rw [← Real.rpow_natCast D₀ 3, ← Real.rpow_mul hD₀]
        norm_num
      rw [h1, h2, h3]
    dsimp only [K]; push_cast; linarith [hceil]
  refine ⟨hK1, hK_ub, fun hnt hsteps ↦ ?_⟩
  obtain ⟨hgap_nn, hconv⟩ := thm_convergence_outer_loop hf hf_conv hsolv x₀ hK1 hnt hsteps
  refine ⟨hgap_nn, ?_⟩
  rw [isEpsFunSol_iff]
  have hK_ge : (48 * M * D₀ ^ 3 / epsF) ^ ((1 : ℝ) / 3) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [K]; push_cast; linarith)
  have hK_cube : 48 * M * D₀ ^ 3 / epsF ≤ (K : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg harg_nn ((1 : ℝ) / 3)) hK_ge 3
    have hcub : ((48 * M * D₀ ^ 3 / epsF) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 48 * M * D₀ ^ 3 / epsF := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul harg_nn]
      norm_num
    rwa [hcub] at hpow
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hprod_ge : (K : ℝ) ^ 3 ≤ (K : ℝ) * (K + 1) * (K + 2) := by nlinarith
  have hden_ge : 48 * M * D₀ ^ 3 / epsF ≤ (K : ℝ) * (K + 1) * (K + 2) := hK_cube.trans hprod_ge
  have hfun_le : 48 * M * D₀ ^ 3 / ((K : ℝ) * (K + 1) * (K + 2)) ≤ epsF := by
    rw [div_le_iff₀ (by positivity : 0 < (K : ℝ) * (K + 1) * (K + 2))]
    have h1 := (div_le_iff₀ hepsF).mp hden_ge
    linarith
  exact hconv.trans hfun_le

/-- Whenever `atrRun` terminates (`terminated = true`), the output iterate `st.x` is an
`epsG`-stationary solution (`IsEpsStatSol f epsG st.x`). -/
theorem atrRun_terminated_stat {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) (heps : 0 < epsG) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, (atrRun f M κH epsG x₀ k).terminated = true →
      IsEpsStatSol f epsG (atrRun f M κH epsG x₀ k).x := by
  intro k
  induction k with
  | zero => intro h; simp [atrRun_zero, atrInit_def] at h
  | succ k ih =>
    intro ht
    by_cases hprev : (atrRun f M κH epsG x₀ k).terminated = true
    · rw [atrRun_succ, atrStep_of_terminated _ _ _ _ _ hprev]
      exact ih hprev
    · have hprev_f : (atrRun f M κH epsG x₀ k).terminated = false :=
        Bool.eq_false_iff.mpr hprev
      set st := atrRun f M κH epsG x₀ k
      set y := atrY st.x st.v st.k
      set p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
      have hp0 : p.2 = 0 := by
        by_contra hp_ne
        rw [atrRun_succ, atrStep_of_not_terminated_lam_ne_zero x₀ hprev_f hp_ne] at ht
        simp at ht
      set ld := localDetection f M κH y (rbMuHi f M y) p.1 epsG
      have hld_true : ld.et = true := by
        by_contra hld_f
        have hld_false : ld.et = false := Bool.eq_false_iff.mpr hld_f
        rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_false x₀ hprev_f hp0 hld_false]
          at ht
        simp at ht
      have hx_eq : (atrRun f M κH epsG x₀ (k + 1)).x = ld.point := by
        rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hprev_f hp0 hld_true]
      have hr_or : 0 < atrRadius f M y ∨ (atrRadius f M y = 0 ∧ ∇ f y = 0) := by
        by_cases hg : ∇ f y = 0
        · exact Or.inr ⟨atrRadius_of_grad_eq_zero M hg, hg⟩
        · exact Or.inl (atrRadius_pos hf.M_pos hg)
      have hKKT := trPlusPair_isTRPlusKKT hf_conv hf.contDiff y (rbMuHi_nonneg f M y) hr_or
      have hKKT0 : IsTRPlusKKT f y (rbMuHi f M y)
          ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) p.1 0 := by
        rw [← hp0]; exact hKKT
      rw [hx_eq]
      exact localDetection_et_true_stat hf hκH heps hKKT0 hld_true

private lemma atrStep_oracleCalls_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) (heps : 0 < epsG) (heps1 : epsG < 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (st : ATRState n) :
    let Q := ((2 * κH) ^ 3 / (4 * M ^ 3)) * max ((2 * κH) ^ 3) (M ^ ((3 : ℝ) / 2))
    let B₀ := max 0 (Real.logb 2 (2 * κH ^ 2 / M)) + max 0 (Real.logb 2 Q + 1) + 3
    ((atrStep f M κH epsG x₀ st).oracleCalls : ℝ) ≤
      (st.oracleCalls : ℝ) + (4 * Real.logb 2 (1 / epsG) + B₀) := by
  intro Q B₀
  have hM := hf.M_pos; have hκ := hκH.κH_pos
  have hinv_gt : 1 < 1 / epsG := (one_lt_div heps).mpr heps1
  have hlog_inv_pos : 0 < Real.logb 2 (1 / epsG) := Real.logb_pos (by norm_num) hinv_gt
  have hB₀_ge : 1 ≤ B₀ := by
    dsimp only [B₀]
    linarith [le_max_left (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / M)),
      le_max_left (0 : ℝ) (Real.logb 2 Q + 1)]
  by_cases hterm : st.terminated = true
  · rw [atrStep_of_terminated _ _ _ _ _ hterm]
    linarith
  · have hnt : st.terminated = false := Bool.eq_false_iff.mpr hterm
    set y := atrY st.x st.v st.k
    set σ := rbMuHi f M y
    set r := atrRadius f M y
    set p := trPlusPair f y σ r
    by_cases hp0 : p.2 = 0
    · set ld := localDetection f M κH y σ p.1 epsG
      have hr_or : 0 < r ∨ (r = 0 ∧ ∇ f y = 0) := by
        by_cases hg : ∇ f y = 0
        · exact Or.inr ⟨atrRadius_of_grad_eq_zero M hg, hg⟩
        · exact Or.inl (atrRadius_pos hM hg)
      have hKKT := trPlusPair_isTRPlusKKT hf_conv hf.contDiff y (rbMuHi_nonneg f M y) hr_or
      have hKKT0 : IsTRPlusKKT f y (rbMuHi f M y)
          ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) p.1 0 := by
        rw [← hp0]; exact hKKT
      have hld := (localDetection_oracleCalls_le hf_conv hf hκH heps hKKT0).2
      have hlog1 : max 0 (Real.logb 2 (2 * κH ^ 2 / (M * epsG))) ≤
          max 0 (Real.logb 2 (2 * κH ^ 2 / M)) + Real.logb 2 (1 / epsG) := by
        have heq : 2 * κH ^ 2 / (M * epsG) = (2 * κH ^ 2 / M) * (1 / epsG) := by ring
        rw [heq, Real.logb_mul (by positivity) (one_div_ne_zero heps.ne')]
        refine max_le (by linarith [le_max_left (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / M))]) ?_
        linarith [le_max_right (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / M))]
      have harg2_le : ((κH + κH) ^ 3 / (4 * M ^ 3)) *
            max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2)) ≤
          Q * (1 / epsG) ^ 3 := by
        have h1 : (2 * κH / epsG) ^ 3 ≤
            max ((2 * κH) ^ 3) (M ^ ((3 : ℝ) / 2)) * (1 / epsG) ^ 3 := by
          rw [show (2 * κH / epsG) ^ 3 = (2 * κH) ^ 3 * (1 / epsG) ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h2 : (M / epsG) ^ ((3 : ℝ) / 2) ≤
            max ((2 * κH) ^ 3) (M ^ ((3 : ℝ) / 2)) * (1 / epsG) ^ 3 := by
          have hrpow : (1 / epsG) ^ ((3 : ℝ) / 2) ≤ (1 / epsG) ^ (3 : ℕ) := by
            simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hinv_gt.le
              (by norm_num : ((3 : ℝ) / 2) ≤ ((3 : ℕ) : ℝ))
          rw [div_eq_mul_one_div, Real.mul_rpow hM.le (by positivity)]
          calc M ^ ((3 : ℝ) / 2) * (1 / epsG) ^ ((3 : ℝ) / 2)
              ≤ M ^ ((3 : ℝ) / 2) * (1 / epsG) ^ 3 := by gcongr
            _ ≤ max ((2 * κH) ^ 3) (M ^ ((3 : ℝ) / 2)) * (1 / epsG) ^ 3 :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hmax := max_le h1 h2
        calc ((κH + κH) ^ 3 / (4 * M ^ 3)) *
              max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))
            ≤ ((2 * κH) ^ 3 / (4 * M ^ 3)) *
                (max ((2 * κH) ^ 3) (M ^ ((3 : ℝ) / 2)) * (1 / epsG) ^ 3) := by
              rw [show κH + κH = 2 * κH by ring]; gcongr
          _ = Q * (1 / epsG) ^ 3 := by dsimp only [Q]; ring
      have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
      have hlog2 : max 0 (Real.logb 2 (((κH + κH) ^ 3 / (4 * M ^ 3)) *
            max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2))) + 1) ≤
          max 0 (Real.logb 2 Q + 1) + 3 * Real.logb 2 (1 / epsG) := by
        have harg_pos : 0 < ((κH + κH) ^ 3 / (4 * M ^ 3)) *
            max ((2 * κH / epsG) ^ 3) ((M / epsG) ^ ((3 : ℝ) / 2)) := by positivity
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) harg_pos harg2_le
        rw [Real.logb_mul hQ_pos.ne' (pow_ne_zero 3 (one_div_ne_zero heps.ne')),
          Real.logb_pow] at hle
        push_cast at hle
        refine max_le (by linarith [le_max_left (0 : ℝ) (Real.logb 2 Q + 1)]) ?_
        linarith [le_max_right (0 : ℝ) (Real.logb 2 Q + 1)]
      have hcalls_step :
          (atrStep f M κH epsG x₀ st).oracleCalls = st.oracleCalls + 1 + ld.oracleCalls := by
        by_cases hlt : ld.et = true
        · rw [atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hnt hp0 hlt]
        · have hlf : ld.et = false := Bool.eq_false_iff.mpr hlt
          rw [atrStep_of_not_terminated_lam_eq_zero_et_false x₀ hnt hp0 hlf]
      rw [hcalls_step]; push_cast; dsimp only [B₀]; linarith
    · rw [atrStep_of_not_terminated_lam_ne_zero x₀ hnt hp0]; dsimp only; push_cast; linarith

/-- **Total global `(TR_+)` oracle complexity**: under `HasLipschitzHessian f M`, `ConvexOn ℝ
Set.univ f`,
`IsSolvable f xStar`, and `HasBoundedHessian f κH`, there exist constants `C₁, C₂ > 0`
(depending only on `M, κH, ‖x₀ - xStar‖`) such that for any tolerances `0 < epsF < 1` and
`0 < epsG < 1`, Algorithm 1 finds an `(epsF, epsG)`-approximate solution with `0 ≤ f st.x - f xStar`
in at most `C₁ * epsF ^ (-1 / 3) * log₂(1 / epsG) + C₂ * epsF ^ (-1 / 3)` oracle calls. -/
theorem thm_total_complexity_newton {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (hκH : HasBoundedHessian f κH) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {epsF epsG : ℝ}, 0 < epsF → epsF < 1 → 0 < epsG → epsG < 1 →
      ∃ K : ℕ,
        let st := atrRun f M κH epsG x₀ K
        0 ≤ f st.x - f xStar ∧ IsApproxSol f (f xStar) epsF epsG st.x ∧
          (st.oracleCalls : ℝ) ≤
            C₁ * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) +
              C₂ * epsF ^ (-(1 : ℝ) / 3) := by
  have hM := hf.M_pos; have hκ := hκH.κH_pos
  let D₀ : ℝ := ‖x₀ - xStar‖
  let Q : ℝ := ((2 * κH) ^ 3 / (4 * M ^ 3)) * max ((2 * κH) ^ 3) (M ^ ((3 : ℝ) / 2))
  let B₀ : ℝ := max 0 (Real.logb 2 (2 * κH ^ 2 / M)) + max 0 (Real.logb 2 Q + 1) + 3
  let C_K : ℝ := (48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) * D₀ + 2
  have hB₀_pos : 0 < B₀ := by
    dsimp only [B₀]
    linarith [le_max_left (0 : ℝ) (Real.logb 2 (2 * κH ^ 2 / M)),
      le_max_left (0 : ℝ) (Real.logb 2 Q + 1)]
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; positivity
  refine ⟨4 * C_K, by positivity, B₀ * C_K, by positivity,
    fun {epsF epsG} hepsF hepsF1 hepsG hepsG1 ↦ ?_⟩
  let K : ℕ := Nat.ceil ((48 * M * D₀ ^ 3 / epsF) ^ ((1 : ℝ) / 3)) + 1
  refine ⟨K, sub_nonneg.mpr (hsolv.le _), ?_, ?_⟩
  · by_cases ht : (atrRun f M κH epsG x₀ K).terminated = true
    · exact IsApproxSol.of_stat (atrRun_terminated_stat hf hf_conv hκH hepsG x₀ K ht)
    · have hnt : (atrRun f M κH epsG x₀ K).terminated = false := Bool.eq_false_iff.mpr ht
      have hcoro := coro_function_value_complexity (κH := κH) (epsG := epsG) hf hf_conv
        hsolv x₀ hepsF
      exact IsApproxSol.of_fun (hcoro.2.2 hnt fun _ hi ↦
        atrRun_step_ratio_of_not_terminated hf hf_conv hκH hepsG x₀
          (atrRun_not_terminated_le hi hnt)).2
  · have hlog_pos : 0 < Real.logb 2 (1 / epsG) :=
      Real.logb_pos (by norm_num) ((one_lt_div hepsG).mpr hepsG1)
    have hrun_calls : ∀ m : ℕ, ((atrRun f M κH epsG x₀ m).oracleCalls : ℝ) ≤
        (m : ℝ) * (4 * Real.logb 2 (1 / epsG) + B₀) := fun m ↦ by
      induction m with
      | zero => simp [atrRun_zero, atrInit_def]
      | succ m ih =>
        have hstep := atrStep_oracleCalls_le hf hf_conv hκH hepsG hepsG1 x₀
          (atrRun f M κH epsG x₀ m)
        rw [atrRun_succ]; push_cast; linarith
    have hK_le := (coro_function_value_complexity (κH := κH) (epsG := epsG) hf hf_conv
      hsolv x₀ hepsF).2.1
    have heps_rpow : 1 < epsF ^ (-(1 : ℝ) / 3) := by
      have hinv : 1 < 1 / epsF := (one_lt_div hepsF).mpr hepsF1
      have h1 : (1 : ℝ) ^ ((1 : ℝ) / 3) < (1 / epsF) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow zero_le_one hinv (by norm_num)
      rw [Real.one_rpow, one_div, Real.inv_rpow hepsF.le, ← Real.rpow_neg hepsF.le] at h1
      simpa [neg_div] using h1
    have hK_ck : (K : ℝ) ≤ C_K * epsF ^ (-(1 : ℝ) / 3) := by
      have hdiv_eq : (48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) * D₀ / epsF ^ ((1 : ℝ) / 3) =
          ((48 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) * D₀) * epsF ^ (-(1 : ℝ) / 3) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hepsF.le, neg_div]
      rw [hdiv_eq] at hK_le
      dsimp only [C_K]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hK_ck
      (by positivity : 0 ≤ 4 * Real.logb 2 (1 / epsG) + B₀)
    have hrhs : (C_K * epsF ^ (-(1 : ℝ) / 3)) * (4 * Real.logb 2 (1 / epsG) + B₀) =
        (4 * C_K) * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) +
          (B₀ * C_K) * epsF ^ (-(1 : ℝ) / 3) := by ring
    exact (hrun_calls K).trans (hmul.trans_eq hrhs)

/-- Single-term `O(ε_f ^ (-1/3) log₂(1 / ε_g))` total oracle complexity bound for
`0 < epsF < 1` and `0 < epsG ≤ 1 / 2`. -/
theorem thm_total_complexity_newton_half {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (hκH : HasBoundedHessian f κH) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ C > 0, ∀ {epsF epsG : ℝ}, 0 < epsF → epsF < 1 → 0 < epsG → epsG ≤ 1 / 2 →
      ∃ K : ℕ,
        let st := atrRun f M κH epsG x₀ K
        0 ≤ f st.x - f xStar ∧ IsApproxSol f (f xStar) epsF epsG st.x ∧
          (st.oracleCalls : ℝ) ≤ C * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := thm_total_complexity_newton hf hf_conv hsolv hκH x₀
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {epsF epsG} hepsF hepsF1 hepsG hepsGhalf ↦ ?_⟩
  have hepsG1 : epsG < 1 := lt_of_le_of_lt hepsGhalf (by norm_num)
  obtain ⟨K, hgap, hsol, hcalls⟩ := hmain hepsF hepsF1 hepsG hepsG1
  have h2_le : (2 : ℝ) ≤ 1 / epsG := (le_div_iff₀ hepsG).mpr (by linarith)
  have hlog_ge : 1 ≤ Real.logb 2 (1 / epsG) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / epsG) := Real.logb_le_logb_of_le (by norm_num) two_pos h2_le
  have hrpow_nn : 0 ≤ epsF ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hepsF.le _
  have hterm : C₂ * epsF ^ (-(1 : ℝ) / 3) ≤
      C₂ * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) := by
    nlinarith [mul_nonneg hC₂.le hrpow_nn]
  refine ⟨K, hgap, hsol, hcalls.trans ?_⟩
  linarith [show (C₁ + C₂) * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) =
    C₁ * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) +
      C₂ * epsF ^ (-(1 : ℝ) / 3) * Real.logb 2 (1 / epsG) by ring]

end GlobalConvergenceAndComplexity

end Papers.arxiv_2511_00680
