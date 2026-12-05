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

public import Papers.arxiv_2506_08181.GlobalConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Difference Gradient Approximations and Error Bounds

This module formalizes the central, forward, and backward finite-difference gradient approximation
schemes, their coordinatewise and Euclidean residual bounds, their Step 1.1 step-size consequences,
and their step-size monotonicity in the dimension-scaling exponent `β` from Subsection 3.3.1 and
Appendices A–B of `arXiv:2506.08181v1` over `EuclideanSpace ℝ (Fin n)`, proved under standard Lean
axioms:

- **Euclidean coordinate norm and dimension-exponent helpers**:
  `norm_le_sqrt_dim_mul_of_abs_ofLp_le` and `rpow_dim_step_ident`.
- **Finite-difference gradient stencils**: `centralFDGrad`, `forwardFDGrad`, and `backwardFDGrad`,
  each equipped with `_def` and `@[simp, grind =]` coordinate `_apply` lemmas.
- **Central differences under Lipschitz Hessians**: coordinatewise error bound
  `abs_centralFDGrad_sub_grad_coord_le`, Euclidean residual bound
  `norm_gradResidual_centralFDGrad_le` (`‖E^G_j(x)‖ ≤ (√n L_j / 6) * h ^ 2`), and inner-step
  bound `norm_gradResidual_centralFDGrad_step` with `κ̄_G = L * n ^ ((1 - 2 * β) / 2)`.
- **First-order differences under quadratic Taylor bounds**: `HasQuadGradBound`, its derivation
  `hasQuadGradBound_of_lipschitz_grad` from Lipschitz-continuous gradients via the fundamental
  theorem of calculus, Euclidean residual bounds `norm_gradResidual_forwardFDGrad_le`,
  `norm_gradResidual_backwardFDGrad_le`, and `norm_gradResidual_centralFDGrad_le_of_quadBound`
  (`‖E^G_j(x)‖ ≤ (√n L̄_j / 2) * h`), and unified inner-step bound
  `norm_gradResidual_step_of_quadBound`.
- **Step-size stability in `β`**: `centralFDStep_antitone_beta` and `quadBoundFDStep_antitone_beta`
  establishing antitonicity of the prescribed step sizes with respect to `β`.

## Main declarations

- `Papers.arxiv_2506_08181.norm_le_sqrt_dim_mul_of_abs_ofLp_le`,
  `Papers.arxiv_2506_08181.rpow_dim_step_ident`
- `Papers.arxiv_2506_08181.centralFDGrad`, `Papers.arxiv_2506_08181.forwardFDGrad`,
  `Papers.arxiv_2506_08181.backwardFDGrad`
- `Papers.arxiv_2506_08181.abs_centralFDGrad_sub_grad_coord_le`,
  `Papers.arxiv_2506_08181.norm_gradResidual_centralFDGrad_le`,
  `Papers.arxiv_2506_08181.norm_gradResidual_centralFDGrad_step`
- `Papers.arxiv_2506_08181.HasQuadGradBound`,
  `Papers.arxiv_2506_08181.hasQuadGradBound_of_lipschitz_grad`,
  `Papers.arxiv_2506_08181.norm_gradResidual_forwardFDGrad_le`,
  `Papers.arxiv_2506_08181.norm_gradResidual_backwardFDGrad_le`,
  `Papers.arxiv_2506_08181.norm_gradResidual_centralFDGrad_le_of_quadBound`,
  `Papers.arxiv_2506_08181.norm_gradResidual_step_of_quadBound`
- `Papers.arxiv_2506_08181.centralFDStep_antitone_beta`,
  `Papers.arxiv_2506_08181.quadBoundFDStep_antitone_beta`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Subsection 3.3.1, lines 1072–1132, and Appendices A–B, lines 1481–1542):
- Lemma 3.9 (`\label{lem:2.378}`, lines 1077–1091 and 1481–1504): `centralFDGrad`,
  `abs_centralFDGrad_sub_grad_coord_le`, `norm_gradResidual_centralFDGrad_le`,
  `norm_gradResidual_centralFDGrad_step`.
- Quadratic Taylor upper-bound hypothesis and Lipschitz-gradient sufficiency (`\label{eq:o90}`,
  lines 1096–1104): `HasQuadGradBound`, `hasQuadGradBound_of_lipschitz_grad`.
- Lemma 3.10 (`\label{lem:2.37890}`,
  lines 1099–1126 and 1506–1542): `forwardFDGrad`, `backwardFDGrad`,
  `norm_gradResidual_forwardFDGrad_le`, `norm_gradResidual_backwardFDGrad_le`,
  `norm_gradResidual_centralFDGrad_le_of_quadBound`, `norm_gradResidual_step_of_quadBound`.
- Remark 3.11 (lines 1129–1131): `centralFDStep_antitone_beta`, `quadBoundFDStep_antitone_beta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient

section FiniteDifferenceHelpers

/-- Euclidean norm bound on `EuclideanSpace ℝ (Fin n)` from a uniform coordinate bound: if `0 ≤ c`
and `|v.ofLp i| ≤ c` for every `i : Fin n`, then `‖v‖ ≤ Real.sqrt n * c`. -/
theorem norm_le_sqrt_dim_mul_of_abs_ofLp_le {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c)
    (hcoord : ∀ i : Fin n, |v.ofLp i| ≤ c) :
    ‖v‖ ≤ Real.sqrt n * c := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt n * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, c ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * c ^ 2 := by simp
      _ = (Real.sqrt n * c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnn : 0 ≤ Real.sqrt n * c := mul_nonneg (Real.sqrt_nonneg _) hc
  nlinarith [norm_nonneg v]

private theorem inner_single_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v.ofLp i := by
  simp [EuclideanSpace.inner_single_right]

private theorem norm_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

/-- Dimension-exponent identity
`Real.sqrt n / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) = (n : ℝ) ^ ((1 - 2 * β) / 2) / α ^ ((i : ℤ) - 1)`
for `n ≥ 1` and `1 < α`. -/
theorem rpow_dim_step_ident {n : ℕ} [NeZero n] {β α : ℝ} (hα : 1 < α) (i : ℕ) :
    Real.sqrt n / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) =
      (n : ℝ) ^ ((1 - 2 * β) / 2) / α ^ ((i : ℤ) - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα_ne : α ^ ((i : ℤ) - 1) ≠ 0 := (zpow_pos (zero_lt_one.trans hα) _).ne'
  have hn_sqrt : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have hexp : (1 - 2 * β) / 2 = (1 / 2 : ℝ) - β := by ring
  rw [hn_sqrt, hexp, Real.rpow_sub hn_pos]
  field_simp [hα_ne, (Real.rpow_pos_of_pos hn_pos β).ne']

end FiniteDifferenceHelpers

section GradientStencilsAndCentralBounds

/-- Central finite-difference gradient approximation of objective `F` with step size `h > 0`:
`(centralFDGrad F h x j).ofLp i = (F_j(x + h e_i) - F_j(x - h e_i)) / (2 * h)`. -/
noncomputable def centralFDGrad {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (F (x + h • EuclideanSpace.single i (1 : ℝ)) j -
      F (x - h • EuclideanSpace.single i (1 : ℝ)) j) / (2 * h)

/-- Definitional unfolding of `centralFDGrad`. -/
theorem centralFDGrad_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    centralFDGrad F h x j = WithLp.toLp 2 fun i : Fin n ↦
      (F (x + h • EuclideanSpace.single i (1 : ℝ)) j -
        F (x - h • EuclideanSpace.single i (1 : ℝ)) j) / (2 * h) := by
  rfl

/-- Coordinate evaluation of `centralFDGrad`. -/
@[simp, grind =]
theorem centralFDGrad_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    (centralFDGrad F h x j).ofLp i =
      (F (x + h • EuclideanSpace.single i (1 : ℝ)) j -
        F (x - h • EuclideanSpace.single i (1 : ℝ)) j) / (2 * h) := by
  rfl

/-- Forward finite-difference gradient approximation of objective `F` with step size `h > 0`:
`(forwardFDGrad F h x j).ofLp i = (F_j(x + h e_i) - F_j(x)) / h`. -/
noncomputable def forwardFDGrad {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (F (x + h • EuclideanSpace.single i (1 : ℝ)) j - F x j) / h

/-- Definitional unfolding of `forwardFDGrad`. -/
theorem forwardFDGrad_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    forwardFDGrad F h x j = WithLp.toLp 2 fun i : Fin n ↦
      (F (x + h • EuclideanSpace.single i (1 : ℝ)) j - F x j) / h := by
  rfl

/-- Coordinate evaluation of `forwardFDGrad`. -/
@[simp, grind =]
theorem forwardFDGrad_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    (forwardFDGrad F h x j).ofLp i =
      (F (x + h • EuclideanSpace.single i (1 : ℝ)) j - F x j) / h := by
  rfl

/-- Backward finite-difference gradient approximation of objective `F` with step size `h > 0`:
`(backwardFDGrad F h x j).ofLp i = (F_j(x) - F_j(x - h e_i)) / h`. -/
noncomputable def backwardFDGrad {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (F x j - F (x - h • EuclideanSpace.single i (1 : ℝ)) j) / h

/-- Definitional unfolding of `backwardFDGrad`. -/
theorem backwardFDGrad_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    backwardFDGrad F h x j = WithLp.toLp 2 fun i : Fin n ↦
      (F x j - F (x - h • EuclideanSpace.single i (1 : ℝ)) j) / h := by
  rfl

/-- Coordinate evaluation of `backwardFDGrad`. -/
@[simp, grind =]
theorem backwardFDGrad_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    (backwardFDGrad F h x j).ofLp i =
      (F x j - F (x - h • EuclideanSpace.single i (1 : ℝ)) j) / h := by
  rfl

/-- Coordinatewise error bound for the central finite-difference gradient under
`HasLipschitzHessian F L_vec` and `0 < h`:
`|(centralFDGrad F h x j - gradient (fun y ↦ F y j) x).ofLp i| ≤ (L_vec j / 6) * h ^ 2`. -/
theorem abs_centralFDGrad_sub_grad_coord_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    |(centralFDGrad F h x j - gradient (fun y ↦ F y j) x).ofLp i| ≤
      (L_vec j / 6) * h ^ 2 := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hp := abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x (x + h • ei)
  have hm := abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x (x - h • ei)
  have hsub_p : (x + h • ei) - x = h • ei := add_sub_cancel_left x (h • ei)
  have hsub_m : (x - h • ei) - x = -(h • ei) := sub_sub_cancel_left x (h • ei)
  rw [hsub_p, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hp
  rw [hsub_m, norm_neg, norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hm
  have hquad_eq :
      ⟪hessianOp (fun y ↦ F y j) x (-(h • ei)), -(h • ei)⟫_ℝ =
        ⟪hessianOp (fun y ↦ F y j) x (h • ei), h • ei⟫_ℝ := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hlin_p : ⟪gradient (fun y ↦ F y j) x, h • ei⟫_ℝ =
      h * (gradient (fun y ↦ F y j) x).ofLp i := by
    rw [inner_smul_right, inner_single_right]
  have hlin_m : ⟪gradient (fun y ↦ F y j) x, -(h • ei)⟫_ℝ =
      -(h * (gradient (fun y ↦ F y j) x).ofLp i) := by
    rw [inner_neg_right, hlin_p]
  rw [hlin_p] at hp
  rw [hlin_m, hquad_eq] at hm
  have hdiff_abs :
      |F (x + h • ei) j - F (x - h • ei) j - 2 * h * (gradient (fun y ↦ F y j) x).ofLp i| ≤
        (L_vec j / 3) * h ^ 3 := by
    have hsplit :
        F (x + h • ei) j - F (x - h • ei) j - 2 * h * (gradient (fun y ↦ F y j) x).ofLp i =
          (F (x + h • ei) j - F x j - h * (gradient (fun y ↦ F y j) x).ofLp i -
              (1 / 2 : ℝ) * ⟪hessianOp (fun y ↦ F y j) x (h • ei), h • ei⟫_ℝ) -
            (F (x - h • ei) j - F x j - -(h * (gradient (fun y ↦ F y j) x).ofLp i) -
              (1 / 2 : ℝ) * ⟪hessianOp (fun y ↦ F y j) x (h • ei), h • ei⟫_ℝ) := by
      ring
    rw [hsplit]
    linarith [abs_sub (F (x + h • ei) j - F x j - h * (gradient (fun y ↦ F y j) x).ofLp i -
        (1 / 2 : ℝ) * ⟪hessianOp (fun y ↦ F y j) x (h • ei), h • ei⟫_ℝ)
      (F (x - h • ei) j - F x j - -(h * (gradient (fun y ↦ F y j) x).ofLp i) -
        (1 / 2 : ℝ) * ⟪hessianOp (fun y ↦ F y j) x (h • ei), h • ei⟫_ℝ)]
  have hcoord :
      (centralFDGrad F h x j - gradient (fun y ↦ F y j) x).ofLp i =
        (F (x + h • ei) j - F (x - h • ei) j -
          2 * h * (gradient (fun y ↦ F y j) x).ofLp i) / (2 * h) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, centralFDGrad_apply, ei]
    have h2h : (2 * h : ℝ) ≠ 0 := by positivity
    field_simp [h2h]
  rw [hcoord, abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_iff₀ (by positivity)]
  linarith [show (L_vec j / 6) * h ^ 2 * (2 * h) = (L_vec j / 3) * h ^ 3 from by ring]

/-- Euclidean residual bound for the central finite-difference gradient under
`HasLipschitzHessian F L_vec` and `0 < h`:
`‖gradResidual F (centralFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_vec j / 6) * h ^ 2`. -/
theorem norm_gradResidual_centralFDGrad_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖gradResidual F (centralFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_vec j / 6) * h ^ 2 := by
  rw [← norm_sub_grad_eq_gradResidual]
  have hc : 0 ≤ (L_vec j / 6) * h ^ 2 := by have := hF.nonneg j; positivity
  exact (norm_le_sqrt_dim_mul_of_abs_ofLp_le hc
    (abs_centralFDGrad_sub_grad_coord_le hF hh x j)).trans_eq (by ring)

/-- Inner-step residual bound for `centralFDGrad` under `HasLipschitzHessian F L_vec`: taking
`h = Real.sqrt 6 * ‖x_curr - x_prev‖ / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ)` with
`0 ≤ β`, `1 < α`, and `x_curr ≠ x_prev` yields
`‖gradResidual F (centralFDGrad F h x_curr) x_curr j‖ ≤`
`(maxLipschitzConst L_vec * n ^ ((1 - 2 * β) / 2)) / α ^ (i - 1) * ‖x_curr - x_prev‖ ^ 2`. -/
theorem norm_gradResidual_centralFDGrad_step {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {β α : ℝ} (_hβ : 0 ≤ β) (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev) (j : Fin m) :
    let h := Real.sqrt 6 * ‖x_curr - x_prev‖ /
      ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ)
    ‖gradResidual F (centralFDGrad F h x_curr) x_curr j‖ ≤
      (maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
        ‖x_curr - x_prev‖ ^ 2 := by
  intro h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hden_base : 0 < (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β) (zpow_pos (zero_lt_one.trans hα) _)
  have hden_pos : 0 < ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hden_base _
  have hdx_pos : 0 < ‖x_curr - x_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh_pos : 0 < h := div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hdx_pos) hden_pos
  have hsq_den : (((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ)) ^ 2 =
      (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hden_base.le]
    norm_num
  have hh_sq : h ^ 2 = 6 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)) := by
    simp only [h, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), hsq_den]
  have hLj_le : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
  calc
    ‖gradResidual F (centralFDGrad F h x_curr) x_curr j‖
        ≤ (Real.sqrt n * L_vec j / 6) * h ^ 2 :=
          norm_gradResidual_centralFDGrad_le hF hh_pos x_curr j
    _ = L_vec j * (Real.sqrt n / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) *
          ‖x_curr - x_prev‖ ^ 2 := by rw [hh_sq]; ring
    _ = (L_vec j * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ ^ 2 := by rw [rpow_dim_step_ident hα i]; ring
    _ ≤ (maxLipschitzConst L_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ ^ 2 := by
        have := (zpow_pos (zero_lt_one.trans hα) ((i : ℤ) - 1)).le
        have := (Real.rpow_pos_of_pos hn_pos ((1 - 2 * β) / 2)).le
        gcongr

end GradientStencilsAndCentralBounds

section QuadraticGradBoundAndStability

/-- Quadratic first-order Taylor upper-bound condition on `F`: every component `F · j` is
differentiable and satisfies `0 ≤ L_bar_vec j` and
`|F y j - F x j - ⟪∇ F_j(x), y - x⟫_ℝ| ≤ (L_bar_vec j / 2) * ‖y - x‖ ^ 2` for all `x, y`. -/
def HasQuadGradBound {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (L_bar_vec : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, Differentiable ℝ (fun y ↦ F y j) ∧ 0 ≤ L_bar_vec j ∧
    ∀ x y : EuclideanSpace ℝ (Fin n),
      |F y j - F x j - ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ| ≤
        (L_bar_vec j / 2) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `HasQuadGradBound`. -/
theorem hasQuadGradBound_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (L_bar_vec : Fin m → ℝ) :
    HasQuadGradBound F L_bar_vec =
      (∀ j : Fin m, Differentiable ℝ (fun y ↦ F y j) ∧ 0 ≤ L_bar_vec j ∧
        ∀ x y : EuclideanSpace ℝ (Fin n),
          |F y j - F x j - ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ| ≤
            (L_bar_vec j / 2) * ‖y - x‖ ^ 2) := by
  rfl

/-- Logical characterization of `HasQuadGradBound`. -/
@[simp, grind =]
theorem hasQuadGradBound_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ} :
    HasQuadGradBound F L_bar_vec ↔
      ∀ j : Fin m, Differentiable ℝ (fun y ↦ F y j) ∧ 0 ≤ L_bar_vec j ∧
        ∀ x y : EuclideanSpace ℝ (Fin n),
          |F y j - F x j - ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ| ≤
            (L_bar_vec j / 2) * ‖y - x‖ ^ 2 := by
  rfl

/-- If every component `F · j` is differentiable and its gradient is `L_bar_vec j`-Lipschitz
continuous with `0 ≤ L_bar_vec j`, then `HasQuadGradBound F L_bar_vec` holds. -/
theorem hasQuadGradBound_of_lipschitz_grad {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ}
    (hdiff : ∀ j : Fin m, Differentiable ℝ (fun y ↦ F y j))
    (hnn : ∀ j : Fin m, 0 ≤ L_bar_vec j)
    (hlip : ∀ j : Fin m, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradient (fun z ↦ F z j) y - gradient (fun z ↦ F z j) x‖ ≤ L_bar_vec j * ‖y - x‖) :
    HasQuadGradBound F L_bar_vec := by
  rw [hasQuadGradBound_iff]
  intro j
  refine ⟨hdiff j, hnn j, fun x y ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x)) j - t * ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ
  let dφ : ℝ → ℝ := fun t ↦
    ⟪gradient (fun z ↦ F z j) (x + t • (y - x)) - gradient (fun z ↦ F z j) x, y - x⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt φ (dφ t) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) ((1 : ℝ) • (y - x)) t :=
        (hasDerivAt_id' t).smul_const (y - x)
      simpa only [one_smul] using h0.const_add x
    have hg := ((hdiff j) (x + t • (y - x))).hasGradientAt.hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ F (x + s • (y - x)) j)
        ⟪gradient (fun z ↦ F z j) (x + t • (y - x)), y - x⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hg.comp_hasDerivAt t hpath
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ)
        ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const _
    convert h1.sub h2 using 1
    simp only [dφ, inner_sub_left]
  have hcont_grad : Continuous (gradient (fun z ↦ F z j)) := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L_bar_vec j + 1), div_pos hε (by linarith [hnn j]), fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    calc
      ‖gradient (fun u ↦ F u j) w - gradient (fun u ↦ F u j) z‖
          ≤ L_bar_vec j * ‖w - z‖ := hlip j z w
      _ ≤ (L_bar_vec j + 1) * ‖w - z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_bar_vec j + 1) * (ε / (L_bar_vec j + 1)) :=
        mul_lt_mul_of_pos_left hw (by linarith [hnn j])
      _ = ε := mul_div_cancel₀ ε (by linarith [hnn j])
  have hcont_dφ : Continuous dφ := by
    refine Continuous.inner ?_ continuous_const
    exact (hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const
  have hftc : φ 1 - φ 0 = ∫ t in (0 : ℝ)..1, dφ t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) (hcont_dφ.intervalIntegrable 0 1)).symm
  have hφ_diff : φ 1 - φ 0 = F y j - F x j - ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ := by
    simp only [φ, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, add_sub_cancel]
    ring
  have hdφ_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |dφ t| ≤ (L_bar_vec j * ‖y - x‖ ^ 2) * t := by
    intro t ht
    have hcs := abs_real_inner_le_norm
      (gradient (fun z ↦ F z j) (x + t • (y - x)) - gradient (fun z ↦ F z j) x) (y - x)
    have hl := hlip j x (x + t • (y - x))
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hl
    calc
      |dφ t| ≤ (L_bar_vec j * (t * ‖y - x‖)) * ‖y - x‖ :=
        hcs.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      _ = (L_bar_vec j * ‖y - x‖ ^ 2) * t := by ring
  rw [← hφ_diff, hftc]
  calc
    |∫ t in (0 : ℝ)..1, dφ t| ≤ ∫ t in (0 : ℝ)..1, |dφ t| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (L_bar_vec j * ‖y - x‖ ^ 2) * t :=
      intervalIntegral.integral_mono_on zero_le_one
        (hcont_dφ.abs.intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) hdφ_abs
    _ = (L_bar_vec j / 2) * ‖y - x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul (μ := MeasureTheory.volume)
        (L_bar_vec j * ‖y - x‖ ^ 2) (fun t : ℝ ↦ t), integral_id]
      ring

private theorem norm_gradResidual_le_of_coord_quadBound {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ}
    (hq : HasQuadGradBound F L_bar_vec) {h : ℝ} (hh : 0 < h)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m)
    (hcoord : ∀ i : Fin n,
      |(g j - gradient (fun y ↦ F y j) x).ofLp i| ≤ (L_bar_vec j / 2) * h) :
    ‖gradResidual F g x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h := by
  have hqj := hasQuadGradBound_iff.mp hq j
  rw [← norm_sub_grad_eq_gradResidual]
  have hc : 0 ≤ (L_bar_vec j / 2) * h := by have := hqj.2.1; positivity
  exact (norm_le_sqrt_dim_mul_of_abs_ofLp_le hc hcoord).trans_eq (by ring)

/-- Forward finite-difference residual bound under `HasQuadGradBound F L_bar_vec` and `0 < h`:
`‖gradResidual F (forwardFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h`. -/
theorem norm_gradResidual_forwardFDGrad_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ}
    (hq : HasQuadGradBound F L_bar_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖gradResidual F (forwardFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h := by
  refine norm_gradResidual_le_of_coord_quadBound hq hh x j fun i ↦ ?_
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hb := (hasQuadGradBound_iff.mp hq j).2.2 x (x + h • ei)
  rw [add_sub_cancel_left, inner_smul_right, inner_single_right, norm_smul,
    Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hb
  have hcoord :
      (forwardFDGrad F h x j - gradient (fun y ↦ F y j) x).ofLp i =
        (F (x + h • ei) j - F x j - h * (gradient (fun y ↦ F y j) x).ofLp i) / h := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, forwardFDGrad_apply, ei]
    field_simp [hh.ne']
  rw [hcoord, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  linarith [show (L_bar_vec j / 2) * h * h = (L_bar_vec j / 2) * h ^ 2 from by ring]

/-- Backward finite-difference residual bound under `HasQuadGradBound F L_bar_vec` and `0 < h`:
`‖gradResidual F (backwardFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h`. -/
theorem norm_gradResidual_backwardFDGrad_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ}
    (hq : HasQuadGradBound F L_bar_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖gradResidual F (backwardFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h := by
  refine norm_gradResidual_le_of_coord_quadBound hq hh x j fun i ↦ ?_
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hb := (hasQuadGradBound_iff.mp hq j).2.2 x (x - h • ei)
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, inner_single_right, norm_neg,
    norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hb
  have hcoord :
      (backwardFDGrad F h x j - gradient (fun y ↦ F y j) x).ofLp i =
        -(F (x - h • ei) j - F x j - -(h * (gradient (fun y ↦ F y j) x).ofLp i)) / h := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, backwardFDGrad_apply, ei]
    field_simp [hh.ne']
    ring
  rw [hcoord, abs_div, abs_neg, abs_of_pos hh, div_le_iff₀ hh]
  linarith [show (L_bar_vec j / 2) * h * h = (L_bar_vec j / 2) * h ^ 2 from by ring]

/-- Central finite-difference residual bound under the first-order condition
`HasQuadGradBound F L_bar_vec` and `0 < h`:
`‖gradResidual F (centralFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h`. -/
theorem norm_gradResidual_centralFDGrad_le_of_quadBound {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ}
    (hq : HasQuadGradBound F L_bar_vec) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖gradResidual F (centralFDGrad F h x) x j‖ ≤ (Real.sqrt n * L_bar_vec j / 2) * h := by
  refine norm_gradResidual_le_of_coord_quadBound hq hh x j fun i ↦ ?_
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hp := (hasQuadGradBound_iff.mp hq j).2.2 x (x + h • ei)
  have hm := (hasQuadGradBound_iff.mp hq j).2.2 x (x - h • ei)
  rw [add_sub_cancel_left, inner_smul_right, inner_single_right, norm_smul,
    Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hp
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, inner_single_right, norm_neg,
    norm_smul, Real.norm_of_nonneg hh.le, norm_single_one, mul_one] at hm
  have hcoord :
      (centralFDGrad F h x j - gradient (fun y ↦ F y j) x).ofLp i =
        ((F (x + h • ei) j - F x j - h * (gradient (fun y ↦ F y j) x).ofLp i) -
          (F (x - h • ei) j - F x j - -(h * (gradient (fun y ↦ F y j) x).ofLp i))) / (2 * h) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, centralFDGrad_apply, ei]
    have h2h : (2 * h : ℝ) ≠ 0 := by positivity
    field_simp [h2h]
    ring
  rw [hcoord, abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_iff₀ (by positivity)]
  have htri := abs_sub (F (x + h • ei) j - F x j - h * (gradient (fun y ↦ F y j) x).ofLp i)
    (F (x - h • ei) j - F x j - -(h * (gradient (fun y ↦ F y j) x).ofLp i))
  linarith [show (L_bar_vec j / 2) * h * (2 * h) = L_bar_vec j * h ^ 2 from by ring]

private theorem quadBound_step_scale {n m : ℕ} [NeZero n] [NeZero m]
    {L_bar_vec : Fin m → ℝ} {β α : ℝ} (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (j : Fin m)
    {r : ℝ} (hr : r ≤ (Real.sqrt n * L_bar_vec j / 2) *
      (2 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1)))) :
    r ≤ (maxLipschitzConst L_bar_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
      ‖x_curr - x_prev‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLj_le : L_bar_vec j ≤ maxLipschitzConst L_bar_vec := le_maxLipschitzConst L_bar_vec j
  calc
    r ≤ (Real.sqrt n * L_bar_vec j / 2) *
          (2 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) := hr
    _ = L_bar_vec j * (Real.sqrt n / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))) *
          ‖x_curr - x_prev‖ ^ 2 := by ring
    _ = (L_bar_vec j * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ ^ 2 := by rw [rpow_dim_step_ident hα i]; ring
    _ ≤ (maxLipschitzConst L_bar_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)) / α ^ ((i : ℤ) - 1) *
          ‖x_curr - x_prev‖ ^ 2 := by
        have := (zpow_pos (zero_lt_one.trans hα) ((i : ℤ) - 1)).le
        have := (Real.rpow_pos_of_pos hn_pos ((1 - 2 * β) / 2)).le
        gcongr

/-- Inner-step residual bounds under `HasQuadGradBound F L_bar_vec`: taking
`h = 2 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))` with `0 ≤ β`, `1 < α`, and
`x_curr ≠ x_prev` ensures that `forwardFDGrad`, `backwardFDGrad`, and `centralFDGrad` all satisfy
`‖gradResidual F (g_FD) x_curr j‖ ≤ κ_G / α ^ (i - 1) * ‖x_curr - x_prev‖ ^ 2` with
`κ_G = maxLipschitzConst L_bar_vec * n ^ ((1 - 2 * β) / 2)`. -/
theorem norm_gradResidual_step_of_quadBound {n m : ℕ} [NeZero n] [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_bar_vec : Fin m → ℝ}
    (hq : HasQuadGradBound F L_bar_vec) {β α : ℝ} (_hβ : 0 ≤ β) (hα : 1 < α) (i : ℕ)
    {x_prev x_curr : EuclideanSpace ℝ (Fin n)} (hx : x_curr ≠ x_prev) (j : Fin m) :
    let h := 2 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β * α ^ ((i : ℤ) - 1))
    let κ_G := maxLipschitzConst L_bar_vec * (n : ℝ) ^ ((1 - 2 * β) / 2)
    ‖gradResidual F (forwardFDGrad F h x_curr) x_curr j‖ ≤
        κ_G / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2 ∧
      ‖gradResidual F (backwardFDGrad F h x_curr) x_curr j‖ ≤
        κ_G / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2 ∧
      ‖gradResidual F (centralFDGrad F h x_curr) x_curr j‖ ≤
        κ_G / α ^ ((i : ℤ) - 1) * ‖x_curr - x_prev‖ ^ 2 := by
  intro h κ_G
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hden_pos : 0 < (n : ℝ) ^ β * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β) (zpow_pos (zero_lt_one.trans hα) _)
  have hdx_pos : 0 < ‖x_curr - x_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh_pos : 0 < h := div_pos (by positivity) hden_pos
  exact ⟨quadBound_step_scale hα i j (norm_gradResidual_forwardFDGrad_le hq hh_pos x_curr j),
    quadBound_step_scale hα i j (norm_gradResidual_backwardFDGrad_le hq hh_pos x_curr j),
    quadBound_step_scale hα i j
      (norm_gradResidual_centralFDGrad_le_of_quadBound hq hh_pos x_curr j)⟩

/-- Antitonicity in `β` of the central finite-difference step size under `HasLipschitzHessian`:
for `n ≥ 1`, `1 < α`, and `β₁ ≤ β₂`, choosing smaller `β` yields a larger step size `h`, preventing
`h` from shrinking excessively with the dimension `n`. -/
theorem centralFDStep_antitone_beta {n : ℕ} [NeZero n] {α : ℝ} (hα : 1 < α) (i : ℕ)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    Real.sqrt 6 * ‖x_curr - x_prev‖ /
        ((n : ℝ) ^ β₂ * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt 6 * ‖x_curr - x_prev‖ /
        ((n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
  have hα_pow : 0 < α ^ ((i : ℤ) - 1) := zpow_pos (zero_lt_one.trans hα) _
  have hden1 : 0 < (n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β₁) hα_pow
  have hle_base : (n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1) ≤ (n : ℝ) ^ β₂ * α ^ ((i : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_ge1 hβ) hα_pow.le
  have hle_rpow :
      ((n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) ≤
        ((n : ℝ) ^ β₂ * α ^ ((i : ℤ) - 1)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hden1.le hle_base (by norm_num)
  exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (Real.rpow_pos_of_pos hden1 _) hle_rpow

/-- Antitonicity in `β` of the quadratic-bound finite-difference step size: for `n ≥ 1`, `1 < α`,
and `β₁ ≤ β₂`, choosing smaller `β` yields a larger step size `h`. -/
theorem quadBoundFDStep_antitone_beta {n : ℕ} [NeZero n] {α : ℝ} (hα : 1 < α) (i : ℕ)
    (x_prev x_curr : EuclideanSpace ℝ (Fin n)) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    2 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β₂ * α ^ ((i : ℤ) - 1)) ≤
      2 * ‖x_curr - x_prev‖ ^ 2 / ((n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1)) := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
  have hα_pow : 0 < α ^ ((i : ℤ) - 1) := zpow_pos (zero_lt_one.trans hα) _
  have hden1 : 0 < (n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos β₁) hα_pow
  have hle_base : (n : ℝ) ^ β₁ * α ^ ((i : ℤ) - 1) ≤ (n : ℝ) ^ β₂ * α ^ ((i : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_ge1 hβ) hα_pow.le
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (sq_nonneg _)) hden1 hle_base

end QuadraticGradBoundAndStability

end Papers.arxiv_2506_08181
