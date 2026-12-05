module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixiao Wang, Zishan Shao, Ting Jiang,
   Aditya Devarakonda, "Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized
   Linear Models", arXiv:2510.19999 (v1), https://arxiv.org/abs/2510.19999. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_19999.ECCDAlgorithm

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Taylor-Approximate Update Error Bound, Strong Rule Screening, and Convergence Check

This module formalizes the Taylor-approximate coordinate update error bound (Theorem 1 and
Appendix A.3), concrete Bernoulli logistic and Gaussian specializations, sequential strong rule
active-set screening with KKT re-entry verification (Section 3.3 and Algorithm 6), and the
deviance-based block convergence check (Appendix B.1, Algorithm 3) from Wang, Shao, Jiang, and
Devarakonda (`arXiv:2510.19999v1`), under standard Lean axioms.

## Main declarations

- **True vs. Taylor-Approximate ECCD Quantities**: `eccdTrueNum`, `eccdTrueDen`,
  `eccdTrueInterimStep`, `eccdTrueNum_eq_coordGrad`, `eccdTrueDen_eq_coordHess`.
- **1D Taylor & Mean-Value Remainder Estimates**: `varFn_sub_abs_le_of_hasBoundedDerivs`,
  `meanFn_taylor_remainder_abs_le`, `eccdNum_sub_eccdTrueNum_abs_le`,
  `eccdTrueDen_sub_eccdDen_abs_le`, `eccdTrueNum_abs_le`, `eccdTrueDen_abs_le`,
  `abs_div_sub_div_le_of_pos_bounds`, `fraction_diff_naive_bound_false`.
- **Theorem 1 Error Bounds**: `taylor_update_error_bound_sharp` (sharp `√n` and `L_∞`-free
  quadratic term), `taylor_update_error_bound` (literal Equations (31)-(32) bound for `1 ≤ n`),
  `taylor_update_error_bound_linear_quad` (main-text Equation (14) `C₁ * θ_max + C₂ * θ_max ^ 2`),
  `taylor_update_error_bound_of_lt_one`.
- **GLM Specializations & Non-Degenerate Witness**: `taylor_update_error_bound_bernoulli`,
  `eccdInterimStep_gaussian_eq_true`, `taylor_update_error_bound_gaussian`,
  `bernoulli_taylor_bound_witness`.
- **Sequential Strong Rule & Deviance Convergence Check**: `strongRuleDiscards`,
  `strongRule_safe_of_grad_lip`, `isElasticNetKKT_activeSet_iff`, `devianceQuadIntercept`,
  `devianceQuadCoord`, `devianceMaxCoord`, `devianceBlockConverged`.

## Source correspondence

Anchored to `arXiv:2510.19999v1`:
- Section 5, Theorem 1, Equation (14) (`\label{thm:taylor-bound}`, `text/analysis.tex`) and
  Appendix A.3, Equations (31)-(51) (`\label{prf:taylor-bound}`, `text/appendix_theory.tex`):
  `eccdTrueNum`, `eccdTrueDen`, `eccdTrueInterimStep`, `taylor_update_error_bound_sharp`,
  `taylor_update_error_bound`, `taylor_update_error_bound_linear_quad`,
  `taylor_update_error_bound_bernoulli`, `taylor_update_error_bound_gaussian`,
  `bernoulli_taylor_bound_witness`.
- Section 3.3, Equation (8) (`\label{thm:kkt}`, `text/preliminary.tex`) and Appendix B.2,
  Algorithm 6 (`\label{alg:pathwise-eccd}`, `text/appendix_algorithm.tex`):
  `strongRuleDiscards`, `strongRule_safe_of_grad_lip`, `isElasticNetKKT_activeSet_iff`.
- Appendix B.1, Algorithm 3 (`\label{alg:deviance-convergence}`, `text/appendix_algorithm.tex`):
  `devianceQuadIntercept`, `devianceQuadCoord`, `devianceQuadCoord_eq_neg_coordHess`,
  `devianceMaxCoord`, `devianceBlockConverged`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_19999

/-! ### True vs. Taylor-Approximate ECCD Quantities -/

section TrueECCDQuantities

/-- Exact (unapproximated) coordinate numerator `ϕ̃_{j_ℓ}` evaluated at the intermediate block
iterate `blockIterate β_anchor idx Δβ ℓ` (Appendix A.3, Equation (37)). -/
noncomputable def eccdTrueNum {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  (1 / ((n : ℝ) * M.dispersion)) *
    ((∑ r : Fin n, y r * X r (idx ℓ)) -
      (∑ r : Fin n, X r (idx ℓ) *
        M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r))) -
    lam * (1 - α) * β_anchor (idx ℓ)

/-- Definitional unfolding of `eccdTrueNum`. -/
theorem eccdTrueNum_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        ((∑ r : Fin n, y r * X r (idx ℓ)) -
          (∑ r : Fin n, X r (idx ℓ) *
            M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r))) -
        lam * (1 - α) * β_anchor (idx ℓ) := rfl

/-- Residual-form expansion of `eccdTrueNum`. -/
theorem eccdTrueNum_eq_sum_residual {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        (∑ r : Fin n,
          (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
            X r (idx ℓ)) -
        lam * (1 - α) * β_anchor (idx ℓ) := by
  rw [eccdTrueNum_def, ← Finset.sum_sub_distrib]
  refine congrArg
    (fun z ↦ (1 / ((n : ℝ) * M.dispersion)) * z - lam * (1 - α) * β_anchor (idx ℓ))
    (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- Relation between `eccdTrueNum` and `coordGrad` at `blockIterate β_anchor idx Δβ ℓ`. -/
theorem eccdTrueNum_eq_coordGrad {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      (1 / (n : ℝ)) * coordGrad M X y β₀ (blockIterate β_anchor idx Δβ ℓ) (idx ℓ) -
        lam * (1 - α) * β_anchor (idx ℓ) := by
  rw [eccdTrueNum_eq_sum_residual, coordGrad_def, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Exact (unfrozen) coordinate denominator `ψ̃_{j_ℓ}` evaluated at the intermediate block
iterate `blockIterate β_anchor idx Δβ ℓ` (Appendix A.3, Equation (39)). -/
noncomputable def eccdTrueDen {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  (1 / ((n : ℝ) * M.dispersion)) *
    (∑ r : Fin n,
      M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) * (X r (idx ℓ)) ^ 2) +
    lam * (1 - α)

/-- Definitional unfolding of `eccdTrueDen`. -/
theorem eccdTrueDen_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        (∑ r : Fin n,
          M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
            (X r (idx ℓ)) ^ 2) +
        lam * (1 - α) := rfl

/-- Relation between `eccdTrueDen` and `coordHess` at `blockIterate β_anchor idx Δβ ℓ`. -/
theorem eccdTrueDen_eq_coordHess {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ =
      -(1 / (n : ℝ)) * coordHess M X β₀ (blockIterate β_anchor idx Δβ ℓ) (idx ℓ) +
        lam * (1 - α) := by
  rw [eccdTrueDen_def, coordHess_def, neg_mul_neg, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (· + lam * (1 - α)) (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- Lower bound `λ * (1 - α) ≤ eccdDen` when `M.varFn ≥ 0` and `M.dispersion > 0`. -/
theorem eccdDen_ge_mul {n p s : ℕ} {M : CanonicalGLM} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (hdisp : 0 < M.dispersion) :
    lam * (1 - α) ≤ eccdDen M X lam α β₀ β_anchor idx ℓ := by
  rw [eccdDen_def]
  have hsum :
      0 ≤ (1 / ((n : ℝ) * M.dispersion)) *
        ∑ r : Fin n, M.varFn (linearPredictor X β₀ β_anchor r) * (X r (idx ℓ)) ^ 2 := by
    have h1 : 0 ≤ 1 / ((n : ℝ) * M.dispersion) := by positivity
    have h2 :
        0 ≤ ∑ r : Fin n, M.varFn (linearPredictor X β₀ β_anchor r) * (X r (idx ℓ)) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hvar _) (sq_nonneg _)
    exact mul_nonneg h1 h2
  linarith

/-- Lower bound `λ * (1 - α) ≤ eccdTrueDen` when `M.varFn ≥ 0` and `M.dispersion > 0`. -/
theorem eccdTrueDen_ge_mul {n p s : ℕ} {M : CanonicalGLM} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (hdisp : 0 < M.dispersion) :
    lam * (1 - α) ≤ eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ := by
  rw [eccdTrueDen_def]
  have hsum :
      0 ≤ (1 / ((n : ℝ) * M.dispersion)) *
        ∑ r : Fin n,
          M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
            (X r (idx ℓ)) ^ 2 := by
    have h1 : 0 ≤ 1 / ((n : ℝ) * M.dispersion) := by positivity
    have h2 :
        0 ≤ ∑ r : Fin n,
          M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
            (X r (idx ℓ)) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hvar _) (sq_nonneg _)
    exact mul_nonneg h1 h2
  linarith

/-- Exact unpenalized coordinate update `Δβ_{j_ℓ}^{true} = ϕ̃_{j_ℓ} / ψ̃_{j_ℓ}`
at block step `ℓ`. -/
noncomputable def eccdTrueInterimStep {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ /
    eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ

/-- Definitional unfolding of `eccdTrueInterimStep`. -/
theorem eccdTrueInterimStep_def {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdTrueInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ =
      eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ /
        eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ := rfl

end TrueECCDQuantities

/-! ### 1D Taylor & Mean-Value Remainder Estimates and Perturbation Bounds -/

section TaylorEstimates

/-- Nonnegativity of derivative bounds `M₂` and `M₃` from `M.HasBoundedDerivs d3 M₂ M₃`. -/
theorem hasBoundedDerivs_bounds_nonneg {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃) : 0 ≤ M₂ ∧ 0 ≤ M₃ :=
  ⟨(abs_nonneg (M.varFn 0)).trans (hM.2.1 0), (abs_nonneg (d3 0)).trans (hM.2.2 0)⟩

/-- First-order Lipschitz bound `|M.varFn (a + δ) - M.varFn a| ≤ M₃ * |δ|` under
`M.HasBoundedDerivs d3 M₂ M₃`. -/
theorem varFn_sub_abs_le_of_hasBoundedDerivs {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃) (a δ : ℝ) :
    |M.varFn (a + δ) - M.varFn a| ≤ M₃ * |δ| := by
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := M.varFn) (f' := d3)
    (s := Set.univ) (C := M₃)
    (fun x _ ↦ (hM.1.2 x).hasDerivWithinAt)
    (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hM.2.2 x)
    convex_univ (Set.mem_univ a) (Set.mem_univ (a + δ))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hlip

private lemma hasDerivAt_taylor_quad_aux {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃) (a δ c t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ M.meanFn (a + s * δ) - M.meanFn a - s * (M.varFn a * δ) + c * s ^ 2)
      ((M.varFn (a + t * δ) - M.varFn a) * δ + 2 * c * t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + s * δ) δ t := by
    simpa using ((hasDerivAt_id t).mul_const δ).const_add a
  have h2 : HasDerivAt (fun s : ℝ ↦ M.meanFn (a + s * δ)) (M.varFn (a + t * δ) * δ) t :=
    (hM.1.1.2.1 (a + t * δ)).comp t h1
  have h3 : HasDerivAt (fun s : ℝ ↦ s * (M.varFn a * δ)) (M.varFn a * δ) t := by
    simpa using (hasDerivAt_id t).mul_const (M.varFn a * δ)
  have h4 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul c) using 1
    ring
  convert ((h2.sub_const (M.meanFn a)).sub h3).add h4 using 1
  ring

private lemma abs_varFn_diff_mul_le {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃) (a δ t : ℝ) (ht0 : 0 ≤ t) :
    |(M.varFn (a + t * δ) - M.varFn a) * δ| ≤ M₃ * δ ^ 2 * t := by
  have hlip := varFn_sub_abs_le_of_hasBoundedDerivs hM a (t * δ)
  calc
    |(M.varFn (a + t * δ) - M.varFn a) * δ|
        = |M.varFn (a + t * δ) - M.varFn a| * |δ| := abs_mul _ _
    _ ≤ (M₃ * |t * δ|) * |δ| := mul_le_mul_of_nonneg_right hlip (abs_nonneg δ)
    _ = M₃ * (|t| * |δ|) * |δ| := by rw [abs_mul]
    _ = M₃ * (t * |δ|) * |δ| := by rw [abs_of_nonneg ht0]
    _ = M₃ * (|δ| * |δ|) * t := by ring
    _ = M₃ * δ ^ 2 * t := by rw [← sq, sq_abs]

/-- Second-order Taylor remainder bound
`|M.meanFn (a + δ) - (M.meanFn a + M.varFn a * δ)| ≤ (M₃ / 2) * δ ^ 2` under
`M.HasBoundedDerivs d3 M₂ M₃`. -/
theorem meanFn_taylor_remainder_abs_le {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃) (a δ : ℝ) :
    |M.meanFn (a + δ) - (M.meanFn a + M.varFn a * δ)| ≤ (M₃ / 2) * δ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦
    M.meanFn (a + t * δ) - M.meanFn a - t * (M.varFn a * δ) + (-(M₃ / 2) * δ ^ 2) * t ^ 2
  have hg_antitone : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hasDerivAt_taylor_quad_aux hM a δ (-(M₃ / 2) * δ ^ 2) t).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_taylor_quad_aux hM a δ (-(M₃ / 2) * δ ^ 2) t).hasDerivWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    have hle := (abs_le.mp (abs_varFn_diff_mul_le hM a δ t ht'.1.le)).2
    linarith
  let h : ℝ → ℝ := fun t ↦
    M.meanFn (a + t * δ) - M.meanFn a - t * (M.varFn a * δ) + ((M₃ / 2) * δ ^ 2) * t ^ 2
  have hh_monotone : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hasDerivAt_taylor_quad_aux hM a δ ((M₃ / 2) * δ ^ 2) t).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_taylor_quad_aux hM a δ ((M₃ / 2) * δ ^ 2) t).hasDerivWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    have hge := (abs_le.mp (abs_varFn_diff_mul_le hM a δ t ht'.1.le)).1
    linarith
  have hg1 : g 1 ≤ g 0 := hg_antitone ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hh1 : h 0 ≤ h 1 := hh_monotone ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp only [zero_mul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  have hh0 : h 0 = 0 := by
    dsimp only [h]
    simp only [zero_mul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  rw [hg0] at hg1
  rw [hh0] at hh1
  dsimp only [g] at hg1
  dsimp only [h] at hh1
  simp only [one_mul, one_pow, mul_one] at hg1 hh1
  rw [abs_le]
  constructor <;> linarith

/-- Cardinality of `{i : Fin s | i < ℓ}` equals `ℓ.val`. -/
theorem card_filter_lt_fin {s : ℕ} (ℓ : Fin s) :
    (Finset.univ.filter (fun i : Fin s ↦ i < ℓ)).card = ℓ.val := by
  have himg :
      (Finset.univ.filter (fun i : Fin s ↦ i < ℓ)).image Fin.val = Finset.range ℓ.val := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hk; exact ⟨⟨k, lt_trans hk ℓ.isLt⟩, hk, rfl⟩
  rw [← Finset.card_range ℓ.val, ← himg, Finset.card_image_of_injective _ Fin.val_injective]

/-- Infinity-norm perturbation bound on the linear predictor along `blockIterate`:
`|z_r^{(k-1)s + ℓ} - z_r^{(k-1)s}| ≤ ℓ * θ_max * L_∞`. -/
theorem linearPredictor_blockIterate_sub_abs_le {n p s : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max L_inf : ℝ}
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hL : ∀ (r : Fin n) (i : Fin s), i < ℓ → |X r (idx i)| ≤ L_inf) (r : Fin n) :
    |linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
      linearPredictor X β₀ β_anchor r| ≤ (ℓ.val : ℝ) * θ_max * L_inf := by
  rw [linearPredictor_blockIterate, add_sub_cancel_left]
  calc
    |∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ), X r (idx i) * Δβ i|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ), |X r (idx i) * Δβ i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ), θ_max * L_inf := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hilt : i < ℓ := (Finset.mem_filter.mp hi).2
          rw [abs_mul, mul_comm]
          exact mul_le_mul (hθ i hilt) (hL r i hilt) (abs_nonneg _) hθ0
    _ = ((Finset.univ.filter (fun i : Fin s ↦ i < ℓ)).card : ℝ) * (θ_max * L_inf) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (ℓ.val : ℝ) * θ_max * L_inf := by
          rw [card_filter_lt_fin]; ring

/-- Squared Euclidean norm bound on the linear predictor perturbation `δ = X *ᵥ (β_step - β_anchor)`
when preceding columns are standardized (`∑ r, X_{r, idx i}^2 = n`):
`∑ r, δ_r^2 ≤ (ℓ * θ_max)^2 * n`. -/
theorem sum_sq_linearPredictor_blockIterate_sub_le {n p s : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) {θ_max : ℝ}
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hstd : ∀ i : Fin s, i < ℓ → ∑ r : Fin n, (X r (idx i)) ^ 2 = (n : ℝ)) :
    ∑ r : Fin n,
      (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
        linearPredictor X β₀ β_anchor r) ^ 2 ≤ ((ℓ.val : ℝ) * θ_max) ^ 2 * (n : ℝ) := by
  let S : Finset (Fin s) := Finset.univ.filter (fun i : Fin s ↦ i < ℓ)
  have hcard : (S.card : ℝ) = (ℓ.val : ℝ) := by
    dsimp only [S]; rw [card_filter_lt_fin]
  have hpoint :
      ∀ r : Fin n,
        (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
          linearPredictor X β₀ β_anchor r) ^ 2 ≤
        (∑ i ∈ S, (Δβ i) ^ 2) * (∑ i ∈ S, (X r (idx i)) ^ 2) := fun r ↦ by
    rw [linearPredictor_blockIterate, add_sub_cancel_left]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ Δβ i) (fun i ↦ X r (idx i))
    have hcomm :
        (∑ i ∈ S, Δβ i * X r (idx i)) = ∑ i ∈ S, X r (idx i) * Δβ i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rwa [hcomm] at hcs
  have hΔ_sum : ∑ i ∈ S, (Δβ i) ^ 2 ≤ (ℓ.val : ℝ) * θ_max ^ 2 := by
    calc
      ∑ i ∈ S, (Δβ i) ^ 2 ≤ ∑ _i ∈ S, θ_max ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hilt : i < ℓ := (Finset.mem_filter.mp hi).2
        have hsq : |Δβ i| ^ 2 ≤ θ_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hθ i hilt) 2
        rwa [sq_abs] at hsq
      _ = (S.card : ℝ) * θ_max ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (ℓ.val : ℝ) * θ_max ^ 2 := by rw [hcard]
  have hX_sum : ∑ r : Fin n, ∑ i ∈ S, (X r (idx i)) ^ 2 = (ℓ.val : ℝ) * (n : ℝ) := by
    rw [Finset.sum_comm]
    calc
      ∑ i ∈ S, ∑ r : Fin n, (X r (idx i)) ^ 2 = ∑ _i ∈ S, (n : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ hstd i (Finset.mem_filter.mp hi).2
      _ = (S.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (ℓ.val : ℝ) * (n : ℝ) := by rw [hcard]
  have hΔ_nonneg : 0 ≤ ∑ i ∈ S, (Δβ i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hn_nonneg : 0 ≤ (ℓ.val : ℝ) * (n : ℝ) := by positivity
  calc
    ∑ r : Fin n,
        (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
          linearPredictor X β₀ β_anchor r) ^ 2
        ≤ ∑ r : Fin n, (∑ i ∈ S, (Δβ i) ^ 2) * (∑ i ∈ S, (X r (idx i)) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ hpoint r
    _ = (∑ i ∈ S, (Δβ i) ^ 2) * (∑ r : Fin n, ∑ i ∈ S, (X r (idx i)) ^ 2) := by
          rw [← Finset.mul_sum]
    _ = (∑ i ∈ S, (Δβ i) ^ 2) * ((ℓ.val : ℝ) * (n : ℝ)) := by rw [hX_sum]
    _ ≤ ((ℓ.val : ℝ) * θ_max ^ 2) * ((ℓ.val : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hΔ_sum hn_nonneg
    _ = ((ℓ.val : ℝ) * θ_max) ^ 2 * (n : ℝ) := by ring

/-- Numerator Taylor approximation error bound (Appendix A.3, Equation (46)):
`|ϕ_{j_ℓ} - ϕ̃_{j_ℓ}| ≤ (M₃ / (2 * d(τ))) * ℓ^2 * θ_max^2 * L_∞`. -/
theorem eccdNum_sub_eccdTrueNum_abs_le {n p s : ℕ} {M : CanonicalGLM} {d3 : ℝ → ℝ}
    {M₂ M₃ : ℝ} (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max L_inf : ℝ}
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hL_col : ∀ r : Fin n, |X r (idx ℓ)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ i : Fin s, i < ℓ → ∑ r : Fin n, (X r (idx i)) ^ 2 = (n : ℝ)) :
    |eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ -
      eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      M₃ / (2 * M.dispersion) * (ℓ.val : ℝ) ^ 2 * θ_max ^ 2 * L_inf := by
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have hM3_nonneg : 0 ≤ M₃ := (hasBoundedDerivs_bounds_nonneg hM).2
  by_cases hn : n = 0
  · subst hn
    have hzero :
        eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ -
          eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ = 0 := by
      rw [eccdNum_def, eccdTrueNum_def]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      ring
    rw [hzero, abs_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiff :
        eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ -
          eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ =
        (1 / ((n : ℝ) * M.dispersion)) *
          ∑ r : Fin n,
            (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
              taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ) := by
      rw [eccdNum_def, eccdTrueNum_def]
      have hsub :
          ((∑ r : Fin n, y r * X r (idx ℓ)) -
              ∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) -
            ((∑ r : Fin n, y r * X r (idx ℓ)) -
              ∑ r : Fin n, X r (idx ℓ) *
                M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) =
          ∑ r : Fin n,
            (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
              taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ) := by
        calc
          ((∑ r : Fin n, y r * X r (idx ℓ)) -
              ∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) -
            ((∑ r : Fin n, y r * X r (idx ℓ)) -
              ∑ r : Fin n, X r (idx ℓ) *
                M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r))
            = (∑ r : Fin n, X r (idx ℓ) *
                M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) -
              (∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) := by ring
          _ = ∑ r : Fin n,
                (X r (idx ℓ) *
                  M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
                 X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) := by
                rw [← Finset.sum_sub_distrib]
          _ = ∑ r : Fin n,
                (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
                  taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ) :=
                Finset.sum_congr rfl fun r _ ↦ by ring
      calc
        (1 / ((n : ℝ) * M.dispersion)) *
            ((∑ r : Fin n, y r * X r (idx ℓ)) -
              ∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) -
            lam * (1 - α) * β_anchor (idx ℓ) -
          ((1 / ((n : ℝ) * M.dispersion)) *
            ((∑ r : Fin n, y r * X r (idx ℓ)) -
              ∑ r : Fin n, X r (idx ℓ) *
                M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) -
            lam * (1 - α) * β_anchor (idx ℓ))
          = (1 / ((n : ℝ) * M.dispersion)) *
              (((∑ r : Fin n, y r * X r (idx ℓ)) -
                ∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) -
              ((∑ r : Fin n, y r * X r (idx ℓ)) -
                ∑ r : Fin n, X r (idx ℓ) *
                  M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r))) := by ring
        _ = (1 / ((n : ℝ) * M.dispersion)) *
              ∑ r : Fin n,
                (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
                  taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ) := by rw [hsub]
    have hrem :
        ∀ r : Fin n,
          |M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
            taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r| ≤
          (M₃ / 2) *
            (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
              linearPredictor X β₀ β_anchor r) ^ 2 := fun r ↦ by
      rw [taylorMeanApprox_eq_firstOrder]
      have hrem0 := meanFn_taylor_remainder_abs_le hM
        (linearPredictor X β₀ β_anchor r)
        (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
          linearPredictor X β₀ β_anchor r)
      have hadd :
          linearPredictor X β₀ β_anchor r +
            (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
              linearPredictor X β₀ β_anchor r) =
          linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r := add_sub_cancel _ _
      rw [hadd] at hrem0
      simpa only [sub_add_eq_sub_sub] using hrem0
    have hsum_bound :
        |∑ r : Fin n,
          (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
            taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ)| ≤
        (M₃ / 2 * L_inf) * (((ℓ.val : ℝ) * θ_max) ^ 2 * (n : ℝ)) := by
      calc
        |∑ r : Fin n,
            (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
              taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ)|
            ≤ ∑ r : Fin n,
                |(M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
                  taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin n,
              ((M₃ / 2) *
                (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
                  linearPredictor X β₀ β_anchor r) ^ 2) * L_inf := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hrem r) (hL_col r) (abs_nonneg _) (by positivity)
        _ = (M₃ / 2 * L_inf) *
              ∑ r : Fin n,
                (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
                  linearPredictor X β₀ β_anchor r) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
        _ ≤ (M₃ / 2 * L_inf) * (((ℓ.val : ℝ) * θ_max) ^ 2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (sum_sq_linearPredictor_blockIterate_sub_le X β₀ β_anchor idx Δβ ℓ hθ hstd)
                (by positivity)
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) * M.dispersion))]
    calc
      1 / ((n : ℝ) * M.dispersion) *
          |∑ r : Fin n,
            (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
              taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ)|
          ≤ 1 / ((n : ℝ) * M.dispersion) *
              ((M₃ / 2 * L_inf) * (((ℓ.val : ℝ) * θ_max) ^ 2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = M₃ / (2 * M.dispersion) * (ℓ.val : ℝ) ^ 2 * θ_max ^ 2 * L_inf := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hd0 : M.dispersion ≠ 0 := hd.ne'
            field_simp

/-- Denominator Taylor approximation error bound (Appendix A.3, Equation (47)):
`|ψ̃_{j_ℓ} - ψ_{j_ℓ}| ≤ (M₃ / d(τ)) * ℓ * θ_max * L_∞`. -/
theorem eccdTrueDen_sub_eccdDen_abs_le {n p s : ℕ} {M : CanonicalGLM} {d3 : ℝ → ℝ}
    {M₂ M₃ : ℝ} (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max L_inf : ℝ}
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hL : ∀ (r : Fin n) (i : Fin s), i < ℓ → |X r (idx i)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd_ℓ : ∑ r : Fin n, (X r (idx ℓ)) ^ 2 = (n : ℝ)) :
    |eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ -
      eccdDen M X lam α β₀ β_anchor idx ℓ| ≤
      M₃ / M.dispersion * (ℓ.val : ℝ) * θ_max * L_inf := by
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have hM3_nonneg : 0 ≤ M₃ := (hasBoundedDerivs_bounds_nonneg hM).2
  by_cases hn : n = 0
  · subst hn
    have hzero :
        eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ -
          eccdDen M X lam α β₀ β_anchor idx ℓ = 0 := by
      rw [eccdTrueDen_def, eccdDen_def]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      ring
    rw [hzero, abs_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiff :
        eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ -
          eccdDen M X lam α β₀ β_anchor idx ℓ =
        (1 / ((n : ℝ) * M.dispersion)) *
          ∑ r : Fin n,
            (M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
              M.varFn (linearPredictor X β₀ β_anchor r)) * (X r (idx ℓ)) ^ 2 := by
      rw [eccdTrueDen_def, eccdDen_def]
      calc
        (1 / ((n : ℝ) * M.dispersion)) *
            (∑ r : Fin n,
              M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
                (X r (idx ℓ)) ^ 2) + lam * (1 - α) -
          ((1 / ((n : ℝ) * M.dispersion)) *
            (∑ r : Fin n,
              M.varFn (linearPredictor X β₀ β_anchor r) * (X r (idx ℓ)) ^ 2) + lam * (1 - α))
          = (1 / ((n : ℝ) * M.dispersion)) *
              ((∑ r : Fin n,
                M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
                  (X r (idx ℓ)) ^ 2) -
               (∑ r : Fin n,
                M.varFn (linearPredictor X β₀ β_anchor r) * (X r (idx ℓ)) ^ 2)) := by ring
        _ = (1 / ((n : ℝ) * M.dispersion)) *
              ∑ r : Fin n,
                (M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
                  M.varFn (linearPredictor X β₀ β_anchor r)) * (X r (idx ℓ)) ^ 2 := by
              rw [← Finset.sum_sub_distrib]
              exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by ring)
    have hvar_bound :
        ∀ r : Fin n,
          |M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
            M.varFn (linearPredictor X β₀ β_anchor r)| ≤
          M₃ * ((ℓ.val : ℝ) * θ_max * L_inf) := fun r ↦ by
      let a := linearPredictor X β₀ β_anchor r
      let δ := linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r - a
      have haδ : linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r = a + δ := by
        dsimp only [δ]; ring
      rw [haδ]
      calc
        |M.varFn (a + δ) - M.varFn a| ≤ M₃ * |δ| :=
          varFn_sub_abs_le_of_hasBoundedDerivs hM a δ
        _ ≤ M₃ * ((ℓ.val : ℝ) * θ_max * L_inf) :=
          mul_le_mul_of_nonneg_left
            (linearPredictor_blockIterate_sub_abs_le X β₀ β_anchor idx Δβ ℓ hθ0 hθ hL r)
            hM3_nonneg
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) * M.dispersion))]
    calc
      1 / ((n : ℝ) * M.dispersion) *
          |∑ r : Fin n,
            (M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
              M.varFn (linearPredictor X β₀ β_anchor r)) * (X r (idx ℓ)) ^ 2|
          ≤ 1 / ((n : ℝ) * M.dispersion) *
              ∑ r : Fin n,
                |(M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) -
                  M.varFn (linearPredictor X β₀ β_anchor r)) * (X r (idx ℓ)) ^ 2| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ 1 / ((n : ℝ) * M.dispersion) *
            ∑ r : Fin n,
              (M₃ * ((ℓ.val : ℝ) * θ_max * L_inf)) * (X r (idx ℓ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
            rw [abs_mul, abs_of_nonneg (sq_nonneg (X r (idx ℓ)))]
            exact mul_le_mul_of_nonneg_right (hvar_bound r) (sq_nonneg _)
      _ = 1 / ((n : ℝ) * M.dispersion) *
            ((M₃ * ((ℓ.val : ℝ) * θ_max * L_inf)) * ∑ r : Fin n, (X r (idx ℓ)) ^ 2) := by
            rw [← Finset.mul_sum]
      _ = 1 / ((n : ℝ) * M.dispersion) *
            ((M₃ * ((ℓ.val : ℝ) * θ_max * L_inf)) * (n : ℝ)) := by rw [hstd_ℓ]
      _ = M₃ / M.dispersion * (ℓ.val : ℝ) * θ_max * L_inf := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hd0 : M.dispersion ≠ 0 := hd.ne'
            field_simp

/-- Magnitude bound on the exact numerator `|ϕ̃_{j_ℓ}|` (Appendix A.3, Equation (48)):
`|ϕ̃_{j_ℓ}| ≤ R / (√n * d(τ)) + λ * (1 - α) * B`. -/
theorem eccdTrueNum_abs_le {n p s : ℕ} (hn : 0 < n) (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {R B : ℝ}
    (hdisp : 0 < M.dispersion)
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2) ≤ R)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hstd_ℓ : ∑ r : Fin n, (X r (idx ℓ)) ^ 2 = (n : ℝ)) :
    |eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hres_sq :
      ∑ r : Fin n,
        (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) ^ 2 ≤ R ^ 2 := by
    have hsq := (Real.sqrt_le_iff.mp hres).2
    refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_) hsq
    have hid :
        (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) ^ 2 =
          (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2 := by
      ring
    exact le_of_eq hid
  have hcs_sq :
      (∑ r : Fin n,
        (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
          X r (idx ℓ)) ^ 2 ≤ (R * Real.sqrt (n : ℝ)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r : Fin n ↦ y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r))
      (fun r : Fin n ↦ X r (idx ℓ))
    rw [hstd_ℓ] at hcs
    calc
      (∑ r : Fin n,
          (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
            X r (idx ℓ)) ^ 2
          ≤ (∑ r : Fin n,
              (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) ^ 2) *
              (n : ℝ) := hcs
      _ ≤ R ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hres_sq hn_pos.le
      _ = R ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      _ = (R * Real.sqrt (n : ℝ)) ^ 2 := by ring
  have hcs_abs :
      |∑ r : Fin n,
        (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
          X r (idx ℓ)| ≤ R * Real.sqrt (n : ℝ) := by
    have hsqrt_le :
        Real.sqrt ((∑ r : Fin n,
          (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
            X r (idx ℓ)) ^ 2) ≤ Real.sqrt ((R * Real.sqrt (n : ℝ)) ^ 2) :=
      Real.sqrt_le_sqrt hcs_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hR0 hsqrt_pos.le)] at hsqrt_le
  have hterm1 :
      |(1 / ((n : ℝ) * M.dispersion)) *
        ∑ r : Fin n,
          (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
            X r (idx ℓ)| ≤ R / (Real.sqrt (n : ℝ) * M.dispersion) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) * M.dispersion))]
    calc
      1 / ((n : ℝ) * M.dispersion) *
          |∑ r : Fin n,
            (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
              X r (idx ℓ)|
          ≤ 1 / ((n : ℝ) * M.dispersion) * (R * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs_abs (by positivity)
      _ = R * Real.sqrt (n : ℝ) / ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * M.dispersion) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
      _ = R / (Real.sqrt (n : ℝ) * M.dispersion) := by
            have hsq0 : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
            have hd0 : M.dispersion ≠ 0 := hdisp.ne'
            field_simp
  have h1α : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα1)
  have hterm2 : |lam * (1 - α) * β_anchor (idx ℓ)| ≤ lam * (1 - α) * B := by
    rw [abs_mul, abs_of_nonneg h1α]
    exact mul_le_mul_of_nonneg_left hB h1α
  rw [eccdTrueNum_eq_sum_residual]
  calc
    |(1 / ((n : ℝ) * M.dispersion)) *
        (∑ r : Fin n,
          (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
            X r (idx ℓ)) - lam * (1 - α) * β_anchor (idx ℓ)|
        ≤ |(1 / ((n : ℝ) * M.dispersion)) *
            ∑ r : Fin n,
              (y r - M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)) *
                X r (idx ℓ)| +
            |lam * (1 - α) * β_anchor (idx ℓ)| := abs_sub _ _
    _ ≤ R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B := add_le_add hterm1 hterm2

/-- Magnitude bound on the exact denominator `|ψ̃_{j_ℓ}|` (Appendix A.3, Equation (49)):
`|ψ̃_{j_ℓ}| ≤ M₂ / d(τ) + λ * (1 - α)`. -/
theorem eccdTrueDen_abs_le {n p s : ℕ} {M : CanonicalGLM} {d3 : ℝ → ℝ}
    {M₂ M₃ : ℝ} (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hstd_ℓ : ∑ r : Fin n, (X r (idx ℓ)) ^ 2 = (n : ℝ)) :
    |eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ| ≤ M₂ / M.dispersion + lam * (1 - α) := by
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have h1α : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα1)
  have hM2_nonneg : 0 ≤ M₂ := (hasBoundedDerivs_bounds_nonneg hM).1
  by_cases hn : n = 0
  · subst hn
    rw [eccdTrueDen_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, abs_of_nonneg h1α]
    have hdiv : 0 ≤ M₂ / M.dispersion := div_nonneg hM2_nonneg hd.le
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum_bound :
        |(1 / ((n : ℝ) * M.dispersion)) *
          ∑ r : Fin n,
            M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
              (X r (idx ℓ)) ^ 2| ≤ M₂ / M.dispersion := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) * M.dispersion))]
      calc
        1 / ((n : ℝ) * M.dispersion) *
            |∑ r : Fin n,
              M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
                (X r (idx ℓ)) ^ 2|
            ≤ 1 / ((n : ℝ) * M.dispersion) *
                ∑ r : Fin n,
                  |M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
                    (X r (idx ℓ)) ^ 2| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / ((n : ℝ) * M.dispersion) * ∑ r : Fin n, M₂ * (X r (idx ℓ)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
              rw [abs_mul, abs_of_nonneg (sq_nonneg (X r (idx ℓ)))]
              exact mul_le_mul_of_nonneg_right (hM.2.1 _) (sq_nonneg _)
        _ = 1 / ((n : ℝ) * M.dispersion) * (M₂ * ∑ r : Fin n, (X r (idx ℓ)) ^ 2) := by
              rw [← Finset.mul_sum]
        _ = 1 / ((n : ℝ) * M.dispersion) * (M₂ * (n : ℝ)) := by rw [hstd_ℓ]
        _ = M₂ / M.dispersion := by
              have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hd0 : M.dispersion ≠ 0 := hd.ne'
              field_simp
    rw [eccdTrueDen_def]
    calc
      |(1 / ((n : ℝ) * M.dispersion)) *
          (∑ r : Fin n,
            M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
              (X r (idx ℓ)) ^ 2) + lam * (1 - α)|
          ≤ |(1 / ((n : ℝ) * M.dispersion)) *
              (∑ r : Fin n,
                M.varFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) *
                  (X r (idx ℓ)) ^ 2)| + |lam * (1 - α)| := abs_add_le _ _
      _ ≤ M₂ / M.dispersion + lam * (1 - α) := by
            rw [abs_of_nonneg h1α]
            exact add_le_add_left hsum_bound (lam * (1 - α))

/-- Valid ratio-difference bound: when `0 < ψ_min`, `ψ_min ≤ ψ`, and `ψ_min ≤ ψ_true`,
`|ϕ / ψ - ϕ_true / ψ_true| ≤`
`(1 / ψ_min ^ 2) * (|ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true|)`. -/
theorem abs_div_sub_div_le_of_pos_bounds {ϕ ψ ϕ_true ψ_true ψ_min : ℝ}
    (hmin : 0 < ψ_min) (hψ : ψ_min ≤ ψ) (hψ_true : ψ_min ≤ ψ_true) :
    |ϕ / ψ - ϕ_true / ψ_true| ≤
      (1 / ψ_min ^ 2) * (|ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true|) := by
  have hψ_pos : 0 < ψ := lt_of_lt_of_le hmin hψ
  have hψt_pos : 0 < ψ_true := lt_of_lt_of_le hmin hψ_true
  have hprod_pos : 0 < ψ * ψ_true := mul_pos hψ_pos hψt_pos
  have hprod_ge : ψ_min ^ 2 ≤ ψ * ψ_true := by
    rw [sq]
    exact mul_le_mul hψ hψ_true hmin.le hψ_pos.le
  have hident :
      ϕ / ψ - ϕ_true / ψ_true =
        (ϕ_true * (ψ_true - ψ) + ψ_true * (ϕ - ϕ_true)) / (ψ * ψ_true) := by
    have h1 : ψ ≠ 0 := hψ_pos.ne'
    have h2 : ψ_true ≠ 0 := hψt_pos.ne'
    field_simp
    ring
  rw [hident, abs_div, abs_of_pos hprod_pos]
  have hnum :
      |ϕ_true * (ψ_true - ψ) + ψ_true * (ϕ - ϕ_true)| ≤
        |ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true| := by
    calc
      |ϕ_true * (ψ_true - ψ) + ψ_true * (ϕ - ϕ_true)|
          ≤ |ϕ_true * (ψ_true - ψ)| + |ψ_true * (ϕ - ϕ_true)| := abs_add_le _ _
      _ = |ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true| := by rw [abs_mul, abs_mul]
  calc
    |ϕ_true * (ψ_true - ψ) + ψ_true * (ϕ - ϕ_true)| / (ψ * ψ_true)
        ≤ (|ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true|) / (ψ * ψ_true) :=
          div_le_div_of_nonneg_right hnum hprod_pos.le
    _ ≤ (|ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true|) / (ψ_min ^ 2) :=
          div_le_div_of_nonneg_left
            (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
            (sq_pos_of_pos hmin) hprod_ge
    _ = (1 / ψ_min ^ 2) * (|ϕ_true| * |ψ_true - ψ| + |ψ_true| * |ϕ - ϕ_true|) := by ring

/-- Concrete counterexample showing that the intermediate fraction inequality written in
Appendix A.3 (`text/appendix_theory.tex`, line 286),
`|ϕ / ψ - ϕ̃ / ψ̃| ≤ (|ϕ̃| * |ψ̃ - ψ| + |ϕ - ϕ̃| * ψ) / (ψ * ψ̃)`, does not hold in general
when `ψ̃ > ψ` (for instance at `ϕ = 1, ϕ̃ = 0, ψ = 1, ψ̃ = 2`, where `LHS = 1 > 1 / 2 = RHS`). -/
theorem fraction_diff_naive_bound_false :
    ∃ ϕ ψ ϕ_true ψ_true : ℝ,
      0 < ψ ∧ 0 < ψ_true ∧
      (|ϕ_true| * |ψ_true - ψ| + |ϕ - ϕ_true| * ψ) / (ψ * ψ_true) <
        |ϕ / ψ - ϕ_true / ψ_true| := by
  refine ⟨1, 1, 0, 2, zero_lt_one, zero_lt_two, ?_⟩
  norm_num

end TaylorEstimates

/-! ### Theorem 1: Taylor-Approximate Update Error Bounds -/

section Theorem1ErrorBound

/-- Sharp Taylor-approximate update error bound (without the redundant `√n` and inner `L_∞`
factors in the quadratic term): for `1 ≤ n`, under `M.HasBoundedDerivs d3 M₂ M₃`, standardized
columns, `ψ_min ≤ ψ_{j_ℓ}, ψ̃_{j_ℓ}`, and Assumptions (A1)-(A3),
`|Δβ̂_{j_ℓ} - Δβ_{j_ℓ}^{true}| ≤ (M₃ * ℓ * θ_max * L_∞) / (ψ_min^2 * d(τ)) *`
`(R / (√n * d(τ)) + λ * (1 - α) * B + (1 / 2) * (M₂ / d(τ) + λ * (1 - α)) * ℓ * θ_max)`. -/
theorem taylor_update_error_bound_sharp {n p s : ℕ} (hn : 1 ≤ n)
    {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max B R L_inf ψ_min : ℝ}
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2) ≤ R)
    (hL : ∀ (r : Fin n) (m : Fin s), |X r (idx m)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ m : Fin s, ∑ r : Fin n, (X r (idx m)) ^ 2 = (n : ℝ))
    (hψ_min : 0 < ψ_min)
    (hden_min : ψ_min ≤ eccdDen M X lam α β₀ β_anchor idx ℓ)
    (htrue_den_min : ψ_min ≤ eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ) :
    |eccdInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ -
      eccdTrueInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      (M₃ * (ℓ.val : ℝ) * θ_max * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B +
          (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have h1α : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα1)
  obtain ⟨hM2_nonneg, hM3_nonneg⟩ := hasBoundedDerivs_bounds_nonneg hM
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hdiff_frac := abs_div_sub_div_le_of_pos_bounds hψ_min hden_min htrue_den_min
    (ϕ := eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ)
    (ϕ_true := eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ)
  have hnum_diff := eccdNum_sub_eccdTrueNum_abs_le hM X y lam α β₀ β_anchor idx Δβ ℓ hθ
    (fun r ↦ hL r ℓ) hL0 (fun i _ ↦ hstd i)
  have hden_diff := eccdTrueDen_sub_eccdDen_abs_le hM X lam α β₀ β_anchor idx Δβ ℓ hθ0 hθ
    (fun r i _ ↦ hL r i) hL0 (hstd ℓ)
  have htrue_num := eccdTrueNum_abs_le hn_pos M X y lam α β₀ β_anchor idx Δβ ℓ hd hlam hα1
    hR0 hres hB (hstd ℓ)
  have htrue_den := eccdTrueDen_abs_le hM X lam α β₀ β_anchor idx Δβ ℓ hlam hα1 (hstd ℓ)
  have hterm1 :
      |eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ| *
        |eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ -
          eccdDen M X lam α β₀ β_anchor idx ℓ| ≤
      (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B) *
        (M₃ / M.dispersion * (ℓ.val : ℝ) * θ_max * L_inf) :=
    mul_le_mul htrue_num hden_diff (abs_nonneg _) (by positivity)
  have hterm2 :
      |eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ| *
        |eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ -
          eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      (M₂ / M.dispersion + lam * (1 - α)) *
        (M₃ / (2 * M.dispersion) * (ℓ.val : ℝ) ^ 2 * θ_max ^ 2 * L_inf) :=
    mul_le_mul htrue_den hnum_diff (abs_nonneg _) (by positivity)
  have hcomb :
      (1 / ψ_min ^ 2) *
        (|eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ| *
          |eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ -
            eccdDen M X lam α β₀ β_anchor idx ℓ| +
        |eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ| *
          |eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ -
            eccdTrueNum M X y lam α β₀ β_anchor idx Δβ ℓ|) ≤
      (1 / ψ_min ^ 2) *
        ((R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B) *
          (M₃ / M.dispersion * (ℓ.val : ℝ) * θ_max * L_inf) +
        (M₂ / M.dispersion + lam * (1 - α)) *
          (M₃ / (2 * M.dispersion) * (ℓ.val : ℝ) ^ 2 * θ_max ^ 2 * L_inf)) :=
    mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
  have halg :
      (1 / ψ_min ^ 2) *
        ((R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B) *
          (M₃ / M.dispersion * (ℓ.val : ℝ) * θ_max * L_inf) +
        (M₂ / M.dispersion + lam * (1 - α)) *
          (M₃ / (2 * M.dispersion) * (ℓ.val : ℝ) ^ 2 * θ_max ^ 2 * L_inf)) =
      (M₃ * (ℓ.val : ℝ) * θ_max * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B +
          (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max) := by
    have hd0 : M.dispersion ≠ 0 := hd.ne'
    have hψ0 : ψ_min ≠ 0 := hψ_min.ne'
    field_simp
  rw [eccdInterimStep_def, eccdTrueInterimStep_def]
  exact hdiff_frac.trans (hcomb.trans_eq halg)

/-- Literal Theorem 1 bound from Appendix A.3, Equations (31)-(32): for `1 ≤ n`, column
standardization `∑ r, X_{r, idx ℓ}^2 = n` implies `1 ≤ L_inf` and `1 ≤ √n`, so
`taylor_update_error_bound_sharp` implies the stated Equations (31)-(32) bound directly. -/
theorem taylor_update_error_bound {n p s : ℕ} (hn : 1 ≤ n)
    {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max B R L_inf ψ_min : ℝ}
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2) ≤ R)
    (hL : ∀ (r : Fin n) (m : Fin s), |X r (idx m)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ m : Fin s, ∑ r : Fin n, (X r (idx m)) ^ 2 = (n : ℝ))
    (hψ_min : 0 < ψ_min)
    (hden_min : ψ_min ≤ eccdDen M X lam α β₀ β_anchor idx ℓ)
    (htrue_den_min : ψ_min ≤ eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ) :
    |eccdInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ -
      eccdTrueInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      (M₃ * (ℓ.val : ℝ) * θ_max * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B +
          (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) *
            Real.sqrt (n : ℝ) * (ℓ.val : ℝ) * θ_max * L_inf) := by
  have hsharp := taylor_update_error_bound_sharp hn hM X y lam α β₀ β_anchor idx Δβ ℓ
    hlam hα1 hθ0 hθ hB hR0 hres hL hL0 hstd hψ_min hden_min htrue_den_min
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have h1α : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα1)
  obtain ⟨hM2_nonneg, hM3_nonneg⟩ := hasBoundedDerivs_bounds_nonneg hM
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn_real
  have hL_ge_one : (1 : ℝ) ≤ L_inf := by
    have hsum_le : (n : ℝ) ≤ (n : ℝ) * L_inf ^ 2 := by
      calc
        (n : ℝ) = ∑ r : Fin n, (X r (idx ℓ)) ^ 2 := (hstd ℓ).symm
        _ ≤ ∑ _r : Fin n, L_inf ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hsq : |X r (idx ℓ)| ^ 2 ≤ L_inf ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hL r ℓ) 2
              rwa [sq_abs] at hsq
        _ = (n : ℝ) * L_inf ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq_ge : (1 : ℝ) ≤ L_inf ^ 2 := by nlinarith
    nlinarith
  have hprod_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L_inf := by
    calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ Real.sqrt (n : ℝ) * L_inf := mul_le_mul hsqrt_ge_one hL_ge_one zero_le_one (by positivity)
  have hquad_nonneg :
      0 ≤ (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max := by
    positivity
  have hquad_le :
      (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max ≤
        (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) *
          Real.sqrt (n : ℝ) * (ℓ.val : ℝ) * θ_max * L_inf := by
    calc
      (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max
          = ((1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max) * 1 := by ring
      _ ≤ ((1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max) *
            (Real.sqrt (n : ℝ) * L_inf) :=
            mul_le_mul_of_nonneg_left hprod_ge_one hquad_nonneg
      _ = (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) *
            Real.sqrt (n : ℝ) * (ℓ.val : ℝ) * θ_max * L_inf := by ring
  have hpref_nonneg :
      0 ≤ (M₃ * (ℓ.val : ℝ) * θ_max * L_inf) / (ψ_min ^ 2 * M.dispersion) := by
    positivity
  refine hsharp.trans (mul_le_mul_of_nonneg_left ?_ hpref_nonneg)
  linarith

/-- Main-text Theorem 1 linear-plus-quadratic form (Section 5, Equation (14)):
`|Δβ̂_{j_ℓ} - Δβ_{j_ℓ}^{true}| ≤ C₁ * θ_max + C₂ * θ_max ^ 2` with nonnegative constants
`C₁` and `C₂` independent of `θ_max` and `ℓ` (using `ℓ.val ≤ s`). -/
theorem taylor_update_error_bound_linear_quad {n p s : ℕ} (hn : 1 ≤ n)
    {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max B R L_inf ψ_min : ℝ}
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2) ≤ R)
    (hL : ∀ (r : Fin n) (m : Fin s), |X r (idx m)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ m : Fin s, ∑ r : Fin n, (X r (idx m)) ^ 2 = (n : ℝ))
    (hψ_min : 0 < ψ_min)
    (hden_min : ψ_min ≤ eccdDen M X lam α β₀ β_anchor idx ℓ)
    (htrue_den_min : ψ_min ≤ eccdTrueDen M X lam α β₀ β_anchor idx Δβ ℓ) :
    let C₁ : ℝ :=
      (M₃ * (s : ℝ) * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B)
    let C₂ : ℝ :=
      (M₃ * (s : ℝ) ^ 2 * L_inf) / (2 * ψ_min ^ 2 * M.dispersion) *
        (M₂ / M.dispersion + lam * (1 - α))
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      |eccdInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ -
        eccdTrueInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
        C₁ * θ_max + C₂ * θ_max ^ 2 := by
  intro C₁ C₂
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have h1α : 0 ≤ lam * (1 - α) := mul_nonneg hlam (sub_nonneg.mpr hα1)
  obtain ⟨hM2_nonneg, hM3_nonneg⟩ := hasBoundedDerivs_bounds_nonneg hM
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hsharp := taylor_update_error_bound_sharp hn hM X y lam α β₀ β_anchor idx Δβ ℓ
    hlam hα1 hθ0 hθ hB hR0 hres hL hL0 hstd hψ_min hden_min htrue_den_min
  have hℓ_le_s : (ℓ.val : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr ℓ.isLt.le
  have hℓ_sq : (ℓ.val : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le_s 2
  have hexpand :
      (M₃ * (ℓ.val : ℝ) * θ_max * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B +
          (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) * (ℓ.val : ℝ) * θ_max) =
      ((M₃ * (ℓ.val : ℝ) * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B)) * θ_max +
      ((M₃ * (ℓ.val : ℝ) ^ 2 * L_inf) / (2 * ψ_min ^ 2 * M.dispersion) *
        (M₂ / M.dispersion + lam * (1 - α))) * θ_max ^ 2 := by
    have hd0 : M.dispersion ≠ 0 := hd.ne'
    have hψ0 : ψ_min ≠ 0 := hψ_min.ne'
    field_simp
  have h1 :
      ((M₃ * (ℓ.val : ℝ) * L_inf) / (ψ_min ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B)) * θ_max ≤ C₁ * θ_max := by
    dsimp only [C₁]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hθ0
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le_s hM3_nonneg) hL0
  have h2 :
      ((M₃ * (ℓ.val : ℝ) ^ 2 * L_inf) / (2 * ψ_min ^ 2 * M.dispersion) *
        (M₂ / M.dispersion + lam * (1 - α))) * θ_max ^ 2 ≤ C₂ * θ_max ^ 2 := by
    dsimp only [C₂]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_sq hM3_nonneg) hL0
  refine ⟨hC₁, hC₂, ?_⟩
  rw [hexpand] at hsharp
  exact hsharp.trans (add_le_add h1 h2)

/-- Specialization of `taylor_update_error_bound` with the canonical denominator lower bound
`ψ_min = λ * (1 - α)` when `0 < λ`, `α < 1`, and `0 ≤ M.varFn θ` for all `θ`. -/
theorem taylor_update_error_bound_of_lt_one {n p s : ℕ} (hn : 1 ≤ n)
    {M : CanonicalGLM} {d3 : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM : M.HasBoundedDerivs d3 M₂ M₃)
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max B R L_inf : ℝ}
    (hlam : 0 < lam) (hα : α < 1)
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      (M.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2) ≤ R)
    (hL : ∀ (r : Fin n) (m : Fin s), |X r (idx m)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ m : Fin s, ∑ r : Fin n, (X r (idx m)) ^ 2 = (n : ℝ)) :
    |eccdInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ -
      eccdTrueInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      (M₃ * (ℓ.val : ℝ) * θ_max * L_inf) / ((lam * (1 - α)) ^ 2 * M.dispersion) *
        (R / (Real.sqrt (n : ℝ) * M.dispersion) + lam * (1 - α) * B +
          (1 / 2) * (M₂ / M.dispersion + lam * (1 - α)) *
            Real.sqrt (n : ℝ) * (ℓ.val : ℝ) * θ_max * L_inf) := by
  have hd : 0 < M.dispersion := hM.1.1.2.2
  have hψ_min : 0 < lam * (1 - α) := mul_pos hlam (sub_pos.mpr hα)
  exact taylor_update_error_bound hn hM X y lam α β₀ β_anchor idx Δβ ℓ hlam.le hα.le
    hθ0 hθ hB hR0 hres hL hL0 hstd hψ_min
    (eccdDen_ge_mul X lam α β₀ β_anchor idx ℓ hvar hd)
    (eccdTrueDen_ge_mul X lam α β₀ β_anchor idx Δβ ℓ hvar hd)

end Theorem1ErrorBound

/-! ### Bernoulli Logistic and Gaussian Specializations and Witness -/

section GLMErrorSpecializations

/-- Bernoulli logistic GLM specialization of Theorem 1 (`M₂ = 1 / 4`, `M₃ = 1 / 4`, `d(τ) = 1`). -/
theorem taylor_update_error_bound_bernoulli {n p s : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max B R L_inf ψ_min : ℝ}
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      (bernoulliGLM.meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2) ≤
      R)
    (hL : ∀ (r : Fin n) (m : Fin s), |X r (idx m)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ m : Fin s, ∑ r : Fin n, (X r (idx m)) ^ 2 = (n : ℝ))
    (hψ_min : 0 < ψ_min)
    (hden_min : ψ_min ≤ eccdDen bernoulliGLM X lam α β₀ β_anchor idx ℓ)
    (htrue_den_min : ψ_min ≤ eccdTrueDen bernoulliGLM X lam α β₀ β_anchor idx Δβ ℓ) :
    |eccdInterimStep bernoulliGLM X y lam α β₀ β_anchor idx Δβ ℓ -
      eccdTrueInterimStep bernoulliGLM X y lam α β₀ β_anchor idx Δβ ℓ| ≤
      ((1 / 4) * (ℓ.val : ℝ) * θ_max * L_inf) / ψ_min ^ 2 *
        (R / Real.sqrt (n : ℝ) + lam * (1 - α) * B +
          (1 / 2) * (1 / 4 + lam * (1 - α)) * Real.sqrt (n : ℝ) * (ℓ.val : ℝ) * θ_max * L_inf) := by
  have hb := taylor_update_error_bound hn bernoulliGLM_hasBoundedDerivs
    X y lam α β₀ β_anchor idx Δβ ℓ hlam hα1 hθ0 hθ hB hR0 hres hL hL0 hstd
    hψ_min hden_min htrue_den_min
  simpa only [bernoulliGLM_dispersion, mul_one, div_one] using hb

/-- Gaussian GLM exactness in the interim step: for `gaussianGLM σ`, `eccdInterimStep` and
`eccdTrueInterimStep` coincide identically (zero Taylor approximation error). -/
theorem eccdInterimStep_gaussian_eq_true {n p s : ℕ} (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdInterimStep (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ =
      eccdTrueInterimStep (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ := by
  have hnum :
      eccdNum (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ =
        eccdTrueNum (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ := by
    rw [eccdNum_def, eccdTrueNum_def]
    congr 2
    refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [taylorMeanApprox_gaussian_eq]
  have hden :
      eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ =
        eccdTrueDen (gaussianGLM σ) X lam α β₀ β_anchor idx Δβ ℓ := by
    rw [eccdDen_def, eccdTrueDen_def]
    simp only [gaussianGLM_varFn]
  rw [eccdInterimStep_def, eccdTrueInterimStep_def, hnum, hden]

/-- Gaussian GLM specialization of Theorem 1 (`M₂ = 1`, `M₃ = 0` for `σ ≠ 0`): the error bound
upper bound evaluates to `0`, matching `eccdInterimStep_gaussian_eq_true`. -/
theorem taylor_update_error_bound_gaussian {n p s : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : σ ≠ 0)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    {θ_max B R L_inf ψ_min : ℝ}
    (hlam : 0 ≤ lam) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ_max)
    (hθ : ∀ i : Fin s, i < ℓ → |Δβ i| ≤ θ_max)
    (hB : |β_anchor (idx ℓ)| ≤ B)
    (hR0 : 0 ≤ R)
    (hres : Real.sqrt (∑ r : Fin n,
      ((gaussianGLM σ).meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) - y r) ^ 2)
      ≤ R)
    (hL : ∀ (r : Fin n) (m : Fin s), |X r (idx m)| ≤ L_inf)
    (hL0 : 0 ≤ L_inf)
    (hstd : ∀ m : Fin s, ∑ r : Fin n, (X r (idx m)) ^ 2 = (n : ℝ))
    (hψ_min : 0 < ψ_min)
    (hden_min : ψ_min ≤ eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ)
    (htrue_den_min : ψ_min ≤ eccdTrueDen (gaussianGLM σ) X lam α β₀ β_anchor idx Δβ ℓ) :
    |eccdInterimStep (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ -
      eccdTrueInterimStep (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ| ≤ 0 := by
  have hg := taylor_update_error_bound hn (gaussianGLM_hasBoundedDerivs hσ)
    X y lam α β₀ β_anchor idx Δβ ℓ hlam hα1 hθ0 hθ hB hR0 hres hL hL0 hstd
    hψ_min hden_min htrue_den_min
  simpa only [zero_mul, zero_div] using hg

private lemma bernoulli_sq_residual_le_one (z y : ℝ) (hy : y = 0 ∨ y = 1) :
    (bernoulliGLM.meanFn z - y) ^ 2 ≤ 1 := by
  rw [bernoulliGLM_meanFn_eq_sigmoid]
  have hs0 : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hs1 : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  rcases hy with rfl | rfl
  · rw [sub_zero]; nlinarith
  · nlinarith

/-- Standardized `4 × 2` design matrix `[[1, 1], [1, -1], [-1, 1], [-1, -1]]` for the concrete
Bernoulli logistic Theorem 1 intended-domain witness. -/
def bernoulliWitnessX : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

/-- Binary response vector `y = (1, 1, 0, 0) ∈ {0, 1}⁴` for the Bernoulli logistic witness. -/
def bernoulliWitnessY : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Non-degenerate intended-domain witness verifying that all hypotheses of
`taylor_update_error_bound_sharp` and `taylor_update_error_bound` are jointly satisfied on a
standardized `4 × 2` Bernoulli logistic problem (`n = 4, p = 2, s = 2`, centered columns with
squared norm `4 = n`, binary responses `y_r ∈ {0, 1}`, `λ = 1`, `α = 1 / 2`, `ℓ = 1`,
`θ_max = 1 / 8`, `L_∞ = 1`, `B = 1 / 4`, `R = 2`, `ψ_min = 1 / 2`). -/
theorem bernoulli_taylor_bound_witness :
    let X := bernoulliWitnessX
    let y := bernoulliWitnessY
    let β_anchor : Fin 2 → ℝ := ![1 / 4, 0]
    let Δβ : Fin 2 → ℝ := ![1 / 8, 0]
    let ℓ : Fin 2 := ⟨1, by omega⟩
    (∀ j : Fin 2, ∑ r : Fin 4, X r j = 0) ∧
      (∀ j : Fin 2, ∑ r : Fin 4, (X r j) ^ 2 = (4 : ℝ)) ∧
      (∀ r : Fin 4, y r = 0 ∨ y r = 1) ∧
      Real.sqrt (∑ r : Fin 4,
        (bernoulliGLM.meanFn (linearPredictor X 0 (blockIterate β_anchor id Δβ ℓ) r) - y r) ^ 2)
        ≤ 2 ∧
      (1 / 2 : ℝ) ≤ eccdDen bernoulliGLM X 1 (1 / 2) 0 β_anchor id ℓ ∧
      (1 / 2 : ℝ) ≤ eccdTrueDen bernoulliGLM X 1 (1 / 2) 0 β_anchor id Δβ ℓ ∧
      |eccdInterimStep bernoulliGLM X y 1 (1 / 2) 0 β_anchor id Δβ ℓ -
        eccdTrueInterimStep bernoulliGLM X y 1 (1 / 2) 0 β_anchor id Δβ ℓ| ≤
        ((1 / 4) * (1 : ℝ) * (1 / 8) * 1) / (1 / 2) ^ 2 *
          (2 / Real.sqrt (4 : ℝ) + 1 * (1 - 1 / 2) * (1 / 4) +
            (1 / 2) * (1 / 4 + 1 * (1 - 1 / 2)) * (1 : ℝ) * (1 / 8)) := by
  intro X y β_anchor Δβ ℓ
  have hcent : ∀ j : Fin 2, ∑ r : Fin 4, X r j = 0 := fun j ↦ by
    rw [Fin.sum_univ_four]; dsimp only [X, bernoulliWitnessX]; fin_cases j <;> norm_num
  have hstd : ∀ j : Fin 2, ∑ r : Fin 4, (X r j) ^ 2 = (4 : ℝ) := fun j ↦ by
    rw [Fin.sum_univ_four]; dsimp only [X, bernoulliWitnessX]; fin_cases j <;> norm_num
  have hy_bin : ∀ r : Fin 4, y r = 0 ∨ y r = 1 := fun r ↦ by
    dsimp only [y, bernoulliWitnessY]; fin_cases r <;> simp
  have hres :
      Real.sqrt (∑ r : Fin 4,
        (bernoulliGLM.meanFn (linearPredictor X 0 (blockIterate β_anchor id Δβ ℓ) r) - y r) ^ 2)
        ≤ 2 := by
    have hsum :
        ∑ r : Fin 4,
          (bernoulliGLM.meanFn (linearPredictor X 0 (blockIterate β_anchor id Δβ ℓ) r) - y r) ^ 2 ≤
          (4 : ℝ) := by
      calc
        ∑ r : Fin 4,
            (bernoulliGLM.meanFn
              (linearPredictor X 0 (blockIterate β_anchor id Δβ ℓ) r) - y r) ^ 2
            ≤ ∑ _r : Fin 4, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ bernoulli_sq_residual_le_one _ (y r) (hy_bin r)
        _ = 4 := by norm_num
    calc
      Real.sqrt (∑ r : Fin 4,
          (bernoulliGLM.meanFn (linearPredictor X 0 (blockIterate β_anchor id Δβ ℓ) r) - y r) ^ 2)
          ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt hsum
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hvar : ∀ θ : ℝ, 0 ≤ bernoulliGLM.varFn θ :=
    fun θ ↦ (bernoulliGLM_isStrictlyConvex θ).le
  have hden : (1 / 2 : ℝ) ≤ eccdDen bernoulliGLM X 1 (1 / 2) 0 β_anchor id ℓ := by
    have h1 := eccdDen_ge_mul X 1 (1 / 2) 0 β_anchor id ℓ hvar zero_lt_one
    linarith
  have htrue_den :
      (1 / 2 : ℝ) ≤ eccdTrueDen bernoulliGLM X 1 (1 / 2) 0 β_anchor id Δβ ℓ := by
    have h1 := eccdTrueDen_ge_mul X 1 (1 / 2) 0 β_anchor id Δβ ℓ hvar zero_lt_one
    linarith
  have hθ : ∀ i : Fin 2, i < ℓ → |Δβ i| ≤ (1 / 8 : ℝ) := fun i hi ↦ by
    have hi0 : i = 0 := by ext; dsimp only [ℓ] at hi; omega
    subst hi0
    dsimp only [Δβ]; norm_num
  have hB : |β_anchor (id ℓ)| ≤ (1 / 4 : ℝ) := by
    dsimp only [β_anchor, ℓ, id_eq]; norm_num
  have hL : ∀ (r : Fin 4) (m : Fin 2), |X r (id m)| ≤ (1 : ℝ) := fun r m ↦ by
    dsimp only [X, bernoulliWitnessX, id_eq]; fin_cases r <;> fin_cases m <;> norm_num
  have hbound := taylor_update_error_bound_sharp (by omega : 1 ≤ 4)
    bernoulliGLM_hasBoundedDerivs X y 1 (1 / 2) 0 β_anchor id Δβ ℓ
    (by norm_num) (by norm_num) (by norm_num) hθ hB (by norm_num) hres hL (by norm_num) hstd
    (by norm_num) hden htrue_den
  dsimp only [ℓ] at hbound
  have hbound' :
      |eccdInterimStep bernoulliGLM X y 1 (1 / 2) 0 β_anchor id Δβ ⟨1, by omega⟩ -
        eccdTrueInterimStep bernoulliGLM X y 1 (1 / 2) 0 β_anchor id Δβ ⟨1, by omega⟩| ≤
        ((1 / 4) * (1 : ℝ) * (1 / 8) * 1) / (1 / 2) ^ 2 *
          (2 / Real.sqrt (4 : ℝ) + 1 * (1 - 1 / 2) * (1 / 4) +
            (1 / 2) * (1 / 4 + 1 * (1 - 1 / 2)) * (1 : ℝ) * (1 / 8)) := by
    rw [bernoulliGLM_dispersion] at hbound
    convert hbound using 2 <;> norm_num
  exact ⟨hcent, hstd, hy_bin, hres, hden, htrue_den, hbound'⟩

end GLMErrorSpecializations

/-! ### Sequential Strong Rule Screening and Deviance Convergence Check -/

section ScreeningAndConvergence

/-- Sequential strong rule discard predicate for coordinate `j` along a decreasing regularization
path `lam_prev ≥ lam_k` (Section 3.3, Equation (8) and Appendix B.2, Algorithm 6, incorporating
the `1 / (n * d(τ))` objective scaling from Equation (4)):
`|(1 / n) * coordGrad M X y β₀ β_prev j| < 2 * lam_k * α - lam_prev * α`. -/
def strongRuleDiscards {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β_prev : Fin p → ℝ) (lam_prev lam_k α : ℝ)
    (j : Fin p) : Prop :=
  |(1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j| < 2 * lam_k * α - lam_prev * α

/-- Logical characterization of `strongRuleDiscards`. -/
theorem strongRuleDiscards_iff {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β_prev : Fin p → ℝ) (lam_prev lam_k α : ℝ) (j : Fin p) :
    strongRuleDiscards M X y β₀ β_prev lam_prev lam_k α j ↔
      |(1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j| < 2 * lam_k * α - lam_prev * α := Iff.rfl

/-- Matrix-vector residual form of `strongRuleDiscards` (Section 3.3, Equation (8) and
Appendix B.2, Algorithm 6, with the `1 / (n * d(τ))` objective scaling from Equation (4)):
`|(1 / (n * d(τ))) * (Xᵀ *ᵥ (y - ∇F(β₀ + X *ᵥ β_prev))) j| < 2 * lam_k * α - lam_prev * α`. -/
theorem strongRuleDiscards_iff_mulVec {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β_prev : Fin p → ℝ)
    (lam_prev lam_k α : ℝ) (j : Fin p) :
    strongRuleDiscards M X y β₀ β_prev lam_prev lam_k α j ↔
      |(1 / ((n : ℝ) * M.dispersion)) *
        (Xᵀ *ᵥ (fun r ↦ y r - M.meanFn (linearPredictor X β₀ β_prev r))) j| <
        2 * lam_k * α - lam_prev * α := by
  have hgrad :
      (1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j =
        (1 / ((n : ℝ) * M.dispersion)) *
          (Xᵀ *ᵥ (fun r ↦ y r - M.meanFn (linearPredictor X β₀ β_prev r))) j := by
    rw [coordGrad_def, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply]
    ring
  rw [strongRuleDiscards_iff, hgrad]

/-- Sufficient condition for the sequential strong rule to be exact (Tibshirani et al., 2012):
whenever `strongRuleDiscards` holds at `β_prev` and the scaled coordinate gradient changes by at
most `(lam_prev - lam_k) * α` between `β_prev` and `β_curr`, coordinate `j` satisfies the
zero-coordinate KKT condition `|(1 / n) * coordGrad M X y β₀ β_curr j| ≤ lam_k * α` (so setting
`β_curr j = 0` satisfies KKT stationarity at `j`). -/
theorem strongRule_safe_of_grad_lip {n p : ℕ} {M : CanonicalGLM}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {β₀ : ℝ}
    {β_prev β_curr : Fin p → ℝ} {lam_prev lam_k α : ℝ} {j : Fin p}
    (hγ : 0 ≤ lam_k * α)
    (hβj : β_curr j = 0)
    (hdisc : strongRuleDiscards M X y β₀ β_prev lam_prev lam_k α j)
    (hlip :
      |(1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j -
        (1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j| ≤ (lam_prev - lam_k) * α) :
    |(1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j| ≤ lam_k * α ∧
      ∃ s : ℝ, |s| ≤ 1 ∧ s * β_curr j = |β_curr j| ∧
        -(1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j +
          lam_k * (1 - α) * β_curr j + lam_k * α * s = 0 := by
  rw [strongRuleDiscards_iff] at hdisc
  have htri :
      |(1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j| ≤
        |(1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j -
          (1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j| +
        |(1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j| := by
    have hsplit :
        (1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j =
          ((1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j -
            (1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j) +
          (1 / (n : ℝ)) * coordGrad M X y β₀ β_prev j := by ring
    conv_lhs => rw [hsplit]
    exact abs_add_le _ _
  have hle : |(1 / (n : ℝ)) * coordGrad M X y β₀ β_curr j| ≤ lam_k * α := by
    linarith
  exact ⟨hle, (isElasticNetKKT_zero_coord_iff hγ hβj).mpr hle⟩

/-- Active-set KKT verification equivalence (Section 3.3 and Appendix B.2, Algorithm 6): when
`0 ≤ lam * α` and all inactive coordinates `j ∉ activeSet` are zero (`β j = 0`), global KKT
stationarity `IsElasticNetKKT M X y lam α β₀ β` holds if and only if KKT stationarity holds on
`activeSet` and every inactive coordinate `j ∉ activeSet` satisfies the KKT check
`|(1 / n) * coordGrad M X y β₀ β j| ≤ lam * α`. -/
theorem isElasticNetKKT_activeSet_iff {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β : Fin p → ℝ) (activeSet : Finset (Fin p))
    (hγ : 0 ≤ lam * α)
    (hinactive : ∀ j : Fin p, j ∉ activeSet → β j = 0) :
    IsElasticNetKKT M X y lam α β₀ β ↔
      (∀ j ∈ activeSet, ∃ s : ℝ, |s| ≤ 1 ∧ s * β j = |β j| ∧
        -(1 / (n : ℝ)) * coordGrad M X y β₀ β j + lam * (1 - α) * β j + lam * α * s = 0) ∧
      (∀ j : Fin p, j ∉ activeSet → |(1 / (n : ℝ)) * coordGrad M X y β₀ β j| ≤ lam * α) := by
  rw [isElasticNetKKT_iff]
  constructor
  · intro hkkt
    exact ⟨fun j _ ↦ hkkt j,
      fun j hj ↦ (isElasticNetKKT_zero_coord_iff hγ (hinactive j hj)).mp (hkkt j)⟩
  · rintro ⟨hact, hcheck⟩ j
    by_cases hj : j ∈ activeSet
    · exact hact j hj
    · exact (isElasticNetKKT_zero_coord_iff hγ (hinactive j hj)).mpr (hcheck j hj)

/-- Quadratic intercept deviance-change quantity `L₀ = (∑ i, F''(η_i)) * (β₀ - β₀_prev)^2`
from Appendix B.1, Algorithm 3. -/
noncomputable def devianceQuadIntercept {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ β₀_prev : ℝ) (β : Fin p → ℝ) : ℝ :=
  (∑ i : Fin n, M.varFn (linearPredictor X β₀ β i)) * (β₀ - β₀_prev) ^ 2

/-- Quadratic coordinate deviance-change quantity
`L_j = (∑ i, F''(η_i) * X_{i,j}^2) * (β_j - β_j_prev)^2` from Appendix B.1, Algorithm 3. -/
noncomputable def devianceQuadCoord {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β β_prev : Fin p → ℝ) (j : Fin p) : ℝ :=
  (∑ i : Fin n, M.varFn (linearPredictor X β₀ β i) * (X i j) ^ 2) * (β j - β_prev j) ^ 2

/-- Exact relation between `devianceQuadCoord` and `coordHess`:
`L_j = -M.dispersion * coordHess M X β₀ β j * (β j - β_prev j)^2`. -/
theorem devianceQuadCoord_eq_neg_coordHess {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β β_prev : Fin p → ℝ) (j : Fin p)
    (hdisp : M.dispersion ≠ 0) :
    devianceQuadCoord M X β₀ β β_prev j =
      -M.dispersion * coordHess M X β₀ β j * (β j - β_prev j) ^ 2 := by
  rw [devianceQuadCoord, coordHess_def]
  have hsum :
      -M.dispersion *
          (-∑ i : Fin n, M.varFn (linearPredictor X β₀ β i) / M.dispersion * (X i j) ^ 2) =
        ∑ i : Fin n, M.varFn (linearPredictor X β₀ β i) * (X i j) ^ 2 := by
    rw [neg_mul_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [mul_assoc (-M.dispersion), ← mul_assoc (-M.dispersion), hsum]

/-- Nonnegativity of `devianceQuadIntercept` when `0 ≤ M.varFn θ`. -/
theorem devianceQuadIntercept_nonneg {n p : ℕ} {M : CanonicalGLM}
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ β₀_prev : ℝ) (β : Fin p → ℝ) :
    0 ≤ devianceQuadIntercept M X β₀ β₀_prev β :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hvar _) (sq_nonneg _)

/-- Nonnegativity of `devianceQuadCoord` when `0 ≤ M.varFn θ`. -/
theorem devianceQuadCoord_nonneg {n p : ℕ} {M : CanonicalGLM}
    (hvar : ∀ θ : ℝ, 0 ≤ M.varFn θ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β β_prev : Fin p → ℝ) (j : Fin p) :
    0 ≤ devianceQuadCoord M X β₀ β β_prev j :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hvar _) (sq_nonneg _)) (sq_nonneg _)

/-- Maximum active-set coordinate deviance-change quantity `L_coef` from Appendix B.1,
Algorithm 3. -/
noncomputable def devianceMaxCoord {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β β_prev : Fin p → ℝ)
    (activeSet : Finset (Fin p)) : ℝ :=
  activeSet.fold max 0 (fun j ↦ devianceQuadCoord M X β₀ β β_prev j)

/-- Deviance-based block convergence criterion from Appendix B.1, Algorithm 3:
`L₀ < tol * dev₀ ∨ L_coef < tol * dev₀ * blz`. -/
def devianceBlockConverged {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ β₀_prev : ℝ) (β β_prev : Fin p → ℝ) (activeSet : Finset (Fin p))
    (tol dev₀ : ℝ) (blz : ℕ) : Prop :=
  devianceQuadIntercept M X β₀ β₀_prev β < tol * dev₀ ∨
    devianceMaxCoord M X β₀ β β_prev activeSet < tol * dev₀ * (blz : ℝ)

/-- Whenever `β₀ = β₀_prev` and `0 < tol * dev₀`, `devianceBlockConverged` holds. -/
theorem devianceBlockConverged_of_intercept_eq {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β β_prev : Fin p → ℝ)
    (activeSet : Finset (Fin p)) {tol dev₀ : ℝ} (hpos : 0 < tol * dev₀) (blz : ℕ) :
    devianceBlockConverged M X β₀ β₀ β β_prev activeSet tol dev₀ blz := by
  left
  rw [devianceQuadIntercept, sub_self]
  simpa using hpos

end ScreeningAndConvergence

end Papers.arxiv_2510_19999
