module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Martins Gomes, "Towards Practical
   Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis",
   arXiv:2504.20096 (v1), https://arxiv.org/abs/2504.20096. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20096.EfficientFisher
public import PaperLib.Optimization.FirstOrder.PreconditionedGradient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex and Strongly Convex Convergence Analysis of AdaFisher

Formalization of Chapter 4 Section 4.3 (`chapters/Chapter_4.tex`, lines 85–94,
`\label{sec:convergenceanalysis}`, Proposition 4.3.1 `\label{prop:convex-case}`) and its proof in
Appendix A (`supplements/Appendix_A.tex`, lines 69–97, `\label{eq:upper_bound1}`) of
`arXiv:2504.20096v1` (*Towards Practical Second-Order Optimizers in Deep Learning: Insights from
Fisher Information Analysis* by Damien Martins Gomes), under standard Lean axioms.

## Main declarations

- **AdaFisher preconditioned iteration & Newton decrement**: `adaFisherGradStep`,
  `adaFisherGradStep_beta_zero_eq_adaFisherStep`, `adaFisherGradIter`, `adaFisherConstGradIter`,
  `adaFisherDecrementSq`, `adaFisherDecrementSq_bounds`,
  `lam_mul_step_norm_sq_le_adaFisherDecrementSq`.
- **Smooth decrement & strongly convex linear convergence**: `adaFisher_smooth_step_decrement_le`,
  `adaFisher_optimal_step_decrement_le`, `adaFisher_step_grad_norm_descent`,
  `adaFisher_optimal_step_grad_norm_descent`, `prop_convex_case_stronglyConvex_converges`.
- **Convex `O(1/k)` convergence & multi-layer `blockEfficientFIM` extension**:
  `prop_convex_case_sublinear_rate`, `prop_convex_case_constKF_rate`,
  `smul_one_le_blockEfficientFIM`, `blockEfficientFIM_le_one_add_smul_one`,
  `blockAdaFisherGradIter`, `blockAdaFisher_stronglyConvex_converges`,
  `blockAdaFisher_convex_sublinear_rate`.
- **Statement-discrepancy counterexamples & anisotropic witness**:
  `prop_convex_case_unscaled_stepsize_counterexample`,
  `prop_convex_case_unscaled_numerator_counterexample`, `adaFisher_convex_anisotropic_witness`.

## Source correspondence

- `chapters/Chapter_4.tex` lines 87–93 (`\label{prop:convex-case}`) and
  `supplements/Appendix_A.tex` lines 69–75: `adaFisherGradStep`, `adaFisherGradIter`,
  `prop_convex_case_stronglyConvex_converges`, `prop_convex_case_sublinear_rate`,
  `prop_convex_case_constKF_rate`.
- `supplements/Appendix_A.tex` lines 79–96 (`\label{eq:upper_bound1}`): `adaFisherDecrementSq`,
  `lam_mul_step_norm_sq_le_adaFisherDecrementSq`, `adaFisher_smooth_step_decrement_le`,
  `adaFisher_optimal_step_decrement_le`, `adaFisher_step_grad_norm_descent`,
  `adaFisher_optimal_step_grad_norm_descent`.
-/

public section

namespace Papers.arxiv_2504_20096

open Matrix Set TauCeti
open scoped InnerProductSpace Kronecker Matrix MatrixOrder RealInnerProductSpace

/-! ### Section 1: AdaFisher Preconditioned Gradient Trajectory & Newton Decrement -/

section LayerTrajectory
variable {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
  [Fintype n] [Nonempty n] [DecidableEq n]

private lemma efficientFIM_diag_pos (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (ij : m × n) :
    0 < minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (minMaxDiag_diag_nonneg H ij.1) (minMaxDiag_diag_nonneg S ij.2)) hlam

/-- Single preconditioned gradient descent step of AdaFisher using `efficientFIM H S lam`. -/
noncomputable def adaFisherGradStep (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n))
    (θ : EuclideanSpace ℝ (m × n)) : EuclideanSpace ℝ (m × n) :=
  Optimization.precondGradStep (efficientFIM H S lam) gradJ α θ
/-- Definitional unfolding of `adaFisherGradStep`. -/
theorem adaFisherGradStep_def (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (θ : EuclideanSpace ℝ (m × n)) :
    adaFisherGradStep H S lam α gradJ θ =
      Optimization.precondGradStep (efficientFIM H S lam) gradJ α θ := by rfl
/-- Coordinatewise update formula for `adaFisherGradStep` when `0 < lam`. -/
@[simp] theorem adaFisherGradStep_apply (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : ℝ) (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n))
    (θ : EuclideanSpace ℝ (m × n)) (ij : m × n) :
    adaFisherGradStep H S lam α gradJ θ ij =
      θ ij - α * gradJ θ ij / (minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam) := by
  rw [adaFisherGradStep_def, efficientFIM_eq_diagonal H S lam]
  exact Optimization.precondGradStep_diagonal_apply
    (fun pq ↦ (efficientFIM_diag_pos H S hlam pq).ne') gradJ α θ ij

/-- Without first-moment momentum (`cfg.beta = 0`), the parameter update of `adaFisherStep`
agrees entrywise with `adaFisherGradStep` on the EMA Kronecker factors. -/
theorem adaFisherGradStep_beta_zero_eq_adaFisherStep (cfg : AdaFisherHyperparams)
    (hβ : cfg.beta = 0) (st : AdaFisherLayerState m n) (H_new : Matrix m m ℝ)
    (S_new : Matrix n n ℝ) (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n))
    (θ : EuclideanSpace ℝ (m × n)) (hθ : st.params = θ.ofLp) :
    (adaFisherStep cfg st H_new S_new (gradJ θ).ofLp).params =
      (adaFisherGradStep (emaKF cfg.gamma H_new st.actKF) (emaKF cfg.gamma S_new st.gradKF)
        cfg.lam cfg.lr gradJ θ).ofLp := by
  ext ij; rw [adaFisherStep_params, adaFisherGradStep_def, Optimization.precondGradStep_apply]
  simp [hβ, hθ, adaFisherFirstMomentHat_def]

/-- Variable-metric AdaFisher trajectory driven by Kronecker factor streams `(H, S)`. -/
noncomputable def adaFisherGradIter (H : ℕ → Matrix m m ℝ) (S : ℕ → Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) : EuclideanSpace ℝ (m × n) :=
  Optimization.varPrecondGradIter (fun t ↦ efficientFIM (H t) (S t) lam) gradJ α k θ₀
/-- Definitional unfolding of `adaFisherGradIter`. -/
theorem adaFisherGradIter_def (H : ℕ → Matrix m m ℝ) (S : ℕ → Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) :
    adaFisherGradIter H S lam α gradJ k θ₀ =
      Optimization.varPrecondGradIter (fun t ↦ efficientFIM (H t) (S t) lam) gradJ α k θ₀ := by
  rfl
@[simp] theorem adaFisherGradIter_zero (H : ℕ → Matrix m m ℝ) (S : ℕ → Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n))
    (θ₀ : EuclideanSpace ℝ (m × n)) : adaFisherGradIter H S lam α gradJ 0 θ₀ = θ₀ := by
  rw [adaFisherGradIter_def, Optimization.varPrecondGradIter_zero]
@[simp] theorem adaFisherGradIter_succ (H : ℕ → Matrix m m ℝ) (S : ℕ → Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) :
    adaFisherGradIter H S lam α gradJ (k + 1) θ₀ =
      adaFisherGradStep (H k) (S k) lam α gradJ (adaFisherGradIter H S lam α gradJ k θ₀) := by
  rw [adaFisherGradIter_def, Optimization.varPrecondGradIter_succ, ← adaFisherGradIter_def,
    ← adaFisherGradStep_def]

/-- Constant-factor AdaFisher trajectory for fixed Kronecker factors `(H, S)`. -/
noncomputable def adaFisherConstGradIter (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) : EuclideanSpace ℝ (m × n) :=
  Optimization.precondGradIter (efficientFIM H S lam) gradJ α k θ₀
/-- Definitional unfolding of `adaFisherConstGradIter`. -/
theorem adaFisherConstGradIter_def (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) :
    adaFisherConstGradIter H S lam α gradJ k θ₀ =
      Optimization.precondGradIter (efficientFIM H S lam) gradJ α k θ₀ := by rfl
@[simp] theorem adaFisherConstGradIter_zero (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n))
    (θ₀ : EuclideanSpace ℝ (m × n)) : adaFisherConstGradIter H S lam α gradJ 0 θ₀ = θ₀ := by
  rw [adaFisherConstGradIter_def, Optimization.precondGradIter_zero]
@[simp] theorem adaFisherConstGradIter_succ (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) :
    adaFisherConstGradIter H S lam α gradJ (k + 1) θ₀ =
      adaFisherGradStep H S lam α gradJ (adaFisherConstGradIter H S lam α gradJ k θ₀) := by
  rw [adaFisherConstGradIter_def, Optimization.precondGradIter_succ, ← adaFisherConstGradIter_def,
    ← adaFisherGradStep_def]
/-- Specialization of `adaFisherGradIter` to constant Kronecker factor streams. -/
theorem adaFisherGradIter_const (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (m × n)) :
    adaFisherGradIter (fun _ ↦ H) (fun _ ↦ S) lam α gradJ k θ₀ =
      adaFisherConstGradIter H S lam α gradJ k θ₀ := by
  rw [adaFisherGradIter_def, adaFisherConstGradIter_def, Optimization.varPrecondGradIter_const]

/-- Squared Newton-like AdaFisher decrement `⟪g, (efficientFIM H S lam)⁻¹ g⟫`. -/
noncomputable def adaFisherDecrementSq (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (m × n)) : ℝ :=
  Optimization.precondNormSq (efficientFIM H S lam)⁻¹ g
/-- Definitional unfolding of `adaFisherDecrementSq`. -/
theorem adaFisherDecrementSq_def (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (m × n)) :
    adaFisherDecrementSq H S lam g =
      Optimization.precondNormSq (efficientFIM H S lam)⁻¹ g := by rfl
@[simp] theorem adaFisherDecrementSq_zero (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    adaFisherDecrementSq H S lam 0 = 0 := by
  rw [adaFisherDecrementSq_def]
  simpa using Optimization.precondNormSq_smul (efficientFIM H S lam)⁻¹ 0 (0 : EuclideanSpace ℝ _)
/-- Coordinatewise weighted-sum expansion of `adaFisherDecrementSq` for `0 < lam`. -/
theorem adaFisherDecrementSq_eq_sum (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : EuclideanSpace ℝ (m × n)) :
    adaFisherDecrementSq H S lam g =
      ∑ ij : m × n, (g ij) ^ 2 / (minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam) := by
  rw [adaFisherDecrementSq_def, Optimization.precondNormSq_eq_dotProduct,
    inv_efficientFIM_eq_diagonal H S hlam]
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun ij _ ↦ by ring
/-- Nonnegativity of `adaFisherDecrementSq H S lam g` when `0 < lam`. -/
theorem adaFisherDecrementSq_nonneg (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : EuclideanSpace ℝ (m × n)) : 0 ≤ adaFisherDecrementSq H S lam g := by
  rw [adaFisherDecrementSq_def]
  exact Optimization.precondNormSq_nonneg_of_posSemidef
    (posDef_efficientFIM H S hlam).inv.posSemidef g
/-- Two-sided Euclidean norm sandwich for `adaFisherDecrementSq H S lam g` when `0 < lam`. -/
theorem adaFisherDecrementSq_bounds (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : EuclideanSpace ℝ (m × n)) :
    (1 + lam)⁻¹ * ‖g‖ ^ 2 ≤ adaFisherDecrementSq H S lam g ∧
      adaFisherDecrementSq H S lam g ≤ lam⁻¹ * ‖g‖ ^ 2 := by
  rw [adaFisherDecrementSq_def]; refine ⟨?_, ?_⟩
  · simpa only [one_div] using Optimization.div_norm_sq_le_precondNormSq_inv hlam
      (smul_one_le_efficientFIM H S lam) (efficientFIM_le_one_add_smul_one H S lam) g
  · simpa only [one_div] using Optimization.precondNormSq_inv_le_div_norm_sq hlam
      (smul_one_le_efficientFIM H S lam) g
/-- Duality identity and lower search-direction norm bound
`lam * ‖(efficientFIM H S lam)⁻¹ g‖² ≤ adaFisherDecrementSq H S lam g` for `0 < lam`. -/
theorem lam_mul_step_norm_sq_le_adaFisherDecrementSq (H : Matrix m m ℝ) (S : Matrix n n ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : EuclideanSpace ℝ (m × n)) :
    Optimization.precondNormSq (efficientFIM H S lam)
        (Matrix.toEuclideanLin (efficientFIM H S lam)⁻¹ g) = adaFisherDecrementSq H S lam g ∧
      lam * ‖Matrix.toEuclideanLin (efficientFIM H S lam)⁻¹ g‖ ^ 2 ≤
        adaFisherDecrementSq H S lam g := by
  rw [adaFisherDecrementSq_def]
  refine ⟨Optimization.precondNormSq_toEuclideanLin_inv (posDef_efficientFIM H S hlam) g, ?_⟩
  have hle := Optimization.norm_sq_toEuclideanLin_inv_le hlam (smul_one_le_efficientFIM H S lam) g
  have hmul := mul_le_mul_of_nonneg_left hle hlam.le
  rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul

end LayerTrajectory

/-! ### Section 2: Smooth Step Decrement & Strongly Convex Linear Convergence -/

section StronglyConvexConvergence
variable {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
  [Fintype n] [Nonempty n] [DecidableEq n]
  {J : EuclideanSpace ℝ (m × n) → ℝ}
  {gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)}

/-- Quadratic step-size upper bound on objective change along `adaFisherGradStep` in terms of
`adaFisherDecrementSq` for any `L`-smooth objective `J` and `0 < lam`. -/
theorem adaFisher_smooth_step_decrement_le {L lam : ℝ} (H : Matrix m m ℝ) (S : Matrix n n ℝ)
    (hsmooth : HasLipschitzGrad L J gradJ) (hlam : 0 < lam) (η : ℝ)
    (θ : EuclideanSpace ℝ (m × n)) :
    J (adaFisherGradStep H S lam η gradJ θ) ≤
      J θ - η * adaFisherDecrementSq H S lam (gradJ θ) +
        (L / (2 * lam)) * η ^ 2 * adaFisherDecrementSq H S lam (gradJ θ) := by
  have hstep := Optimization.precondGradStep_sub_le_neg_mul_precondNormSq_inv hsmooth hlam
    (smul_one_le_efficientFIM H S lam) η θ
  rw [← adaFisherGradStep_def, ← adaFisherDecrementSq_def] at hstep
  linarith [show -(η - L * η ^ 2 / (2 * lam)) * adaFisherDecrementSq H S lam (gradJ θ) =
    -η * adaFisherDecrementSq H S lam (gradJ θ) +
      (L / (2 * lam)) * η ^ 2 * adaFisherDecrementSq H S lam (gradJ θ) by ring]

/-- Optimal-stepsize (`η = lam / L`) Newton-decrement descent bound for `adaFisherGradStep`. -/
theorem adaFisher_optimal_step_decrement_le {L lam : ℝ} (H : Matrix m m ℝ) (S : Matrix n n ℝ)
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L J gradJ) (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (m × n)) :
    J (adaFisherGradStep H S lam (lam / L) gradJ θ) - J θ ≤
      -(1 / 2) * (lam / L) * adaFisherDecrementSq H S lam (gradJ θ) := by
  have hstep := Optimization.precondGradStep_optimal_sub_le_precondNormSq_inv hL hsmooth hlam
    (smul_one_le_efficientFIM H S lam) θ
  rw [← adaFisherGradStep_def, ← adaFisherDecrementSq_def] at hstep
  rwa [show -(lam / (2 * L)) = -(1 / 2) * (lam / L) by ring] at hstep

/-- Euclidean gradient-norm descent along `adaFisherGradStep` for `0 ≤ α ≤ lam / L`. -/
theorem adaFisher_step_grad_norm_descent {L lam α : ℝ} (H : Matrix m m ℝ) (S : Matrix n n ℝ)
    (hsmooth : HasLipschitzGrad L J gradJ) (hlam : 0 < lam) (hα_nn : 0 ≤ α)
    (hα_le : α ≤ lam / L) (θ : EuclideanSpace ℝ (m × n)) :
    J (adaFisherGradStep H S lam α gradJ θ) - J θ ≤ -(α / (2 * (1 + lam))) * ‖gradJ θ‖ ^ 2 := by
  rw [adaFisherGradStep_def]
  exact Optimization.precondGradStep_sub_le_neg_div_norm_grad_sq hsmooth hlam
    (smul_one_le_efficientFIM H S lam) (efficientFIM_le_one_add_smul_one H S lam) hα_nn hα_le θ

/-- Euclidean gradient-norm sufficient decrease at `α = lam / L` (`0 < L`, `0 < lam`). -/
theorem adaFisher_optimal_step_grad_norm_descent {L lam : ℝ} (H : Matrix m m ℝ) (S : Matrix n n ℝ)
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L J gradJ) (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (m × n)) :
    J (adaFisherGradStep H S lam (lam / L) gradJ θ) - J θ ≤
      -(lam / (2 * L * (1 + lam))) * ‖gradJ θ‖ ^ 2 := by
  rw [adaFisherGradStep_def]
  exact Optimization.precondGradStep_optimal_sub_le_neg_div_norm_grad_sq hL hsmooth hlam
    (smul_one_le_efficientFIM H S lam) (efficientFIM_le_one_add_smul_one H S lam) θ

/-- Global `(1 - μ * α / (1 + lam)) ^ k` linear suboptimality contraction and iterate convergence
to the unique minimizer `θStar` for `adaFisherGradIter` on `μ`-strongly convex, `L`-smooth
objectives under arbitrary time-varying Kronecker factors (`0 < lam`, `0 < α ≤ lam / L`). -/
theorem prop_convex_case_stronglyConvex_converges {μ L lam α : ℝ}
    (H : ℕ → Matrix m m ℝ) (S : ℕ → Matrix n n ℝ) (hμ : 0 < μ)
    (hJ : StrongConvexOn Set.univ μ J) (hsmooth : HasLipschitzGrad L J gradJ) (hlam : 0 < lam)
    (hα_pos : 0 < α) (hα_le : α ≤ lam / L) (θ₀ : EuclideanSpace ℝ (m × n))
    {θStar : EuclideanSpace ℝ (m × n)} (hmin : IsMinOn J Set.univ θStar) :
    (∀ k : ℕ, J (adaFisherGradIter H S lam α gradJ k θ₀) - J θStar ≤
        (1 - μ * α / (1 + lam)) ^ k * (J θ₀ - J θStar)) ∧
      Filter.Tendsto (fun k ↦ J (adaFisherGradIter H S lam α gradJ k θ₀))
        Filter.atTop (nhds (J θStar)) ∧
      Filter.Tendsto (fun k ↦ adaFisherGradIter H S lam α gradJ k θ₀)
        Filter.atTop (nhds θStar) := by
  simp only [adaFisherGradIter_def]
  have hlo := fun t ↦ smul_one_le_efficientFIM (H t) (S t) lam
  have hhi := fun t ↦ efficientFIM_le_one_add_smul_one (H t) (S t) lam
  exact ⟨fun k ↦ Optimization.varPrecondGradIter_stronglyConvex_sub_le hμ hJ hsmooth hlam
      hlo hhi hα_pos.le hα_le θ₀ θStar k,
    Optimization.tendsto_eval_varPrecondGradIter_of_strongConvexOn hμ hJ hsmooth hlam
      hlo hhi hα_pos hα_le θ₀ hmin,
    Optimization.tendsto_varPrecondGradIter_of_strongConvexOn hμ hJ hsmooth hlam
      hlo hhi hα_pos hα_le θ₀ hmin⟩

end StronglyConvexConvergence

/-! ### Section 3: Convex `L`-Smooth `O(1/k)` Rate & Multi-Layer `blockEfficientFIM` Extension -/

section ConvexSublinearAndMultiLayer
variable {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
  [Fintype n] [Nonempty n] [DecidableEq n]
  {J : EuclideanSpace ℝ (m × n) → ℝ}
  {gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)}

/-- Sublinear `O(1/k)` suboptimality bounds for `adaFisherGradIter` on convex `L`-smooth
objectives under Loewner-nonincreasing preconditioners and step size `0 < α ≤ lam / L`. -/
theorem prop_convex_case_sublinear_rate {L lam α : ℝ} {k : ℕ}
    (H : ℕ → Matrix m m ℝ) (S : ℕ → Matrix n n ℝ) (hJ : ConvexOn ℝ Set.univ J)
    (hsmooth : HasLipschitzGrad L J gradJ) {θStar : EuclideanSpace ℝ (m × n)}
    (hmin : IsMinOn J Set.univ θStar) (hlam : 0 < lam)
    (hmono : ∀ t < k, efficientFIM (H (t + 1)) (S (t + 1)) lam ≤ efficientFIM (H t) (S t) lam)
    (hα_pos : 0 < α) (hα_le : α ≤ lam / L) (θ₀ : EuclideanSpace ℝ (m × n)) (hk : 1 ≤ k) :
    0 ≤ J (adaFisherGradIter H S lam α gradJ k θ₀) - J θStar ∧
      J (adaFisherGradIter H S lam α gradJ k θ₀) - J θStar ≤
        Optimization.precondNormSq (efficientFIM (H 0) (S 0) lam) (θ₀ - θStar) /
          (2 * α * (k : ℝ)) ∧
      J (adaFisherGradIter H S lam α gradJ k θ₀) - J θStar ≤
        (1 + lam) * ‖θ₀ - θStar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  refine ⟨sub_nonneg.mpr (hmin (Set.mem_univ _)), ?_, ?_⟩ <;> rw [adaFisherGradIter_def]
  · exact Optimization.varPrecondGradIter_convex_sub_le hJ hsmooth hlam
      (fun t _ ↦ smul_one_le_efficientFIM (H t) (S t) lam) hmono hα_pos hα_le θ₀ θStar hk
  · exact Optimization.varPrecondGradIter_convex_sub_le_euc hJ hsmooth hlam
      (fun t _ ↦ smul_one_le_efficientFIM (H t) (S t) lam)
      (efficientFIM_le_one_add_smul_one (H 0) (S 0) lam) hmono hα_pos hα_le θ₀ θStar hk

/-- Constant-Kronecker-factor `O(1/k)` convergence of `adaFisherConstGradIter` on convex
`L`-smooth objectives for `0 < α ≤ lam / L`. -/
theorem prop_convex_case_constKF_rate {L lam α : ℝ} {k : ℕ}
    (H : Matrix m m ℝ) (S : Matrix n n ℝ) (hJ : ConvexOn ℝ Set.univ J)
    (hsmooth : HasLipschitzGrad L J gradJ) {θStar : EuclideanSpace ℝ (m × n)}
    (hmin : IsMinOn J Set.univ θStar) (hlam : 0 < lam) (hα_pos : 0 < α) (hα_le : α ≤ lam / L)
    (θ₀ : EuclideanSpace ℝ (m × n)) (hk : 1 ≤ k) :
    0 ≤ J (adaFisherConstGradIter H S lam α gradJ k θ₀) - J θStar ∧
      J (adaFisherConstGradIter H S lam α gradJ k θ₀) - J θStar ≤
        Optimization.precondNormSq (efficientFIM H S lam) (θ₀ - θStar) / (2 * α * (k : ℝ)) ∧
      J (adaFisherConstGradIter H S lam α gradJ k θ₀) - J θStar ≤
        (1 + lam) * ‖θ₀ - θStar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  rw [← adaFisherGradIter_const]
  exact prop_convex_case_sublinear_rate (fun _ ↦ H) (fun _ ↦ S) hJ hsmooth hmin hlam
    (fun _ _ ↦ le_rfl) hα_pos hα_le θ₀ hk

end ConvexSublinearAndMultiLayer

section BlockConvergence
variable {numLayers : ℕ} {m n : Fin numLayers → Type*}
  [∀ i, Fintype (m i)] [∀ i, Nonempty (m i)] [∀ i, DecidableEq (m i)]
  [∀ i, Fintype (n i)] [∀ i, Nonempty (n i)] [∀ i, DecidableEq (n i)]

/-- Loewner lower bound `lam • 1 ≤ blockEfficientFIM H S lam` across all network layers. -/
theorem smul_one_le_blockEfficientFIM (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) :
    lam • (1 : Matrix (Σ i, m i × n i) (Σ i, m i × n i) ℝ) ≤ blockEfficientFIM H S lam := by
  rw [Matrix.le_iff, show blockEfficientFIM H S lam - lam • 1 = Matrix.diagonal
      (fun idx : Σ i, m i × n i ↦
        minMaxDiag (H idx.1) idx.2.1 idx.2.1 * minMaxDiag (S idx.1) idx.2.2 idx.2.2) by
    rw [blockEfficientFIM_eq_diagonal]; ext p q; by_cases h : p = q <;> simp [h]]
  exact Matrix.posSemidef_diagonal_iff.mpr fun idx ↦
    mul_nonneg (minMaxDiag_diag_nonneg (H idx.1) idx.2.1)
      (minMaxDiag_diag_nonneg (S idx.1) idx.2.2)

/-- Loewner upper bound `blockEfficientFIM H S lam ≤ (1 + lam) • 1` across all network layers. -/
theorem blockEfficientFIM_le_one_add_smul_one (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) :
    blockEfficientFIM H S lam ≤ (1 + lam) • (1 : Matrix (Σ i, m i × n i) (Σ i, m i × n i) ℝ) := by
  rw [Matrix.le_iff, show (1 + lam) • 1 - blockEfficientFIM H S lam = Matrix.diagonal
      (fun idx : Σ i, m i × n i ↦
        1 - minMaxDiag (H idx.1) idx.2.1 idx.2.1 * minMaxDiag (S idx.1) idx.2.2 idx.2.2) by
    rw [blockEfficientFIM_eq_diagonal]; ext p q; by_cases h : p = q <;> simp [h]]
  refine Matrix.posSemidef_diagonal_iff.mpr fun idx ↦ ?_
  nlinarith [minMaxDiag_diag_nonneg (H idx.1) idx.2.1, minMaxDiag_diag_le_one (H idx.1) idx.2.1,
    minMaxDiag_diag_nonneg (S idx.1) idx.2.2, minMaxDiag_diag_le_one (S idx.1) idx.2.2]

/-- Multi-layer AdaFisher preconditioned gradient trajectory using `blockEfficientFIM`. -/
noncomputable def blockAdaFisherGradIter (H : ℕ → ∀ i, Matrix (m i) (m i) ℝ)
    (S : ℕ → ∀ i, Matrix (n i) (n i) ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (Σ i, m i × n i) → EuclideanSpace ℝ (Σ i, m i × n i)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (Σ i, m i × n i)) : EuclideanSpace ℝ (Σ i, m i × n i) :=
  Optimization.varPrecondGradIter (fun t ↦ blockEfficientFIM (H t) (S t) lam) gradJ α k θ₀
/-- Definitional unfolding of `blockAdaFisherGradIter`. -/
theorem blockAdaFisherGradIter_def (H : ℕ → ∀ i, Matrix (m i) (m i) ℝ)
    (S : ℕ → ∀ i, Matrix (n i) (n i) ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (Σ i, m i × n i) → EuclideanSpace ℝ (Σ i, m i × n i)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (Σ i, m i × n i)) :
    blockAdaFisherGradIter H S lam α gradJ k θ₀ =
      Optimization.varPrecondGradIter
        (fun t ↦ blockEfficientFIM (H t) (S t) lam) gradJ α k θ₀ := by rfl
@[simp] theorem blockAdaFisherGradIter_zero (H : ℕ → ∀ i, Matrix (m i) (m i) ℝ)
    (S : ℕ → ∀ i, Matrix (n i) (n i) ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (Σ i, m i × n i) → EuclideanSpace ℝ (Σ i, m i × n i))
    (θ₀ : EuclideanSpace ℝ (Σ i, m i × n i)) :
    blockAdaFisherGradIter H S lam α gradJ 0 θ₀ = θ₀ := by
  rw [blockAdaFisherGradIter_def, Optimization.varPrecondGradIter_zero]
@[simp] theorem blockAdaFisherGradIter_succ (H : ℕ → ∀ i, Matrix (m i) (m i) ℝ)
    (S : ℕ → ∀ i, Matrix (n i) (n i) ℝ) (lam α : ℝ)
    (gradJ : EuclideanSpace ℝ (Σ i, m i × n i) → EuclideanSpace ℝ (Σ i, m i × n i)) (k : ℕ)
    (θ₀ : EuclideanSpace ℝ (Σ i, m i × n i)) :
    blockAdaFisherGradIter H S lam α gradJ (k + 1) θ₀ =
      Optimization.precondGradStep (blockEfficientFIM (H k) (S k) lam) gradJ α
        (blockAdaFisherGradIter H S lam α gradJ k θ₀) := by
  rw [blockAdaFisherGradIter_def, Optimization.varPrecondGradIter_succ,
    ← blockAdaFisherGradIter_def]

/-- Multi-layer global linear convergence and iterate convergence of `blockAdaFisherGradIter` on
`μ`-strongly convex, `L`-smooth objectives under `0 < α ≤ lam / L`. -/
theorem blockAdaFisher_stronglyConvex_converges {μ L lam α : ℝ}
    {J : EuclideanSpace ℝ (Σ i, m i × n i) → ℝ}
    {gradJ : EuclideanSpace ℝ (Σ i, m i × n i) → EuclideanSpace ℝ (Σ i, m i × n i)}
    (H : ℕ → ∀ i, Matrix (m i) (m i) ℝ) (S : ℕ → ∀ i, Matrix (n i) (n i) ℝ) (hμ : 0 < μ)
    (hJ : StrongConvexOn Set.univ μ J) (hsmooth : HasLipschitzGrad L J gradJ) (hlam : 0 < lam)
    (hα_pos : 0 < α) (hα_le : α ≤ lam / L) (θ₀ : EuclideanSpace ℝ (Σ i, m i × n i))
    {θStar : EuclideanSpace ℝ (Σ i, m i × n i)} (hmin : IsMinOn J Set.univ θStar) :
    (∀ k : ℕ, J (blockAdaFisherGradIter H S lam α gradJ k θ₀) - J θStar ≤
        (1 - μ * α / (1 + lam)) ^ k * (J θ₀ - J θStar)) ∧
      Filter.Tendsto (fun k ↦ blockAdaFisherGradIter H S lam α gradJ k θ₀)
        Filter.atTop (nhds θStar) := by
  simp only [blockAdaFisherGradIter_def]
  have hlo := fun t ↦ smul_one_le_blockEfficientFIM (H t) (S t) lam
  have hhi := fun t ↦ blockEfficientFIM_le_one_add_smul_one (H t) (S t) lam
  exact ⟨fun k ↦ Optimization.varPrecondGradIter_stronglyConvex_sub_le hμ hJ hsmooth hlam
      hlo hhi hα_pos.le hα_le θ₀ θStar k,
    Optimization.tendsto_varPrecondGradIter_of_strongConvexOn hμ hJ hsmooth hlam
      hlo hhi hα_pos hα_le θ₀ hmin⟩

/-- Multi-layer `O(1/k)` convergence of `blockAdaFisherGradIter` on convex `L`-smooth objectives
under Loewner-nonincreasing `blockEfficientFIM` and `0 < α ≤ lam / L`. -/
theorem blockAdaFisher_convex_sublinear_rate {L lam α : ℝ} {k : ℕ}
    {J : EuclideanSpace ℝ (Σ i, m i × n i) → ℝ}
    {gradJ : EuclideanSpace ℝ (Σ i, m i × n i) → EuclideanSpace ℝ (Σ i, m i × n i)}
    (H : ℕ → ∀ i, Matrix (m i) (m i) ℝ) (S : ℕ → ∀ i, Matrix (n i) (n i) ℝ)
    (hJ : ConvexOn ℝ Set.univ J) (hsmooth : HasLipschitzGrad L J gradJ)
    {θStar : EuclideanSpace ℝ (Σ i, m i × n i)} (hmin : IsMinOn J Set.univ θStar) (hlam : 0 < lam)
    (hmono : ∀ t < k,
      blockEfficientFIM (H (t + 1)) (S (t + 1)) lam ≤ blockEfficientFIM (H t) (S t) lam)
    (hα_pos : 0 < α) (hα_le : α ≤ lam / L) (θ₀ : EuclideanSpace ℝ (Σ i, m i × n i))
    (hk : 1 ≤ k) :
    0 ≤ J (blockAdaFisherGradIter H S lam α gradJ k θ₀) - J θStar ∧
      J (blockAdaFisherGradIter H S lam α gradJ k θ₀) - J θStar ≤
        (1 + lam) * ‖θ₀ - θStar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  refine ⟨sub_nonneg.mpr (hmin (Set.mem_univ _)), ?_⟩; rw [blockAdaFisherGradIter_def]
  exact Optimization.varPrecondGradIter_convex_sub_le_euc hJ hsmooth hlam
    (fun t _ ↦ smul_one_le_blockEfficientFIM (H t) (S t) lam)
    (blockEfficientFIM_le_one_add_smul_one (H 0) (S 0) lam) hmono hα_pos hα_le θ₀ θStar hk

end BlockConvergence

/-! ### Section 4: Genuine `efficientFIM` Counterexamples & Anisotropic `Fin 2 × Fin 2` Witness -/

section CounterexamplesAndWitness

private lemma minMaxDiag_finTwo_pair :
    (minMaxDiag (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 ∧
      minMaxDiag (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1) ∧
    minMaxDiag (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have h1_min : diagMin M₁ = 1 := le_antisymm (by simpa [M₁] using diagMin_le M₁ 0)
    ((le_diagMin_iff M₁ 1).mpr fun i ↦ by fin_cases i <;> simp [M₁])
  have h1_max : diagMax M₁ = 2 := le_antisymm
    ((diagMax_le_iff M₁ 2).mpr fun i ↦ by fin_cases i <;> simp [M₁])
    (by simpa [M₁] using le_diagMax M₁ 1)
  have h2_min : diagMin M₂ = 1 := le_antisymm (by simpa [M₂] using diagMin_le M₂ 1)
    ((le_diagMin_iff M₂ 1).mpr fun i ↦ by fin_cases i <;> simp [M₂])
  have h2_max : diagMax M₂ = 2 := le_antisymm
    ((diagMax_le_iff M₂ 2).mpr fun i ↦ by fin_cases i <;> simp [M₂])
    (by simpa [M₂] using le_diagMax M₂ 0)
  simp only [minMaxDiag_apply, ↓reduceIte, h1_min, h1_max, h2_min, h2_max, M₁, M₂]; norm_num

private lemma norm_sq_single_finTwoProd (ij₀ : Fin 2 × Fin 2) :
    ‖(WithLp.toLp 2 (Pi.single ij₀ (1 : ℝ)) : EuclideanSpace ℝ (Fin 2 × Fin 2))‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ij₀]
  · simp
  · intro pq _ hpq; simp [Pi.single_eq_of_ne hpq]
  · intro h; exact (h (Finset.mem_univ ij₀)).elim

private lemma weighted_quad_properties {ι : Type*} [Fintype ι] {w : ι → ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hw : ∀ i : ι, μ ≤ w i ∧ w i ≤ L) :
    let J : EuclideanSpace ℝ ι → ℝ := fun θ ↦ (1 / 2 : ℝ) * ∑ i : ι, w i * (θ i) ^ 2
    let gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun θ ↦ WithLp.toLp 2 fun i ↦ w i * θ i
    StrongConvexOn Set.univ μ J ∧ HasLipschitzGrad L J gradJ ∧ IsMinOn J Set.univ 0 := by
  intro J gradJ
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩, ?_⟩
  · simp only [J, smul_eq_mul]; rw [PiLp.norm_sq_eq_of_L2]
    have hsum_eq : a * ((1 / 2 : ℝ) * ∑ i, w i * (x i) ^ 2) +
        b * ((1 / 2 : ℝ) * ∑ i, w i * (y i) ^ 2) - a * b * (μ / 2 * ∑ i, ‖(x - y) i‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i, (a * (w i * (x i) ^ 2) + b * (w i * (y i) ^ 2) -
        a * b * μ * (x i - y i) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hwi := (hw i).1
    have hid : a * (w i * (x i) ^ 2) + b * (w i * (y i) ^ 2) -
        w i * (a * x i + b * y i) ^ 2 = w i * (a * b * (x i - y i) ^ 2) := by
      rw [show b = 1 - a by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨2 * c / L, by positivity, fun h hh ↦ ?_⟩; rw [dist_zero_right] at hh
    have hdiff : J (x + h) - J x - (innerSL ℝ (gradJ x)) h =
        (1 / 2 : ℝ) * ∑ i, w i * (h i) ^ 2 := by
      rw [innerSL_apply_apply, PiLp.inner_apply]
      simp only [J, gradJ, PiLp.add_apply, RCLike.inner_apply, conj_trivial,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_le : (∑ i, w i * (h i) ^ 2) ≤ L * ‖h‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.norm_eq_abs, sq_abs] using
          mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg (h i))
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i, w i * (h i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hμ.le.trans (hw i).1) (sq_nonneg _))
    rw [hdiff, Real.norm_of_nonneg hnn]; nlinarith [(lt_div_iff₀' hL).mp hh, norm_nonneg h]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [gradJ, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hw_sq : (w i) ^ 2 ≤ L ^ 2 := (sq_le_sq₀ (hμ.le.trans (hw i).1) hL.le).mpr (hw i).2
    calc (w i * x i - w i * y i) ^ 2
      = (w i) ^ 2 * (x i - y i) ^ 2 := by ring
      _ ≤ L ^ 2 * (x i - y i) ^ 2 := mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)
  · rw [isMinOn_iff]; intro z _
    simp only [J, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hμ.le.trans (hw i).1) (sq_nonneg _))

/-- Counterexample on `Fin 2 × Fin 2` refuting the unscaled step-size bound `α ≤ 1 / L`: with
default damping `lam = 1 / 1000`, `H = S = Matrix.diagonal ![1, 2]`, `1`-strongly convex
`1`-smooth `J θ = (1 / 2) * ‖θ‖ ^ 2`, and `α = 1 ≤ 1 / 1`, `adaFisherConstGradIter` violates the
`O(1/k)` inequality at `k = 1` and diverges exponentially (`999 ^ k ≤ ‖θ_k‖`). -/
theorem prop_convex_case_unscaled_stepsize_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let J : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 (Pi.single (0, 0) 1)
    StrongConvexOn Set.univ 1 J ∧ HasLipschitzGrad 1 J id ∧ IsMinOn J Set.univ 0 ∧
      ‖θ₀ - 0‖ ^ 2 / (2 * 1 * (1 : ℝ)) <
        J (adaFisherConstGradIter H S (1 / 1000) 1 id 1 θ₀) - J 0 ∧
      (∀ k : ℕ, (999 : ℝ) ^ k ≤ ‖adaFisherConstGradIter H S (1 / 1000) 1 id k θ₀‖) := by
  intro H S J θ₀
  have hJ_eq : J = fun θ : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
      (1 / 2 : ℝ) * ∑ ij, (1 : ℝ) * (θ ij) ^ 2 := by
    ext θ; simp [J, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hid_eq : (id : EuclideanSpace ℝ (Fin 2 × Fin 2) → _) =
      fun θ ↦ WithLp.toLp 2 fun ij ↦ (1 : ℝ) * θ ij := by ext θ ij; simp
  obtain ⟨hsc, hsmooth, hmin⟩ := hJ_eq.symm ▸ hid_eq.symm ▸
    weighted_quad_properties (ι := Fin 2 × Fin 2) (w := fun _ ↦ 1) zero_lt_one zero_lt_one
      (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hHS0 : minMaxDiag H 0 0 = 0 ∧ minMaxDiag S 0 0 = 0 :=
    ⟨minMaxDiag_finTwo_pair.1.1, minMaxDiag_finTwo_pair.1.1⟩
  have hlam : (0 : ℝ) < 1 / 1000 := by norm_num
  have hiter : ∀ k : ℕ,
      adaFisherConstGradIter H S (1 / 1000) 1 id k θ₀ = (-999 : ℝ) ^ k • θ₀ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      ext ij; rw [adaFisherConstGradIter_succ, adaFisherGradStep_apply H S hlam, ih]
      by_cases hij : ij = (0, 0)
      · subst hij
        simp only [id_eq, θ₀, PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same,
          hHS0.1, hHS0.2, pow_succ]; ring
      · simp only [id_eq, θ₀, PiLp.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij,
          mul_zero, zero_div, sub_zero]
  have hnorm0 : ‖θ₀‖ = 1 := by nlinarith [norm_sq_single_finTwoProd (0, 0), norm_nonneg θ₀]
  refine ⟨hsc, hsmooth, hmin, ?_, fun k ↦ ?_⟩
  · rw [hiter 1]
    simp only [J, sub_zero, norm_smul, Real.norm_eq_abs, hnorm0, mul_one, norm_zero]; norm_num
  · rw [hiter k, norm_smul, Real.norm_eq_abs, hnorm0, mul_one, abs_pow]; norm_num

private noncomputable def huberAux (u : ℝ) : ℝ :=
  if u ≤ -1 then -u - 1 / 2 else if u ≤ 1 then u ^ 2 / 2 else u - 1 / 2
private noncomputable def huberDerivAux (u : ℝ) : ℝ :=
  if u ≤ -1 then -1 else if u ≤ 1 then u else 1
private lemma huber_eq_aux (u : ℝ) :
    (if |u| ≤ 1 then u ^ 2 / 2 else |u| - 1 / 2) = huberAux u := by
  dsimp only [huberAux]
  rcases lt_or_ge u (-1) with hu1 | hu1
  · simp [hu1.le, abs_of_neg (by linarith : u < 0), not_le.mpr (by linarith : 1 < -u)]
  · rcases hu1.eq_or_lt with rfl | hu1'
    · norm_num
    · rcases le_or_gt u 1 with hu2 | hu2
      · simp [not_le.mpr hu1', hu2, abs_le.mpr ⟨hu1'.le, hu2⟩]
      · simp [not_le.mpr hu1', not_le.mpr hu2, abs_of_pos (by linarith : 0 < u)]
private lemma huberDeriv_eq_aux (u : ℝ) : max (-1) (min 1 u) = huberDerivAux u := by
  rw [min_def, max_def]; dsimp only [huberDerivAux]; split_ifs <;> linarith
private lemma huberAux_bregman_bounds (u v : ℝ) :
    0 ≤ huberAux v - huberAux u - huberDerivAux u * (v - u) ∧
      huberAux v - huberAux u - huberDerivAux u * (v - u) ≤ (v - u) ^ 2 / 2 := by
  dsimp only [huberAux, huberDerivAux]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (v - u), sq_nonneg (v + 1), sq_nonneg (v - 1),
      sq_nonneg (u + 1), sq_nonneg (u - 1)]
private lemma huberDerivAux_lipschitz (u v : ℝ) :
    (huberDerivAux u - huberDerivAux v) ^ 2 ≤ (u - v) ^ 2 := by
  dsimp only [huberDerivAux]; split_ifs <;> nlinarith [sq_nonneg (u - v)]

/-- Counterexample on `Fin 2 × Fin 2` refuting the unscaled numerator `‖θ₀ - θStar‖² / (2 α k)`
even when both `0 < α ≤ lam / L` and `α ≤ 1 / L` hold (`lam = 3`, `L = 1`, `α = 1`): on a
`1`-smooth convex Huber objective with constant `H = S = Matrix.diagonal ![1, 2]`, `k = 4` gives
`‖θ₀ - 0‖² / (2 * 1 * 4) < J θ_4 - J 0`. -/
theorem prop_convex_case_unscaled_numerator_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let huber1D : ℝ → ℝ := fun u ↦ if |u| ≤ 1 then u ^ 2 / 2 else |u| - 1 / 2
    let J : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ := fun θ ↦ huber1D (θ (1, 1))
    let gradJ : EuclideanSpace ℝ (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      fun θ ↦ WithLp.toLp 2 (Pi.single (1, 1) (max (-1) (min 1 (θ (1, 1)))))
    let θ₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := (4 : ℝ) • WithLp.toLp 2 (Pi.single (1, 1) 1)
    ConvexOn ℝ Set.univ J ∧ HasLipschitzGrad 1 J gradJ ∧ IsMinOn J Set.univ 0 ∧
      (1 : ℝ) ≤ (3 : ℝ) / 1 ∧
      ‖θ₀ - 0‖ ^ 2 / (2 * 1 * (4 : ℝ)) <
        J (adaFisherConstGradIter H S 3 1 gradJ 4 θ₀) - J 0 := by
  intro H S huber1D J gradJ θ₀
  have hJ_aux : ∀ z : EuclideanSpace ℝ (Fin 2 × Fin 2), J z = huberAux (z (1, 1)) :=
    fun z ↦ huber_eq_aux (z (1, 1))
  have hcoord_sq : ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2), (v (1, 1)) ^ 2 ≤ ‖v‖ ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
      (f := fun pq : Fin 2 × Fin 2 ↦ ‖v pq‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hinner : ∀ z h : EuclideanSpace ℝ (Fin 2 × Fin 2),
      (innerSL ℝ (gradJ z)) h = huberDerivAux (z (1, 1)) * h (1, 1) := fun z h ↦ by
    rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single (1, 1)]
    · simp only [gradJ, Pi.single_eq_same, RCLike.inner_apply, conj_trivial, huberDeriv_eq_aux]
      ring
    · intro pq _ hpq; simp [gradJ, Pi.single_eq_of_ne hpq]
    · intro hmem; exact (hmem (Finset.mem_univ (1, 1))).elim
  have hconv : ConvexOn ℝ Set.univ J := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : EuclideanSpace ℝ (Fin 2 × Fin 2) := a • x + b • y
    have hx := (huberAux_bregman_bounds (z (1, 1)) (x (1, 1))).1
    have hy := (huberAux_bregman_bounds (z (1, 1)) (y (1, 1))).1
    have hlin : a * (x (1, 1) - z (1, 1)) + b * (y (1, 1) - z (1, 1)) = 0 := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]; ring
    have hzero : a * (huberDerivAux (z (1, 1)) * (x (1, 1) - z (1, 1))) +
        b * (huberDerivAux (z (1, 1)) * (y (1, 1) - z (1, 1))) = 0 := by
      linear_combination huberDerivAux (z (1, 1)) * hlin
    have hcomb : (a + b) * J z ≤ a * J x + b * J y := by
      rw [hJ_aux z, hJ_aux x, hJ_aux y]; linarith [mul_nonneg ha hx, mul_nonneg hb hy]
    rw [hab, one_mul] at hcomb; simpa only [z, smul_eq_mul] using hcomb
  have hsmooth : HasLipschitzGrad 1 J gradJ := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc; rw [Metric.eventually_nhds_iff]
      refine ⟨2 * c, by positivity, fun h hh ↦ ?_⟩; rw [dist_zero_right] at hh
      have hb := huberAux_bregman_bounds (x (1, 1)) ((x + h) (1, 1))
      rw [show (x + h) (1, 1) - x (1, 1) = h (1, 1) by simp] at hb
      rw [hJ_aux (x + h), hJ_aux x, hinner x h, Real.norm_of_nonneg hb.1]
      nlinarith [hb.2, hcoord_sq h, norm_nonneg h]
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), one_mul]
      have lhs_eq : ‖gradJ x - gradJ y‖ ^ 2 =
          (huberDerivAux (x (1, 1)) - huberDerivAux (y (1, 1))) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (1, 1)]
        · simp only [gradJ, PiLp.sub_apply, Pi.single_eq_same, Real.norm_eq_abs, sq_abs,
            huberDeriv_eq_aux]
        · intro pq _ hpq; simp [gradJ, hpq]
        · intro hmem; exact (hmem (Finset.mem_univ (1, 1))).elim
      exact (lhs_eq.le.trans (huberDerivAux_lipschitz _ _)).trans
        (by simpa using hcoord_sq (x - y))
  have hmin : IsMinOn J Set.univ 0 := by
    rw [isMinOn_iff]; intro z _; rw [hJ_aux 0, hJ_aux z]
    have hb := (huberAux_bregman_bounds 0 (z (1, 1))).1
    have h0 : huberAux 0 = 0 ∧ huberDerivAux 0 = 0 := by simp [huberAux, huberDerivAux]
    simp only [PiLp.zero_apply]; rw [h0.1, h0.2, zero_mul] at hb; rw [h0.1]; linarith
  have hHS1 : minMaxDiag H 1 1 = 1 ∧ minMaxDiag S 1 1 = 1 :=
    ⟨minMaxDiag_finTwo_pair.1.2, minMaxDiag_finTwo_pair.1.2⟩
  have hstep_val : ∀ c : ℝ, 1 ≤ c →
      adaFisherGradStep H S 3 1 gradJ (c • WithLp.toLp 2 (Pi.single (1, 1) 1)) =
        (c - 1 / 4) • WithLp.toLp 2 (Pi.single (1, 1) 1) := by
    intro c hc; ext ij; rw [adaFisherGradStep_apply H S (by norm_num : (0 : ℝ) < 3)]
    by_cases hij : ij = (1, 1)
    · subst hij
      have hderiv : max (-1) (min 1 (c * 1)) = 1 := by
        rw [mul_one, huberDeriv_eq_aux]; dsimp [huberDerivAux]; split_ifs <;> linarith
      simp only [gradJ, PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same, hderiv, hHS1.1, hHS1.2]
      ring
    · simp only [gradJ, PiLp.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij,
        mul_zero, zero_div, sub_zero]
  have h4 : adaFisherConstGradIter H S 3 1 gradJ 4 θ₀ =
      (3 : ℝ) • WithLp.toLp 2 (Pi.single (1, 1) 1) := by
    dsimp only [θ₀]
    rw [adaFisherConstGradIter_succ, adaFisherConstGradIter_succ, adaFisherConstGradIter_succ,
      adaFisherConstGradIter_succ, adaFisherConstGradIter_zero,
      hstep_val 4 (by norm_num), hstep_val (4 - 1 / 4) (by norm_num),
      hstep_val (4 - 1 / 4 - 1 / 4) (by norm_num),
      hstep_val (4 - 1 / 4 - 1 / 4 - 1 / 4) (by norm_num)]; norm_num
  refine ⟨hconv, hsmooth, hmin, by norm_num, ?_⟩
  have hn0 : ‖θ₀ - 0‖ ^ 2 = 16 := by
    rw [sub_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_single_finTwoProd]
    norm_num
  have hJ4 : J (adaFisherConstGradIter H S 3 1 gradJ 4 θ₀) = 5 / 2 := by
    rw [h4, hJ_aux]
    simp only [PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, huberAux]; norm_num
  have hJ0 : J 0 = 0 := by rw [hJ_aux]; simp [huberAux]
  linarith

/-- Genuine `Fin 2 × Fin 2` anisotropic strongly convex and convex witness with non-constant
Kronecker factors `H_seq` and `H_dec` satisfying `prop_convex_case_stronglyConvex_converges`,
`prop_convex_case_sublinear_rate`, and `prop_convex_case_constKF_rate`. -/
theorem adaFisher_convex_anisotropic_witness :
    let w : Fin 2 × Fin 2 → ℝ := fun ij ↦ if ij = (0, 0) then 1 else 2
    let J : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ :=
      fun θ ↦ (1 / 2 : ℝ) * ∑ ij : Fin 2 × Fin 2, w ij * (θ ij) ^ 2
    let gradJ : EuclideanSpace ℝ (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      fun θ ↦ WithLp.toLp 2 fun ij ↦ w ij * θ ij
    let H_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Matrix.diagonal (if Even t then ![1, 2] else ![2, 1])
    let H_dec : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Matrix.diagonal (if t = 0 then ![1, 2] else ![1, 1])
    let S_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 2]
    let θ₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ 1
    efficientFIM (H_seq 0) (S_seq 0) (1 / 2) ≠ efficientFIM (H_seq 1) (S_seq 1) (1 / 2) ∧
      efficientFIM (H_dec 1) (S_seq 1) (1 / 2) < efficientFIM (H_dec 0) (S_seq 0) (1 / 2) ∧
      StrongConvexOn Set.univ 1 J ∧ HasLipschitzGrad 2 J gradJ ∧
      (∀ k : ℕ, J (adaFisherGradIter H_seq S_seq (1 / 2) (1 / 4) gradJ k θ₀) - J 0 ≤
        (5 / 6 : ℝ) ^ k * (J θ₀ - J 0)) ∧
      Filter.Tendsto (fun k ↦ adaFisherGradIter H_seq S_seq (1 / 2) (1 / 4) gradJ k θ₀)
        Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        J (adaFisherGradIter H_dec S_seq (1 / 2) (1 / 4) gradJ k θ₀) - J 0 ≤
          (3 / 2 : ℝ) * ‖θ₀ - 0‖ ^ 2 / (2 * (1 / 4) * (k : ℝ))) ∧
      (∀ k : ℕ, 1 ≤ k →
        J (adaFisherConstGradIter (H_seq 0) (S_seq 0) (1 / 2) (1 / 4) gradJ k θ₀) - J 0 ≤
          (3 / 2 : ℝ) * ‖θ₀ - 0‖ ^ 2 / (2 * (1 / 4) * (k : ℝ))) := by
  intro w J gradJ H_seq H_dec S_seq θ₀
  have hne_fim :
      efficientFIM (H_seq 0) (S_seq 0) (1 / 2) ≠ efficientFIM (H_seq 1) (S_seq 1) (1 / 2) := by
    intro heq
    have hval := congrArg (fun M ↦ M (0, 1) (0, 1)) heq
    rw [efficientFIM_apply, efficientFIM_apply] at hval; simp only [↓reduceIte] at hval
    have hH0 : minMaxDiag (H_seq 0) 0 0 = 0 := by
      simp only [H_seq, Even.zero, ↓reduceIte]; exact minMaxDiag_finTwo_pair.1.1
    have hH1 : minMaxDiag (H_seq 1) 0 0 = 1 := by
      simp only [H_seq, Nat.not_even_one, ↓reduceIte]; exact minMaxDiag_finTwo_pair.2
    have hS0 : minMaxDiag (S_seq 0) 1 1 = 1 := minMaxDiag_finTwo_pair.1.2
    rw [hH0, hH1, hS0] at hval; norm_num at hval
  have hdec_mono : ∀ t : ℕ,
      efficientFIM (H_dec (t + 1)) (S_seq (t + 1)) (1 / 2) ≤
        efficientFIM (H_dec t) (S_seq t) (1 / 2) := fun t ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [Matrix.le_iff]
      have hdiff : efficientFIM (H_dec 0) (S_seq 0) (1 / 2) -
            efficientFIM (H_dec 1) (S_seq 1) (1 / 2) =
          Matrix.diagonal fun ij : Fin 2 × Fin 2 ↦
            minMaxDiag (H_dec 0) ij.1 ij.1 * minMaxDiag (S_seq 0) ij.2 ij.2 -
              minMaxDiag (H_dec 1) ij.1 ij.1 * minMaxDiag (S_seq 1) ij.2 ij.2 := by
        ext p q; by_cases hpq : p = q <;> simp [hpq, efficientFIM_apply]
      rw [hdiff, Matrix.posSemidef_diagonal_iff]
      intro ij
      have hH1_zero : minMaxDiag (H_dec 1) ij.1 ij.1 = 0 := by
        have hH1_eq : H_dec 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [H_dec]
        have hlo : (1 : ℝ) ≤ diagMin (H_dec 1) :=
          (le_diagMin_iff (H_dec 1) 1).mpr fun a ↦ by rw [hH1_eq]; simp
        have hhi : diagMax (H_dec 1) ≤ 1 :=
          (diagMax_le_iff (H_dec 1) 1).mpr fun a ↦ by rw [hH1_eq]; simp
        have heq : diagMin (H_dec 1) = diagMax (H_dec 1) :=
          le_antisymm (diagMin_le_diagMax _) (hhi.trans hlo)
        simp [minMaxDiag_apply, heq]
      rw [hH1_zero, zero_mul, sub_zero]
      exact mul_nonneg (minMaxDiag_diag_nonneg _ _) (minMaxDiag_diag_nonneg _ _)
    · have hHt : H_dec (t + 1) = H_dec t := by simp [H_dec, show t ≠ 0 by omega]
      rw [hHt]
  have hdec_ne :
      efficientFIM (H_dec 1) (S_seq 1) (1 / 2) ≠ efficientFIM (H_dec 0) (S_seq 0) (1 / 2) := by
    intro heq
    have hval := congrArg (fun M ↦ M (1, 1) (1, 1)) heq
    rw [efficientFIM_apply, efficientFIM_apply] at hval; simp only [↓reduceIte] at hval
    have hH1_eq : H_dec 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [H_dec]
    have hH1 : minMaxDiag (H_dec 1) 1 1 = 0 := by
      have hlo : (1 : ℝ) ≤ diagMin (H_dec 1) :=
        (le_diagMin_iff (H_dec 1) 1).mpr fun a ↦ by rw [hH1_eq]; simp
      have hhi : diagMax (H_dec 1) ≤ 1 :=
        (diagMax_le_iff (H_dec 1) 1).mpr fun a ↦ by rw [hH1_eq]; simp
      simp [minMaxDiag_apply, le_antisymm (diagMin_le_diagMax _) (hhi.trans hlo)]
    have hH0 : minMaxDiag (H_dec 0) 1 1 = 1 := by
      simp only [H_dec, ↓reduceIte]; exact minMaxDiag_finTwo_pair.1.2
    have hS0 : minMaxDiag (S_seq 0) 1 1 = 1 := minMaxDiag_finTwo_pair.1.2
    rw [hH1, hH0, hS0] at hval; norm_num at hval
  obtain ⟨hsc, hsmooth, hmin0⟩ := weighted_quad_properties (w := w) zero_lt_one zero_lt_two
    fun ij ↦ by dsimp [w]; split_ifs <;> norm_num
  obtain ⟨hlin, -, htend⟩ := prop_convex_case_stronglyConvex_converges (lam := 1 / 2)
    (α := 1 / 4) H_seq S_seq zero_lt_one hsc hsmooth (by norm_num) (by norm_num) (by norm_num)
    θ₀ hmin0
  have hconv : ConvexOn ℝ Set.univ J := hsc.convexOn fun r ↦ by positivity
  refine ⟨hne_fim, lt_of_le_of_ne (hdec_mono 0) hdec_ne, hsc, hsmooth,
    fun k ↦ (hlin k).trans_eq (by ring), htend, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact (prop_convex_case_sublinear_rate (lam := 1 / 2) (α := 1 / 4) H_dec S_seq hconv hsmooth
      hmin0 (by norm_num) (fun t _ ↦ hdec_mono t) (by norm_num) (by norm_num) θ₀ hk).2.2.trans_eq
      (by ring)
  · exact (prop_convex_case_constKF_rate (lam := 1 / 2) (α := 1 / 4) (H_seq 0) (S_seq 0) hconv
      hsmooth hmin0 (by norm_num) (by norm_num) (by norm_num) θ₀ hk).2.2.trans_eq (by ring)

end CounterexamplesAndWitness

end Papers.arxiv_2504_20096
