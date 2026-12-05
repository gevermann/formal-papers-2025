module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16574.Models
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regularization Penalties, Penalized Likelihoods, BIC, and Error Metrics

Formalizes Section 2.2 (*Regularization methods*), Remark 1 (`BIC`), and Section 5.2 error
metrics (`Bias`, `RMSE`) of `arXiv:2502.16574v1` (Ndoye & Diop) under standard Lean axioms:
* Coordinate/vector penalties (`main.tex:129-138, 154-168`), noting `\gamma_i` index typos,
  `"L_1 norm"` in Ridge (`main.tex:159`), and the omitted factor `n` relative to
  `\label{flasso}`, and `\label{fenet}`.
* Verbatim ($l_n + P$) vs. repaired ($l_n - P$) objectives, with concrete binary counterexamples
  proving the verbatim objectives are unbounded above (`main.tex:141, 154, 161, 167`).
* Compact and global coercive MLE existence on `ParamSpace p q` plus $L^1$/$L^2$ shrinkage.
* BIC (`main.tex:169-174`, omitting trailing `+`) and empirical/population Bias and RMSE
  (`main.tex:317-319`), including the bias-variance decomposition.
-/

public section

namespace Papers.arxiv_2502_16574

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ## Coordinate and Vector Penalty Functions -/

/-- General penalty $n(\sum_i p(\lambda_\beta, |\beta_i|) +
\sum_j p(\lambda_\gamma, |\gamma_j|))$. -/
noncomputable def penaltyTerm {p q : ℕ} (n : ℕ) (pPen : ℝ → ℝ → ℝ) (lamβ lamγ : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  (n : ℝ) * ((∑ i : Fin p, pPen lamβ |β i|) + ∑ j : Fin q, pPen lamγ |γ j|)

/-- Definitional unfolding of `penaltyTerm`. -/
theorem penaltyTerm_def {p q : ℕ} (n : ℕ) (pPen : ℝ → ℝ → ℝ) (lamβ lamγ : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : penaltyTerm n pPen lamβ lamγ β γ =
      (n : ℝ) * ((∑ i, pPen lamβ |β i|) + ∑ j, pPen lamγ |γ j|) := by rfl

/-- Non-negativity of `penaltyTerm` when `pPen` is non-negative on `[0, ∞)`. -/
theorem penaltyTerm_nonneg {p q : ℕ} (n : ℕ) {pPen : ℝ → ℝ → ℝ} {lamβ lamγ : ℝ}
    (hβ : ∀ u : ℝ, 0 ≤ u → 0 ≤ pPen lamβ u) (hγ : ∀ u : ℝ, 0 ≤ u → 0 ≤ pPen lamγ u)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : 0 ≤ penaltyTerm n pPen lamβ lamγ β γ := by
  rw [penaltyTerm_def]; exact mul_nonneg (Nat.cast_nonneg n) (add_nonneg
    (Finset.sum_nonneg fun _ _ => hβ _ (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => hγ _ (abs_nonneg _)))

/-- Coordinate LASSO penalty $p(\lambda, u) = \lambda |u|$. -/
noncomputable abbrev lassoCoordPenalty (lam u : ℝ) : ℝ := lam * |u|

/-- Coordinate Ridge penalty $p(\lambda, u) = \lambda u^2$. -/
noncomputable abbrev ridgeCoordPenalty (lam u : ℝ) : ℝ := lam * u ^ 2

/-- Coordinate Elastic-Net penalty $\alpha \lambda |u| + \frac{1 - \alpha}{2} \lambda u^2$. -/
noncomputable abbrev elasticNetCoordPenalty (α lam u : ℝ) : ℝ :=
  α * lam * |u| + ((1 - α) / 2) * lam * u ^ 2

/-- At `α = 1`, `elasticNetCoordPenalty` reduces to `lassoCoordPenalty`. -/
theorem elasticNetCoordPenalty_alpha_one (lam u : ℝ) :
    elasticNetCoordPenalty 1 lam u = lassoCoordPenalty lam u := by
  dsimp only [elasticNetCoordPenalty, lassoCoordPenalty]; ring

/-- At `α = 0`, `elasticNetCoordPenalty` reduces to `(1 / 2) * ridgeCoordPenalty`. -/
theorem elasticNetCoordPenalty_alpha_zero (lam u : ℝ) :
    elasticNetCoordPenalty 0 lam u = (1 / 2) * ridgeCoordPenalty lam u := by ring

/-- Non-negativity of `elasticNetCoordPenalty` for `0 ≤ α ≤ 1` and `0 ≤ lam`. -/
theorem elasticNetCoordPenalty_nonneg {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (u : ℝ) : 0 ≤ elasticNetCoordPenalty α lam u := by
  have : 0 ≤ (1 - α) / 2 := by linarith
  positivity

/-- Strict positivity of `elasticNetCoordPenalty` for `0 ≤ α ≤ 1`, `0 < lam`, and `u ≠ 0`. -/
theorem elasticNetCoordPenalty_pos {α lam u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (hu : u ≠ 0) : 0 < elasticNetCoordPenalty α lam u := by
  dsimp only [elasticNetCoordPenalty]
  rcases eq_or_lt_of_le hα0 with rfl | hαp
  · have h2 : 0 < ((1 - 0) / 2) * lam * u ^ 2 := by positivity
    linarith
  · have h1α : 0 ≤ (1 - α) / 2 := by linarith
    have h1 : 0 < α * lam * |u| := mul_pos (mul_pos hαp hlam) (abs_pos.mpr hu)
    have h2 : 0 ≤ ((1 - α) / 2) * lam * u ^ 2 := by positivity
    linarith

/-- Total LASSO penalty $\lambda_\beta \sum_i |\beta_i| + \lambda_\gamma \sum_j |\gamma_j|$. -/
noncomputable def lassoPenalty {p q : ℕ} (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  lamβ * (∑ i : Fin p, |β i|) + lamγ * (∑ j : Fin q, |γ j|)

/-- Definitional unfolding of `lassoPenalty`. -/
theorem lassoPenalty_def {p q : ℕ} (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    lassoPenalty lamβ lamγ β γ = lamβ * (∑ i, |β i|) + lamγ * (∑ j, |γ j|) := by rfl

/-- `lassoPenalty` vanishes at `(0, 0)`. -/
@[simp] theorem lassoPenalty_zero {p q : ℕ} (lamβ lamγ : ℝ) :
    lassoPenalty lamβ lamγ (0 : Fin p → ℝ) (0 : Fin q → ℝ) = 0 := by simp [lassoPenalty_def]

/-- Non-negativity of `lassoPenalty` for `0 ≤ lamβ` and `0 ≤ lamγ`. -/
theorem lassoPenalty_nonneg {p q : ℕ} {lamβ lamγ : ℝ} (hβ : 0 ≤ lamβ) (hγ : 0 ≤ lamγ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : 0 ≤ lassoPenalty lamβ lamγ β γ := by
  rw [lassoPenalty_def]; positivity

/-- Continuity of `lassoPenalty` on `ParamSpace p q`. -/
theorem continuous_lassoPenalty_paramSpace {p q : ℕ} (lamβ lamγ : ℝ) :
    Continuous fun θ : ParamSpace p q => lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  simp only [lassoPenalty_def]
  exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    continuous_abs.comp ((continuous_apply i).comp continuous_paramBeta))).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      continuous_abs.comp ((continuous_apply j).comp continuous_paramGamma)))

/-- Total Ridge penalty $\lambda_\beta \sum_i \beta_i^2 + \lambda_\gamma \sum_j \gamma_j^2$. -/
noncomputable def ridgePenalty {p q : ℕ} (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  lamβ * (∑ i : Fin p, (β i) ^ 2) + lamγ * (∑ j : Fin q, (γ j) ^ 2)

/-- Definitional unfolding of `ridgePenalty`. -/
theorem ridgePenalty_def {p q : ℕ} (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    ridgePenalty lamβ lamγ β γ = lamβ * (∑ i, (β i) ^ 2) + lamγ * (∑ j, (γ j) ^ 2) := by rfl

/-- `ridgePenalty` vanishes at `(0, 0)`. -/
@[simp] theorem ridgePenalty_zero {p q : ℕ} (lamβ lamγ : ℝ) :
    ridgePenalty lamβ lamγ (0 : Fin p → ℝ) (0 : Fin q → ℝ) = 0 := by simp [ridgePenalty_def]

/-- Non-negativity of `ridgePenalty` for `0 ≤ lamβ` and `0 ≤ lamγ`. -/
theorem ridgePenalty_nonneg {p q : ℕ} {lamβ lamγ : ℝ} (hβ : 0 ≤ lamβ) (hγ : 0 ≤ lamγ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : 0 ≤ ridgePenalty lamβ lamγ β γ := by
  rw [ridgePenalty_def]; positivity

/-- Continuity of `ridgePenalty` on `ParamSpace p q`. -/
theorem continuous_ridgePenalty_paramSpace {p q : ℕ} (lamβ lamγ : ℝ) :
    Continuous fun θ : ParamSpace p q => ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  simp only [ridgePenalty_def]
  exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp continuous_paramBeta).pow 2)).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp continuous_paramGamma).pow 2))

/-- Combined Elastic-Net penalty $\lambda_\beta \alpha (\|\beta\|_1 + \|\gamma\|_1) +
\lambda_\gamma \frac{1-\alpha}{2} (\|\beta\|_2^2 + \|\gamma\|_2^2)$. -/
noncomputable def elasticNetPenalty {p q : ℕ} (α lamβ lamγ : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  lamβ * α * ((∑ i : Fin p, |β i|) + ∑ j : Fin q, |γ j|) +
    lamγ * ((1 - α) / 2) * ((∑ i : Fin p, (β i) ^ 2) + ∑ j : Fin q, (γ j) ^ 2)

/-- Definitional unfolding of `elasticNetPenalty`. -/
theorem elasticNetPenalty_def {p q : ℕ} (α lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    elasticNetPenalty α lamβ lamγ β γ = lamβ * α * ((∑ i, |β i|) + ∑ j, |γ j|) +
      lamγ * ((1 - α) / 2) * ((∑ i, (β i) ^ 2) + ∑ j, (γ j) ^ 2) := by rfl

/-- `elasticNetPenalty` vanishes at `(0, 0)`. -/
@[simp] theorem elasticNetPenalty_zero {p q : ℕ} (α lamβ lamγ : ℝ) :
    elasticNetPenalty α lamβ lamγ (0 : Fin p → ℝ) (0 : Fin q → ℝ) = 0 := by
  simp [elasticNetPenalty_def]

private theorem elasticNetPenalty_decomp {p q : ℕ} (α lamβ lamγ : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : elasticNetPenalty α lamβ lamγ β γ =
      lassoPenalty (lamβ * α) (lamβ * α) β γ +
        ridgePenalty (lamγ * ((1 - α) / 2)) (lamγ * ((1 - α) / 2)) β γ := by
  simp only [elasticNetPenalty_def, lassoPenalty_def, ridgePenalty_def]; ring

/-- Non-negativity of `elasticNetPenalty` for `0 ≤ α ≤ 1`, `0 ≤ lamβ`, and `0 ≤ lamγ`. -/
theorem elasticNetPenalty_nonneg {p q : ℕ} {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ lamβ) (hγ : 0 ≤ lamγ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    0 ≤ elasticNetPenalty α lamβ lamγ β γ := by
  rw [elasticNetPenalty_decomp]; have : 0 ≤ (1 - α) / 2 := by linarith
  exact add_nonneg (lassoPenalty_nonneg (by positivity) (by positivity) β γ)
    (ridgePenalty_nonneg (by positivity) (by positivity) β γ)

/-- Continuity of `elasticNetPenalty` on `ParamSpace p q`. -/
theorem continuous_elasticNetPenalty_paramSpace {p q : ℕ} (α lamβ lamγ : ℝ) :
    Continuous fun θ : ParamSpace p q =>
      elasticNetPenalty α lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  simp_rw [elasticNetPenalty_decomp]
  exact (continuous_lassoPenalty_paramSpace _ _).add (continuous_ridgePenalty_paramSpace _ _)

/-- Block-separable Elastic-Net penalty summing `elasticNetCoordPenalty` over $\beta, \gamma$. -/
noncomputable def sepElasticNetPenalty {p q : ℕ} (α lamβ lamγ : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  (∑ i : Fin p, elasticNetCoordPenalty α lamβ (β i)) +
    ∑ j : Fin q, elasticNetCoordPenalty α lamγ (γ j)

/-- Definitional unfolding of `sepElasticNetPenalty`. -/
theorem sepElasticNetPenalty_def {p q : ℕ} (α lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    sepElasticNetPenalty α lamβ lamγ β γ = (∑ i, elasticNetCoordPenalty α lamβ (β i)) +
      ∑ j, elasticNetCoordPenalty α lamγ (γ j) := by rfl

/-- `sepElasticNetPenalty` vanishes at `(0, 0)`. -/
@[simp] theorem sepElasticNetPenalty_zero {p q : ℕ} (α lamβ lamγ : ℝ) :
    sepElasticNetPenalty α lamβ lamγ (0 : Fin p → ℝ) (0 : Fin q → ℝ) = 0 := by
  simp [sepElasticNetPenalty_def]

/-- When `lamβ = lamγ`, `elasticNetPenalty` and `sepElasticNetPenalty` coincide. -/
theorem elasticNetPenalty_eq_sepElasticNetPenalty_of_eq {p q : ℕ} (α lam : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    elasticNetPenalty α lam lam β γ = sepElasticNetPenalty α lam lam β γ := by
  simp only [elasticNetPenalty_def, sepElasticNetPenalty_def, Finset.sum_add_distrib,
    ← Finset.mul_sum]; ring

private theorem sepElasticNetPenalty_decomp {p q : ℕ} (α lamβ lamγ : ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : sepElasticNetPenalty α lamβ lamγ β γ =
      lassoPenalty (α * lamβ) (α * lamγ) β γ +
        ridgePenalty (((1 - α) / 2) * lamβ) (((1 - α) / 2) * lamγ) β γ := by
  simp only [sepElasticNetPenalty_def, lassoPenalty_def, ridgePenalty_def,
    Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Non-negativity of `sepElasticNetPenalty` for `0 ≤ α ≤ 1`, `0 ≤ lamβ`, and `0 ≤ lamγ`. -/
theorem sepElasticNetPenalty_nonneg {p q : ℕ} {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ lamβ) (hγ : 0 ≤ lamγ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    0 ≤ sepElasticNetPenalty α lamβ lamγ β γ := by
  rw [sepElasticNetPenalty_decomp]; have : 0 ≤ (1 - α) / 2 := by linarith
  exact add_nonneg (lassoPenalty_nonneg (by positivity) (by positivity) β γ)
    (ridgePenalty_nonneg (by positivity) (by positivity) β γ)

/-- Continuity of `sepElasticNetPenalty` on `ParamSpace p q`. -/
theorem continuous_sepElasticNetPenalty_paramSpace {p q : ℕ} (α lamβ lamγ : ℝ) :
    Continuous fun θ : ParamSpace p q =>
      sepElasticNetPenalty α lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  simp_rw [sepElasticNetPenalty_decomp]
  exact (continuous_lassoPenalty_paramSpace _ _).add (continuous_ridgePenalty_paramSpace _ _)

/-! ## Norm Bounds and Strict Positivity on `ParamSpace p q` -/

/-- Exact decomposition `‖θ‖ ^ 2 = ∑ i, (paramBeta θ i) ^ 2 + ∑ j, (paramGamma θ j) ^ 2`. -/
theorem norm_sq_paramSpace {p q : ℕ} (θ : ParamSpace p q) :
    ‖θ‖ ^ 2 = (∑ i : Fin p, (paramBeta θ i) ^ 2) + ∑ j : Fin q, (paramGamma θ j) ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, paramBeta_def, paramGamma_def]

/-- Lower bound `min lamβ lamγ * ‖θ‖ ^ 2 ≤ ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ)`. -/
theorem min_mul_norm_sq_le_ridgePenalty {p q : ℕ} (lamβ lamγ : ℝ) (θ : ParamSpace p q) :
    min lamβ lamγ * ‖θ‖ ^ 2 ≤ ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  rw [norm_sq_paramSpace, ridgePenalty_def, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))

/-- Upper bound `ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ) ≤ max lamβ lamγ * ‖θ‖ ^ 2`. -/
theorem ridgePenalty_le_max_mul_norm_sq {p q : ℕ} (lamβ lamγ : ℝ) (θ : ParamSpace p q) :
    ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ) ≤ max lamβ lamγ * ‖θ‖ ^ 2 := by
  rw [norm_sq_paramSpace, ridgePenalty_def, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Lower bound `‖θ‖ ≤ ‖paramBeta θ‖₁ + ‖paramGamma θ‖₁` relating Euclidean and $L^1$ norms. -/
theorem norm_le_l1_paramSpace {p q : ℕ} (θ : ParamSpace p q) :
    ‖θ‖ ≤ (∑ i : Fin p, |paramBeta θ i|) + ∑ j : Fin q, |paramGamma θ j| := by
  have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin p ⊕ Fin q)))
    (f := fun k => |θ k|) fun k _ => abs_nonneg (θ k)
  have hsq : ‖θ‖ ^ 2 = ∑ k : Fin p ⊕ Fin q, |θ k| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun k _ => (sq_abs (θ k)).symm
  have hrhs : ∑ k : Fin p ⊕ Fin q, |θ k| = (∑ i, |paramBeta θ i|) + ∑ j, |paramGamma θ j| := by
    simp only [Fintype.sum_sum_type, paramBeta_def, paramGamma_def]
  rw [← hsq, hrhs] at hle; exact (abs_le_of_sq_le_sq' hle (by positivity)).2

/-- Lower bound `min lamβ lamγ * ‖θ‖ ≤ lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ)`. -/
theorem min_mul_norm_le_lassoPenalty {p q : ℕ} {lamβ lamγ : ℝ} (hβ : 0 ≤ lamβ) (hγ : 0 ≤ lamγ)
    (θ : ParamSpace p q) :
    min lamβ lamγ * ‖θ‖ ≤ lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  have h1 := mul_le_mul_of_nonneg_left (norm_le_l1_paramSpace θ) (le_min hβ hγ)
  rw [mul_add] at h1; rw [lassoPenalty_def]
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))

/-- Cauchy-Schwarz upper bound `‖paramBeta θ‖₁ + ‖paramGamma θ‖₁ ≤ √(p + q) * ‖θ‖`. -/
theorem l1_le_sqrt_mul_norm_paramSpace {p q : ℕ} (θ : ParamSpace p q) :
    (∑ i : Fin p, |paramBeta θ i|) + ∑ j : Fin q, |paramGamma θ j| ≤
      Real.sqrt ((p + q : ℕ) : ℝ) * ‖θ‖ := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p ⊕ Fin q)))
    (f := fun k => |θ k|)
  have hsq : ∑ k : Fin p ⊕ Fin q, |θ k| ^ 2 = ‖θ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun k _ => sq_abs (θ k)
  have hrhs : ∑ k : Fin p ⊕ Fin q, |θ k| = (∑ i, |paramBeta θ i|) + ∑ j, |paramGamma θ j| := by
    simp only [Fintype.sum_sum_type, paramBeta_def, paramGamma_def]
  rw [hrhs, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsq] at hcs
  have hpow : ((∑ i, |paramBeta θ i|) + ∑ j, |paramGamma θ j|) ^ 2 ≤
      (Real.sqrt ((p + q : ℕ) : ℝ) * ‖θ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
  exact (abs_le_of_sq_le_sq' hpow (by positivity)).2

/-- Upper bound `lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ) ≤ max * √(p + q) * ‖θ‖`. -/
theorem lassoPenalty_le_max_mul_sqrt_norm {p q : ℕ} {lamβ lamγ : ℝ} (hβ : 0 ≤ lamβ)
    (θ : ParamSpace p q) : lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
      max lamβ lamγ * Real.sqrt ((p + q : ℕ) : ℝ) * ‖θ‖ := by
  have h1 : lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
      max lamβ lamγ * ((∑ i, |paramBeta θ i|) + ∑ j, |paramGamma θ j|) := by
    rw [lassoPenalty_def, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have h2 := mul_le_mul_of_nonneg_left (l1_le_sqrt_mul_norm_paramSpace θ)
    (le_max_of_le_left hβ : 0 ≤ max lamβ lamγ)
  linarith

private theorem mkParam_ne_zero {p q : ℕ} {β : Fin p → ℝ} {γ : Fin q → ℝ}
    (hne : β ≠ 0 ∨ γ ≠ 0) : mkParam β γ ≠ 0 := by
  intro h0; rcases hne with h | h
  · exact h (by simpa using congrArg paramBeta h0)
  · exact h (by simpa using congrArg paramGamma h0)

/-- Strict positivity of `lassoPenalty` away from `(0, 0)` when `0 < lamβ` and `0 < lamγ`. -/
theorem lassoPenalty_pos_of_ne_zero {p q : ℕ} {lamβ lamγ : ℝ} (hβ : 0 < lamβ) (hγ : 0 < lamγ)
    {β : Fin p → ℝ} {γ : Fin q → ℝ} (hne : β ≠ 0 ∨ γ ≠ 0) : 0 < lassoPenalty lamβ lamγ β γ :=
  (mul_pos (lt_min hβ hγ) (norm_pos_iff.mpr (mkParam_ne_zero hne))).trans_le
    (by simpa using min_mul_norm_le_lassoPenalty hβ.le hγ.le (mkParam β γ))

/-- Strict positivity of `ridgePenalty` away from `(0, 0)` when `0 < lamβ` and `0 < lamγ`. -/
theorem ridgePenalty_pos_of_ne_zero {p q : ℕ} {lamβ lamγ : ℝ} (hβ : 0 < lamβ) (hγ : 0 < lamγ)
    {β : Fin p → ℝ} {γ : Fin q → ℝ} (hne : β ≠ 0 ∨ γ ≠ 0) : 0 < ridgePenalty lamβ lamγ β γ :=
  (mul_pos (lt_min hβ hγ) (sq_pos_of_pos (norm_pos_iff.mpr (mkParam_ne_zero hne)))).trans_le
    (by simpa using min_mul_norm_sq_le_ridgePenalty lamβ lamγ (mkParam β γ))

/-- Strict positivity of `elasticNetPenalty` away from `(0, 0)` under active weights. -/
theorem elasticNetPenalty_pos_of_ne_zero {p q : ℕ} {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hpos : (0 < α ∧ 0 < lamβ ∧ 0 ≤ lamγ) ∨ (α < 1 ∧ 0 ≤ lamβ ∧ 0 < lamγ))
    {β : Fin p → ℝ} {γ : Fin q → ℝ} (hne : β ≠ 0 ∨ γ ≠ 0) :
    0 < elasticNetPenalty α lamβ lamγ β γ := by
  rw [elasticNetPenalty_decomp]; have : 0 ≤ (1 - α) / 2 := by linarith
  rcases hpos with ⟨hαp, hβp, hγnn⟩ | ⟨hαlt, hβnn, hγp⟩
  · exact add_pos_of_pos_of_nonneg (lassoPenalty_pos_of_ne_zero (mul_pos hβp hαp)
      (mul_pos hβp hαp) hne) (ridgePenalty_nonneg (by positivity) (by positivity) β γ)
  · have h1α : 0 < (1 - α) / 2 := by linarith
    exact add_pos_of_nonneg_of_pos (lassoPenalty_nonneg (by positivity) (by positivity) β γ)
      (ridgePenalty_pos_of_ne_zero (mul_pos hγp h1α) (mul_pos hγp h1α) hne)

/-- Strict positivity of `sepElasticNetPenalty` away from `(0, 0)` when `0 ≤ α ≤ 1`,
`0 < lamβ`, and `0 < lamγ`. -/
theorem sepElasticNetPenalty_pos_of_ne_zero {p q : ℕ} {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hβ : 0 < lamβ) (hγ : 0 < lamγ) {β : Fin p → ℝ} {γ : Fin q → ℝ}
    (hne : β ≠ 0 ∨ γ ≠ 0) : 0 < sepElasticNetPenalty α lamβ lamγ β γ := by
  rw [sepElasticNetPenalty_decomp]
  rcases eq_or_lt_of_le hα1 with rfl | hαlt
  · exact add_pos_of_pos_of_nonneg (lassoPenalty_pos_of_ne_zero (by linarith) (by linarith) hne)
      (by simp [ridgePenalty_def])
  · have h1α : 0 < (1 - α) / 2 := by linarith
    exact add_pos_of_nonneg_of_pos (lassoPenalty_nonneg (by positivity) (by positivity) β γ)
      (ridgePenalty_pos_of_ne_zero (mul_pos h1α hβ) (mul_pos h1α hγ) hne)

/-! ## Verbatim Additive vs. Repaired Subtractive Penalized Log-Likelihoods -/

/-- Verbatim additive penalized log-likelihood $l_n(\beta, \gamma) + P(\beta, \gamma)$. -/
noncomputable def verbatimPenalizedLogLikelihood {p q n : ℕ}
    (sample : Fin n → Observation p q) (pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ := logLikelihood sample β γ + pen β γ

/-- Definitional unfolding of `verbatimPenalizedLogLikelihood`. -/
theorem verbatimPenalizedLogLikelihood_def {p q n : ℕ} (sample : Fin n → Observation p q)
    (pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    verbatimPenalizedLogLikelihood sample pen β γ = logLikelihood sample β γ + pen β γ := by rfl

/-- Verbatim additive LASSO log-likelihood $l_n + \mathrm{lassoPenalty}$. -/
noncomputable abbrev verbatimLassoLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  verbatimPenalizedLogLikelihood sample (lassoPenalty lamβ lamγ) β γ

/-- Verbatim additive Ridge log-likelihood $l_n + \mathrm{ridgePenalty}$. -/
noncomputable abbrev verbatimRidgeLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  verbatimPenalizedLogLikelihood sample (ridgePenalty lamβ lamγ) β γ

/-- Verbatim additive Elastic-Net log-likelihood $l_n + \mathrm{elasticNetPenalty}$. -/
noncomputable abbrev verbatimElasticNetLogLikelihood {p q n : ℕ}
    (sample : Fin n → Observation p q) (α lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  verbatimPenalizedLogLikelihood sample (elasticNetPenalty α lamβ lamγ) β γ

/-- Repaired subtractive penalized log-likelihood $l_n(\beta, \gamma) - P(\beta, \gamma)$. -/
noncomputable def penalizedLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  logLikelihood sample β γ - pen β γ

/-- Definitional unfolding of `penalizedLogLikelihood`. -/
theorem penalizedLogLikelihood_def {p q n : ℕ} (sample : Fin n → Observation p q)
    (pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    penalizedLogLikelihood sample pen β γ = logLikelihood sample β γ - pen β γ := by rfl

/-- Continuity of `penalizedLogLikelihood` on `ParamSpace p q` for any continuous penalty. -/
theorem continuous_penalizedLogLikelihood_paramSpace {p q n : ℕ}
    (sample : Fin n → Observation p q) {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    (hpen : Continuous fun θ : ParamSpace p q => pen (paramBeta θ) (paramGamma θ)) :
    Continuous fun θ : ParamSpace p q =>
      penalizedLogLikelihood sample pen (paramBeta θ) (paramGamma θ) := by
  simp only [penalizedLogLikelihood_def]
  exact Continuous.sub (continuous_logLikelihood_paramSpace sample) hpen

/-- Repaired subtractive LASSO log-likelihood $l_n - \mathrm{lassoPenalty}$. -/
noncomputable abbrev lassoLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  penalizedLogLikelihood sample (lassoPenalty lamβ lamγ) β γ

/-- Repaired subtractive Ridge log-likelihood $l_n - \mathrm{ridgePenalty}$. -/
noncomputable abbrev ridgeLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  penalizedLogLikelihood sample (ridgePenalty lamβ lamγ) β γ

/-- Repaired subtractive Elastic-Net log-likelihood $l_n - \mathrm{elasticNetPenalty}$. -/
noncomputable abbrev elasticNetLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (α lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  penalizedLogLikelihood sample (elasticNetPenalty α lamβ lamγ) β γ

/-- Repaired subtractive block-separable Elastic-Net log-likelihood. -/
noncomputable abbrev sepElasticNetLogLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (α lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  penalizedLogLikelihood sample (sepElasticNetPenalty α lamβ lamγ) β γ

/-- Concrete binary sample with $Y_1 = 0$ and intercepts $X_1 = (1), Z_1 = (1)$ witnessing
unboundedness of the verbatim additive penalized objectives. -/
def counterexampleSample : Fin 1 → Observation 1 1 := fun _ => ⟨0, fun _ => 1, fun _ => 1⟩

/-- Every observation in `counterexampleSample` is binary ($Y_i \in \{0, 1\}$). -/
theorem counterexampleSample_binary (i : Fin 1) :
    (counterexampleSample i).y = 0 ∨ (counterexampleSample i).y = 1 := Or.inl rfl

/-- Along $\beta = (t), \gamma = (t)$ with $t \ge 0$, `logLikelihood counterexampleSample` is
bounded below by $-\log 2$. -/
theorem logLikelihood_counterexampleSample_diag_ge {t : ℝ} (ht : 0 ≤ t) :
    -Real.log 2 ≤ logLikelihood counterexampleSample (fun _ => t) (fun _ => t) := by
  rw [logLikelihood_def, Fin.sum_univ_one, obsLogLikelihood_zero_response _ _ _ rfl]
  have hdx : (fun _ : Fin 1 => t) ⬝ᵥ (counterexampleSample 0).x = t := by
    simp [dotProduct, counterexampleSample]
  have hdz : (fun _ : Fin 1 => t) ⬝ᵥ (counterexampleSample 0).z = t := by
    simp [dotProduct, counterexampleSample]
  rw [hdx, hdz]; have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h1e : 0 < 1 + Real.exp t := by linarith
  have hge : t ≤ Real.log (Real.exp t + (1 + Real.exp t)⁻¹) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos t)
      (le_add_of_nonneg_right (inv_nonneg.mpr h1e.le))
  have hle : Real.log (1 + Real.exp t) ≤ Real.log 2 + t := by
    simpa [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp] using
      Real.log_le_log h1e (by linarith : 1 + Real.exp t ≤ 2 * Real.exp t)
  linarith

private theorem not_bddAbove_verbatim_quad {pen : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ} (a b : ℝ)
    (hb : 0 ≤ b) (hab : 0 < a + b)
    (hle : ∀ t : ℝ, 1 ≤ t → a * t + b * t ^ 2 ≤ pen (fun _ => t) (fun _ => t)) :
    ¬ BddAbove (Set.range fun θ : ParamSpace 1 1 =>
      verbatimPenalizedLogLikelihood counterexampleSample pen (paramBeta θ) (paramGamma θ)) := by
  rintro ⟨M, hM⟩; let t := max 1 ((M + Real.log 2 + 1) / (a + b))
  have ht1 : 1 ≤ t := le_max_left _ _; have htsq : t ≤ t ^ 2 := by nlinarith
  have hct : M + Real.log 2 + 1 ≤ (a + b) * t := (div_le_iff₀' hab).mp (le_max_right _ _)
  have hbt : b * t ≤ b * t ^ 2 := mul_le_mul_of_nonneg_left htsq hb
  have hll := logLikelihood_counterexampleSample_diag_ge (by linarith : 0 ≤ t)
  have hleM := hM ⟨mkParam (fun _ : Fin 1 => t) (fun _ : Fin 1 => t), rfl⟩
  simp only [verbatimPenalizedLogLikelihood_def, paramBeta_mkParam, paramGamma_mkParam] at hleM
  linarith [hle t ht1]

/-- Any function whose range is not bounded above admits no global maximizer. -/
theorem not_exists_max_of_not_bddAbove {α : Type*} {f : α → ℝ}
    (hunb : ¬ BddAbove (Set.range f)) : ¬ ∃ xHat : α, ∀ x : α, f x ≤ f xHat := by
  rintro ⟨xHat, hmax⟩; exact hunb ⟨f xHat, Set.forall_mem_range.mpr hmax⟩

/-- For positive weights, the verbatim additive LASSO objective is unbounded above. -/
theorem not_bddAbove_verbatimLassoLogLikelihood {lamβ lamγ : ℝ} (hβ0 : 0 < lamβ)
    (hγ0 : 0 < lamγ) : ¬ BddAbove (Set.range fun θ : ParamSpace 1 1 =>
      verbatimLassoLogLikelihood counterexampleSample lamβ lamγ
        (paramBeta θ) (paramGamma θ)) :=
  not_bddAbove_verbatim_quad (lamβ + lamγ) 0 le_rfl (by linarith) fun t ht => by
    simp only [lassoPenalty_def, Fin.sum_univ_one, abs_of_nonneg (by linarith : 0 ≤ t)]; linarith

/-- For positive weights, the verbatim additive LASSO objective has no global maximizer. -/
theorem not_exists_max_verbatimLassoLogLikelihood {lamβ lamγ : ℝ} (hβ0 : 0 < lamβ)
    (hγ0 : 0 < lamγ) : ¬ ∃ θHat : ParamSpace 1 1, ∀ θ : ParamSpace 1 1,
      verbatimLassoLogLikelihood counterexampleSample lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        verbatimLassoLogLikelihood counterexampleSample lamβ lamγ
          (paramBeta θHat) (paramGamma θHat) :=
  not_exists_max_of_not_bddAbove (not_bddAbove_verbatimLassoLogLikelihood hβ0 hγ0)

/-- For positive weights, the verbatim additive Ridge objective is unbounded above. -/
theorem not_bddAbove_verbatimRidgeLogLikelihood {lamβ lamγ : ℝ} (hβ0 : 0 < lamβ)
    (hγ0 : 0 < lamγ) : ¬ BddAbove (Set.range fun θ : ParamSpace 1 1 =>
      verbatimRidgeLogLikelihood counterexampleSample lamβ lamγ
        (paramBeta θ) (paramGamma θ)) :=
  not_bddAbove_verbatim_quad 0 (lamβ + lamγ) (add_pos hβ0 hγ0).le (by linarith) fun t _ => by
    simp only [ridgePenalty_def, Fin.sum_univ_one]; linarith

/-- For positive weights, the verbatim additive Ridge objective has no global maximizer. -/
theorem not_exists_max_verbatimRidgeLogLikelihood {lamβ lamγ : ℝ} (hβ0 : 0 < lamβ)
    (hγ0 : 0 < lamγ) : ¬ ∃ θHat : ParamSpace 1 1, ∀ θ : ParamSpace 1 1,
      verbatimRidgeLogLikelihood counterexampleSample lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        verbatimRidgeLogLikelihood counterexampleSample lamβ lamγ
          (paramBeta θHat) (paramGamma θHat) :=
  not_exists_max_of_not_bddAbove (not_bddAbove_verbatimRidgeLogLikelihood hβ0 hγ0)

/-- For $0 \le \alpha \le 1$ and positive weights, the verbatim Elastic-Net objective is
unbounded above on `ParamSpace 1 1`. -/
theorem not_bddAbove_verbatimElasticNetLogLikelihood {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hβ0 : 0 < lamβ) (hγ0 : 0 < lamγ) :
    ¬ BddAbove (Set.range fun θ : ParamSpace 1 1 =>
      verbatimElasticNetLogLikelihood counterexampleSample α lamβ lamγ
        (paramBeta θ) (paramGamma θ)) := by
  have hc : 0 < 2 * lamβ * α + lamγ * (1 - α) := by
    rcases eq_or_lt_of_le hα0 with rfl | hαp
    · linarith
    · have : 0 ≤ lamγ * (1 - α) := mul_nonneg hγ0.le (sub_nonneg.mpr hα1); positivity
  exact not_bddAbove_verbatim_quad (2 * lamβ * α) (lamγ * (1 - α))
    (mul_nonneg hγ0.le (sub_nonneg.mpr hα1)) hc fun t ht => by
      simp only [elasticNetPenalty_def, Fin.sum_univ_one, abs_of_nonneg (by linarith : 0 ≤ t)]
      nlinarith

/-- For $0 \le \alpha \le 1$ and positive weights, the verbatim Elastic-Net objective has no
global maximizer on `ParamSpace 1 1`. -/
theorem not_exists_max_verbatimElasticNetLogLikelihood {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hβ0 : 0 < lamβ) (hγ0 : 0 < lamγ) :
    ¬ ∃ θHat : ParamSpace 1 1, ∀ θ : ParamSpace 1 1,
      verbatimElasticNetLogLikelihood counterexampleSample α lamβ lamγ
          (paramBeta θ) (paramGamma θ) ≤
        verbatimElasticNetLogLikelihood counterexampleSample α lamβ lamγ
          (paramBeta θHat) (paramGamma θHat) :=
  not_exists_max_of_not_bddAbove (not_bddAbove_verbatimElasticNetLogLikelihood hα0 hα1 hβ0 hγ0)

/-- Even when restricted to a compact box `[-10, 10] × [-10, 10]` containing `0` in its interior
(satisfying **C2**), the verbatim additive $n$-scaled LASSO objective (`Eqs. (5)–(7)`) with
`0 < λ_β = λ_γ = 3/4 < 1` strictly prefers the boundary `(10, 10)` over every parameter in the
unit ball `‖θ‖ ≤ 1` for every binary sample of size `n ≥ 1`. -/
theorem not_consistent_verbatimScaledLasso_on_compact {n : ℕ} (hn : 0 < n)
    (sample : Fin n → Observation 1 1)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    (hxz : ∀ i : Fin n, (sample i).x 0 = 1 ∧ (sample i).z 0 = 1) :
    let Θ : Set (ParamSpace 1 1) :=
      {θ | (∀ i, paramBeta θ i ∈ Set.Icc (-10 : ℝ) 10) ∧
        (∀ j, paramGamma θ j ∈ Set.Icc (-10 : ℝ) 10)}
    let θStar : ParamSpace 1 1 := mkParam (fun _ => 10) (fun _ => 10)
    θStar ∈ Θ ∧ 0 ∈ Θ ∧ ∀ θ ∈ Θ, ‖θ‖ ≤ 1 →
      verbatimPenalizedLogLikelihood sample
          (penaltyTerm n lassoCoordPenalty (3 / 4) (3 / 4)) (paramBeta θ) (paramGamma θ) <
        verbatimPenalizedLogLikelihood sample
          (penaltyTerm n lassoCoordPenalty (3 / 4) (3 / 4))
          (paramBeta θStar) (paramGamma θStar) := by
  intro Θ θStar
  refine ⟨⟨fun _ => by simp [θStar, paramBeta_mkParam],
      fun _ => by simp [θStar, paramGamma_mkParam]⟩,
    ⟨fun _ => by simp [paramBeta_zero],
      fun _ => by simp [paramGamma_zero]⟩, fun θ _ hnorm => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hll_le : logLikelihood sample (paramBeta θ) (paramGamma θ) ≤ 0 :=
    logLikelihood_nonpos sample _ _ hbin
  have hd : dist θ (0 : ParamSpace 1 1) ≤ 1 := by simpa [dist_zero_right] using hnorm
  have hβ0 : |paramBeta θ 0| ≤ 1 := by simpa using (abs_paramBeta_sub_le_dist θ 0 0).trans hd
  have hγ0 : |paramGamma θ 0| ≤ 1 := by simpa using (abs_paramGamma_sub_le_dist θ 0 0).trans hd
  have hpen_le : penaltyTerm n lassoCoordPenalty (3 / 4) (3 / 4) (paramBeta θ) (paramGamma θ) ≤
      (3 / 2 : ℝ) * (n : ℝ) := by
    rw [penaltyTerm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [lassoCoordPenalty, abs_abs]
    nlinarith
  have hll_star : -12 * (n : ℝ) < logLikelihood sample (paramBeta θStar) (paramGamma θStar) := by
    rw [logLikelihood_def]
    have hobs : ∀ i : Fin n, -12 < obsLogLikelihood (paramBeta θStar) (paramGamma θStar)
        (sample i) := fun i => by
      have hdx : paramBeta θStar ⬝ᵥ (sample i).x = 10 := by
        simp [θStar, dotProduct, (hxz i).1]
      have hdz : paramGamma θStar ⬝ᵥ (sample i).z = 10 := by
        simp [θStar, dotProduct, (hxz i).2]
      have hexp10 : 1 ≤ Real.exp 10 := Real.one_le_exp (by norm_num)
      have h1e : 0 < 1 + Real.exp 10 := by linarith
      have hle_log : Real.log (1 + Real.exp 10) ≤ Real.log 2 + 10 := by
        simpa [Real.log_mul two_ne_zero (Real.exp_pos 10).ne', Real.log_exp] using
          Real.log_le_log h1e (by linarith : 1 + Real.exp 10 ≤ 2 * Real.exp 10)
      rcases hbin i with hy0 | hy1
      · rw [obsLogLikelihood_zero_response _ _ _ hy0, hdx, hdz]
        have hge : 10 ≤ Real.log (Real.exp 10 + (1 + Real.exp 10)⁻¹) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10)
            (le_add_of_nonneg_right (inv_nonneg.mpr h1e.le))
        linarith
      · rw [obsLogLikelihood_one_response _ _ _ hy1, hdx, hdz]
        linarith
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n))
      (fun i _ => hobs i)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
    linarith
  have hpen_star : penaltyTerm n lassoCoordPenalty (3 / 4) (3 / 4)
      (paramBeta θStar) (paramGamma θStar) = 15 * (n : ℝ) := by
    rw [penaltyTerm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [θStar, paramBeta_mkParam, paramGamma_mkParam, lassoCoordPenalty]
    norm_num; ring
  simp only [verbatimPenalizedLogLikelihood_def]
  linarith

/-! ## Finite-Sample Existence of Penalized MLEs and Shrinkage Bounds -/

/-- Attainment of the penalized MLE on any nonempty compact parameter subset. -/
theorem exists_penalizedMLE_on_compact {p q n : ℕ} (sample : Fin n → Observation p q)
    {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    (hpen : Continuous fun θ : ParamSpace p q => pen (paramBeta θ) (paramGamma θ))
    {Θ : Set (ParamSpace p q)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ∃ θHat ∈ Θ, IsMaxOn (fun θ : ParamSpace p q =>
      penalizedLogLikelihood sample pen (paramBeta θ) (paramGamma θ)) Θ θHat :=
  hΘ_compact.exists_isMaxOn hΘ_ne
    (continuous_penalizedLogLikelihood_paramSpace sample hpen).continuousOn

/-- Attainment of the LASSO penalized MLE on any nonempty compact parameter subset. -/
theorem exists_lassoMLE_on_compact {p q n : ℕ} (sample : Fin n → Observation p q)
    (lamβ lamγ : ℝ) {Θ : Set (ParamSpace p q)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ∃ θHat ∈ Θ, IsMaxOn (fun θ : ParamSpace p q =>
      lassoLogLikelihood sample lamβ lamγ (paramBeta θ) (paramGamma θ)) Θ θHat :=
  exists_penalizedMLE_on_compact sample (continuous_lassoPenalty_paramSpace lamβ lamγ)
    hΘ_compact hΘ_ne

/-- Attainment of the Ridge penalized MLE on any nonempty compact parameter subset. -/
theorem exists_ridgeMLE_on_compact {p q n : ℕ} (sample : Fin n → Observation p q)
    (lamβ lamγ : ℝ) {Θ : Set (ParamSpace p q)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ∃ θHat ∈ Θ, IsMaxOn (fun θ : ParamSpace p q =>
      ridgeLogLikelihood sample lamβ lamγ (paramBeta θ) (paramGamma θ)) Θ θHat :=
  exists_penalizedMLE_on_compact sample (continuous_ridgePenalty_paramSpace lamβ lamγ)
    hΘ_compact hΘ_ne

/-- Attainment of the Elastic-Net penalized MLE on any nonempty compact parameter subset. -/
theorem exists_elasticNetMLE_on_compact {p q n : ℕ} (sample : Fin n → Observation p q)
    (α lamβ lamγ : ℝ) {Θ : Set (ParamSpace p q)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ∃ θHat ∈ Θ, IsMaxOn (fun θ : ParamSpace p q =>
      elasticNetLogLikelihood sample α lamβ lamγ (paramBeta θ) (paramGamma θ)) Θ θHat :=
  exists_penalizedMLE_on_compact sample (continuous_elasticNetPenalty_paramSpace α lamβ lamγ)
    hΘ_compact hΘ_ne

/-- Global existence of the penalized MLE on `ParamSpace p q` for any binary sample and
continuous coercive penalty. -/
theorem exists_penalizedMLE_of_coercive {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    (hpen_cont : Continuous fun θ : ParamSpace p q => pen (paramBeta θ) (paramGamma θ))
    (hpen_coercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ θ : ParamSpace p q, R < ‖θ‖ → M < pen (paramBeta θ) (paramGamma θ)) :
    ∃ θHat : ParamSpace p q, ∀ θ : ParamSpace p q,
      penalizedLogLikelihood sample pen (paramBeta θ) (paramGamma θ) ≤
        penalizedLogLikelihood sample pen (paramBeta θHat) (paramGamma θHat) := by
  let obj := fun θ : ParamSpace p q =>
    penalizedLogLikelihood sample pen (paramBeta θ) (paramGamma θ)
  obtain ⟨R, hRpos, hR⟩ := hpen_coercive (-obj 0)
  have h0 : (0 : ParamSpace p q) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hRpos.le
  obtain ⟨θHat, _, hmax⟩ := exists_penalizedMLE_on_compact sample hpen_cont
    (isCompact_closedBall 0 R) ⟨0, h0⟩
  refine ⟨θHat, fun θ => ?_⟩
  by_cases hball : ‖θ‖ ≤ R
  · exact hmax (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)
  · have := logLikelihood_nonpos sample (paramBeta θ) (paramGamma θ) hbin
    have := hR θ (lt_of_not_ge hball)
    have hlt : obj θ < obj 0 := by dsimp [obj]; rw [penalizedLogLikelihood_def]; linarith
    exact (hlt.trans_le (hmax h0)).le

private theorem coercive_of_linear_bound {p q : ℕ} {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    {c : ℝ} (hc : 0 < c) (hlow : ∀ θ : ParamSpace p q, c * ‖θ‖ ≤ pen (paramBeta θ) (paramGamma θ))
    (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ : ParamSpace p q, R < ‖θ‖ → M < pen (paramBeta θ) (paramGamma θ) :=
  ⟨max 1 (M / c), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun θ hθ =>
    ((div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_right _ _) hθ)).trans_le (hlow θ)⟩

private theorem coercive_of_sq_bound {p q : ℕ} {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ θ : ParamSpace p q, c * ‖θ‖ ^ 2 ≤ pen (paramBeta θ) (paramGamma θ)) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ : ParamSpace p q, R < ‖θ‖ → M < pen (paramBeta θ) (paramGamma θ) :=
  ⟨max 1 (M / c), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun θ hθ => by
    have h1 : 1 < ‖θ‖ := lt_of_le_of_lt (le_max_left _ _) hθ
    have hM : M < c * ‖θ‖ := (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_right _ _) hθ)
    exact (hM.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)).trans_le (hlow θ)⟩

/-- Global existence of the LASSO penalized MLE on `ParamSpace p q` for `0 < lamβ, lamγ`. -/
theorem exists_lassoMLE {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {lamβ lamγ : ℝ} (hβ : 0 < lamβ) (hγ : 0 < lamγ) :
    ∃ θHat : ParamSpace p q, ∀ θ : ParamSpace p q,
      lassoLogLikelihood sample lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        lassoLogLikelihood sample lamβ lamγ (paramBeta θHat) (paramGamma θHat) :=
  exists_penalizedMLE_of_coercive sample hbin (continuous_lassoPenalty_paramSpace lamβ lamγ)
    (coercive_of_linear_bound (lt_min hβ hγ) (min_mul_norm_le_lassoPenalty hβ.le hγ.le))

/-- Global existence of the Ridge penalized MLE on `ParamSpace p q` for `0 < lamβ, lamγ`. -/
theorem exists_ridgeMLE {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {lamβ lamγ : ℝ} (hβ : 0 < lamβ) (hγ : 0 < lamγ) :
    ∃ θHat : ParamSpace p q, ∀ θ : ParamSpace p q,
      ridgeLogLikelihood sample lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        ridgeLogLikelihood sample lamβ lamγ (paramBeta θHat) (paramGamma θHat) :=
  exists_penalizedMLE_of_coercive sample hbin (continuous_ridgePenalty_paramSpace lamβ lamγ)
    (coercive_of_sq_bound (lt_min hβ hγ) (min_mul_norm_sq_le_ridgePenalty lamβ lamγ))

/-- Global existence of the Elastic-Net penalized MLE on `ParamSpace p q`. -/
theorem exists_elasticNetMLE {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hpos : (0 < α ∧ 0 < lamβ ∧ 0 ≤ lamγ) ∨ (α < 1 ∧ 0 ≤ lamβ ∧ 0 < lamγ)) :
    ∃ θHat : ParamSpace p q, ∀ θ : ParamSpace p q,
      elasticNetLogLikelihood sample α lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        elasticNetLogLikelihood sample α lamβ lamγ (paramBeta θHat) (paramGamma θHat) := by
  refine exists_penalizedMLE_of_coercive sample hbin
    (continuous_elasticNetPenalty_paramSpace α lamβ lamγ) ?_
  have : 0 ≤ (1 - α) / 2 := by linarith
  rcases hpos with ⟨hαp, hβp, hγnn⟩ | ⟨hαlt, hβnn, hγp⟩
  · refine coercive_of_linear_bound (mul_pos hβp hαp) fun θ => ?_
    rw [elasticNetPenalty_decomp]
    have hL := min_mul_norm_le_lassoPenalty (mul_pos hβp hαp).le (mul_pos hβp hαp).le θ
    have hR := ridgePenalty_nonneg (mul_nonneg hγnn (by linarith : 0 ≤ (1 - α) / 2))
      (mul_nonneg hγnn (by linarith : 0 ≤ (1 - α) / 2)) (paramBeta θ) (paramGamma θ)
    simp only [min_self] at hL; linarith
  · have h1α : 0 < (1 - α) / 2 := by linarith
    refine coercive_of_sq_bound (mul_pos hγp h1α) fun θ => ?_
    rw [elasticNetPenalty_decomp]
    have hR := min_mul_norm_sq_le_ridgePenalty (lamγ * ((1 - α) / 2)) (lamγ * ((1 - α) / 2)) θ
    have hL := lassoPenalty_nonneg (mul_nonneg hβnn hα0) (mul_nonneg hβnn hα0)
      (paramBeta θ) (paramGamma θ)
    simp only [min_self] at hR; linarith

/-- Global existence of the block-separable Elastic-Net MLE on `ParamSpace p q`. -/
theorem exists_sepElasticNetMLE {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < lamβ) (hγ : 0 < lamγ) :
    ∃ θHat : ParamSpace p q, ∀ θ : ParamSpace p q,
      sepElasticNetLogLikelihood sample α lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        sepElasticNetLogLikelihood sample α lamβ lamγ (paramBeta θHat) (paramGamma θHat) := by
  refine exists_penalizedMLE_of_coercive sample hbin
    (continuous_sepElasticNetPenalty_paramSpace α lamβ lamγ) ?_
  rcases eq_or_lt_of_le hα1 with rfl | hαlt
  · refine coercive_of_linear_bound (lt_min hβ hγ) fun θ => ?_
    rw [sepElasticNetPenalty_decomp]
    have hL := min_mul_norm_le_lassoPenalty hβ.le hγ.le θ
    have hR : ridgePenalty (((1 - 1) / 2) * lamβ) (((1 - 1) / 2) * lamγ)
        (paramBeta θ) (paramGamma θ) = 0 := by simp [ridgePenalty_def]
    simp only [one_mul]; linarith
  · have h1α : 0 < (1 - α) / 2 := by linarith
    refine coercive_of_sq_bound (mul_pos h1α (lt_min hβ hγ)) fun θ => ?_
    rw [sepElasticNetPenalty_decomp]
    have hR := mul_le_mul_of_nonneg_left (min_mul_norm_sq_le_ridgePenalty lamβ lamγ θ) h1α.le
    have hL := lassoPenalty_nonneg (mul_nonneg hα0 hβ.le) (mul_nonneg hα0 hγ.le)
      (paramBeta θ) (paramGamma θ)
    have hRR : ((1 - α) / 2) * ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ) =
        ridgePenalty (((1 - α) / 2) * lamβ) (((1 - α) / 2) * lamγ)
          (paramBeta θ) (paramGamma θ) := by simp [ridgePenalty_def]; ring
    linarith

/-- Global maximizers satisfy `pen (paramBeta θHat) (paramGamma θHat) ≤ -l_n(0, 0)`. -/
theorem penalty_le_neg_logLikelihood_zero_of_isMax {p q n : ℕ}
    (sample : Fin n → Observation p q) (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ} (hpen0 : pen 0 0 = 0) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      penalizedLogLikelihood sample pen (paramBeta θ) (paramGamma θ) ≤
        penalizedLogLikelihood sample pen (paramBeta θHat) (paramGamma θHat)) :
    pen (paramBeta θHat) (paramGamma θHat) ≤ -logLikelihood sample 0 0 := by
  have h0 := hmax 0
  simp only [penalizedLogLikelihood_def, paramBeta_zero, paramGamma_zero, hpen0, sub_zero] at h0
  linarith [logLikelihood_nonpos sample (paramBeta θHat) (paramGamma θHat) hbin]

/-- Explicit $L^1$ shrinkage bounds on any global LASSO MLE. -/
theorem lasso_l1_bound_of_isMax {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {lamβ lamγ : ℝ} (hβ : 0 < lamβ) (hγ : 0 < lamγ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      lassoLogLikelihood sample lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        lassoLogLikelihood sample lamβ lamγ (paramBeta θHat) (paramGamma θHat)) :
    (∑ i : Fin p, |paramBeta θHat i|) ≤ (-logLikelihood sample 0 0) / lamβ ∧
      (∑ j : Fin q, |paramGamma θHat j|) ≤ (-logLikelihood sample 0 0) / lamγ := by
  have hpen := penalty_le_neg_logLikelihood_zero_of_isMax
    sample hbin (lassoPenalty_zero lamβ lamγ) hmax
  rw [lassoPenalty_def] at hpen
  have : 0 ≤ lamβ * ∑ i, |paramBeta θHat i| := by positivity
  have : 0 ≤ lamγ * ∑ j, |paramGamma θHat j| := by positivity
  exact ⟨(le_div_iff₀' hβ).mpr (by linarith), (le_div_iff₀' hγ).mpr (by linarith)⟩

/-- Explicit $L^2$ shrinkage bounds on any global Ridge MLE. -/
theorem ridge_l2_bound_of_isMax {p q n : ℕ} (sample : Fin n → Observation p q)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1)
    {lamβ lamγ : ℝ} (hβ : 0 < lamβ) (hγ : 0 < lamγ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      ridgeLogLikelihood sample lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        ridgeLogLikelihood sample lamβ lamγ (paramBeta θHat) (paramGamma θHat)) :
    (∑ i : Fin p, (paramBeta θHat i) ^ 2) ≤ (-logLikelihood sample 0 0) / lamβ ∧
      (∑ j : Fin q, (paramGamma θHat j) ^ 2) ≤ (-logLikelihood sample 0 0) / lamγ ∧
      ‖θHat‖ ^ 2 ≤ (-logLikelihood sample 0 0) / min lamβ lamγ := by
  have hpen := penalty_le_neg_logLikelihood_zero_of_isMax
    sample hbin (ridgePenalty_zero lamβ lamγ) hmax
  have hnorm := (min_mul_norm_sq_le_ridgePenalty lamβ lamγ θHat).trans hpen
  rw [ridgePenalty_def] at hpen
  have : 0 ≤ lamβ * ∑ i, (paramBeta θHat i) ^ 2 := by positivity
  have : 0 ≤ lamγ * ∑ j, (paramGamma θHat j) ^ 2 := by positivity
  exact ⟨(le_div_iff₀' hβ).mpr (by linarith), (le_div_iff₀' hγ).mpr (by linarith),
    (le_div_iff₀' (lt_min hβ hγ)).mpr hnorm⟩

/-! ## BIC Criterion and Simulation Error Metrics -/

/-- Active parameter count $\sum_i \mathbf{1}_{\{\beta_i \neq 0\}} +
\sum_j \mathbf{1}_{\{\gamma_j \neq 0\}}$ as a natural number. -/
noncomputable def supportCount {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℕ :=
  (@Finset.filter (Fin p) (fun i => β i ≠ 0) (Classical.decPred _) Finset.univ).card +
    (@Finset.filter (Fin q) (fun j => γ j ≠ 0) (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `supportCount`. -/
theorem supportCount_def {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) : supportCount β γ =
    (@Finset.filter (Fin p) (fun i => β i ≠ 0) (Classical.decPred _) Finset.univ).card +
      (@Finset.filter (Fin q) (fun j => γ j ≠ 0) (Classical.decPred _) Finset.univ).card := by
  rfl

/-- Real-valued active parameter count expressed directly as a sum of indicators. -/
noncomputable abbrev supportCountReal {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  (∑ i : Fin p, @ite ℝ (β i ≠ 0) (Classical.propDecidable _) 1 0) +
    ∑ j : Fin q, @ite ℝ (γ j ≠ 0) (Classical.propDecidable _) 1 0

private theorem card_filter_ne_zero_cast {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ((@Finset.filter ι (fun i => f i ≠ 0) (Classical.decPred _) Finset.univ).card : ℝ) =
      ∑ i : ι, @ite ℝ (f i ≠ 0) (Classical.propDecidable _) 1 0 := by
  rw [@Finset.card_filter _ _ (Classical.decPred _) Finset.univ, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : f i = 0 <;> simp [h]

/-- Equivalence between `(supportCount β γ : ℝ)` and `supportCountReal β γ`. -/
theorem supportCount_cast_eq_supportCountReal {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    (supportCount β γ : ℝ) = supportCountReal β γ := by
  rw [supportCount_def, Nat.cast_add, card_filter_ne_zero_cast, card_filter_ne_zero_cast]

/-- `supportCount` vanishes at `(0, 0)`. -/
@[simp] theorem supportCount_zero {p q : ℕ} :
    supportCount (0 : Fin p → ℝ) (0 : Fin q → ℝ) = 0 := by
  rw [supportCount_def]; simp [Finset.filter_false_of_mem]

/-- `supportCount` is bounded above by the ambient dimension `p + q`. -/
theorem supportCount_le {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) : supportCount β γ ≤ p + q := by
  rw [supportCount_def]; exact Nat.add_le_add
    ((@Finset.card_filter_le _ Finset.univ _ (Classical.decPred _)).trans_eq (Fintype.card_fin p))
    ((@Finset.card_filter_le _ Finset.univ _ (Classical.decPred _)).trans_eq (Fintype.card_fin q))

/-- Monotonicity of `supportCount` under inclusion of nonzero supports. -/
theorem supportCount_mono {p q : ℕ} {β β' : Fin p → ℝ} {γ γ' : Fin q → ℝ}
    (hβ : ∀ i : Fin p, β i ≠ 0 → β' i ≠ 0) (hγ : ∀ j : Fin q, γ j ≠ 0 → γ' j ≠ 0) :
    supportCount β γ ≤ supportCount β' γ' := by
  rw [supportCount_def, supportCount_def]
  refine Nat.add_le_add (Finset.card_le_card fun i hi => ?_) (Finset.card_le_card fun j hj => ?_)
  · rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ] at hi ⊢
    exact ⟨Finset.mem_univ i, hβ i hi.2⟩
  · rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ] at hj ⊢
    exact ⟨Finset.mem_univ j, hγ j hj.2⟩

/-- Bayesian Information Criterion
$\mathrm{BIC} = -2\, lp_n(\theta) + \log(n) \cdot |S(\theta)|$. -/
noncomputable def bicCriterion {p q : ℕ} (n : ℕ) (lpVal : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    ℝ := -2 * lpVal + Real.log (n : ℝ) * (supportCount β γ : ℝ)

/-- Definitional unfolding of `bicCriterion`. -/
theorem bicCriterion_def {p q : ℕ} (n : ℕ) (lpVal : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    bicCriterion n lpVal β γ = -2 * lpVal + Real.log (n : ℝ) * (supportCount β γ : ℝ) := by rfl

/-- At equal support size, higher penalized log-likelihood gives smaller BIC. -/
theorem bicCriterion_anti_lpVal {p q : ℕ} (n : ℕ) {lp₁ lp₂ : ℝ} (hlp : lp₁ ≤ lp₂)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : bicCriterion n lp₂ β γ ≤ bicCriterion n lp₁ β γ := by
  simp only [bicCriterion_def]; linarith

/-- For `1 ≤ n` and equal penalized log-likelihood, sparser support gives smaller BIC. -/
theorem bicCriterion_mono_supportCount {p q : ℕ} {n : ℕ} (hn : 1 ≤ n) (lpVal : ℝ)
    {β β' : Fin p → ℝ} {γ γ' : Fin q → ℝ} (hsupp : supportCount β γ ≤ supportCount β' γ') :
    bicCriterion n lpVal β γ ≤ bicCriterion n lpVal β' γ' := by
  simp only [bicCriterion_def]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsupp : (supportCount β γ : ℝ) ≤ _) hlog]

/-- Monte Carlo empirical bias $N^{-1} \sum_{k=1}^N (\hat{\theta}^{(k)} - \theta)$. -/
noncomputable def empiricalBias {N : ℕ} (est : Fin N → ℝ) (θTrue : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, (est k - θTrue)

/-- Definitional unfolding of `empiricalBias`. -/
theorem empiricalBias_def {N : ℕ} (est : Fin N → ℝ) (θTrue : ℝ) :
    empiricalBias est θTrue = (N : ℝ)⁻¹ * ∑ k : Fin N, (est k - θTrue) := by rfl

/-- Monte Carlo empirical RMSE $\sqrt{N^{-1} \sum_{k=1}^N (\hat{\theta}^{(k)} - \theta)^2}$. -/
noncomputable def empiricalRMSE {N : ℕ} (est : Fin N → ℝ) (θTrue : ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ k : Fin N, (est k - θTrue) ^ 2)

/-- Definitional unfolding of `empiricalRMSE`. -/
theorem empiricalRMSE_def {N : ℕ} (est : Fin N → ℝ) (θTrue : ℝ) :
    empiricalRMSE est θTrue = Real.sqrt ((N : ℝ)⁻¹ * ∑ k : Fin N, (est k - θTrue) ^ 2) := by rfl

/-- Non-negativity of `empiricalRMSE`. -/
theorem empiricalRMSE_nonneg {N : ℕ} (est : Fin N → ℝ) (θTrue : ℝ) :
    0 ≤ empiricalRMSE est θTrue := Real.sqrt_nonneg _

/-- For `N ≠ 0`, `empiricalBias` equals the replicate average minus `θTrue`. -/
theorem empiricalBias_eq_avg_sub {N : ℕ} (hN : N ≠ 0) (est : Fin N → ℝ) (θTrue : ℝ) :
    empiricalBias est θTrue = (N : ℝ)⁻¹ * (∑ k : Fin N, est k) - θTrue := by
  rw [empiricalBias_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]

/-- Bound `|empiricalBias est θTrue| ≤ empiricalRMSE est θTrue` for any number of replicates. -/
theorem abs_empiricalBias_le_empiricalRMSE {N : ℕ} (est : Fin N → ℝ) (θTrue : ℝ) :
    |empiricalBias est θTrue| ≤ empiricalRMSE est θTrue := by
  rw [empiricalBias_def, empiricalRMSE_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun k => est k - θTrue)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsq : ((N : ℝ)⁻¹ * ∑ k : Fin N, (est k - θTrue)) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ k : Fin N, (est k - θTrue) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
      rw [mul_pow, inv_pow]; convert hmul using 1; field_simp [hN_pos.ne']
    exact Real.abs_le_sqrt hsq

/-- Population bias $\mathbb{E}[\hat{\theta} - \theta]$ on a measure space `(Ω, μ)`. -/
noncomputable def estimatorBias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → ℝ) (θTrue : ℝ) : ℝ := ∫ ω, (θHat ω - θTrue) ∂μ

/-- Definitional unfolding of `estimatorBias`. -/
theorem estimatorBias_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → ℝ) (θTrue : ℝ) :
    estimatorBias μ θHat θTrue = ∫ ω, (θHat ω - θTrue) ∂μ := by rfl

/-- Population RMSE $\sqrt{\mathbb{E}[(\hat{\theta} - \theta)^2]}$ on `(Ω, μ)`. -/
noncomputable def estimatorRMSE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → ℝ) (θTrue : ℝ) : ℝ := Real.sqrt (∫ ω, (θHat ω - θTrue) ^ 2 ∂μ)

/-- Definitional unfolding of `estimatorRMSE`. -/
theorem estimatorRMSE_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → ℝ) (θTrue : ℝ) :
    estimatorRMSE μ θHat θTrue = Real.sqrt (∫ ω, (θHat ω - θTrue) ^ 2 ∂μ) := by rfl

/-- Non-negativity of `estimatorRMSE`. -/
theorem estimatorRMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → ℝ) (θTrue : ℝ) : 0 ≤ estimatorRMSE μ θHat θTrue := Real.sqrt_nonneg _

/-- On a probability space, `estimatorBias μ θHat θTrue = ∫ ω, θHat ω ∂μ - θTrue` for any
integrable estimator. -/
theorem estimatorBias_eq_expectation_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {θHat : Ω → ℝ} (hθ : Integrable θHat μ) (θTrue : ℝ) :
    estimatorBias μ θHat θTrue = (∫ ω, θHat ω ∂μ) - θTrue := by
  rw [estimatorBias_def, integral_sub hθ (integrable_const θTrue)]; simp

/-- Population bias-variance decomposition
$\mathrm{RMSE}^2 = \mathrm{Var}(\hat{\theta}) + \mathrm{Bias}(\hat{\theta})^2$. -/
theorem estimatorRMSE_sq_eq_variance_add_bias_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {θHat : Ω → ℝ} (hθ : MemLp θHat 2 μ) (θTrue : ℝ) :
    estimatorRMSE μ θHat θTrue ^ 2 = variance θHat μ + estimatorBias μ θHat θTrue ^ 2 := by
  have hsub_mem : MemLp (fun ω => θHat ω - θTrue) 2 μ := MemLp.sub hθ (memLp_const θTrue)
  have hvar_eq := variance_eq_sub hsub_mem
  rw [variance_sub_const hθ.aestronglyMeasurable θTrue] at hvar_eq
  rw [estimatorRMSE_def, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), estimatorBias_def]
  change ∫ ω, (θHat ω - θTrue) ^ 2 ∂μ = variance θHat μ + (∫ ω, (θHat ω - θTrue) ∂μ) ^ 2
  have hpi : (∫ ω, ((fun ω => θHat ω - θTrue) ^ 2) ω ∂μ) = ∫ ω, (θHat ω - θTrue) ^ 2 ∂μ := rfl
  linarith [hvar_eq, hpi]

/-- Bound `|estimatorBias μ θHat θTrue| ≤ estimatorRMSE μ θHat θTrue` for square-integrable
estimators on a probability space. -/
theorem abs_estimatorBias_le_estimatorRMSE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {θHat : Ω → ℝ} (hθ : MemLp θHat 2 μ) (θTrue : ℝ) :
    |estimatorBias μ θHat θTrue| ≤ estimatorRMSE μ θHat θTrue := by
  have hbv := estimatorRMSE_sq_eq_variance_add_bias_sq μ hθ θTrue
  rw [estimatorRMSE_def, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hbv
  have hvar : 0 ≤ variance θHat μ := variance_nonneg _ _
  rw [estimatorRMSE_def]; exact Real.abs_le_sqrt (by linarith)

end Papers.arxiv_2502_16574
