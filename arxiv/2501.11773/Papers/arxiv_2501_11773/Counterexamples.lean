module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11773.ReluEquivalence
public import Papers.arxiv_2501_11773.Classification
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Errata Counterexamples, Approximate ReLU Heuristic Suboptimality, and Joint Non-Vacuity Witness

This module formalizes concrete counterexamples on canonical carriers for the two formula
discrepancies documented in `README.md#formalization-notes`, a strict suboptimality theorem
showing why Section 4 Eq. (11) (`reluConjecturedGram`) is an approximate heuristic (`≈`) rather than
an exact global ReLU maximizer, and a joint non-vacuity witness for the multi-layer
discretized-prior Bayesian neural network predictive mixture:

1. **Appendix D Eq. (20) (`main.tex` line 380)**: `paperLiteralLogLikelihoodFormula` reproduces the
   literal expression written with linear `q_kᵀ Y` in the quadratic term instead of `(q_kᵀ Y)²`.
   For `n = 1`, `p = 1`, `γ = 1`, `X_L = 0`, and `Y = (-2)`, `erratum1_eq_false` proves this
   expression differs from `logMarginalLikelihood`, and for `Y = (-3)`,
   `erratum1_violates_upper_bound` proves it even exceeds the upper bound `n⁻¹ log ℒ(X_L) ≤ -log γ`
   stated on the immediately following line.
2. **Section 4 Eq. (10) & Appendix D Eq. (21) (`main.tex` lines 173 & 400)**:
   `paperUnscaledOptGram` reproduces the optimal Gram matrix formula `Y Yᵀ (1 - γ² / (Yᵀ Y))`
   without the feature-dimension factor `p`. For `p = 2`, `n = 1`, `γ = 1`, and `Y = (2)`,
   `erratum2_strictly_suboptimal` proves that a matrix `X₁` with `X₁ᵀ X₁ = paperUnscaledOptGram 1 Y`
   achieves strictly smaller log marginal likelihood than `X₂` with
   `X₂ᵀ X₂ = p • paperUnscaledOptGram 1 Y`.
3. **Section 4 Eq. (11) approximate heuristic (`reluConjecturedGram_not_global_maximizer`)**: on
   the intended domain (`p = n = d = 2`, `γ = 1/2 > 0`, centered unit-variance `Y = (1, -1)ᵀ` with
   `Yᵀ Y = 2 > γ²`, `X₁ = I₂`), a zero-bias two-layer ReLU network realizing `(3/2) I₂` achieves
   strictly higher `logMarginalLikelihood` than `reluConjecturedGram` (`(7/4) I₂`), confirming that
   Eq. (11)'s `≈` cannot be strengthened to exact global optimality.
4. **Joint non-vacuity (`bnn_posterior_mixture_nonvacuous`)**: constructs an explicit `L = 2`
   ReLU architecture with layer widths `d = ![3, 2, 2]` and `J = 2` uniform interior candidates
   whose posterior weights lie strictly in `(0, 1)`, whose conditional predictive means differ,
   yielding a genuine non-Gaussian two-mode predictive mixture, and whose binary probit predictive
   probability lies strictly in `(0, 1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2501_11773

/-! ### Erratum 1: Missing Square Exponent in Appendix D Spectral Log-Likelihood -/

/-- Literal spectral log-marginal-likelihood formula with linear `q_kᵀ Y` in place of
`(q_kᵀ Y)²`. -/
def paperLiteralLogLikelihoodFormula {n : ℕ} (γ : ℝ)
    (eigvals : Fin n → ℝ) (eigvecs : Fin n → Fin n → ℝ) (Y : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    ∑ k : Fin n,
      (Real.log (2 * Real.pi) + Real.log (eigvals k + γ ^ 2) +
        (eigvecs k ⬝ᵥ Y) / (eigvals k + γ ^ 2))

theorem paperLiteralLogLikelihoodFormula_def {n : ℕ} (γ : ℝ)
    (eigvals : Fin n → ℝ) (eigvecs : Fin n → Fin n → ℝ) (Y : Fin n → ℝ) :
    paperLiteralLogLikelihoodFormula γ eigvals eigvecs Y =
      -(1 / 2 : ℝ) *
        ∑ k : Fin n,
          (Real.log (2 * Real.pi) + Real.log (eigvals k + γ ^ 2) +
            (eigvecs k ⬝ᵥ Y) / (eigvals k + γ ^ 2)) := (rfl)

private lemma logMarginalLikelihood_one_zero (y : ℝ) :
    logMarginalLikelihood 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => y) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - y ^ 2 / 2 := by
  rw [logMarginalLikelihood_def, marginalLikelihood_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hK : gramKernelN 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [gramKernelN_def]
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hK]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, inv_one, sub_zero]
  have hinner :
      inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 => y))
        ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
          (WithLp.toLp 2 (fun _ : Fin 1 => y))) = y ^ 2 := by
    rw [PiLp.inner_apply]
    simp [sq]
  rw [hinner]
  have hpos1 : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpos2 : 0 < Real.exp (-y ^ 2 / 2) := Real.exp_pos _
  simp only [Real.one_rpow, mul_one]
  rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_rpow (by positivity), Real.log_exp]
  ring

/-- Counterexample showing that the un-squared spectral formula disagrees with the exact log
marginal likelihood on `n = 1, p = 1, γ = 1, X_L = 0, Y = (-2)`. -/
theorem erratum1_eq_false :
    paperLiteralLogLikelihoodFormula 1 (fun _ : Fin 1 => (0 : ℝ))
      (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-2 : ℝ)) ≠
      logMarginalLikelihood 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ : Fin 1 => (-2 : ℝ)) := by
  rw [paperLiteralLogLikelihoodFormula_def, logMarginalLikelihood_one_zero]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct,
    zero_add, one_pow, Real.log_one, add_zero, div_one]
  linarith

/-- Counterexample showing that for `Y = (-3)`, the un-squared spectral formula exceeds the upper
bound `n⁻¹ log ℒ(X_L) ≤ -log γ` (`= 0` at `γ = 1`). -/
theorem erratum1_violates_upper_bound :
    -Real.log 1 <
      (1 : ℝ)⁻¹ *
        paperLiteralLogLikelihoodFormula 1 (fun _ : Fin 1 => (0 : ℝ))
          (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-3 : ℝ)) := by
  rw [paperLiteralLogLikelihoodFormula_def]
  simp only [Real.log_one, neg_zero, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, dotProduct, zero_add, one_pow, add_zero, div_one]
  have hpi : 2 * Real.pi < Real.exp 3 := by
    have h1 : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog : Real.log (2 * Real.pi) < 3 := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (by positivity) hpi
  linarith

/-! ### Erratum 2: Missing Feature-Dimension Factor `p` in Optimal Gram Matrix -/

/-- Unscaled Gram matrix formula `(1 - γ² / (Yᵀ Y)) Y Yᵀ` omitting the prefactor `p`. -/
def paperUnscaledOptGram {n : ℕ} (γ : ℝ) (Y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - γ ^ 2 / (Y ⬝ᵥ Y)) • Matrix.vecMulVec Y Y

theorem paperUnscaledOptGram_def {n : ℕ} (γ : ℝ) (Y : Fin n → ℝ) :
    paperUnscaledOptGram γ Y = (1 - γ ^ 2 / (Y ⬝ᵥ Y)) • Matrix.vecMulVec Y Y := (rfl)

/-- Feature matrix `X₁ ∈ ℝ^{2 × 1}` satisfying `X₁ᵀ X₁ = paperUnscaledOptGram 1 Y` for `Y = (2)`. -/
def erratum2UnscaledMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  !![Real.sqrt 3; 0]

/-- Feature matrix `X₂ ∈ ℝ^{2 × 1}` satisfying `X₂ᵀ X₂ = 2 • paperUnscaledOptGram 1 Y` for
`Y = (2)`. -/
def erratum2ScaledMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  !![Real.sqrt 6; 0]

theorem erratum2_unscaled_gram_eq :
    let Y : Fin 1 → ℝ := fun _ => 2
    erratum2UnscaledMatrixᵀ * erratum2UnscaledMatrix = paperUnscaledOptGram 1 Y ∧
      erratum2ScaledMatrixᵀ * erratum2ScaledMatrix = (2 : ℝ) • paperUnscaledOptGram 1 Y := by
  intro Y
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    simp only [erratum2UnscaledMatrix, paperUnscaledOptGram_def, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Y]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · ext i j
    fin_cases i
    fin_cases j
    simp only [erratum2ScaledMatrix, paperUnscaledOptGram_def, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Y]
    have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    linarith

private lemma logMarginalLikelihood_two_one_diag (c : ℝ) (hc : 0 < c) :
    logMarginalLikelihood 2 1 !![Real.sqrt c; 0] (fun _ : Fin 1 => (2 : ℝ)) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log (c / 2 + 1) - 2 / (c / 2 + 1) := by
  rw [logMarginalLikelihood_def, marginalLikelihood_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hK : gramKernelN 2 1 !![Real.sqrt c; 0] = !![c / 2 + 1] := by
    rw [gramKernelN_def]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, smul_eq_mul]
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    linarith
  rw [hK]
  have hdet : (!![c / 2 + 1] : Matrix (Fin 1) (Fin 1) ℝ).det = c / 2 + 1 := by
    simp
  have hinv : (!![c / 2 + 1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![(c / 2 + 1)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    have hne : c / 2 + 1 ≠ 0 := by linarith
    simp [mul_inv_cancel₀ hne]
  rw [hdet, hinv]
  simp only [Fintype.card_fin, Nat.cast_one, sub_zero]
  have hinner :
      inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ)))
        ((!![(c / 2 + 1)⁻¹] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
          (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ)))) = 4 / (c / 2 + 1) := by
    simp [PiLp.inner_apply, dotProduct]
    ring
  rw [hinner]
  have hpos1 : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpos2 : 0 < (c / 2 + 1) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpos3 : 0 < Real.exp (-(4 / (c / 2 + 1)) / 2) := Real.exp_pos _
  rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
    Real.log_mul hpos1.ne' hpos2.ne',
    Real.log_rpow (by positivity), Real.log_rpow (by linarith), Real.log_exp]
  ring

/-- Counterexample showing that for `p = 2, n = 1, γ = 1, Y = (2)` (`Yᵀ Y = 4 > γ²`), the unscaled
matrix `X₁` (`X₁ᵀ X₁ = paperUnscaledOptGram 1 Y`) yields strictly smaller log marginal likelihood
than the `p`-scaled matrix `X₂` (`X₂ᵀ X₂ = 2 • paperUnscaledOptGram 1 Y`). -/
theorem erratum2_strictly_suboptimal :
    let Y : Fin 1 → ℝ := fun _ => 2
    logMarginalLikelihood 2 1 erratum2UnscaledMatrix Y <
      logMarginalLikelihood 2 1 erratum2ScaledMatrix Y := by
  dsimp only [erratum2UnscaledMatrix, erratum2ScaledMatrix]
  rw [logMarginalLikelihood_two_one_diag 3 (by norm_num),
    logMarginalLikelihood_two_one_diag 6 (by norm_num)]
  have hlog : Real.log 4 - Real.log (5 / 2) < 3 / 5 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have hlt := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 4 / (5 / 2) by norm_num)
      (by norm_num)
    linarith
  linarith

/-! ### Section 4 Eq. (11): Approximate Heuristic vs. Exact Nonnegative ReLU Optimum -/

private lemma logMarginalLikelihood_two_half_smul_one (c : ℝ) (hc : 0 ≤ c) :
    logMarginalLikelihood 2 (1 / 2) (Real.sqrt c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![1, -1] =
      -Real.log (2 * Real.pi) - Real.log (c / 2 + 1 / 4) - 1 / (c / 2 + 1 / 4) := by
  rw [logMarginalLikelihood_def, marginalLikelihood_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hcsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  have hK : gramKernelN 2 (1 / 2) (Real.sqrt c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (c / 2 + 1 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [gramKernelN_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hcsq] <;> ring
  rw [hK]
  have hd_pos : 0 < c / 2 + 1 / 4 := by linarith
  have hdet : ((c / 2 + 1 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (c / 2 + 1 / 4) ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : ((c / 2 + 1 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (c / 2 + 1 / 4)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hd_ne : c / 2 + 4⁻¹ ≠ 0 := by norm_num at hd_pos ⊢; linarith
    simp [smul_smul, inv_mul_cancel₀ hd_ne]
  rw [hdet, hinv]
  simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero]
  have hinner :
      inner ℝ (WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ))
        (((c / 2 + 1 / 4)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ))) = 2 / (c / 2 + 1 / 4) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [hinner]
  have hpos1 : 0 < (2 * Real.pi) ^ (-(2 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hpos2 : 0 < ((c / 2 + 1 / 4) ^ 2) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (sq_pos_of_pos hd_pos) _
  have hpos3 : 0 < Real.exp (-(2 / (c / 2 + 1 / 4)) / 2) := Real.exp_pos _
  rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
    Real.log_mul hpos1.ne' hpos2.ne',
    Real.log_rpow (by positivity), Real.log_rpow (sq_pos_of_pos hd_pos), Real.log_pow,
    Real.log_exp]
  ring

/-- On the intended two-layer ReLU domain (`p = n = d = 2`, `γ = 1/2 > 0`, centered unit-variance
`Y = (1, -1)ᵀ` with `Yᵀ Y = 2 > γ²`, `X₁ = I₂`), the heuristic Gram target
`reluConjecturedGram 2 (1/2) Y = (7/4) I₂` from Eq. (11) is strictly outperformed by the zero-bias
two-layer ReLU feature matrix `√(3/2) I₂` (`X_Lᵀ X_L = (3/2) I₂`), confirming that Eq. (11) holds
only as an approximate heuristic (`≈`). -/
theorem reluConjecturedGram_not_global_maximizer :
    let arch : BNNArchitecture 1 := { d := fun _ => 2, σ := NeuralNetwork.relu }
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Fin 2 → ℝ := ![1, -1]
    ∃ params_star params_opt : InteriorParams arch,
      params_star.b 0 = 0 ∧
      params_opt.b 0 = 0 ∧
      (forwardBatch arch params_star X₁)ᵀ * (forwardBatch arch params_star X₁) =
        reluConjecturedGram 2 (1 / 2) Y ∧
      logMarginalLikelihood 2 (1 / 2) (forwardBatch arch params_star X₁) Y <
        logMarginalLikelihood 2 (1 / 2) (forwardBatch arch params_opt X₁) Y := by
  intro arch X₁ Y
  have hY : (1 / 2 : ℝ) ^ 2 ≤ Y ⬝ᵥ Y := by
    simp [Y, dotProduct, Fin.sum_univ_two]
    norm_num
  have hsurj : Function.Surjective X₁ᵀ.mulVec := by
    intro v
    refine ⟨v, ?_⟩
    simp [X₁]
  obtain ⟨params_star, hb_star, hgram_star⟩ :=
    exists_twoLayer_relu_realizing_conjecturedGram arch rfl (by decide) (1 / 2) X₁ hsurj hY
  let c : ℝ := Real.sqrt (3 / 2)
  let params_opt' : InteriorParams arch :=
    { W := fun _ => c • (1 : Matrix (Fin 2) (Fin 2) ℝ), b := fun _ => 0 }
  have hbatch_opt' :
      forwardBatch arch params_opt' X₁ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    ext r i
    rw [forwardBatch_apply, forwardFeatures_def]
    change forwardLayer arch params_opt' (fun d_idx => X₁ d_idx i) (0 : Fin 1).succ r =
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r i
    rw [forwardLayer_succ, forwardStep_apply]
    have h0 : forwardLayer arch params_opt' (fun d_idx => X₁ d_idx i) (0 : Fin 1).castSucc =
        fun d_idx => X₁ d_idx i :=
      forwardLayer_zero arch params_opt' _
    rw [h0]
    fin_cases r <;> fin_cases i <;>
      simp [arch, params_opt', X₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        NeuralNetwork.relu_eq_self_of_nonneg hc]
  refine ⟨params_star, params_opt', hb_star, rfl, hgram_star, ?_⟩
  have hgram_eq : reluConjecturedGram 2 (1 / 2) Y =
      (Real.sqrt (7 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (Real.sqrt (7 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reluConjecturedGram_def, Y, dotProduct, Fin.sum_univ_two,
        NeuralNetwork.relu_def] <;> norm_num
  have hll_star :
      logMarginalLikelihood 2 (1 / 2) (forwardBatch arch params_star X₁) Y =
        logMarginalLikelihood 2 (1 / 2)
          (Real.sqrt (7 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Y := by
    rw [logMarginalLikelihood_def, logMarginalLikelihood_def,
      marginalLikelihood_congr_gram 2 (1 / 2) (hgram_star.trans hgram_eq) Y]
  rw [hll_star, hbatch_opt']
  change logMarginalLikelihood 2 (1 / 2) (Real.sqrt (7 / 4) • 1) ![1, -1] <
    logMarginalLikelihood 2 (1 / 2) (Real.sqrt (3 / 2) • 1) ![1, -1]
  rw [logMarginalLikelihood_two_half_smul_one (7 / 4) (by norm_num),
    logMarginalLikelihood_two_half_smul_one (3 / 2) (by norm_num)]
  have h1 : (7 / 4 : ℝ) / 2 + 1 / 4 = 9 / 8 := by norm_num
  have h2 : (3 / 2 : ℝ) / 2 + 1 / 4 = 1 := by norm_num
  rw [h1, h2, Real.log_one]
  have hlog : 1 / 9 < Real.log (9 / 8) := by
    have hlt := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num) (by norm_num)
    have hinv : Real.log (8 / 9) = -Real.log (9 / 8) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  linarith

/-! ### Joint Non-Vacuity Witness for Multi-Layer BNN Predictive Mixtures -/

/-- Concrete `L = 2` (`3`-layer) ReLU architecture with distinct layer widths `d = ![3, 2, 2]`. -/
@[expose] def witnessBNNArch : BNNArchitecture 2 where
  d := ![3, 2, 2]
  σ := NeuralNetwork.relu

/-- First interior parameter realization `Θ^(0)`: maps training input `(1, 0, 0)ᵀ` to `(1, 0)ᵀ`
and test input `(0, 1, 0)ᵀ` to `(0, 0)ᵀ`. -/
@[expose] def witnessCand0 : InteriorParams witnessBNNArch where
  W := fun
    | 0 => !![1, 0; 0, 0; 0, 0]
    | 1 => !![1, 0; 0, 1]
  b := fun _ => 0

/-- Second interior parameter realization `Θ^(1)`: maps both training input `(1, 0, 0)ᵀ` and
test input `(0, 1, 0)ᵀ` to `(1, 0)ᵀ`. -/
@[expose] def witnessCand1 : InteriorParams witnessBNNArch where
  W := fun
    | 0 => !![1, 0; 0, 1; 0, 0]
    | 1 => !![1, 0; 1, 0]
  b := fun _ => 0

/-- Uniform `J = 2` discretized prior supported on `{Θ^(0), Θ^(1)}`. -/
@[expose] def witnessPrior : DiscretePrior witnessBNNArch 2 :=
  uniformDiscretePrior witnessBNNArch (by decide : 0 < 2) ![witnessCand0, witnessCand1]

/-- Single training input matrix `X₁ ∈ ℝ^{3 × 1}` with column `(1, 0, 0)ᵀ`. -/
@[expose] def witnessTrainX : Matrix (Fin (witnessBNNArch.d 0)) (Fin 1) ℝ :=
  !![1; 0; 0]

/-- Training target vector `Y = (2) ∈ ℝ^1` satisfying `Yᵀ Y = 4 > γ² = 1`. -/
@[expose] def witnessTrainY : Fin 1 → ℝ :=
  fun _ => 2

/-- Out-of-sample test input `x̃₀ = (0, 1, 0)ᵀ ∈ ℝ^3`. -/
@[expose] def witnessTestX : Fin (witnessBNNArch.d 0) → ℝ :=
  ![0, 1, 0]

private lemma witnessCand0_forward_eval (x : Fin (witnessBNNArch.d 0) → ℝ) :
    forwardFeatures witnessBNNArch witnessCand0 x =
      forwardStep witnessBNNArch witnessCand0 (1 : Fin 2)
        (forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x) := by
  have h0 : forwardLayer witnessBNNArch witnessCand0 x ((0 : Fin 2).castSucc) = x :=
    forwardLayer_zero _ _ _
  have h1 : forwardLayer witnessBNNArch witnessCand0 x ((1 : Fin 2).castSucc) =
      forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x := by
    change forwardLayer witnessBNNArch witnessCand0 x (0 : Fin 2).succ = _
    rw [forwardLayer_succ, h0]
  rw [forwardFeatures_def]
  change forwardLayer witnessBNNArch witnessCand0 x (1 : Fin 2).succ = _
  rw [forwardLayer_succ, h1]

private lemma witnessCand1_forward_eval (x : Fin (witnessBNNArch.d 0) → ℝ) :
    forwardFeatures witnessBNNArch witnessCand1 x =
      forwardStep witnessBNNArch witnessCand1 (1 : Fin 2)
        (forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x) := by
  have h0 : forwardLayer witnessBNNArch witnessCand1 x ((0 : Fin 2).castSucc) = x :=
    forwardLayer_zero _ _ _
  have h1 : forwardLayer witnessBNNArch witnessCand1 x ((1 : Fin 2).castSucc) =
      forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x := by
    change forwardLayer witnessBNNArch witnessCand1 x (0 : Fin 2).succ = _
    rw [forwardLayer_succ, h0]
  rw [forwardFeatures_def]
  change forwardLayer witnessBNNArch witnessCand1 x (1 : Fin 2).succ = _
  rw [forwardLayer_succ, h1]

private lemma witnessCand0_step_eval (x : Fin (witnessBNNArch.d 0) → ℝ)
    (k : Fin (witnessBNNArch.d (Fin.last 2))) :
    forwardStep witnessBNNArch witnessCand0 (1 : Fin 2)
        (forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x) k =
      NeuralNetwork.relu (NeuralNetwork.relu (x ⟨0, by decide⟩)) *
        (if k.1 = 0 then 1 else 0) := by
  have h0 : forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x ⟨0, by decide⟩ =
      NeuralNetwork.relu (x ⟨0, by decide⟩) := by
    rw [forwardStep_apply]
    change NeuralNetwork.relu ((!![(1 : ℝ), 0; 0, 0; 0, 0]ᵀ *ᵥ
        (fun i : Fin 3 => x i)) (0 : Fin 2) - 0) =
      NeuralNetwork.relu (x (0 : Fin 3))
    simp [NeuralNetwork.relu_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x ⟨1, by decide⟩ = 0 := by
    rw [forwardStep_apply]
    change NeuralNetwork.relu ((!![(1 : ℝ), 0; 0, 0; 0, 0]ᵀ *ᵥ
        (fun i : Fin 3 => x i)) (1 : Fin 2) - 0) = 0
    simp [NeuralNetwork.relu_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change forwardStep witnessBNNArch witnessCand0 (1 : Fin 2)
      (forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x) (Fin.cast (by decide) k) = _
  rw [forwardStep_apply]
  fin_cases k
  · change NeuralNetwork.relu ((!![(1 : ℝ), 0; 0, 1]ᵀ *ᵥ
        (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x i)) (0 : Fin 2) -
        0) =
      NeuralNetwork.relu (NeuralNetwork.relu (x (0 : Fin 3))) * 1
    have hsum :
        (!![(1 : ℝ), 0; 0, 1]ᵀ *ᵥ
          (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x i)) (0 : Fin 2) -
          0 =
        (1 : ℝ) * forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x ⟨0, by decide⟩ +
          0 * forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x ⟨1, by decide⟩ - 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Fin.isValue]
      exact rfl
    rw [hsum, h0]
    simp only [Fin.isValue, NeuralNetwork.relu_def, one_mul, Fin.succ_zero_eq_one,
      forwardStep_apply, Fin.castSucc_zero, Pi.sub_apply, zero_mul, add_zero, sub_zero,
      le_sup_right, sup_of_le_left, mul_one]
    exact rfl
  · change NeuralNetwork.relu ((!![(1 : ℝ), 0; 0, 1]ᵀ *ᵥ
        (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x i)) (1 : Fin 2) -
        0) =
      NeuralNetwork.relu (NeuralNetwork.relu (x (0 : Fin 3))) * 0
    have hsum :
        (!![(1 : ℝ), 0; 0, 1]ᵀ *ᵥ
          (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x i)) (1 : Fin 2) -
          0 =
        (0 : ℝ) * forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x ⟨0, by decide⟩ +
          1 * forwardStep witnessBNNArch witnessCand0 (0 : Fin 2) x ⟨1, by decide⟩ - 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Fin.isValue]
      exact rfl
    rw [hsum, h1]
    simp [NeuralNetwork.relu_def]

private lemma witnessCand1_step_eval (x : Fin (witnessBNNArch.d 0) → ℝ)
    (k : Fin (witnessBNNArch.d (Fin.last 2))) :
    forwardStep witnessBNNArch witnessCand1 (1 : Fin 2)
        (forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x) k =
      NeuralNetwork.relu (NeuralNetwork.relu (x ⟨0, by decide⟩) +
        NeuralNetwork.relu (x ⟨1, by decide⟩)) *
        (if k.1 = 0 then 1 else 0) := by
  have h0 : forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x ⟨0, by decide⟩ =
      NeuralNetwork.relu (x ⟨0, by decide⟩) := by
    rw [forwardStep_apply]
    change NeuralNetwork.relu ((!![(1 : ℝ), 0; 0, 1; 0, 0]ᵀ *ᵥ
        (fun i : Fin 3 => x i)) (0 : Fin 2) - 0) =
      NeuralNetwork.relu (x (0 : Fin 3))
    simp [NeuralNetwork.relu_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x ⟨1, by decide⟩ =
      NeuralNetwork.relu (x ⟨1, by decide⟩) := by
    rw [forwardStep_apply]
    change NeuralNetwork.relu ((!![(1 : ℝ), 0; 0, 1; 0, 0]ᵀ *ᵥ
        (fun i : Fin 3 => x i)) (1 : Fin 2) - 0) =
      NeuralNetwork.relu (x (1 : Fin 3))
    simp [NeuralNetwork.relu_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change forwardStep witnessBNNArch witnessCand1 (1 : Fin 2)
      (forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x) (Fin.cast (by decide) k) = _
  rw [forwardStep_apply]
  fin_cases k
  · change NeuralNetwork.relu ((!![(1 : ℝ), 0; 1, 0]ᵀ *ᵥ
        (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x i)) (0 : Fin 2) -
        0) =
      NeuralNetwork.relu (NeuralNetwork.relu (x (0 : Fin 3)) +
        NeuralNetwork.relu (x (1 : Fin 3))) * 1
    have hsum :
        (!![(1 : ℝ), 0; 1, 0]ᵀ *ᵥ
          (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x i)) (0 : Fin 2) -
          0 =
        (1 : ℝ) * forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x ⟨0, by decide⟩ +
          1 * forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x ⟨1, by decide⟩ - 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Fin.isValue]
      exact rfl
    rw [hsum, h0, h1]
    simp only [Fin.isValue, NeuralNetwork.relu_def, one_mul, sub_zero, mul_one]
    exact rfl
  · change NeuralNetwork.relu ((!![(1 : ℝ), 0; 1, 0]ᵀ *ᵥ
        (fun i : Fin 2 => forwardStep witnessBNNArch witnessCand1 (0 : Fin 2) x i)) (1 : Fin 2) -
        0) =
      NeuralNetwork.relu (NeuralNetwork.relu (x (0 : Fin 3)) +
        NeuralNetwork.relu (x (1 : Fin 3))) * 0
    simp [NeuralNetwork.relu_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma witnessCand0_train_features :
    forwardBatch witnessBNNArch witnessCand0 witnessTrainX =
      fun (r : Fin (witnessBNNArch.d (Fin.last 2))) (_ : Fin 1) =>
        if r.1 = 0 then (1 : ℝ) else 0 := by
  ext r i
  rw [forwardBatch_apply, witnessCand0_forward_eval, witnessCand0_step_eval]
  fin_cases r <;> fin_cases i <;>
    simp [witnessBNNArch, witnessTrainX, NeuralNetwork.relu_def]

private lemma witnessCand1_train_features :
    forwardBatch witnessBNNArch witnessCand1 witnessTrainX =
      fun (r : Fin (witnessBNNArch.d (Fin.last 2))) (_ : Fin 1) =>
        if r.1 = 0 then (1 : ℝ) else 0 := by
  ext r i
  rw [forwardBatch_apply, witnessCand1_forward_eval, witnessCand1_step_eval]
  fin_cases r <;> fin_cases i <;>
    simp [witnessBNNArch, witnessTrainX, NeuralNetwork.relu_def]

private lemma witnessCand0_test_features :
    forwardFeatures witnessBNNArch witnessCand0 witnessTestX =
      fun _ : Fin (witnessBNNArch.d (Fin.last 2)) => (0 : ℝ) := by
  ext r
  rw [witnessCand0_forward_eval, witnessCand0_step_eval]
  fin_cases r <;> simp [witnessBNNArch, witnessTestX, NeuralNetwork.relu_def]

private lemma witnessCand1_test_features :
    forwardFeatures witnessBNNArch witnessCand1 witnessTestX =
      fun k : Fin (witnessBNNArch.d (Fin.last 2)) => if k.1 = 0 then (1 : ℝ) else 0 := by
  ext r
  rw [witnessCand1_forward_eval, witnessCand1_step_eval]
  fin_cases r <;> simp [witnessBNNArch, witnessTestX, NeuralNetwork.relu_def]

private lemma witness_posteriorWeight_eq_half (j : Fin 2) :
    posteriorWeight witnessPrior 1 witnessTrainX witnessTrainY j = 1 / 2 := by
  rw [posteriorWeight_def, posteriorEvidence_def]
  have h0 : witnessPrior.candidates 0 = witnessCand0 := by
    simp [witnessPrior]
  have h1 : witnessPrior.candidates 1 = witnessCand1 := by
    simp [witnessPrior]
  have hw0 : (witnessPrior.weights.weights 0 : ℝ) = 1 / 2 := by
    simp [witnessPrior]
  have hw1 : (witnessPrior.weights.weights 1 : ℝ) = 1 / 2 := by
    simp [witnessPrior]
  have hpos : 0 < marginalLikelihood (witnessBNNArch.d (Fin.last 2)) 1
      (fun (r : Fin (witnessBNNArch.d (Fin.last 2))) (_ : Fin 1) =>
        if r.1 = 0 then (1 : ℝ) else 0) witnessTrainY :=
    marginalLikelihood_pos _ one_ne_zero _ _
  have hne : marginalLikelihood (witnessBNNArch.d (Fin.last 2)) 1
      (fun (r : Fin (witnessBNNArch.d (Fin.last 2))) (_ : Fin 1) =>
        if r.1 = 0 then (1 : ℝ) else 0) witnessTrainY ≠ 0 :=
    hpos.ne'
  rw [Fin.sum_univ_two, h0, h1, witnessCand0_train_features, witnessCand1_train_features,
    hw0, hw1]
  fin_cases j
  · have hj0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [hj0, h0, witnessCand0_train_features, hw0]
    field_simp [hne]
    norm_num
  · have hj1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hj1, h1, witnessCand1_train_features, hw1]
    field_simp [hne]
    norm_num

private lemma witness_condPredMean_zero :
    condPredMean (witnessBNNArch.d (Fin.last 2)) 1
      (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX) witnessTrainY
      (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX) = 0 := by
  have hc0 : witnessPrior.candidates 0 = witnessCand0 := by
    simp [witnessPrior]
  rw [hc0, condPredMean_def, witnessCand0_train_features, witnessCand0_test_features]
  simp only [dotProduct, zero_mul, Finset.sum_const_zero, mul_zero]

private lemma witness_condPredMean_one :
    condPredMean (witnessBNNArch.d (Fin.last 2)) 1
      (forwardBatch witnessBNNArch (witnessPrior.candidates 1) witnessTrainX) witnessTrainY
      (forwardFeatures witnessBNNArch (witnessPrior.candidates 1) witnessTestX) = 2 / 3 := by
  have hc1 : witnessPrior.candidates 1 = witnessCand1 := by
    simp [witnessPrior]
  rw [hc1, condPredMean_def, gramKernelN_def, witnessCand1_train_features,
    witnessCand1_test_features]
  let Φ1 : Matrix (Fin (witnessBNNArch.d (Fin.last 2))) (Fin 1) ℝ :=
    fun r _ => if r.1 = 0 then 1 else 0
  have hK :
      ((witnessBNNArch.d (Fin.last 2) : ℝ)⁻¹ • (Φ1ᵀ * Φ1) + (1 : ℝ) ^ 2 • 1) =
        !![(3 / 2 : ℝ)] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply_eq, smul_eq_mul]
    dsimp only [Φ1]
    rw [← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ (⟨0, by decide⟩ : Fin (witnessBNNArch.d (Fin.last 2))))]
    have herase :
        ∑ x ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin (witnessBNNArch.d (Fin.last 2))),
          (if x.1 = 0 then (1 : ℝ) else 0) * (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      fin_cases x
      · exact absurd rfl (Finset.ne_of_mem_erase hx)
      · simp
    rw [herase]
    simp [witnessBNNArch]
    norm_num
  have hinv :
      ((witnessBNNArch.d (Fin.last 2) : ℝ)⁻¹ • (Φ1ᵀ * Φ1) + (1 : ℝ) ^ 2 • 1)⁻¹ =
        !![(2 / 3 : ℝ)] := by
    rw [hK]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  change (witnessBNNArch.d (Fin.last 2) : ℝ)⁻¹ *
      ((fun k : Fin (witnessBNNArch.d (Fin.last 2)) => if k.1 = 0 then (1 : ℝ) else 0) ⬝ᵥ
        (Φ1 *ᵥ (((witnessBNNArch.d (Fin.last 2) : ℝ)⁻¹ • (Φ1ᵀ * Φ1) + (1 : ℝ) ^ 2 • 1)⁻¹ *ᵥ
          witnessTrainY))) = 2 / 3
  rw [hinv]
  simp only [dotProduct]
  have hsingle :
      ∑ i : Fin (witnessBNNArch.d (Fin.last 2)),
        (if i.1 = 0 then (1 : ℝ) else 0) *
          (Φ1 *ᵥ ((!![(2 / 3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ witnessTrainY)) i = 4 / 3 := by
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (witnessBNNArch.d (Fin.last 2)))]
    · simp [Φ1, witnessTrainY, Matrix.mulVec, dotProduct]
      norm_num
    · intro b _ hb
      fin_cases b
      · exact absurd rfl hb
      · simp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsingle]
  have hd : (witnessBNNArch.d (Fin.last 2) : ℝ) = 2 := rfl
  rw [hd]
  norm_num

/-- Joint non-vacuity witness showing that on a genuine `L = 2` ReLU network with distinct
layer widths `d = ![3, 2, 2]`, `γ = 1`, and `Yᵀ Y > γ²`, the posterior predictive measure has
strictly interior weights `ℙ(Θ^(0) | X_1, Y) = ℙ(Θ^(1) | X_1, Y) = 1/2`, distinct component means
`0 ≠ 2/3`, is distinct from any single Gaussian component, and yields a binary probit predictive
probability strictly in `(0, 1)`. -/
theorem bnn_posterior_mixture_nonvacuous :
    witnessBNNArch.d 0 ≠ witnessBNNArch.d 1 ∧
      (1 : ℝ) ^ 2 < witnessTrainY ⬝ᵥ witnessTrainY ∧
      0 < posteriorEvidence witnessPrior 1 witnessTrainX witnessTrainY ∧
      posteriorWeight witnessPrior 1 witnessTrainX witnessTrainY 0 ∈ Set.Ioo 0 1 ∧
      posteriorWeight witnessPrior 1 witnessTrainX witnessTrainY 1 ∈ Set.Ioo 0 1 ∧
      condPredMean (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX) ≠
        condPredMean (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 1) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 1) witnessTestX) ∧
      posteriorPredictiveMeasure witnessPrior one_ne_zero witnessTrainX witnessTrainY
          witnessTestX ≠
        condPredMeasure (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX) ∧
      posteriorClassProb witnessPrior 1 witnessTrainX witnessTrainY witnessTestX probitApprox ∈
        Set.Ioo 0 1 := by
  refine ⟨?_, ?_, posteriorEvidence_pos witnessPrior one_ne_zero _ _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessBNNArch]
  · simp [witnessTrainY, dotProduct]
    norm_num
  · rw [witness_posteriorWeight_eq_half 0]
    norm_num
  · rw [witness_posteriorWeight_eq_half 1]
    norm_num
  · rw [witness_condPredMean_zero, witness_condPredMean_one]
    norm_num
  · intro heq
    have hint_eq :
        ∫ x, x ∂(posteriorPredictiveMeasure witnessPrior one_ne_zero witnessTrainX witnessTrainY
          witnessTestX) =
        ∫ x, x ∂(condPredMeasure (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX)) := by
      rw [heq]
    rw [posteriorPredictiveMeasure_def, condPredMeasure_def,
      TauCeti.Probability.integral_id_gaussianMixtureMeasure,
      ProbabilityTheory.integral_id_gaussianReal] at hint_eq
    simp only [Fin.sum_univ_two, posteriorSimplex_weights_apply,
      witness_posteriorWeight_eq_half, witness_condPredMean_zero,
      witness_condPredMean_one] at hint_eq
    norm_num at hint_eq
  · rw [binaryProbitPredictive_eq witnessPrior one_ne_zero, Fin.sum_univ_two,
      witness_posteriorWeight_eq_half 0, witness_posteriorWeight_eq_half 1]
    refine ⟨?_, ?_⟩
    · linarith [probit_pos
        (condPredMean (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX) /
        Real.sqrt (8 / Real.pi + condPredVar (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX)
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX))),
        probit_pos
        (condPredMean (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 1) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 1) witnessTestX) /
        Real.sqrt (8 / Real.pi + condPredVar (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 1) witnessTrainX)
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 1) witnessTestX)))]
    · linarith [probit_lt_one
        (condPredMean (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX) /
        Real.sqrt (8 / Real.pi + condPredVar (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 0) witnessTrainX)
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 0) witnessTestX))),
        probit_lt_one
        (condPredMean (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 1) witnessTrainX) witnessTrainY
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 1) witnessTestX) /
        Real.sqrt (8 / Real.pi + condPredVar (witnessBNNArch.d (Fin.last 2)) 1
          (forwardBatch witnessBNNArch (witnessPrior.candidates 1) witnessTrainX)
          (forwardFeatures witnessBNNArch (witnessPrior.candidates 1) witnessTestX)))]

end Papers.arxiv_2501_11773
