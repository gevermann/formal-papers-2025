module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17697.LinearModelAsymptotics
public import Papers.arxiv_2507_17697.LinearModelExactVI
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Exact Mean-Field Gaussian VI Asymptotics and Bahadur Linearization in the Linear Model

This module completes the frequentist asymptotic analysis of exact mean-field Gaussian variational
inference in the two-parameter linear Gaussian model with unknown log-variance from Janis Keck,
*Frequentist Asymptotics of Variational Laplace* (`arXiv:2507.17697`):

1. **Exact mean-field Gaussian VI remaining asymptotics**: consistency of `(σ_θ*, σ_λ*, μ_λ*)`,
   residual second-moment convergence, rescaled covariance limit `n diag(σ_θ*, σ_λ*) →
   I(θ₀, λ₀)⁻¹`, and `√n * σ_θ* = o_P(1)`.
2. **Exact Gaussian VI Bahadur linearization and asymptotic efficiency**: `√n`-Bahadur expansion
   around `I(θ₀, λ₀)⁻¹ √n Ψ^{(n)}(θ₀, λ₀)` and asymptotic normality `√n ((μ_θ*, μ_λ*) -
   (θ₀, λ₀)) →_d N(0, I(θ₀, λ₀)⁻¹)`.

## Main declarations

* `Papers.arxiv_2507_17697.linear_exact_vi_sigmaLambda_consistent`,
  `Papers.arxiv_2507_17697.linear_exact_vi_sigmaTheta_consistent`,
  `Papers.arxiv_2507_17697.linear_exact_vi_residualSqMean_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_exact_vi_muLambda_consistent`,
  `Papers.arxiv_2507_17697.linear_exact_vi_rescaled_sigmaTheta_tendsto`,
  `Papers.arxiv_2507_17697.linear_exact_vi_rescaled_cov_entry_tendsto`,
  `Papers.arxiv_2507_17697.linear_exact_vi_sqrt_sigmaTheta_isLittleOP`: exact VI consistency,
  rescaled covariance convergence, and variance rates.
* `Papers.arxiv_2507_17697.linearExactVIRemainder`,
  `Papers.arxiv_2507_17697.linearExactVIRemainder_def`,
  `Papers.arxiv_2507_17697.linearExactVIRemainder_apply_zero`,
  `Papers.arxiv_2507_17697.linearExactVIRemainder_apply_one`,
  `Papers.arxiv_2507_17697.linearSampleScore_add_exactVIRemainder_eq_zero`,
  `Papers.arxiv_2507_17697.linear_exact_vi_sqrt_remainder_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_exact_vi_sqrt_sampleScore_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_exact_vi_bahadur_representation`,
  `Papers.arxiv_2507_17697.linear_exact_vi_asymptotic_efficiency`: Bahadur linearization and
  asymptotic efficiency of exact mean-field Gaussian VI.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):
* Sections `sec:review` and `sec:linear` (`optimalGaussian`, `variationalbernstein`, L596,
  L812–840, L960–970, L1851–1868): consistency, rescaled covariance convergence, and Bahadur
  linearization of the exact mean-field Gaussian KL-minimizer `q*^{(n)}`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Exact Mean-Field Gaussian VI Remaining Asymptotics -/

section ExactVIRemainingAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {vi : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

/-- Consistency `σ_λ* = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_sigmaLambda_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ (vi n ω).2.2.2) := by
  refine (isLittleOP_div_nat_of_isBigOP (isBigOP_of_isLittleOP_sub_const
    (linear_exact_vi_rescaled_sigmaLambda_tendsto ha hs_θ hs_lam hindep hlaw hvi))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne']

/-- Consistency `σ_θ* = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_sigmaTheta_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ (vi n ω).2.1) := by
  have hσl := linear_exact_vi_sigmaLambda_consistent ha hs_θ hs_lam hindep hlaw hvi
  have hμl := linear_exact_vi_muLambda_isBigOP ha hs_θ hs_lam hindep hlaw hvi
  have hdiff : IsBigOP P (fun n ω ↦ (vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) :=
    isBigOP_of_norm_le (hμl.add (hσl.const_mul (-2⁻¹)).isBigOP)
      (Eventually.of_forall fun _ _ ↦ by ring_nf; rfl)
  have hnum : IsLittleOP P (fun n ω ↦
      Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) * s_θ ^ 2 / (n : ℝ)) :=
    ((isLittleOP_div_nat_of_isBigOP (isBigOP_exp_of_isBigOP hdiff)).const_mul
      (s_θ ^ 2)).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hraw : IsLittleOP P (fun n ω ↦
      (Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) * s_θ ^ 2 / (n : ℝ)) /
        (a ^ 2 * s_θ ^ 2 * ((1 : ℝ) + 0) +
          Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) / (n : ℝ))) :=
    isLittleOP_div_add_nonneg (Z := fun _ _ ↦ (0 : ℝ))
      (by positivity : 0 < a ^ 2 * s_θ ^ 2) zero_lt_one hnum
      (fun n ω ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg n)) fun _ _ ↦ le_rfl
  refine hraw.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [(hvi n hn ω).sigmaTheta_eq hs_θ]
  have h1 : 0 < a ^ 2 * s_θ ^ 2 * (1 + 0) +
      Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) / (n : ℝ) := by positivity
  have h2 : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 +
      Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) := by positivity
  field_simp [hn_pos.ne', h1.ne', h2.ne']; ring

/-- Residual second-moment convergence in probability for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_residualSqMean_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦
      (∑ i ∈ Finset.range n, (y i ω - a * (vi n ω).1) ^ 2) / (n : ℝ) -
        Real.exp lam₀) := by
  have hμ := linear_exact_vi_muTheta_consistent ha hs_θ hs_lam hindep hlaw hvi
  have hlin : IsLittleOP P (fun n ω ↦ a * (θ₀ - (vi n ω).1) - 0) :=
    (hμ.neg.const_mul a).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hsq : IsLittleOP P (fun n ω ↦ (a * (θ₀ - (vi n ω).1)) ^ 2) := by
    simpa using isLittleOP_sub_of_continuousAt (E := ℝ) (F := ℝ)
      ((continuous_pow 2).continuousAt) hlin
  have hprod := ((linear_sampleMean_isLittleOP hindep hlaw).const_mul (2 * a)).mul_isBigOP
    (isBigOP_of_isLittleOP_sub_const hμ)
  refine (((linear_sampleSqMean_isLittleOP hindep hlaw).sub hprod).add hsq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  linarith [residualSqMean_sub_identity a θ₀ lam₀ (vi n ω).1 n hn (fun i ↦ y i ω)]

/-- Consistency `μ_λ* - λ₀ = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_muLambda_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ (vi n ω).2.2.1 - lam₀) := by
  let A_n : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, (y i ω - a * (vi n ω).1) ^ 2) / (n : ℝ) + a ^ 2 * (vi n ω).2.1
  let B_n : ℕ → Ω → ℝ := fun n ω ↦ Real.exp ((vi n ω).2.2.2 / 2) * A_n n ω
  have hA : IsLittleOP P (fun n ω ↦ A_n n ω - Real.exp lam₀) :=
    ((linear_exact_vi_residualSqMean_isLittleOP ha hs_θ hs_lam hindep hlaw hvi).add
      ((linear_exact_vi_sigmaTheta_consistent ha hs_θ hs_lam hindep hlaw hvi).const_mul
        (a ^ 2))).congr' (Eventually.of_forall fun _ ↦ by funext ω; dsimp [A_n]; ring)
  have harg : IsLittleOP P (fun n ω ↦ (vi n ω).2.2.2 / 2 - 0) :=
    ((linear_exact_vi_sigmaLambda_consistent ha hs_θ hs_lam hindep hlaw hvi).const_mul
      2⁻¹).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hexp : IsLittleOP P (fun n ω ↦ Real.exp ((vi n ω).2.2.2 / 2) - 1) := by
    simpa [Real.exp_zero] using
      isLittleOP_sub_of_continuousAt Real.continuous_exp.continuousAt harg
  have hB : IsLittleOP P (fun n ω ↦ B_n n ω - Real.exp lam₀) := by
    simpa only [one_mul] using isLittleOP_mul_sub_mul hexp hA
  rw [isLittleOP_iff]; intro ε hε
  set δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  set m_lo : ℝ := Real.exp (lam₀ - δ); set M_hi : ℝ := Real.exp (lam₀ + δ)
  have hm_pos : 0 < m_lo := Real.exp_pos _; have hM_pos : 0 < M_hi := Real.exp_pos _
  set η_gap : ℝ := min (Real.exp lam₀ - m_lo) (M_hi - Real.exp lam₀)
  have hη_pos : 0 < η_gap := lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  let W_seq (c : ℝ) (n : ℕ) : ℝ :=
    Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2) * c *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
  have hW_lo : Tendsto (W_seq m_lo) atTop (𝓝 (lam₀ - δ)) := by
    simpa [m_lo, Real.log_exp] using tendsto_lambertW_linear_arg hm_pos hs_lam m_lam
  have hW_hi : Tendsto (W_seq M_hi) atTop (𝓝 (lam₀ + δ)) := by
    simpa [M_hi, Real.log_exp] using tendsto_lambertW_linear_arg hM_pos hs_lam m_lam
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hB η_gap hη_pos)
  filter_upwards [eventually_ge_atTop 1,
    hW_lo.eventually (Metric.ball_mem_nhds (lam₀ - δ) (half_pos hδ)),
    hW_hi.eventually (Metric.ball_mem_nhds (lam₀ + δ) (half_pos hδ))] with n hn1 hnlo hnhi
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hBc; rw [Real.norm_eq_abs] at hBc
  have hB_lo : m_lo ≤ B_n n ω := by
    linarith [(abs_lt.mp hBc).1, min_le_left (Real.exp lam₀ - m_lo) (M_hi - Real.exp lam₀)]
  have hB_hi : B_n n ω ≤ M_hi := by
    linarith [(abs_lt.mp hBc).2, min_le_right (Real.exp lam₀ - m_lo) (M_hi - Real.exp lam₀)]
  set k_n : ℝ := (n : ℝ) * (s_lam ^ 2 / 2) * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
  have hk_nn : 0 ≤ k_n := by positivity
  have hneg_e : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1 : ℝ)]
  have hμ_eq : (vi n ω).2.2.1 = Real.lambertW (k_n * B_n n ω) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) := by
    rw [(hvi n hn1 ω).muLambda_eq_lambertW hs_lam hn1]
    dsimp only [k_n, B_n, A_n]; congr 2; ring
  have hmono_lo : W_seq m_lo n ≤ (vi n ω).2.2.1 := by
    rw [hμ_eq]; dsimp [W_seq]
    rw [show (n : ℝ) * (s_lam ^ 2 / 2) * m_lo *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * m_lo by dsimp [k_n]; ring]
    linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn hm_pos.le))
      (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans hB_lo)))
      (mul_le_mul_of_nonneg_left hB_lo hk_nn)]
  have hmono_hi : (vi n ω).2.2.1 ≤ W_seq M_hi n := by
    rw [hμ_eq]; dsimp [W_seq]
    rw [show (n : ℝ) * (s_lam ^ 2 / 2) * M_hi *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * M_hi by dsimp [k_n]; ring]
    linarith [Real.lambertW_monoOn
      (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans hB_lo)))
      (hneg_e.trans (mul_nonneg hk_nn hM_pos.le))
      (mul_le_mul_of_nonneg_left hB_hi hk_nn)]
  rw [Real.dist_eq] at hnlo hnhi; rw [Real.norm_eq_abs] at hω
  have hlo : lam₀ - 3 * (δ / 2) < (vi n ω).2.2.1 := by linarith [(abs_lt.mp hnlo).1]
  have hhi : (vi n ω).2.2.1 < lam₀ + 3 * (δ / 2) := by linarith [(abs_lt.mp hnhi).2]
  have : |(vi n ω).2.2.1 - lam₀| < 3 * (δ / 2) := abs_lt.mpr ⟨by linarith, by linarith⟩
  dsimp [δ] at this; linarith

/-- Rescaled variance convergence `n σ_θ* - e^{λ₀} / a² = o_P(1)` for exact mean-field
Gaussian VI. -/
theorem linear_exact_vi_rescaled_sigmaTheta_tendsto (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ (n : ℝ) * (vi n ω).2.1 - Real.exp lam₀ / a ^ 2) := by
  have harg : IsLittleOP P (fun n ω ↦ (vi n ω).2.2.1 - (vi n ω).2.2.2 / 2 - lam₀) :=
    ((linear_exact_vi_muLambda_consistent ha hs_θ hs_lam hindep hlaw hvi).sub
      ((linear_exact_vi_sigmaLambda_consistent ha hs_θ hs_lam hindep hlaw hvi).const_mul
        2⁻¹)).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hexp := isLittleOP_sub_of_continuousAt Real.continuous_exp.continuousAt harg
  have hnum : IsLittleOP P (fun n ω ↦
      Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) * s_θ ^ 2 - Real.exp lam₀ * s_θ ^ 2) :=
    (hexp.const_mul (s_θ ^ 2)).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hden : IsLittleOP P (fun n ω ↦
      (a ^ 2 * s_θ ^ 2 + Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) / (n : ℝ)) -
        a ^ 2 * s_θ ^ 2) :=
    (isLittleOP_div_nat_of_isBigOP (isBigOP_of_isLittleOP_sub_const hexp)).congr'
      (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hquot := isLittleOP_div_sub_div (by positivity : a ^ 2 * s_θ ^ 2 ≠ 0) hnum hden
  rw [show Real.exp lam₀ * s_θ ^ 2 / (a ^ 2 * s_θ ^ 2) = Real.exp lam₀ / a ^ 2 by
    field_simp [hs_θ.ne', ha]] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [(hvi n hn ω).sigmaTheta_eq hs_θ]
  have h1 : 0 < a ^ 2 * s_θ ^ 2 +
      Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) / (n : ℝ) := by positivity
  have h2 : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 +
      Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) := by positivity
  field_simp [hn_pos.ne', h1.ne', h2.ne']

/-- Entrywise rescaled covariance convergence `n diag(σ_θ*, σ_λ*) - I(θ₀, λ₀)⁻¹ = o_P(1)` for
exact mean-field Gaussian VI. -/
theorem linear_exact_vi_rescaled_cov_entry_tendsto (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω))
    (i j : Fin 2) :
    IsLittleOP P (fun n ω ↦
      ((n : ℝ) • Matrix.diagonal ![(vi n ω).2.1, (vi n ω).2.2.2]) i j -
        linearFisherInfoInv a lam₀ i j) := by
  rw [linearFisherInfoInv_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      sub_zero]
  · exact linear_exact_vi_rescaled_sigmaTheta_tendsto ha hs_θ hs_lam hindep hlaw hvi
  · exact isLittleOP_const tendsto_const_nhds
  · exact isLittleOP_const tendsto_const_nhds
  · exact linear_exact_vi_rescaled_sigmaLambda_tendsto ha hs_θ hs_lam hindep hlaw hvi

/-- `√n * σ_θ* = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_sqrt_sigmaTheta_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ √(n : ℝ) * (vi n ω).2.1) := by
  have hbig := isBigOP_of_isLittleOP_sub_const
    (linear_exact_vi_rescaled_sigmaTheta_tendsto ha hs_θ hs_lam hindep hlaw hvi)
  have hinv : IsLittleOP P (fun (n : ℕ) (_ : Ω) ↦ (√(n : ℝ))⁻¹) :=
    isLittleOP_const (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine (hinv.mul_isBigOP hbig).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (√(n : ℝ))⁻¹ * ((n : ℝ) * (vi n ω).2.1)
      = (√(n : ℝ))⁻¹ * ((√(n : ℝ) * √(n : ℝ)) * (vi n ω).2.1) := by
          rw [Real.mul_self_sqrt hn_pos.le]
    _ = √(n : ℝ) * (vi n ω).2.1 := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']

end ExactVIRemainingAsymptotics

/-! ### 2. Exact Mean-Field Gaussian VI Bahadur Linearization & Efficiency -/

section ExactVIBahadur

/-- Remainder term `R_exact^{(n)}` for exact mean-field Gaussian VI stationarity equations,
such that `linearSampleScore a n y ![μ_θ*, μ_λ*] + linearExactVIRemainder ... x = 0` for `n ≥ 1`.
-/
noncomputable def linearExactVIRemainder (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (x : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(m_θ - x.1) / ((n : ℝ) * s_θ ^ 2 * Real.exp (x.2.2.2 / 2)),
      2⁻¹ * (a ^ 2 * x.2.1 / Real.exp x.2.2.1) + 2⁻¹ * (1 - Real.exp (-x.2.2.2 / 2)) -
        (x.2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2 * Real.exp (x.2.2.2 / 2))]

/-- Definitional unfolding of `linearExactVIRemainder`. -/
theorem linearExactVIRemainder_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (x : ℝ × ℝ × ℝ × ℝ) :
    linearExactVIRemainder a m_θ s_θ m_lam s_lam n x =
      WithLp.toLp 2
        ![(m_θ - x.1) / ((n : ℝ) * s_θ ^ 2 * Real.exp (x.2.2.2 / 2)),
          2⁻¹ * (a ^ 2 * x.2.1 / Real.exp x.2.2.1) + 2⁻¹ * (1 - Real.exp (-x.2.2.2 / 2)) -
            (x.2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2 * Real.exp (x.2.2.2 / 2))] :=
  by rfl

/-- First coordinate of `linearExactVIRemainder`. -/
@[simp]
theorem linearExactVIRemainder_apply_zero (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    linearExactVIRemainder a m_θ s_θ m_lam s_lam n x 0 =
      (m_θ - x.1) / ((n : ℝ) * s_θ ^ 2 * Real.exp (x.2.2.2 / 2)) :=
  by rfl

/-- Second coordinate of `linearExactVIRemainder`. -/
@[simp]
theorem linearExactVIRemainder_apply_one (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    linearExactVIRemainder a m_θ s_θ m_lam s_lam n x 1 =
      2⁻¹ * (a ^ 2 * x.2.1 / Real.exp x.2.2.1) + 2⁻¹ * (1 - Real.exp (-x.2.2.2 / 2)) -
        (x.2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2 * Real.exp (x.2.2.2 / 2)) :=
  by rfl

/-- Exact score + remainder identity at any `IsLinearGaussianVIFixedPoint` for `n ≥ 1`. -/
theorem linearSampleScore_add_exactVIRemainder_eq_zero {a m_θ s_θ m_lam s_lam : ℝ}
    (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam) {n : ℕ} (hn : 1 ≤ n) {y : ℕ → ℝ}
    {x : ℝ × ℝ × ℝ × ℝ} (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    linearSampleScore a n y (WithLp.toLp 2 ![x.1, x.2.2.1]) +
      linearExactVIRemainder a m_θ s_θ m_lam s_lam n x = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases (isLinearGaussianVIFixedPoint_def ..).mp hx with ⟨_, _, h1, _, h3, _⟩
  have hsplit : Real.exp (-x.2.2.1 + x.2.2.2 / 2) =
      (Real.exp x.2.2.1)⁻¹ * Real.exp (x.2.2.2 / 2) := by rw [Real.exp_add, Real.exp_neg]
  have hneg_half : Real.exp (-x.2.2.2 / 2) = (Real.exp (x.2.2.2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.zero_apply, linearSampleScore_apply_zero,
      linearExactVIRemainder_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show ∑ j ∈ Finset.range n, a * (y j - a * x.1) / Real.exp x.2.2.1 =
        (a * ∑ j ∈ Finset.range n, (y j - a * x.1)) / Real.exp x.2.2.1 by
      rw [← Finset.sum_div, ← Finset.mul_sum]]
    rw [hsplit] at h1
    field_simp [hn_pos.ne', hs_θ.ne', (Real.exp_pos x.2.2.1).ne',
      (Real.exp_pos (x.2.2.2 / 2)).ne'] at h1 ⊢
    linarith
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.zero_apply, linearSampleScore_apply_one,
      linearExactVIRemainder_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show ∑ j ∈ Finset.range n, 2⁻¹ * ((y j - a * x.1) ^ 2 / Real.exp x.2.2.1 - 1) =
        2⁻¹ * (∑ j ∈ Finset.range n, (y j - a * x.1) ^ 2) / Real.exp x.2.2.1 -
          (n : ℝ) / 2 by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring,
      hneg_half]
    rw [hsplit] at h3
    field_simp [hn_pos.ne', hs_lam.ne', (Real.exp_pos x.2.2.1).ne',
      (Real.exp_pos (x.2.2.2 / 2)).ne'] at h3 ⊢
    linarith

section ExactVIBahadurProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {vi : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

private lemma abs_one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : |1 - Real.exp (-x)| ≤ x := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h2 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private lemma sqrt_mul_diff_div_exp_isLittleOP {X S : ℕ → Ω → ℝ} {c s : ℝ} (hs : 0 < s)
    (hS : ∀ n, 1 ≤ n → ∀ ω, 0 < S n ω) (hX : IsBigOP P X) :
    IsLittleOP P (fun n ω ↦
      √(n : ℝ) * ((X n ω - c) / ((n : ℝ) * s ^ 2 * Real.exp (S n ω / 2)))) := by
  have hinv : IsLittleOP P (fun (n : ℕ) (_ : Ω) ↦ (√(n : ℝ))⁻¹) :=
    isLittleOP_const (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hc : IsBigOP P (fun _ _ ↦ -c) := isBigOP_of_isLittleOP_sub_const (c := -c)
    (by simpa using isLittleOP_const (P := P) (a := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds)
  have hsub : IsBigOP P (fun n ω ↦ X n ω - c) :=
    isBigOP_of_norm_le (hX.add hc) (Eventually.of_forall fun _ _ ↦ by rw [sub_eq_add_neg])
  have hbig : IsBigOP P (fun n ω ↦ (X n ω - c) / s ^ 2) := by
    intro ε hε; obtain ⟨M, hM, hev⟩ := hsub ε hε
    refine ⟨M / s ^ 2, by positivity, hev.mono fun n hn ↦ ?_⟩
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hs)] at hω ⊢
    exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hs)).mp hω
  have hraw : IsLittleOP P (fun n ω ↦ √(n : ℝ) * ((X n ω - c) / ((n : ℝ) * s ^ 2))) := by
    refine (hinv.mul_isBigOP hbig).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (√(n : ℝ))⁻¹ * ((X n ω - c) / s ^ 2)
        = √(n : ℝ) * ((X n ω - c) / ((√(n : ℝ) * √(n : ℝ)) * s ^ 2)) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hs.ne']
      _ = √(n : ℝ) * ((X n ω - c) / ((n : ℝ) * s ^ 2)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
  refine isLittleOP_of_norm_le hraw ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hexp : 1 ≤ Real.exp (S n ω / 2) := Real.one_le_exp (by linarith [hS n hn ω])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_pos (by positivity : 0 < (n : ℝ) * s ^ 2 * Real.exp (S n ω / 2)),
    abs_of_pos (by positivity : 0 < (n : ℝ) * s ^ 2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (le_mul_of_one_le_right (by positivity) hexp)

/-- Asymptotic negligibility `√n • R_exact^{(n)} = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_sqrt_remainder_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦
      √(n : ℝ) • linearExactVIRemainder a m_θ s_θ m_lam s_lam n (vi n ω)) := by
  have hμθ_cons := linear_exact_vi_muTheta_consistent ha hs_θ hs_lam hindep hlaw hvi
  have hμl_cons := linear_exact_vi_muLambda_consistent ha hs_θ hs_lam hindep hlaw hvi
  have hexp_inv_big : IsBigOP P (fun n ω ↦ (Real.exp (vi n ω).2.2.1)⁻¹) :=
    isBigOP_of_isLittleOP_sub_const
      (isLittleOP_sub_of_continuousAt (g := fun l : ℝ ↦ (Real.exp l)⁻¹)
        ((continuousAt_inv₀ (Real.exp_pos lam₀).ne').comp Real.continuous_exp.continuousAt)
        hμl_cons)
  have h_prior_θ : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * ((m_θ - (vi n ω).1) /
        ((n : ℝ) * s_θ ^ 2 * Real.exp ((vi n ω).2.2.2 / 2)))) :=
    (sqrt_mul_diff_div_exp_isLittleOP (c := m_θ) (S := fun n ω ↦ (vi n ω).2.2.2) hs_θ
      (fun n hn ω ↦ ((isLinearGaussianVIFixedPoint_def ..).mp (hvi n hn ω)).2.1)
      (isBigOP_of_isLittleOP_sub_const hμθ_cons)).neg.congr'
      (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have h_prior_l := sqrt_mul_diff_div_exp_isLittleOP (c := m_lam)
    (S := fun n ω ↦ (vi n ω).2.2.2) hs_lam
    (fun n hn ω ↦ ((isLinearGaussianVIFixedPoint_def ..).mp (hvi n hn ω)).2.1)
    (isBigOP_of_isLittleOP_sub_const hμl_cons)
  have h_curv_l : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * (2⁻¹ * (a ^ 2 * (vi n ω).2.1 / Real.exp (vi n ω).2.2.1))) :=
    (((linear_exact_vi_sqrt_sigmaTheta_isLittleOP ha hs_θ hs_lam hindep hlaw hvi).const_mul
      (2⁻¹ * a ^ 2)).mul_isBigOP hexp_inv_big).congr'
      (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have h_exp_half_rem : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * (2⁻¹ * (1 - Real.exp (-(vi n ω).2.2.2 / 2)))) := by
    refine isLittleOP_of_norm_le ((linear_exact_vi_sqrt_sigmaLambda_isLittleOP ha hs_θ hs_lam
      hindep hlaw hvi).const_mul (4⁻¹ : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hσl_pos : 0 < (vi n ω).2.2.2 :=
      ((isLinearGaussianVIFixedPoint_def ..).mp (hvi n hn ω)).2.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < 4⁻¹), abs_of_pos hσl_pos]
    have hbd := abs_one_sub_exp_neg_le (x := (vi n ω).2.2.2 / 2) (by linarith)
    rw [show -(vi n ω).2.2.2 / 2 = -((vi n ω).2.2.2 / 2) by ring]
    linarith [mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ √(n : ℝ) * 2⁻¹)]
  refine (isLittleOP_toLp_fin2 h_prior_θ ((h_curv_l.add h_exp_half_rem).sub h_prior_l)).congr'
    (Eventually.of_forall fun _ ↦ ?_)
  funext ω; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
      linearExactVIRemainder_apply_zero, linearExactVIRemainder_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Approximate $Z$-estimator rate `√n • Ψ^{(n)}(μ_θ*, μ_λ*) = o_P(1)` for exact mean-field
Gaussian VI. -/
theorem linear_exact_vi_sqrt_sampleScore_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ √(n : ℝ) •
      linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1])) := by
  refine (linear_exact_vi_sqrt_remainder_isLittleOP ha hs_θ hs_lam hindep hlaw hvi).neg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  rw [eq_neg_of_add_eq_zero_left
    (linearSampleScore_add_exactVIRemainder_eq_zero hs_θ hs_lam hn (hvi n hn ω)), smul_neg]

/-- **Bahadur Linearization of Exact Mean-Field Gaussian VI Means**:
`√n • ((μ_θ*, μ_λ*) - (θ₀, λ₀)) - I(θ₀, λ₀)⁻¹ (√n • Ψ^{(n)}(θ₀, λ₀)) = o_P(1)`. -/
theorem linear_exact_vi_bahadur_representation (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦
      √(n : ℝ) • (WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1] - WithLp.toLp 2 ![θ₀, lam₀]) -
        (linearFisherInfoInv a lam₀).toEuclideanLin
          (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω)
            (WithLp.toLp 2 ![θ₀, lam₀]))) := by
  let θ_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₀, lam₀]
  let θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1]
  let V_cle :=
    (linearFisherInfo a lam₀).toEuclideanCLE (posDef_linearFisherInfo ha lam₀).det_pos.ne'
  have hΦ_deriv : HasFDerivAt (fun v ↦ -linearPopScore a θ₀ lam₀ v)
      (V_cle : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) θ_true := by
    have hneg := (hasFDerivAt_linearPopScore a θ₀ lam₀).neg
    rw [← map_neg, neg_neg] at hneg
    dsimp only [V_cle]; rwa [Matrix.coe_toEuclideanCLE]
  have hθ_cons : IsLittleOP P (fun n ω ↦ θ_hat n ω - θ_true) :=
    (isLittleOP_toLp_fin2
      (linear_exact_vi_muTheta_consistent ha hs_θ hs_lam hindep hlaw hvi)
      (linear_exact_vi_muLambda_consistent ha hs_θ hs_lam hindep hlaw hvi)).congr'
      (Eventually.of_forall fun _ ↦ by funext ω; ext i; fin_cases i <;> rfl)
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (-linearSampleScore a n (fun i ↦ y i ω) θ_true))
      atTop (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) (fun _ ↦ P)
      (multivariateGaussian 0 (linearFisherInfo a lam₀)) := by
    dsimp only [θ_true]
    simpa only [Function.comp_def, id_eq, smul_neg] using
      (tendstoInDistribution_sqrt_linearSampleScore hindep hlaw).continuous_comp continuous_neg
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rw [isLittleOP_iff]; intro ε hε
  have hbah := tendsto_bahadur_representation_of_zEstimator
    (Ψ := fun v ↦ -linearPopScore a θ₀ lam₀ v)
    (Ψ_est := fun n ω v ↦ -linearSampleScore a n (fun i ↦ y i ω) v)
    (V := V_cle) (θ_hat := θ_hat) (θ₀ := θ_true)
    hr (by simp [θ_true])
    hΦ_deriv hθ_cons
    (fun c hc ↦ by
      simpa only [smul_neg, norm_neg] using
        linear_exact_vi_sqrt_sampleScore_isLittleOP ha hs_θ hs_lam hindep hlaw hvi c hc)
    (fun c hc ↦ by
      refine (linearSampleScore_stochastic_equicontinuity hindep hlaw hθ_cons c hc).congr
        fun n ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hdiff : (-linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
          -linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (-linearSampleScore a n (fun i ↦ y i ω) θ_true - -linearPopScore a θ₀ lam₀ θ_true) =
          -((linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
            linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (linearSampleScore a n (fun i ↦ y i ω) θ_true -
            linearPopScore a θ₀ lam₀ θ_true)) := by abel
      rw [hdiff, norm_neg])
    hclt_neg hε
  refine hbah.congr fun n ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hsymm : V_cle.symm (√(n : ℝ) • (-linearSampleScore a n (fun i ↦ y i ω) θ_true)) =
      -(linearFisherInfoInv a lam₀).toEuclideanLin
        (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) θ_true) := by
    dsimp only [V_cle]
    rw [smul_neg, map_neg, Matrix.toEuclideanCLE_symm_apply, inv_linearFisherInfo ha lam₀]
  rw [hsymm, ← sub_eq_add_neg]

/-- **Asymptotic efficiency of exact mean-field Gaussian VI means**:
`√n • ((μ_θ*, μ_λ*) - (θ₀, λ₀)) →_d N(0, I(θ₀, λ₀)⁻¹)`. -/
theorem linear_exact_vi_asymptotic_efficiency {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G : Ω' → EuclideanSpace ℝ (Fin 2)}
    (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω))
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1]) P)
    (hG : HasLaw G (multivariateGaussian 0 (linearFisherInfoInv a lam₀)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1] -
        WithLp.toLp 2 ![θ₀, lam₀]))
      atTop G (fun _ ↦ P) P' := by
  let V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (linearFisherInfoInv a lam₀)
  have hclt :=
    (tendstoInDistribution_sqrt_linearSampleScore hindep hlaw).continuous_comp V.continuous
  have hmap : (multivariateGaussian 0 (linearFisherInfo a lam₀)).map (V ∘ id) = P'.map G := by
    have hfun : (V ∘ id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun x ↦ (linearFisherInfoInv a lam₀).toEuclideanLin x + 0 := by ext x i; simp [V]
    have hcov : linearFisherInfoInv a lam₀ * linearFisherInfo a lam₀ *
        (linearFisherInfoInv a lam₀).transpose = linearFisherInfoInv a lam₀ := by
      have htr : (linearFisherInfoInv a lam₀).transpose = linearFisherInfoInv a lam₀ := by
        rw [linearFisherInfoInv_def]; ext i j
        by_cases hij : i = j <;> simp [hij, Ne.symm]
      rw [htr, ← inv_linearFisherInfo ha lam₀,
        Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr (posDef_linearFisherInfo ha lam₀).det_pos.ne'),
        Matrix.one_mul]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0
      (posDef_linearFisherInfo ha lam₀).posSemidef (linearFisherInfoInv a lam₀) 0,
      map_zero, zero_add, hcov, hG.map_eq]
  have hlim : TendstoInDistribution
      (fun (n : ℕ) ω ↦
        V (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀])))
      atTop G (fun _ ↦ P) P' := by
    refine ⟨hclt.forall_aemeasurable, hG.aemeasurable, ?_⟩
    have hpm : (⟨(multivariateGaussian 0 (linearFisherInfo a lam₀)).map (V ∘ id),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
        ⟨P'.map G, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hmap
    exact hpm ▸ hclt.tendsto
  have hbah := linear_exact_vi_bahadur_representation ha hs_θ hs_lam hindep hlaw hvi
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlim
    (fun n ↦ (((hmeas n).sub aemeasurable_const).const_smul (√(n : ℝ)))) fun ε hε ↦ ?_
  have hV_eq : ∀ x, V x = (linearFisherInfoInv a lam₀).toEuclideanLin x := fun x ↦ by
    ext i; simp [V]
  simpa only [dist_eq_norm, hV_eq] using hbah ε hε

end ExactVIBahadurProb

end ExactVIBahadur

end Papers.arxiv_2507_17697
