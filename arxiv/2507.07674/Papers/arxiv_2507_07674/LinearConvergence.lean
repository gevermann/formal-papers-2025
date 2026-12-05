module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_07674.TikhonovSystem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Non-Adaptive Tikhonov Linear Convergence (`arxiv-2507.07674`)

This module formalizes Theorem 4.1 (`\label{thm5}`) from Section 4 of Barsha Shaw and Md Abu
Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient Descent Method for
Multi-objective Optimization Problems* (`arXiv:2507.07674v1`), together with compiling
counterexamples for the statement discrepancies in Theorem 4.1:

- **Spectral contraction and linear convergence (Theorem 4.1)**: exact spectral contraction
  `norm_sub_stepsize_toEuclideanLin_le`, `norm_sub_stepsize_toEuclideanLin_le_of_le`,
  `fixedWeightStep`, `fixedWeightStep_eq_moaocfgdGradFamily`,
  `thm5_tikhonov_contraction_sq` (unconditional contraction for `0 < η < 2` with sharp spectral
  rate `max (1 - η / κ) (η - 1)`), `thm5_tikhonov_contraction_le_one` (`(1 - η / κ) ^ (2 * k)`
  and `(1 - η / κ) ^ k` when `0 < η ≤ 2 * κ / (κ + 1)`), and `thm5_tendsto_tikhonovSol`.
- **Theorem 4.1 compiling counterexamples**: `thm5_plus_sign_divergence_counterexample`,
  `thm5_large_eta_counterexample`, and `thm5_gamma_alpha_mismatch_counterexample`.

## Main declarations

- `Papers.arxiv_2507_07674.fixedWeightStep`,
  `Papers.arxiv_2507_07674.fixedWeightStep_def`,
  `Papers.arxiv_2507_07674.fixedWeightStep_eq_moaocfgdGradFamily`,
  `Papers.arxiv_2507_07674.fixedWeightStep_sub_tikhonovSol`,
  `Papers.arxiv_2507_07674.norm_sub_stepsize_toEuclideanLin_le`,
  `Papers.arxiv_2507_07674.norm_sub_stepsize_toEuclideanLin_le_of_le`,
  `Papers.arxiv_2507_07674.thm5_tikhonov_contraction_sq`,
  `Papers.arxiv_2507_07674.thm5_tikhonov_contraction_le_one`,
  `Papers.arxiv_2507_07674.thm5_tendsto_tikhonovSol`.
- `Papers.arxiv_2507_07674.thm5_plus_sign_divergence_counterexample`,
  `Papers.arxiv_2507_07674.thm5_large_eta_counterexample`,
  `Papers.arxiv_2507_07674.thm5_gamma_alpha_mismatch_counterexample`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 4,
Theorem 4.1, `\label{thm5}`, lines 270–378):

- Fixed-multiplier update, spectral contraction, and linear convergence:
  `fixedWeightStep`, `fixedWeightStep_eq_moaocfgdGradFamily`,
  `norm_sub_stepsize_toEuclideanLin_le`, `norm_sub_stepsize_toEuclideanLin_le_of_le`,
  `thm5_tikhonov_contraction_sq`, `thm5_tikhonov_contraction_le_one`,
  `thm5_tendsto_tikhonovSol`.
- Compiling counterexamples for Theorem 4.1:
  `thm5_plus_sign_divergence_counterexample`, `thm5_large_eta_counterexample`,
  `thm5_gamma_alpha_mismatch_counterexample`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Filter Matrix Topology
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Private algebraic helpers -/

section Helpers

private lemma toEuclideanLin_mul {d k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m]
    (A : Matrix d k ℝ) (B : Matrix k m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma norm_toEuclideanLin_le_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

end Helpers

/-! ### Section 4.3: Spectral contraction and Theorem 4.1 (`\label{thm5}`) -/

section Theorem41

section FixedStep

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- Fixed-multiplier smoothed Caputo gradient descent update step for `quadMopObj A b c₀`. -/
noncomputable def fixedWeightStep (A : ι → Matrix d d ℝ)
    (b : ι → EuclideanSpace ℝ d) (lam : ι → ℝ) (γ : ℝ) (c : EuclideanSpace ℝ d)
    (η σmax : ℝ) (x : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  x - (η / σmax) • ∑ j, lam j • ((A j).toEuclideanLin x + b j +
    γ • (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c))

/-- Definitional equality for `fixedWeightStep`. -/
theorem fixedWeightStep_def (A : ι → Matrix d d ℝ)
    (b : ι → EuclideanSpace ℝ d) (lam : ι → ℝ) (γ : ℝ) (c : EuclideanSpace ℝ d)
    (η σmax : ℝ) (x : EuclideanSpace ℝ d) :
    fixedWeightStep A b lam γ c η σmax x =
      x - (η / σmax) • ∑ j, lam j • ((A j).toEuclideanLin x + b j +
        γ • (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c)) := rfl

/-- Identification of `fixedWeightStep` with the smoothed Caputo gradient family update whenever
`γ = tikhonovWeight α β`, `α ∈ (0, 1)`, and `∀ i, x i ≠ c i`. -/
theorem fixedWeightStep_eq_moaocfgdGradFamily {A : ι → Matrix d d ℝ}
    (hA : ∀ j, (A j).IsSymm) (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) (lam : ι → ℝ)
    {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {c x : EuclideanSpace ℝ d} (hx : ∀ i, x i ≠ c i)
    (η σmax : ℝ) :
    fixedWeightStep A b lam (tikhonovWeight α β) c η σmax x =
      x - (η / σmax) • ∑ j, lam j • moaocfgdGradFamily α β c (quadMopObj A b c₀) x j := by
  rw [fixedWeightStep_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [moaocfgdGradFamily_quadMopObj hA b c₀ hα hx j]

/-- Error-vector recursion for `fixedWeightStep` around `tikhonovSol`. -/
theorem fixedWeightStep_sub_tikhonovSol {A : ι → Matrix d d ℝ}
    (b : ι → EuclideanSpace ℝ d) {lam : ι → ℝ} {γ : ℝ}
    (hT : (weightedTikhonovMatrix A lam γ).PosDef) (c : EuclideanSpace ℝ d)
    (η σmax : ℝ) (x : EuclideanSpace ℝ d) :
    fixedWeightStep A b lam γ c η σmax x - tikhonovSol A b lam γ c =
      (x - tikhonovSol A b lam γ c) -
        (η / σmax) • (weightedTikhonovMatrix A lam γ).toEuclideanLin
          (x - tikhonovSol A b lam γ c) := by
  rw [fixedWeightStep_def, weightedTikhonovMatrix_toEuclideanLin_sub_tikhonovSol hT b c x]
  abel

end FixedStep

section Contraction

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- **Symmetric positive-definite gradient-step spectral contraction**: for `M.PosDef`,
`σmax = M.maxEigenvalue`, `κ = matrixCond M hM`, and `η ∈ (0, 2)`,
`‖v - (η / σmax) • M v‖ ≤ max (1 - η / κ) (η - 1) * ‖v‖` with factor in `[0, 1)`. -/
theorem norm_sub_stepsize_toEuclideanLin_le {M : Matrix d d ℝ} (hM : M.PosDef)
    {η : ℝ} (hη₀ : 0 < η) (hη₂ : η < 2) (v : EuclideanSpace ℝ d) :
    let σmax := hM.isHermitian.maxEigenvalue
    let κ := matrixCond M hM
    ‖v - (η / σmax) • M.toEuclideanLin v‖ ≤ max (1 - η / κ) (η - 1) * ‖v‖ ∧
      0 ≤ max (1 - η / κ) (η - 1) ∧ max (1 - η / κ) (η - 1) < 1 := by
  intro σmax κ
  have hσmin_pos : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  have hσmin_le : hM.isHermitian.minEigenvalue ≤ σmax :=
    hM.isHermitian.minEigenvalue_le_maxEigenvalue
  have hσmax_pos : 0 < σmax := hσmin_pos.trans_le hσmin_le
  have hκ_ge : 1 ≤ κ := matrixCond_ge_one M hM
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge
  let ρ : ℝ := max (1 - η / κ) (η - 1)
  have hρ_lt : ρ < 1 := by
    refine max_lt ?_ (by linarith)
    linarith [div_pos hη₀ hκ_pos]
  have hηdiv_le : η / κ ≤ η := div_le_self hη₀.le hκ_ge
  have hρ_nn : 0 ≤ ρ := by
    by_cases h1 : η ≤ 1
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  let N : Matrix d d ℝ := (1 : Matrix d d ℝ) - (η / σmax) • M
  have hN : N.IsHermitian :=
    Matrix.isHermitian_one.sub (hM.isHermitian.smul (isSelfAdjoint_iff.mpr rfl))
  have heig_bound : ∀ i : d, |hN.eigenvalues i| ≤ ρ := by
    intro i
    let u : EuclideanSpace ℝ d := hN.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hN.eigenvectorBasis.norm_eq_one i
    have heig_eq : hN.eigenvalues i = ⟪u, N.toEuclideanLin u⟫ := by
      have hv := hN.eigenvalues_eq i
      rw [RCLike.re_to_real, star_trivial] at hv
      rw [hv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have hNu : N.toEuclideanLin u = u - (η / σmax) • M.toEuclideanLin u := by
      simp only [N, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hquad : ⟪u, N.toEuclideanLin u⟫ = 1 - (η / σmax) * ⟪u, M.toEuclideanLin u⟫ := by
      rw [hNu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
        one_pow]
    have hlow := hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner u
    have hupp := hM.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq u
    simp only [RCLike.re_to_real, hu_norm, one_pow, mul_one] at hlow hupp
    have hησ_nn : 0 ≤ η / σmax := div_nonneg hη₀.le hσmax_pos.le
    have hdiv_upp : (η / σmax) * ⟪u, M.toEuclideanLin u⟫ ≤ η := by
      calc (η / σmax) * ⟪u, M.toEuclideanLin u⟫ ≤ (η / σmax) * σmax :=
            mul_le_mul_of_nonneg_left hupp hησ_nn
        _ = η := div_mul_cancel₀ η hσmax_pos.ne'
    have hdiv_low : η / κ ≤ (η / σmax) * ⟪u, M.toEuclideanLin u⟫ := by
      have hκ_eq : η / κ = (η / σmax) * hM.isHermitian.minEigenvalue := by
        dsimp only [κ, σmax, matrixCond_def]
        field_simp [hσmax_pos.ne', hσmin_pos.ne']
      rw [hκ_eq]
      exact mul_le_mul_of_nonneg_left hlow hησ_nn
    rw [heig_eq, hquad, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_right (1 - η / κ) (η - 1)]
    · linarith [le_max_left (1 - η / κ) (η - 1)]
  have hN_norm : ‖N‖ ≤ ρ := by
    rw [hN.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    obtain ⟨i, hi⟩ := hN.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨j, hj⟩ := hN.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact max_le (hi ▸ heig_bound i) (hj ▸ heig_bound j)
  have hvec : v - (η / σmax) • M.toEuclideanLin v = N.toEuclideanLin v := by
    simp only [N, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  refine ⟨?_, hρ_nn, hρ_lt⟩
  rw [hvec]
  exact (norm_toEuclideanLin_le_opNorm N v).trans
    (mul_le_mul_of_nonneg_right hN_norm (norm_nonneg v))

/-- Tight contraction factor `1 - η / κ` when `0 < η ≤ 2 * κ / (κ + 1)` (in particular `η ≤ 1`). -/
theorem norm_sub_stepsize_toEuclideanLin_le_of_le {M : Matrix d d ℝ} (hM : M.PosDef)
    {η : ℝ} (hη₀ : 0 < η) (hη_le : η ≤ 2 * matrixCond M hM / (matrixCond M hM + 1))
    (v : EuclideanSpace ℝ d) :
    ‖v - (η / hM.isHermitian.maxEigenvalue) • M.toEuclideanLin v‖ ≤
      (1 - η / matrixCond M hM) * ‖v‖ := by
  have hκ : 0 < matrixCond M hM := matrixCond_pos M hM
  have hη₂ : η < 2 := by
    have hlt : 2 * matrixCond M hM / (matrixCond M hM + 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    exact hη_le.trans_lt hlt
  have hmax : max (1 - η / matrixCond M hM) (η - 1) = 1 - η / matrixCond M hM := by
    refine max_eq_left ?_
    have hmul : η * (matrixCond M hM + 1) ≤ 2 * matrixCond M hM :=
      (le_div_iff₀ (by linarith)).mp hη_le
    have hsum : η + η / matrixCond M hM ≤ 2 := by
      rw [show η + η / matrixCond M hM = η * (matrixCond M hM + 1) / matrixCond M hM by
        field_simp [hκ.ne'], div_le_iff₀ hκ]
      linarith
    linarith
  simpa only [hmax] using (norm_sub_stepsize_toEuclideanLin_le hM hη₀ hη₂ v).1

/-- **Fixed-weight spectral contraction (general `0 < η < 2`)**: the `k`-th iterate of
`fixedWeightStep` with step length `η / σmax` satisfies
`‖x^k - x*_{Tik}‖ ^ 2 ≤ (max (1 - η / κ) (η - 1)) ^ (2 * k) * ‖x^0 - x*_{Tik}‖ ^ 2`. -/
theorem thm5_tikhonov_contraction_sq [Fintype ι] {A : ι → Matrix d d ℝ}
    (b : ι → EuclideanSpace ℝ d) {lam : ι → ℝ} {γ : ℝ}
    (hT : (weightedTikhonovMatrix A lam γ).PosDef) (c : EuclideanSpace ℝ d)
    {η : ℝ} (hη₀ : 0 < η) (hη₂ : η < 2) (x₀ : EuclideanSpace ℝ d) (k : ℕ) :
    let σmax := hT.isHermitian.maxEigenvalue
    let κ := matrixCond (weightedTikhonovMatrix A lam γ) hT
    ‖(fixedWeightStep A b lam γ c η σmax)^[k] x₀ - tikhonovSol A b lam γ c‖ ^ 2 ≤
      (max (1 - η / κ) (η - 1)) ^ (2 * k) * ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2 := by
  intro σmax κ
  let ρ : ℝ := max (1 - η / κ) (η - 1)
  have hnorm : ∀ m : ℕ,
      ‖(fixedWeightStep A b lam γ c η σmax)^[m] x₀ - tikhonovSol A b lam γ c‖ ≤
        ρ ^ m * ‖x₀ - tikhonovSol A b lam γ c‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', fixedWeightStep_sub_tikhonovSol b hT c η σmax]
      have hstep := norm_sub_stepsize_toEuclideanLin_le hT hη₀ hη₂
        ((fixedWeightStep A b lam γ c η σmax)^[m] x₀ - tikhonovSol A b lam γ c)
      calc ‖((fixedWeightStep A b lam γ c η σmax)^[m] x₀ - tikhonovSol A b lam γ c) -
              (η / σmax) • (weightedTikhonovMatrix A lam γ).toEuclideanLin
                ((fixedWeightStep A b lam γ c η σmax)^[m] x₀ - tikhonovSol A b lam γ c)‖
          ≤ ρ * ‖(fixedWeightStep A b lam γ c η σmax)^[m] x₀ - tikhonovSol A b lam γ c‖ :=
            hstep.1
        _ ≤ ρ * (ρ ^ m * ‖x₀ - tikhonovSol A b lam γ c‖) :=
            mul_le_mul_of_nonneg_left ih hstep.2.1
        _ = ρ ^ (m + 1) * ‖x₀ - tikhonovSol A b lam γ c‖ := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm k) 2
  simpa only [mul_pow, ← pow_mul, mul_comm k 2] using hsq

/-- **Fixed-weight linear contraction `(1 - η / κ)`**: when `0 < η ≤ 2 * κ / (κ + 1)`
(in particular for `0 < η ≤ 1`),
`‖x^k - x*_{Tik}‖ ^ 2 ≤ (1 - η / κ) ^ (2 * k) * ‖x^0 - x*_{Tik}‖ ^ 2 ≤
(1 - η / κ) ^ k * ‖x^0 - x*_{Tik}‖ ^ 2`. -/
theorem thm5_tikhonov_contraction_le_one [Fintype ι] {A : ι → Matrix d d ℝ}
    (b : ι → EuclideanSpace ℝ d) {lam : ι → ℝ} {γ : ℝ}
    (hT : (weightedTikhonovMatrix A lam γ).PosDef) (c : EuclideanSpace ℝ d)
    {η : ℝ} (hη₀ : 0 < η)
    (hη_le : η ≤ 2 * matrixCond (weightedTikhonovMatrix A lam γ) hT /
      (matrixCond (weightedTikhonovMatrix A lam γ) hT + 1))
    (x₀ : EuclideanSpace ℝ d) (k : ℕ) :
    let σmax := hT.isHermitian.maxEigenvalue
    let κ := matrixCond (weightedTikhonovMatrix A lam γ) hT
    ‖(fixedWeightStep A b lam γ c η σmax)^[k] x₀ - tikhonovSol A b lam γ c‖ ^ 2 ≤
        (1 - η / κ) ^ (2 * k) * ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2 ∧
      ‖(fixedWeightStep A b lam γ c η σmax)^[k] x₀ - tikhonovSol A b lam γ c‖ ^ 2 ≤
        (1 - η / κ) ^ k * ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2 := by
  intro σmax κ
  have hκ_pos : 0 < κ := matrixCond_pos _ hT
  have hη₂ : η < 2 := by
    have hlt : 2 * κ / (κ + 1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact hη_le.trans_lt hlt
  have hstep_max : max (1 - η / κ) (η - 1) = 1 - η / κ := by
    refine max_eq_left ?_
    have hmul : η * (κ + 1) ≤ 2 * κ := (le_div_iff₀ (by linarith)).mp hη_le
    have hsum : η + η / κ ≤ 2 := by
      have hdiv : η + η / κ = η * (κ + 1) / κ := by
        rw [mul_add, mul_one, add_div, mul_div_cancel_right₀ _ hκ_pos.ne']
      rw [hdiv, div_le_iff₀ hκ_pos]
      linarith
    linarith
  have hmain := thm5_tikhonov_contraction_sq b hT c hη₀ hη₂ x₀ k
  dsimp only at hmain
  rw [hstep_max] at hmain
  have hbase_nn : 0 ≤ 1 - η / κ := by
    rw [← hstep_max]
    exact (norm_sub_stepsize_toEuclideanLin_le hT hη₀ hη₂ 0).2.1
  have hbase_le : 1 - η / κ ≤ 1 := by
    linarith [div_pos hη₀ hκ_pos]
  have hpow_le : (1 - η / κ) ^ (2 * k) ≤ (1 - η / κ) ^ k :=
    pow_le_pow_of_le_one hbase_nn hbase_le (by omega)
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _))⟩

/-- **Linear convergence limit for fixed Tikhonov regularization**: for every `η ∈ (0, 2)`,
the iterates of `fixedWeightStep` converge to `tikhonovSol A b lam γ c`. -/
theorem thm5_tendsto_tikhonovSol [Fintype ι] {A : ι → Matrix d d ℝ}
    (b : ι → EuclideanSpace ℝ d) {lam : ι → ℝ} {γ : ℝ}
    (hT : (weightedTikhonovMatrix A lam γ).PosDef) (c : EuclideanSpace ℝ d)
    {η : ℝ} (hη₀ : 0 < η) (hη₂ : η < 2) (x₀ : EuclideanSpace ℝ d) :
    Tendsto (fun k ↦ (fixedWeightStep A b lam γ c η hT.isHermitian.maxEigenvalue)^[k] x₀)
      atTop (𝓝 (tikhonovSol A b lam γ c)) := by
  let σmax := hT.isHermitian.maxEigenvalue
  let κ := matrixCond (weightedTikhonovMatrix A lam γ) hT
  let ρ : ℝ := max (1 - η / κ) (η - 1)
  have hρ_spec := norm_sub_stepsize_toEuclideanLin_le hT hη₀ hη₂ 0
  have hpow : Tendsto (fun k : ℕ ↦ (ρ ^ 2) ^ k * ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2)
      atTop (𝓝 (0 * ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2)) := by
    refine Tendsto.mul_const _ (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ?_)
    nlinarith [hρ_spec.2.1, hρ_spec.2.2]
  rw [zero_mul] at hpow
  have hsq : Tendsto (fun k ↦
      ‖(fixedWeightStep A b lam γ c η σmax)^[k] x₀ - tikhonovSol A b lam γ c‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ sq_nonneg _) (fun k ↦ by
        simpa only [pow_mul] using thm5_tikhonov_contraction_sq b hT c hη₀ hη₂ x₀ k)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hsqrt

end Contraction

end Theorem41

/-! ### Theorem 4.1 Compiling Counterexamples -/

section Theorem41Counterexamples

/-- **Counterexample to the `+`-sign ascent update and `(1 + η / κ) ^ k` growth factor**:
on `ℝ¹` with `A = I₁`, `b = 0`, `c = 0`, `α = 1 / 2`, `β = 1 / 3` (`tikhonovWeight = 0`),
`η = 1 ∈ (0, 2)`, and `x₀ = 1`, one has `κ = 1`, `x*_{Tik} = 0`, and:
- The `+`-sign update `x₁ = x₀ + η * ∇f(x₀) = 2` increases squared distance `4 > 1`, whereas
  the actual descent update `fixedWeightStep` gives `x₁ = 0 = x*_{Tik}` with
  `‖x₁ - x*_{Tik}‖ ^ 2 = 0 ≤ (1 - 1 / 1) ^ 2 * 1`;
- Meanwhile `(1 + η / κ) ^ 1 = 2 > 1` grows without bound as `k → ∞`. -/
theorem thm5_plus_sign_divergence_counterexample :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let γ : ℝ := tikhonovWeight (1 / 2) (1 / 3)
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ∃ hT : (weightedTikhonovMatrix A lam γ).PosDef,
      matrixCond (weightedTikhonovMatrix A lam γ) hT = 1 ∧
      tikhonovSol A b lam γ c = 0 ∧
      ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2 = 1 ∧
      ‖fixedWeightStep A b lam γ c 1 hT.isHermitian.maxEigenvalue x₀ -
        tikhonovSol A b lam γ c‖ ^ 2 = 0 ∧
      (1 : ℝ) < (1 + 1 / matrixCond (weightedTikhonovMatrix A lam γ) hT) ^ (1 : ℕ) ∧
      ‖x₀‖ ^ 2 < ‖x₀ + (1 / hT.isHermitian.maxEigenvalue) •
        ((weightedTikhonovMatrix A lam γ).toEuclideanLin (x₀ - tikhonovSol A b lam γ c))‖ ^ 2 := by
  intro A b lam γ c x₀
  have hγ : γ = 0 := tikhonovWeight_one_half_one_third
  have hmat : weightedTikhonovMatrix A lam γ = 1 := by
    rw [weightedTikhonovMatrix_def, Finset.univ_unique, Finset.sum_singleton, hγ, zero_smul,
      add_zero, one_smul]
  have hT : (weightedTikhonovMatrix A lam γ).PosDef := by
    rw [hmat]; exact Matrix.PosDef.one
  have hmin : hT.isHermitian.minEigenvalue = 1 := by
    rw [hT.isHermitian.minEigenvalue_congr hmat Matrix.isHermitian_one,
      Matrix.IsHermitian.minEigenvalue_one]
  have hmax : hT.isHermitian.maxEigenvalue = 1 := by
    rw [maxEigenvalue_congr hmat hT.isHermitian Matrix.isHermitian_one,
      Matrix.IsHermitian.maxEigenvalue_one]
  have hcond : matrixCond (weightedTikhonovMatrix A lam γ) hT = 1 := by
    rw [matrixCond_def, hmax, hmin, div_one]
  have hsol : tikhonovSol A b lam γ c = 0 := by
    rw [tikhonovSol_def]
    simp [b, c, Matrix.toEuclideanLin]
  have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_one]
    simp [x₀]
  have hstep : fixedWeightStep A b lam γ c 1 hT.isHermitian.maxEigenvalue x₀ = 0 := by
    rw [fixedWeightStep_def, hmax, div_one, one_smul, Finset.univ_unique, Finset.sum_singleton,
      one_smul, hγ, zero_smul, add_zero]
    simp only [b, add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      sub_self, A, Fin.default_eq_zero]
  refine ⟨hT, hcond, hsol, ?_, ?_, ?_, ?_⟩
  · rw [hsol, sub_zero, hx₀_norm]
  · rw [hstep, hsol, sub_zero, norm_zero]; norm_num
  · rw [hcond]; norm_num
  · rw [hsol, sub_zero, hmax, div_one, one_smul, hmat, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, ← two_smul ℝ x₀, norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow, hx₀_norm]
    norm_num

/-- **Counterexample to `(1 - η / κ) ^ k` for `η ∈ (2κ / (κ + 1), 2)`**:
on `ℝ²` with `A = diag(1, 10)`, `κ = 10`, `σmax = 10`, `η = 39 / 20 ∈ (0, 2)` (exceeding
`20 / 11`), `x₀ = (0, 1)`, and `k = 1`, one has `‖x₁ - x*‖ ^ 2 = 361 / 400 > 161 / 200 =
(1 - η / κ) ^ 1 * ‖x₀ - x*‖ ^ 2`. -/
theorem thm5_large_eta_counterexample :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 10]
    let b : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let γ : ℝ := 0
    let c : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let η : ℝ := 39 / 20
    ∃ hT : (weightedTikhonovMatrix A lam γ).PosDef,
      0 < η ∧ η < 2 ∧
      matrixCond (weightedTikhonovMatrix A lam γ) hT = 10 ∧
      tikhonovSol A b lam γ c = 0 ∧
      (1 - η / matrixCond (weightedTikhonovMatrix A lam γ) hT) ^ (1 : ℕ) *
        ‖x₀ - tikhonovSol A b lam γ c‖ ^ 2 <
        ‖fixedWeightStep A b lam γ c η hT.isHermitian.maxEigenvalue x₀ -
          tikhonovSol A b lam γ c‖ ^ 2 := by
  intro A b lam γ c x₀ η
  have hmat : weightedTikhonovMatrix A lam γ = Matrix.diagonal ![1, 10] := by
    rw [weightedTikhonovMatrix_def, Finset.univ_unique, Finset.sum_singleton, zero_smul,
      add_zero, one_smul]
  have hT : (weightedTikhonovMatrix A lam γ).PosDef := by
    rw [hmat, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hD : (Matrix.diagonal ![(1 : ℝ), 10]).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
  have htr : (Matrix.diagonal ![(1 : ℝ), 10]).trace = 11 := by
    simp [Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hdet : (Matrix.diagonal ![(1 : ℝ), 10]).det = 10 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  have hmin : hT.isHermitian.minEigenvalue = 1 := by
    rw [hT.isHermitian.minEigenvalue_congr hmat hD,
      Matrix.minEigenvalue_fin_two_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hD), htr, hdet]
    have h81 : (11 : ℝ) ^ 2 - 4 * 10 = 9 ^ 2 := by norm_num
    rw [h81, Real.sqrt_sq (by norm_num)]
    norm_num
  have hmax : hT.isHermitian.maxEigenvalue = 10 := by
    rw [maxEigenvalue_congr hmat hT.isHermitian hD,
      Matrix.maxEigenvalue_fin_two_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hD), htr, hdet]
    have h81 : (11 : ℝ) ^ 2 - 4 * 10 = 9 ^ 2 := by norm_num
    rw [h81, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcond : matrixCond (weightedTikhonovMatrix A lam γ) hT = 10 := by
    rw [matrixCond_def, hmax, hmin, div_one]
  have hsol : tikhonovSol A b lam γ c = 0 := by
    rw [tikhonovSol_def]
    simp [b, c, Matrix.toEuclideanLin]
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two]
    simp [x₀]
  have hstep : fixedWeightStep A b lam γ c η hT.isHermitian.maxEigenvalue x₀ =
      WithLp.toLp 2 ![0, -19 / 20] := by
    rw [fixedWeightStep_def, hmax, Finset.univ_unique, Finset.sum_singleton, one_smul, zero_smul,
      add_zero]
    ext i
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    fin_cases i
    · simp [A, b, x₀, η, Matrix.mulVec_diagonal]
    · simp [A, b, x₀, η, Matrix.mulVec_diagonal]
      norm_num
  have hstep_sq : ‖WithLp.toLp 2 ![0, (-19 / 20 : ℝ)]‖ ^ 2 = 361 / 400 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two]
    simp
    norm_num
  refine ⟨hT, by norm_num, by norm_num, hcond, hsol, ?_⟩
  rw [hcond, hsol, sub_zero, sub_zero, hx₀_sq, hstep, hstep_sq]
  norm_num

/-- **Counterexample to `γ_α = (1 - α) / (2 - α)` as the smoothed stationary weight**:
on `ℝ¹` with `W = [[1]]`, `y = [1]` (`x* = 1`), `c = 0`, `α = 1 / 2`, `β = 1`, the actual
smoothed Caputo gradient `smoothedCaputoGrad` vanishes at `x = 3 / 5` (where `γ_{α,β} = 2 / 3`),
not at the `γ_α = 1 / 3` solution `3 / 4`. -/
theorem thm5_gamma_alpha_mismatch_counterexample :
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ W j * (W j)ᵀ
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun j ↦ -((W j).toEuclideanLin (y j))
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let c : EuclideanSpace ℝ (Fin 1) := 0
    smoothedCaputoGrad (1 / 2) 1 c (fun z ↦ leastSquaresObj W y z 0)
        (tikhonovSol A b lam (tikhonovWeight (1 / 2) 1) c) = 0 ∧
      smoothedCaputoGrad (1 / 2) 1 c (fun z ↦ leastSquaresObj W y z 0)
        (tikhonovSol A b lam ((1 - (1 / 2 : ℝ)) / (2 - (1 / 2 : ℝ))) c) ≠ 0 := by
  intro W y A b lam c
  have hfun : (fun z ↦ leastSquaresObj W y z 0) =
      fun z ↦ quadMopObj A b (fun l ↦ (1 / 2 : ℝ) * ‖y l‖ ^ 2) z 0 := by
    ext z
    exact leastSquaresObj_eq_quadMopObj W y z 0
  have hA : ∀ j : Fin 1, (A j).IsSymm := fun _ ↦ by
    simp only [A, W, Matrix.transpose_one, Matrix.mul_one, Matrix.isSymm_one]
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsol_eval : ∀ γ : ℝ, 0 ≤ γ →
      tikhonovSol A b lam γ c = WithLp.toLp 2 ![1 / (1 + γ)] := by
    intro γ hγ
    have hmat : weightedTikhonovMatrix A lam γ = Matrix.diagonal ![1 + γ] := by
      rw [weightedTikhonovMatrix_def, Finset.univ_unique, Finset.sum_singleton, one_smul]
      ext i j; fin_cases i; fin_cases j
      simp [A, W]
    have hinv : (weightedTikhonovMatrix A lam γ)⁻¹ = Matrix.diagonal ![(1 + γ)⁻¹] := by
      rw [hmat]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [mul_inv_cancel₀ (by linarith : (1 + γ) ≠ 0)]
    rw [tikhonovSol_def, hinv]
    dsimp only [c]
    ext i; fin_cases i
    rw [PiLp.sub_apply, PiLp.zero_apply, zero_sub, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp [b, W, y, lam, Matrix.mulVec_diagonal]
  have h1 : tikhonovSol A b lam (tikhonovWeight (1 / 2) 1) c =
      WithLp.toLp 2 ![(3 / 5 : ℝ)] := by
    rw [hsol_eval _ (tikhonovWeight_nonneg (by norm_num)),
      tikhonovWeight_def]
    ext i; fin_cases i; simp; norm_num
  have h2 : tikhonovSol A b lam ((1 - (1 / 2 : ℝ)) / (2 - (1 / 2 : ℝ))) c =
      WithLp.toLp 2 ![(3 / 4 : ℝ)] := by
    rw [hsol_eval _ (by norm_num)]
    ext i; fin_cases i; simp; norm_num
  have hx1 : ∀ i : Fin 1, (WithLp.toLp 2 ![(3 / 5 : ℝ)] : EuclideanSpace ℝ (Fin 1)) i ≠ c i := by
    intro i; fin_cases i; simp [c]
  have hx2 : ∀ i : Fin 1, (WithLp.toLp 2 ![(3 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 1)) i ≠ c i := by
    intro i; fin_cases i; simp [c]
  rw [hfun, h1, h2]
  constructor
  · rw [smoothedCaputoGrad_quadMopObj hA b _ hα hx1 0]
    ext i; fin_cases i
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      tikhonovWeight_def]
    simp [A, b, W, y, c, Matrix.toEuclideanLin]
    norm_num
  · intro h0
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    rw [smoothedCaputoGrad_quadMopObj hA b _ hα hx2 0] at hc0
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      tikhonovWeight_def] at hc0
    simp [A, b, W, y, c, Matrix.toEuclideanLin] at hc0
    norm_num at hc0

end Theorem41Counterexamples

end Papers.arxiv_2507_07674
