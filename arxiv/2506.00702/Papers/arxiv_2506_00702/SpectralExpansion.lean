module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Dione, "Stabilization of the
   Gradient Method for Solving Linear Algebraic Systems -- A Method Related to the Normal
   Equation", arXiv:2506.00702 (v1), https://arxiv.org/abs/2506.00702. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_00702/README.md.
-/

public import Papers.arxiv_2506_00702.StabilizedGradient

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral and Singular Value Expansion of the Stabilized Gradient Iterate

This module formalizes Section 2.2 (`Main_File.tex`, lines 170–240) and Remark 2
of Ibrahima Dione, *Stabilization of the Gradient Method for Solving Linear Algebraic Systems —
A Method Related to the Normal Equation* (`arXiv:2506.00702v1`), under standard Lean axioms on
canonical finite-dimensional Euclidean carriers (`EuclideanSpace ℝ (Fin n)` and
`Matrix (Fin n) (Fin n) ℝ`).

## Main declarations

- **Power-sum expansion, column vectors & filter factors**:
  `Papers.arxiv_2506_00702.stabGradIter_const_zero_eq_sum`,
  `Papers.arxiv_2506_00702.colVec`, `Papers.arxiv_2506_00702.filterGeomSum`,
  `Papers.arxiv_2506_00702.filterGeomSum_eq_div`,
  `Papers.arxiv_2506_00702.filterFactor`,
  `Papers.arxiv_2506_00702.filterFactor_eq_mul_div`,
  `Papers.arxiv_2506_00702.filterFactor_eq_one_sub_pow`,
  `Papers.arxiv_2506_00702.tendsto_filterFactor_atTop`,
  `Papers.arxiv_2506_00702.filterFactor_mem_Ioo_zero_one`,
  `Papers.arxiv_2506_00702.filterFactor_strictMono_gamma`,
  `Papers.arxiv_2506_00702.filterFactor_strictMono_k`.
- **Orthogonal diagonalization & filtered spectral expansion**:
  `Papers.arxiv_2506_00702.exists_orthogonal_diagonal_pos_eq_iff_posDef`,
  `Papers.arxiv_2506_00702.transpose_mul_self_of_orthogonal_diagonal`,
  `Papers.arxiv_2506_00702.inv_stabPrecond_mul_stabRem_of_orthogonal_diagonal`,
  `Papers.arxiv_2506_00702.inv_stabPrecond_stabRhs_of_orthogonal_diagonal`,
  `Papers.arxiv_2506_00702.stabGradIter_const_zero_eq_bgay_of_orthogonal_diagonal`,
  `Papers.arxiv_2506_00702.stabGradIter_const_zero_eq_filterFactor_sum`,
  `Papers.arxiv_2506_00702.exactSol_eq_orthogonal_diagonal_sum`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_const_zero_atTop`.
- **Nonsymmetric SVD counterexample & general nonsingular `FullSVD` repair**:
  `Papers.arxiv_2506_00702.rotMat2`,
  `Papers.arxiv_2506_00702.filtered_svd_nonsymmetric_counterexample`,
  `Papers.arxiv_2506_00702.fullSVD_singularValues_pos_of_isUnit`,
  `Papers.arxiv_2506_00702.exactSol_eq_fullSVD_sum`,
  `Papers.arxiv_2506_00702.stabGradIter_one_eq_fullSVD_sum`.
- **Noisy-data perturbation & $1/\sigma_i$ amplification**:
  `Papers.arxiv_2506_00702.stabGradIter_const_zero_add_rhs`,
  `Papers.arxiv_2506_00702.norm_sq_sum_smul_colVec_of_mem_orthogonalGroup`,
  `Papers.arxiv_2506_00702.norm_sq_stabGradIter_noise_of_orthogonal_diagonal`,
  `Papers.arxiv_2506_00702.norm_sq_exactSol_noise_fullSVD`,
  `Papers.arxiv_2506_00702.norm_exactSol_noise_along_leftSingularVector`.

## Source correspondence

Corresponds to `Main_File.tex` (`arXiv:2506.00702v1`),
lines 170–240:
- Section 2.2, `\eqref{Iter3}`–`\eqref{SVD1}` and Remark 2 (`\label{RMK1}`, bullet 1):
  power-sum expansion, orthogonal diagonalization characterization, filter factors, asymptotic
  limit $\gamma \to \infty$, and recovery of the exact naive solution.
- Section 2.2, lines 206 & 222: strict monotonicity of the filter factors
  $\phi_{(\gamma, \sigma)}^{[k]} \in (0, 1)$ in both $\gamma$ and $k$ for $0 \le \alpha \sigma < 1$.
- Section 2.2, Remark 2 (`\label{RMK1}`, bullet 2, line 218): linear propagation of right-hand-side
  noise $\delta$, Parseval identity in orthogonal column bases, filtered noise norm for
  orthogonally diagonalizable systems, and $1/\sigma_i$ amplification along left singular vectors.
- Section 2.2, `\eqref{Decom1}`–`\eqref{SVD1}` nonsymmetric counterexample and general `FullSVD`
  repair: `rotMat2`, `filtered_svd_nonsymmetric_counterexample`, `exactSol_eq_fullSVD_sum`, and
  `stabGradIter_one_eq_fullSVD_sum`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2506_00702

private lemma toEuclideanLin_mul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  change (M * N) *ᵥ v.ofLp = M *ᵥ (N *ᵥ v.ofLp)
  rw [Matrix.mulVec_mulVec]

/-! ### 1. Filtered Spectral / SVD Expansion
(`\eqref{Iter3}`–`\eqref{SVD1}`, Remark 2 `\label{RMK1}`) -/

/-- Operator power-sum expansion $x_\gamma^{[k]} = \sum_{\ell=0}^{k-1} (M_\gamma^{-1} N)^\ell
M_\gamma^{-1} c_{(\gamma, \alpha)}$ for constant stepsize $\alpha$ and $x_\gamma^{[0]} = 0$. -/
theorem stabGradIter_const_zero_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (k : ℕ) :
    stabGradIter A b (fun _ ↦ α) γ 0 k =
      ∑ ℓ ∈ Finset.range k,
        (((stabPrecond A γ)⁻¹ * stabRem A α) ^ ℓ * (stabPrecond A γ)⁻¹).toEuclideanLin
          (stabRhs A b α γ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stabGradIter_succ, ih, stabGradStep_def, Finset.sum_range_succ', pow_zero, Matrix.one_mul,
      map_add, map_sum, map_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_) rfl
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← pow_succ']

/-- The $i$-th column vector of $V \in \mathbb{R}^{n \times n}$ in `EuclideanSpace ℝ (Fin n)`. -/
def colVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ V j i)

/-- Definitional expansion of `colVec`. -/
theorem colVec_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    colVec V i = WithLp.toLp 2 (fun j ↦ V j i) := by rfl

/-- Underlying coordinate function of `colVec`. -/
@[simp, grind =]
theorem ofLp_colVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (colVec V i).ofLp = fun j ↦ V j i := by rfl

/-- Coordinatewise entry of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (colVec V i).ofLp j = V j i := by rfl

/-- Euclidean inner product $\langle v_i, b\rangle = (V^T b)_i$ of column $i$ of $V$ with $b$. -/
@[simp, grind =]
theorem inner_colVec_left {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (b : EuclideanSpace ℝ (Fin n)) : ⟪colVec V i, b⟫_ℝ = (Vᵀ *ᵥ b.ofLp) i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Symmetric inner product $\langle b, v_i\rangle = (V^T b)_i$. -/
@[simp, grind =]
theorem inner_colVec_right {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ⟪b, colVec V i⟫_ℝ = (Vᵀ *ᵥ b.ofLp) i := by
  rw [real_inner_comm, inner_colVec_left]

private lemma toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    (W * Matrix.diagonal d * Uᵀ).toEuclideanLin b =
      ∑ i : Fin n, (d i * ⟪colVec U i, b⟫_ℝ) • colVec W i := by
  apply WithLp.ofLp_injective 2
  ext j
  change ((W * Matrix.diagonal d * Uᵀ) *ᵥ b.ofLp) j = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    colVec_apply, inner_colVec_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Partial geometric sum $\varphi_{(\gamma, \sigma)}^{[k]} = \sum_{\ell=0}^{k-1}
\left(\frac{1 - \alpha \sigma}{1 + \gamma \sigma^2}\right)^\ell$. -/
noncomputable def filterGeomSum (α γ σ : ℝ) (k : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range k, ((1 - α * σ) / (1 + γ * σ ^ 2)) ^ ℓ

/-- Definitional expansion of `filterGeomSum`. -/
theorem filterGeomSum_def (α γ σ : ℝ) (k : ℕ) :
    filterGeomSum α γ σ k = ∑ ℓ ∈ Finset.range k, ((1 - α * σ) / (1 + γ * σ ^ 2)) ^ ℓ := by rfl

/-- At $k = 0$, `filterGeomSum α γ σ 0 = 0`. -/
@[simp, grind =]
theorem filterGeomSum_zero (α γ σ : ℝ) : filterGeomSum α γ σ 0 = 0 := by simp [filterGeomSum_def]

/-- At $k = 1$, `filterGeomSum α γ σ 1 = 1`. -/
@[simp, grind =]
theorem filterGeomSum_one (α γ σ : ℝ) : filterGeomSum α γ σ 1 = 1 := by simp [filterGeomSum_def]

private lemma one_sub_mul_sum_range_pow (r : ℝ) (k : ℕ) :
    (1 - r) * ∑ ℓ ∈ Finset.range k, r ^ ℓ = 1 - r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Rational closed form of `filterGeomSum` when $1 + \gamma \sigma^2 \neq 0$ and
$\alpha \sigma + \gamma \sigma^2 \neq 0$. -/
theorem filterGeomSum_eq_div {α γ σ : ℝ} (hden : 1 + γ * σ ^ 2 ≠ 0)
    (hnum : α * σ + γ * σ ^ 2 ≠ 0) (k : ℕ) :
    filterGeomSum α γ σ k =
      (1 - ((1 - α * σ) / (1 + γ * σ ^ 2)) ^ k) / (1 - (1 - α * σ) / (1 + γ * σ ^ 2)) := by
  set r := (1 - α * σ) / (1 + γ * σ ^ 2)
  have h1r : 1 - r ≠ 0 := by
    have heq : 1 - r = (α * σ + γ * σ ^ 2) / (1 + γ * σ ^ 2) := by
      dsimp [r]; rw [one_sub_div hden]; congr 1; ring
    rw [heq]
    exact div_ne_zero hnum hden
  rw [eq_div_iff h1r, mul_comm, filterGeomSum_def]
  exact one_sub_mul_sum_range_pow r k

/-- Stabilized filter factor $\phi_{(\gamma, \sigma)}^{[k]} = \sigma
\frac{\alpha + \gamma \sigma}{1 + \gamma \sigma^2} \varphi_{(\gamma, \sigma)}^{[k]}$. -/
noncomputable def filterFactor (α γ σ : ℝ) (k : ℕ) : ℝ :=
  σ * ((α + γ * σ) / (1 + γ * σ ^ 2)) * filterGeomSum α γ σ k

/-- Definitional expansion of `filterFactor`. -/
theorem filterFactor_def (α γ σ : ℝ) (k : ℕ) :
    filterFactor α γ σ k = σ * ((α + γ * σ) / (1 + γ * σ ^ 2)) * filterGeomSum α γ σ k := by rfl

/-- At $k = 0$, `filterFactor α γ σ 0 = 0`. -/
@[simp, grind =]
theorem filterFactor_zero (α γ σ : ℝ) : filterFactor α γ σ 0 = 0 := by simp [filterFactor_def]

/-- Factored rational form of `filterFactor` when $1 + \gamma \sigma^2 \neq 0$ and
$\alpha \sigma + \gamma \sigma^2 \neq 0$. -/
theorem filterFactor_eq_mul_div {α γ σ : ℝ} (hden : 1 + γ * σ ^ 2 ≠ 0)
    (hnum : α * σ + γ * σ ^ 2 ≠ 0) (k : ℕ) :
    filterFactor α γ σ k =
      ((α * σ + γ * σ ^ 2) / (1 + γ * σ ^ 2)) *
        ((1 - ((1 - α * σ) / (1 + γ * σ ^ 2)) ^ k) / (1 - (1 - α * σ) / (1 + γ * σ ^ 2))) := by
  rw [filterFactor_def, filterGeomSum_eq_div hden hnum]
  congr 1
  rw [← mul_div_assoc]
  congr 1
  ring

/-- Telescoping closed form $\phi_{(\gamma, \sigma)}^{[k]} = 1 -
\left(\frac{1 - \alpha \sigma}{1 + \gamma \sigma^2}\right)^k$, valid whenever
$1 + \gamma \sigma^2 \neq 0$. -/
theorem filterFactor_eq_one_sub_pow {α γ σ : ℝ} (hden : 1 + γ * σ ^ 2 ≠ 0) (k : ℕ) :
    filterFactor α γ σ k = 1 - ((1 - α * σ) / (1 + γ * σ ^ 2)) ^ k := by
  have hcoef : σ * ((α + γ * σ) / (1 + γ * σ ^ 2)) = 1 - (1 - α * σ) / (1 + γ * σ ^ 2) := by
    rw [← mul_div_assoc, one_sub_div hden]; congr 1; ring
  rw [filterFactor_def, filterGeomSum_def, hcoef]
  exact one_sub_mul_sum_range_pow ((1 - α * σ) / (1 + γ * σ ^ 2)) k

/-- Asymptotic convergence $\lim_{\gamma \to \infty} \phi_{(\gamma, \sigma)}^{[k]} = 1$ for every
$\sigma > 0$, $k \ge 1$, and $\alpha \in \mathbb{R}$. -/
theorem tendsto_filterFactor_atTop {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    Filter.Tendsto (fun γ ↦ filterFactor α γ σ k) Filter.atTop (nhds 1) := by
  have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
  have hden_atTop : Filter.Tendsto (fun γ : ℝ ↦ 1 + γ * σ ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [Filter.eventually_ge_atTop ((M - 1) / σ ^ 2)] with γ hγ
    have hmul := mul_le_mul_of_nonneg_right hγ hσ2.le
    rw [div_mul_cancel₀ _ hσ2.ne'] at hmul
    linarith
  have hinv_zero : Filter.Tendsto (fun γ : ℝ ↦ (1 + γ * σ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden_atTop
  have hrat_zero : Filter.Tendsto (fun γ : ℝ ↦ (1 - α * σ) / (1 + γ * σ ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv_zero
  have hpow_one : Filter.Tendsto (fun γ : ℝ ↦ 1 - ((1 - α * σ) / (1 + γ * σ ^ 2)) ^ k)
      Filter.atTop (nhds 1) := by
    simpa only [zero_pow (Nat.one_le_iff_ne_zero.mp hk), sub_zero] using
      tendsto_const_nhds.sub (hrat_zero.pow k)
  refine hpow_one.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (filterFactor_eq_one_sub_pow (by positivity) k).symm

/-- For $\sigma > 0$, $\gamma > 0$, $0 \le \alpha$, $\alpha \sigma < 1$, and $k \ge 1$, the
stabilized filter factor lies strictly inside $(0, 1)$. -/
theorem filterFactor_mem_Ioo_zero_one {α γ σ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hα0 : 0 ≤ α) (hασ : α * σ < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < filterFactor α γ σ k ∧ filterFactor α γ σ k < 1 := by
  have hden : 0 < 1 + γ * σ ^ 2 := by positivity
  have hr_pos : 0 < (1 - α * σ) / (1 + γ * σ ^ 2) := div_pos (by linarith) hden
  have hγσ2 : 0 < γ * σ ^ 2 := by positivity
  have hασ0 : 0 ≤ α * σ := mul_nonneg hα0 hσ.le
  have hr_lt1 : (1 - α * σ) / (1 + γ * σ ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  rw [filterFactor_eq_one_sub_pow hden.ne' k]
  exact ⟨sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt1 hk0), sub_lt_self 1 (pow_pos hr_pos k)⟩

/-- Strict monotonicity of the filter factor in the stabilization parameter $\gamma$: for
$\sigma > 0$, $\alpha \sigma < 1$, $k \ge 1$, and $0 < \gamma_1 < \gamma_2$,
we have $\phi_{(\gamma_1, \sigma)}^{[k]} < \phi_{(\gamma_2, \sigma)}^{[k]}$. -/
theorem filterFactor_strictMono_gamma {α σ γ₁ γ₂ : ℝ} (hσ : 0 < σ)
    (hασ : α * σ < 1) {k : ℕ} (hk : 1 ≤ k) (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) :
    filterFactor α γ₁ σ k < filterFactor α γ₂ σ k := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  have hden₁ : 0 < 1 + γ₁ * σ ^ 2 := by positivity
  have hden₂ : 0 < 1 + γ₂ * σ ^ 2 := by positivity
  have hden_lt : 1 + γ₁ * σ ^ 2 < 1 + γ₂ * σ ^ 2 := by
    linarith [mul_lt_mul_of_pos_right hγ (pow_pos hσ 2)]
  have hr₂_pos : 0 < (1 - α * σ) / (1 + γ₂ * σ ^ 2) := div_pos (by linarith) hden₂
  have hr_lt : (1 - α * σ) / (1 + γ₂ * σ ^ 2) < (1 - α * σ) / (1 + γ₁ * σ ^ 2) :=
    div_lt_div_of_pos_left (by linarith) hden₁ hden_lt
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  rw [filterFactor_eq_one_sub_pow hden₁.ne' k, filterFactor_eq_one_sub_pow hden₂.ne' k]
  exact sub_lt_sub_left (pow_lt_pow_left₀ hr_lt hr₂_pos.le hk0) 1

/-- Strict monotonicity of the filter factor in the iteration index $k$: for $\sigma > 0$,
$\gamma > 0$, $0 \le \alpha$, $\alpha \sigma < 1$, and $k_1 < k_2$, we have
$\phi_{(\gamma, \sigma)}^{[k_1]} < \phi_{(\gamma, \sigma)}^{[k_2]}$. -/
theorem filterFactor_strictMono_k {α γ σ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hα0 : 0 ≤ α) (hασ : α * σ < 1) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    filterFactor α γ σ k₁ < filterFactor α γ σ k₂ := by
  have hden : 0 < 1 + γ * σ ^ 2 := by positivity
  have hr_pos : 0 < (1 - α * σ) / (1 + γ * σ ^ 2) := div_pos (by linarith) hden
  have hγσ2 : 0 < γ * σ ^ 2 := by positivity
  have hασ0 : 0 ≤ α * σ := mul_nonneg hα0 hσ.le
  have hr_lt1 : (1 - α * σ) / (1 + γ * σ ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
  rw [filterFactor_eq_one_sub_pow hden.ne' k₁, filterFactor_eq_one_sub_pow hden.ne' k₂]
  exact sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 hk) 1

/-- A square real matrix $A$ admits an orthogonal diagonalization $A = V \Sigma V^T$ with strictly
positive diagonal entries $\sigma_i > 0$ if and only if $A$ is symmetric positive definite. -/
theorem exists_orthogonal_diagonal_pos_eq_iff_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ σ : Fin n → ℝ,
      (∀ i, 0 < σ i) ∧ A = V * Matrix.diagonal σ * Vᵀ) ↔ A.PosDef := by
  constructor
  · rintro ⟨V, hV, σ, hσ, rfl⟩
    have hVunit : IsUnit V :=
      isUnit_iff_exists_inv.mpr ⟨Vᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV⟩
    have hstar : star V = Vᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← hstar]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hVunit).mpr (Matrix.PosDef.diagonal hσ)
  · intro hA
    let hH : A.IsHermitian := hA.isHermitian
    let V : Matrix (Fin n) (Fin n) ℝ := (Matrix.IsHermitian.eigenvectorUnitary hH : _)
    have hVmem : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      simpa only [V, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp (Matrix.IsHermitian.eigenvectorUnitary hH).2
    have hσpos : ∀ i : Fin n, 0 < Matrix.IsHermitian.eigenvalues hH i := fun i ↦
      hA.eigenvalues_pos i
    have hspec : A = V * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hH) * Vᵀ := by
      have hid : (RCLike.ofReal ∘ Matrix.IsHermitian.eigenvalues hH : Fin n → ℝ) =
          id ∘ Matrix.IsHermitian.eigenvalues hH := rfl
      have hst := Matrix.IsHermitian.spectral_theorem hH
      rw [hid, Function.id_comp] at hst
      simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_assoc] using hst
    exact ⟨V, hVmem, Matrix.IsHermitian.eigenvalues hH, hσpos, hspec⟩

private lemma orth_diag_mul {n : ℕ} {U V W : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1)
    (d₁ d₂ : Fin n → ℝ) :
    (U * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Wᵀ) =
      U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Wᵀ := by
  calc
    (U * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Wᵀ)
        = U * Matrix.diagonal d₁ * (Vᵀ * V) * Matrix.diagonal d₂ * Wᵀ := by simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Wᵀ := by
          rw [hVtV, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Wᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma orth_diag_inv {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hUUt : U * Uᵀ = 1) (hVtV : Vᵀ * V = 1) {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * Matrix.diagonal d * Vᵀ)⁻¹ = V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [orth_diag_mul hVtV]
  have h1 : Matrix.diagonal (fun i : Fin n ↦ d i * (d i)⁻¹) = 1 := by
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
    exact mul_inv_cancel₀ (hd i)
  rw [h1, Matrix.mul_one, hUUt]

private lemma orth_diag_linComb {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hVVt : V * Vᵀ = 1)
    (a c : ℝ) (d : Fin n → ℝ) :
    a • 1 + c • (V * Matrix.diagonal d * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ a + c * d i) * Vᵀ := by
  have hd : a • (1 : Matrix (Fin n) (Fin n) ℝ) + c • Matrix.diagonal d =
      Matrix.diagonal (fun i ↦ a + c * d i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  calc
    a • (1 : Matrix (Fin n) (Fin n) ℝ) + c • (V * Matrix.diagonal d * Vᵀ)
        = (V * (a • 1)) * Vᵀ + (V * (c • Matrix.diagonal d)) * Vᵀ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt,
            Matrix.mul_smul, Matrix.smul_mul]
    _ = (V * (a • 1) + V * (c • Matrix.diagonal d)) * Vᵀ := by rw [← Matrix.add_mul]
    _ = V * (a • 1 + c • Matrix.diagonal d) * Vᵀ := by rw [← Matrix.mul_add]
    _ = V * Matrix.diagonal (fun i ↦ a + c * d i) * Vᵀ := by rw [hd]

/-- Under $A = V \Sigma V^T$ with orthogonal $V$, the normal matrix is $A^T A = V \Sigma^2 V^T$. -/
theorem transpose_mul_self_of_orthogonal_diagonal {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) :
    Aᵀ * A = V * (Matrix.diagonal σ) ^ 2 * Vᵀ := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hsym : Aᵀ = A := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hsym, hA, sq, orth_diag_mul hVtV, Matrix.diagonal_mul_diagonal]

private lemma inv_one_add_smul_diagonal_sq {n : ℕ} (σ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ = Matrix.diagonal (fun i ↦ (1 + γ * σ i ^ 2)⁻¹) := by
  have hdiag : 1 + γ • (Matrix.diagonal σ) ^ 2 = Matrix.diagonal (fun i ↦ 1 + γ * σ i ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [sq, hij]
  rw [hdiag]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
  exact mul_inv_cancel₀ (by positivity)

private lemma inv_stabPrecond_of_orthogonal_diagonal {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) {γ : ℝ} (hγ : 0 < γ) :
    (stabPrecond A γ)⁻¹ = V * Matrix.diagonal (fun i ↦ (1 + γ * σ i ^ 2)⁻¹) * Vᵀ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hsq : (Matrix.diagonal σ) ^ 2 = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ (sq (σ i)).symm)
  have hM : stabPrecond A γ = V * Matrix.diagonal (fun i ↦ 1 + γ * σ i ^ 2) * Vᵀ := by
    rw [stabPrecond_def, transpose_mul_self_of_orthogonal_diagonal hV hA, hsq]
    simpa only [one_smul] using orth_diag_linComb hVVt 1 γ (fun i ↦ σ i ^ 2)
  rw [hM, orth_diag_inv hVVt hVtV (fun i ↦ by positivity)]

/-- Spectral diagonalization $M_\gamma^{-1} N_k = V (I + \gamma \Sigma^2)^{-1}
(I - \alpha \Sigma) V^T$ under $A = V \Sigma V^T$ and $\gamma > 0$. -/
theorem inv_stabPrecond_mul_stabRem_of_orthogonal_diagonal {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (stabPrecond A γ)⁻¹ * stabRem A α =
      V * (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (1 - α • Matrix.diagonal σ) * Vᵀ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hrem : stabRem A α = V * Matrix.diagonal (fun i ↦ 1 - α * σ i) * Vᵀ := by
    rw [stabRem_def, hA, sub_eq_add_neg, ← neg_smul]
    simpa only [one_smul, neg_mul, ← sub_eq_add_neg] using orth_diag_linComb hVVt 1 (-α) σ
  have hd : Matrix.diagonal (fun i : Fin n ↦ (1 + γ * σ i ^ 2)⁻¹ * (1 - α * σ i)) =
      Matrix.diagonal (fun i ↦ (1 + γ * σ i ^ 2)⁻¹) * (1 - α • Matrix.diagonal σ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [inv_stabPrecond_of_orthogonal_diagonal hV hA hγ, hrem, orth_diag_mul hVtV,
    inv_one_add_smul_diagonal_sq σ hγ, hd]
  simp only [Matrix.mul_assoc]

/-- Spectral diagonalization $M_\gamma^{-1} c_{(\gamma, k)} = V (I + \gamma \Sigma^2)^{-1}
(\alpha I + \gamma \Sigma) V^T b$ under $A = V \Sigma V^T$ and $\gamma > 0$. -/
theorem inv_stabPrecond_stabRhs_of_orthogonal_diagonal {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (stabPrecond A γ)⁻¹.toEuclideanLin (stabRhs A b α γ) =
      (V * (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (α • 1 + γ • Matrix.diagonal σ) *
        Vᵀ).toEuclideanLin b := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hAt : Aᵀ = V * Matrix.diagonal σ * Vᵀ := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hrhs_mat : α • 1 + γ • Aᵀ = V * Matrix.diagonal (fun i ↦ α + γ * σ i) * Vᵀ := by
    rw [hAt]; exact orth_diag_linComb hVVt α γ σ
  have hd : Matrix.diagonal (fun i : Fin n ↦ (1 + γ * σ i ^ 2)⁻¹ * (α + γ * σ i)) =
      Matrix.diagonal (fun i ↦ (1 + γ * σ i ^ 2)⁻¹) * (α • 1 + γ • Matrix.diagonal σ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [stabRhs_eq_toEuclideanLin, ← toEuclideanLin_mul_apply,
    inv_stabPrecond_of_orthogonal_diagonal hV hA hγ, hrhs_mat, orth_diag_mul hVtV,
    inv_one_add_smul_diagonal_sq σ hγ, hd]
  simp only [Matrix.mul_assoc]

private lemma orthogonal_diagonal_pow {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (r : Fin n → ℝ) (ℓ : ℕ) :
    (V * Matrix.diagonal r * Vᵀ) ^ ℓ = V * Matrix.diagonal (fun i ↦ r i ^ ℓ) * Vᵀ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  induction ℓ with
  | zero => simp [hVVt]
  | succ ℓ ih =>
    rw [pow_succ, ih, orth_diag_mul hVtV]
    exact congrArg (fun D ↦ V * D * Vᵀ)
      (congrArg Matrix.diagonal (funext fun i ↦ (pow_succ (r i) ℓ).symm))

/-- Matrix filter-polynomial identity $x_\gamma^{[k]} = V \varphi_\gamma^{[k]}
(I + \gamma \Sigma^2)^{-1} (\alpha I + \gamma \Sigma) V^T b$ for constant stepsize $\alpha$,
$x_\gamma^{[0]} = 0$, $A = V \Sigma V^T$, and $\gamma > 0$. -/
theorem stabGradIter_const_zero_eq_bgay_of_orthogonal_diagonal {n : ℕ}
    {A V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = V * Matrix.diagonal σ * Vᵀ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    stabGradIter A b (fun _ ↦ α) γ 0 k =
      (V * Matrix.diagonal (fun i ↦ filterGeomSum α γ (σ i) k) *
        (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (α • 1 + γ • Matrix.diagonal σ) *
        Vᵀ).toEuclideanLin b := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hiter_mat : (stabPrecond A γ)⁻¹ * stabRem A α =
      V * Matrix.diagonal (fun i ↦ (1 - α * σ i) / (1 + γ * σ i ^ 2)) * Vᵀ := by
    rw [inv_stabPrecond_mul_stabRem_of_orthogonal_diagonal hV hA α hγ,
      inv_one_add_smul_diagonal_sq σ hγ]
    have hd : Matrix.diagonal (fun i : Fin n ↦ (1 + γ * σ i ^ 2)⁻¹) *
        (1 - α • Matrix.diagonal σ) =
        Matrix.diagonal (fun i : Fin n ↦ (1 - α * σ i) / (1 + γ * σ i ^ 2)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
    rw [Matrix.mul_assoc V, hd]
  have hc_vec := inv_stabPrecond_stabRhs_of_orthogonal_diagonal hV hA b α hγ
  have hsum_mat : ∑ ℓ ∈ Finset.range k,
      Matrix.diagonal (fun i : Fin n ↦ ((1 - α * σ i) / (1 + γ * σ i ^ 2)) ^ ℓ) =
      Matrix.diagonal (fun i : Fin n ↦ filterGeomSum α γ (σ i) k) := by
    ext a c; rw [Matrix.sum_apply]; by_cases hac : a = c <;> simp [hac, filterGeomSum_def]
  rw [stabGradIter_const_zero_eq_sum]
  have hterm : ∀ ℓ : ℕ,
      (((stabPrecond A γ)⁻¹ * stabRem A α) ^ ℓ * (stabPrecond A γ)⁻¹).toEuclideanLin
        (stabRhs A b α γ) =
      (V * Matrix.diagonal (fun i ↦ ((1 - α * σ i) / (1 + γ * σ i ^ 2)) ^ ℓ) *
        (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (α • 1 + γ • Matrix.diagonal σ) *
        Vᵀ).toEuclideanLin b := fun ℓ ↦ by
    rw [toEuclideanLin_mul_apply, hc_vec, ← toEuclideanLin_mul_apply, hiter_mat,
      orthogonal_diagonal_pow hV]
    refine congrArg (fun (M : Matrix (Fin n) (Fin n) ℝ) ↦ M.toEuclideanLin b) ?_
    calc
      (V * Matrix.diagonal (fun i ↦ ((1 - α * σ i) / (1 + γ * σ i ^ 2)) ^ ℓ) * Vᵀ) *
          (V * (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (α • 1 + γ • Matrix.diagonal σ) * Vᵀ)
          = V * Matrix.diagonal (fun i ↦ ((1 - α * σ i) / (1 + γ * σ i ^ 2)) ^ ℓ) * (Vᵀ * V) *
              (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (α • 1 + γ • Matrix.diagonal σ) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ ((1 - α * σ i) / (1 + γ * σ i ^ 2)) ^ ℓ) *
              (1 + γ • (Matrix.diagonal σ) ^ 2)⁻¹ * (α • 1 + γ • Matrix.diagonal σ) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]
  simp_rw [hterm]
  rw [← hsum_mat, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply WithLp.ofLp_injective 2
  simp

/-- Filtered spectral expansion
$x_\gamma^{[k]} = \sum_{i=1}^n \left(\phi_{(\gamma, i)}^{[k]}
\frac{\langle v_i, b\rangle}{\sigma_i}\right) v_i$ under $A = V \Sigma V^T$ with orthogonal $V$,
$\sigma_i > 0$, and $\gamma > 0$. -/
theorem stabGradIter_const_zero_eq_filterFactor_sum {n : ℕ}
    {A V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hσ : ∀ i, 0 < σ i)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    stabGradIter A b (fun _ ↦ α) γ 0 k =
      ∑ i : Fin n, (filterFactor α γ (σ i) k * (⟪colVec V i, b⟫_ℝ / σ i)) • colVec V i := by
  rw [stabGradIter_const_zero_eq_bgay_of_orthogonal_diagonal hV hA b α hγ k,
    inv_one_add_smul_diagonal_sq σ hγ]
  have hd_lin : α • (1 : Matrix (Fin n) (Fin n) ℝ) + γ • Matrix.diagonal σ =
      Matrix.diagonal (fun i ↦ α + γ * σ i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hprod : Matrix.diagonal (fun i ↦ filterGeomSum α γ (σ i) k) *
      Matrix.diagonal (fun i ↦ (1 + γ * σ i ^ 2)⁻¹) * (α • 1 + γ • Matrix.diagonal σ) =
      Matrix.diagonal (fun i ↦ filterFactor α γ (σ i) k / σ i) := by
    rw [hd_lin, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    have hsi : σ i ≠ 0 := (hσ i).ne'
    rw [filterFactor_def]
    field_simp [hsi]
  have hassoc : V * Matrix.diagonal (fun i ↦ filterGeomSum α γ (σ i) k) *
      Matrix.diagonal (fun i ↦ (1 + γ * σ i ^ 2)⁻¹) * (α • 1 + γ • Matrix.diagonal σ) * Vᵀ =
      V * Matrix.diagonal (fun i ↦ filterFactor α γ (σ i) k / σ i) * Vᵀ := by
    rw [← hprod]; simp only [Matrix.mul_assoc]
  rw [hassoc, toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

/-- Under $A = V \Sigma V^T$ with orthogonal $V$ and $\sigma_i > 0$,
$\sum_{i=1}^n \frac{\langle v_i, b\rangle}{\sigma_i} v_i = A^{-1} b$. -/
theorem exactSol_eq_orthogonal_diagonal_sum {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hσ : ∀ i, 0 < σ i)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) (b : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (⟪colVec V i, b⟫_ℝ / σ i) • colVec V i = exactSol A b := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rw [exactSol_def, hA, orth_diag_inv hVVt hVtV (fun i ↦ (hσ i).ne'),
    toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul]

private lemma tendsto_finset_sum_nhds {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {l : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun γ ↦ ∑ i ∈ s, f i γ) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic limit $\lim_{\gamma \to \infty} x_\gamma^{[k]} = \sum_{i=1}^n
\frac{\langle v_i, b\rangle}{\sigma_i} v_i$ for every $k \ge 1$ and $\alpha \in \mathbb{R}$ under
$A = V \Sigma V^T$ with orthogonal $V$ and $\sigma_i > 0$. -/
theorem tendsto_stabGradIter_const_zero_atTop {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hσ : ∀ i, 0 < σ i)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun γ ↦ stabGradIter A b (fun _ ↦ α) γ 0 k) Filter.atTop
      (nhds (∑ i : Fin n, (⟪colVec V i, b⟫_ℝ / σ i) • colVec V i)) := by
  have hsum : Filter.Tendsto
      (fun γ ↦ ∑ i : Fin n, (filterFactor α γ (σ i) k * (⟪colVec V i, b⟫_ℝ / σ i)) • colVec V i)
      Filter.atTop (nhds (∑ i : Fin n, (⟪colVec V i, b⟫_ℝ / σ i) • colVec V i)) := by
    refine tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_
    simpa only [one_mul] using
      ((tendsto_filterFactor_atTop (hσ i) hk α).mul_const
        (⟪colVec V i, b⟫_ℝ / σ i)).smul_const (colVec V i)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (stabGradIter_const_zero_eq_filterFactor_sum hV hσ hA b α hγ k).symm

/-! ### 2. Nonsymmetric Counterexample and General Nonsingular `FullSVD` Formulas -/

/-- Quarter-turn orthogonal rotation matrix $\begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ on
$\mathbb{R}^2$, which is nonsingular ($\det = 1$) with both singular values equal to $1$, yet
nonsymmetric. -/
def rotMat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]

/-- Definitional expansion of `rotMat2`. -/
theorem rotMat2_def : rotMat2 = Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by rfl

/-- Determinant of `rotMat2` equals $1$. -/
@[simp, grind =]
theorem det_rotMat2 : rotMat2.det = 1 := by simp [rotMat2_def, Matrix.det_fin_two]

/-- `rotMat2` is nonsingular (`IsUnit rotMat2`). -/
theorem isUnit_rotMat2 : IsUnit rotMat2 := rotMat2.isUnit_iff_isUnit_det.mpr (by simp)

private lemma fullSVD_sigmaMatrix_square {n : ℕ} (D : Matrix.FullSVD n n) :
    D.sigmaMatrix = Matrix.diagonal (fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i)) := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [dite_true, ite_true]; rfl
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [dite_eq_right_iff.mpr fun h ↦ (hval h).elim, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

/-- Counterexample showing that for the nonsingular $2 \times 2$ orthogonal rotation `rotMat2`
($\det = 1$, both singular values equal to $1$) and $b = (1, 0)^T$:
1. No orthogonal $V$ and positive $\sigma$ satisfy $A = V \mathrm{diag}(\sigma) V^T$;
2. For **every** $V \in O(2)$, every $\gamma > 0$, and every $\alpha \in \mathbb{R}$, neither the
   single-basis filtered SVD sum at $k = 1$ nor the single-basis limiting SVD sum agrees with
   `stabGradIter` or `exactSol`. -/
theorem filtered_svd_nonsymmetric_counterexample :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsUnit rotMat2 ∧ rotMat2.det = 1 ∧
      (∀ i : Fin (min 2 2), (Matrix.toEuclideanLin rotMat2).singularValues i = 1) ∧
      (¬ ∃ V ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ σ : Fin 2 → ℝ,
        (∀ i, 0 < σ i) ∧ rotMat2 = V * Matrix.diagonal σ * Vᵀ) ∧
      (∀ V ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ {γ : ℝ}, 0 < γ → ∀ α : ℝ,
        ∑ i : Fin 2, (filterFactor α γ 1 1 * (⟪colVec V i, b⟫_ℝ / 1)) • colVec V i ≠
          stabGradIter rotMat2 b (fun _ ↦ α) γ 0 1 ∧
        ∑ i : Fin 2, (⟪colVec V i, b⟫_ℝ / 1) • colVec V i ≠ exactSol rotMat2 b) := by
  dsimp only
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hrot_orth : rotMat2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hsvd : (⟨rotMat2, fun _ ↦ 1, 1⟩ : Matrix.FullSVD 2 2).IsFullSVD rotMat2 := by
    refine ⟨hrot_orth, Submonoid.one_mem _, fun _ ↦ zero_le_one, antitone_const, ?_⟩
    rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_square]
    simp
  refine ⟨isUnit_rotMat2, det_rotMat2, fun i ↦ (hsvd.singularValues_eq i).symm, ?_, ?_⟩
  · rintro ⟨V, _, σ, _, hdecomp⟩
    have hsym : rotMat2ᵀ = rotMat2 := by
      rw [hdecomp, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have h01 := congrFun (congrFun hsym 0) 1
    norm_num [rotMat2_def] at h01
  · intro V hV γ hγ α
    have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV
    have hVsum : ∀ c : ℝ,
        ∑ i : Fin 2, (c * (⟪colVec V i, b⟫_ℝ / 1)) • colVec V i = c • b := fun c ↦ by
      have hd := toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec V (fun _ ↦ c) V b
      have hmat : V * Matrix.diagonal (fun _ : Fin 2 ↦ c) * Vᵀ = c • 1 := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
      have hd' : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin b = c • b := by
        apply WithLp.ofLp_injective 2; simp
      rw [hmat, hd'] at hd
      simpa only [div_one] using hd.symm
    have hRtR : rotMat2ᵀ * rotMat2 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hrot_orth
    have hRinv : rotMat2⁻¹ = rotMat2ᵀ := Matrix.inv_eq_left_inv hRtR
    constructor
    · rw [hVsum (filterFactor α γ 1 1)]
      intro heq
      have hM : stabPrecond rotMat2 γ = (1 + γ) • 1 := by
        rw [stabPrecond_def, hRtR, add_smul, one_smul]
      have hMinv : (stabPrecond rotMat2 γ)⁻¹ = (1 + γ)⁻¹ • 1 := by
        rw [hM]
        refine Matrix.inv_eq_right_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (by positivity), one_smul, Matrix.one_mul]
      have hcoord := congrFun (congrArg (WithLp.ofLp (p := 2)) heq) 1
      simp only [stabGradIter_succ, stabGradIter_zero, stabGradStep_def, hMinv, stabRhs_def,
        map_zero, zero_add, WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, b,
        WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at hcoord
      have hRt_b : (rotMat2ᵀ *ᵥ ![1, 0]) 1 = -1 := by
        simp [rotMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hRt_b] at hcoord
      linarith [inv_pos.mpr (show 0 < 1 + γ by linarith),
        mul_pos (inv_pos.mpr (show 0 < 1 + γ by linarith)) hγ]
    · have hb1 := hVsum 1
      simp only [one_mul, one_smul] at hb1
      rw [hb1]
      intro heq
      have hcoord := congrFun (congrArg (WithLp.ofLp (p := 2)) heq) 0
      simp only [exactSol_def, hRinv, Matrix.toLpLin_apply, b, WithLp.ofLp_toLp,
        Matrix.cons_val_zero] at hcoord
      have hRt_b0 : (rotMat2ᵀ *ᵥ ![1, 0]) 0 = 0 := by
        simp [rotMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hRt_b0] at hcoord
      norm_num at hcoord

/-- Every singular value of a nonsingular square matrix $A \in \mathbb{R}^{n \times n}$ in a full
SVD is strictly positive. -/
theorem fullSVD_singularValues_pos_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) (hA : IsUnit A) (i : Fin (min n n)) :
    0 < D.s i := by
  have hdet_ne : A.det ≠ 0 := (A.isUnit_iff_isUnit_det.mp hA).ne_zero
  rw [hSVD.2.2.2.2, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_square, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal] at hdet_ne
  have hprod_ne : (∏ j : Fin n, D.s (Fin.cast (min_self n).symm j)) ≠ 0 := fun hp ↦
    hdet_ne (by rw [hp, mul_zero, zero_mul])
  have hi_ne : D.s i ≠ 0 := by
    simpa using (Finset.prod_ne_zero_iff.mp hprod_ne) (Fin.cast (min_self n) i) (Finset.mem_univ _)
  exact lt_of_le_of_ne (hSVD.2.2.1 i) hi_ne.symm

/-- General nonsingular full-SVD expansion of the exact solution:
$x^\star = A^{-1} b = \sum_{i=1}^n \frac{\langle u_i, b\rangle}{\sigma_i} v_i$. -/
theorem exactSol_eq_fullSVD_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) :
    exactSol A b =
      ∑ i : Fin n,
        (⟪colVec D.U i, b⟫_ℝ / D.s (Fin.cast (min_self n).symm i)) • colVec D.V i := by
  set s' : Fin n → ℝ := fun i ↦ D.s (Fin.cast (min_self n).symm i)
  have hUUt : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hSVD.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hSVD.2.1
  have hs'_ne : ∀ i : Fin n, s' i ≠ 0 := fun i ↦
    (fullSVD_singularValues_pos_of_isUnit hSVD hA (Fin.cast (min_self n).symm i)).ne'
  have hAeq : A = D.U * Matrix.diagonal s' * D.Vᵀ := by
    rw [hSVD.2.2.2.2, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_square]
  rw [exactSol_def, hAeq, orth_diag_inv hUUt hVtV hs'_ne,
    toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul]

/-- General full-SVD expansion of the first stabilized gradient iterate $x_\gamma^{[1]}$ from
$x_\gamma^{[0]} = 0$ for any $A \in \mathbb{R}^{n \times n}$ and $\gamma > 0$, displaying the
separate left and right singular-vector projections $\langle u_i, b\rangle$ and
$\langle v_i, b\rangle$. -/
theorem stabGradIter_one_eq_fullSVD_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    stabGradIter A b (fun _ ↦ α) γ 0 1 =
      ∑ i : Fin n,
        ((α * ⟪colVec D.V i, b⟫_ℝ +
            γ * D.s (Fin.cast (min_self n).symm i) * ⟪colVec D.U i, b⟫_ℝ) /
          (1 + γ * D.s (Fin.cast (min_self n).symm i) ^ 2)) • colVec D.V i := by
  set s' : Fin n → ℝ := fun i ↦ D.s (Fin.cast (min_self n).symm i)
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hSVD.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hSVD.2.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hSVD.2.1
  have hAeq : A = D.U * Matrix.diagonal s' * D.Vᵀ := by
    rw [hSVD.2.2.2.2, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_square]
  have hAt : Aᵀ = D.V * Matrix.diagonal s' * D.Uᵀ := by
    rw [hAeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hAtA : Aᵀ * A = D.V * Matrix.diagonal (fun i ↦ s' i ^ 2) * D.Vᵀ := by
    rw [hAt, hAeq, orth_diag_mul hUtU]
    exact congrArg (fun M ↦ D.V * M * D.Vᵀ)
      (congrArg Matrix.diagonal (funext fun i ↦ (sq (s' i)).symm))
  have hMinv : (stabPrecond A γ)⁻¹ =
      D.V * Matrix.diagonal (fun i ↦ (1 + γ * s' i ^ 2)⁻¹) * D.Vᵀ := by
    have hM : stabPrecond A γ = D.V * Matrix.diagonal (fun i ↦ 1 + γ * s' i ^ 2) * D.Vᵀ := by
      rw [stabPrecond_def, hAtA]
      simpa only [one_smul] using orth_diag_linComb hVVt 1 γ (fun i ↦ s' i ^ 2)
    rw [hM, orth_diag_inv hVVt hVtV (fun i ↦ by positivity)]
  have hterm1 : (stabPrecond A γ)⁻¹.toEuclideanLin (α • b) =
      ∑ i : Fin n, ((α * ⟪colVec D.V i, b⟫_ℝ) / (1 + γ * s' i ^ 2)) • colVec D.V i := by
    have hd_smul : α • Matrix.diagonal (fun i : Fin n ↦ (1 + γ * s' i ^ 2)⁻¹) =
        Matrix.diagonal (fun i ↦ α / (1 + γ * s' i ^ 2)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [div_eq_mul_inv]
      · simp [hij]
    have hsmul : α • (stabPrecond A γ)⁻¹ =
        D.V * Matrix.diagonal (fun i ↦ α / (1 + γ * s' i ^ 2)) * D.Vᵀ := by
      rw [hMinv, Matrix.mul_assoc D.V, ← Matrix.mul_smul, ← Matrix.smul_mul, hd_smul,
        ← Matrix.mul_assoc]
    have heq : (stabPrecond A γ)⁻¹.toEuclideanLin (α • b) =
        (α • (stabPrecond A γ)⁻¹).toEuclideanLin b := by
      rw [map_smul]; apply WithLp.ofLp_injective 2; simp
    rw [heq, hsmul, toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  have hterm2 : (stabPrecond A γ)⁻¹.toEuclideanLin (γ • Aᵀ.toEuclideanLin b) =
      ∑ i : Fin n, ((γ * s' i * ⟪colVec D.U i, b⟫_ℝ) / (1 + γ * s' i ^ 2)) • colVec D.V i := by
    have hd_smul : γ • Matrix.diagonal (fun i : Fin n ↦ (1 + γ * s' i ^ 2)⁻¹ * s' i) =
        Matrix.diagonal (fun i ↦ (γ * s' i) / (1 + γ * s' i ^ 2)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [div_eq_inv_mul]; ring
      · simp [hij]
    have hprod : (stabPrecond A γ)⁻¹ * (γ • Aᵀ) =
        D.V * Matrix.diagonal (fun i ↦ (γ * s' i) / (1 + γ * s' i ^ 2)) * D.Uᵀ := by
      rw [hMinv, hAt, Matrix.mul_smul, orth_diag_mul hVtV, Matrix.mul_assoc D.V, ← Matrix.mul_smul,
        ← Matrix.smul_mul, hd_smul, ← Matrix.mul_assoc]
    have heq : (stabPrecond A γ)⁻¹.toEuclideanLin (γ • Aᵀ.toEuclideanLin b) =
        ((stabPrecond A γ)⁻¹ * (γ • Aᵀ)).toEuclideanLin b := by
      rw [map_smul, ← toEuclideanLin_mul_apply, Matrix.mul_smul, map_smul]
      rfl
    rw [heq, hprod, toEuclideanLin_mul_diagonal_mul_transpose_eq_sum_colVec]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  rw [stabGradIter_succ, stabGradIter_zero, stabGradStep_def, map_zero, zero_add, stabRhs_def,
    map_add, hterm1, hterm2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, ← add_div]

/-! ### 3. Noisy-Data Perturbation and $1/\sigma_i$ Amplification
(Remark 2 `\label{RMK1}`, bullet 2) -/

/-- Additivity of the zero-initialized constant-stepsize stabilized gradient iterate with respect
to perturbations of the right-hand side $b + \delta$. -/
theorem stabGradIter_const_zero_add_rhs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b δ : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (k : ℕ) :
    stabGradIter A (b + δ) (fun _ ↦ α) γ 0 k =
      stabGradIter A b (fun _ ↦ α) γ 0 k + stabGradIter A δ (fun _ ↦ α) γ 0 k := by
  have hrhs : stabRhs A (b + δ) α γ = stabRhs A b α γ + stabRhs A δ α γ := by
    rw [stabRhs_eq_toEuclideanLin, map_add, ← stabRhs_eq_toEuclideanLin,
      ← stabRhs_eq_toEuclideanLin]
  rw [stabGradIter_const_zero_eq_sum, stabGradIter_const_zero_eq_sum,
    stabGradIter_const_zero_eq_sum, hrhs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ map_add _ _ _

private lemma inner_colVec_colVec_of_mem_orthogonalGroup {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) : ⟪colVec V i, colVec V j⟫_ℝ = if i = j then 1 else 0 := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rw [inner_colVec_left]
  have hmul : (Vᵀ *ᵥ (colVec V j).ofLp) i = (Vᵀ * V) i j := by
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, colVec_apply]
  rw [hmul, hVtV, Matrix.one_apply]

/-- Parseval identity for linear combinations of the orthonormal columns of an orthogonal matrix
$V \in O(n)$: $\left\|\sum_{i=1}^n c_i v_i\right\|^2 = \sum_{i=1}^n c_i^2$. -/
theorem norm_sq_sum_smul_colVec_of_mem_orthogonalGroup {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (c : Fin n → ℝ) :
    ‖∑ i : Fin n, c i • colVec V i‖ ^ 2 = ∑ i : Fin n, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  simp only [inner_smul_left, inner_smul_right, conj_trivial,
    inner_colVec_colVec_of_mem_orthogonalGroup hV, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]

/-- Squared Euclidean norm of the iterate perturbation induced by right-hand-side noise $\delta$
under $A = V \Sigma V^T$ with orthogonal $V$, $\sigma_i > 0$, and $\gamma > 0$. -/
theorem norm_sq_stabGradIter_noise_of_orthogonal_diagonal {n : ℕ}
    {A V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hσ : ∀ i, 0 < σ i)
    (hA : A = V * Matrix.diagonal σ * Vᵀ) (b δ : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ‖stabGradIter A (b + δ) (fun _ ↦ α) γ 0 k -
        stabGradIter A b (fun _ ↦ α) γ 0 k‖ ^ 2 =
      ∑ i : Fin n, (filterFactor α γ (σ i) k * (⟪colVec V i, δ⟫_ℝ / σ i)) ^ 2 := by
  rw [stabGradIter_const_zero_add_rhs, add_sub_cancel_left,
    stabGradIter_const_zero_eq_filterFactor_sum hV hσ hA δ α hγ k,
    norm_sq_sum_smul_colVec_of_mem_orthogonalGroup hV]

/-- Squared Euclidean norm of the exact-solution perturbation induced by right-hand-side noise
$\delta$ in terms of the full SVD of a nonsingular matrix $A$:
$\|A^{-1}(b + \delta) - A^{-1} b\|^2 = \sum_{i=1}^n (\langle u_i, \delta\rangle / \sigma_i)^2$. -/
theorem norm_sq_exactSol_noise_fullSVD {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) (hA : IsUnit A)
    (b δ : EuclideanSpace ℝ (Fin n)) :
    ‖exactSol A (b + δ) - exactSol A b‖ ^ 2 =
      ∑ i : Fin n, (⟪colVec D.U i, δ⟫_ℝ / D.s (Fin.cast (min_self n).symm i)) ^ 2 := by
  have hsub : exactSol A (b + δ) - exactSol A b = exactSol A δ := by
    rw [exactSol_def, exactSol_def, exactSol_def, map_add, add_sub_cancel_left]
  rw [hsub, exactSol_eq_fullSVD_sum hSVD hA δ,
    norm_sq_sum_smul_colVec_of_mem_orthogonalGroup hSVD.2.1]

/-- Noise amplification along a single left singular vector $u_i$ of a nonsingular matrix $A$:
perturbing the right-hand side by $\eta u_i$ shifts the exact solution by $|\eta| / \sigma_i$. -/
theorem norm_exactSol_noise_along_leftSingularVector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) (η : ℝ) :
    ‖exactSol A (b + η • colVec D.U i) - exactSol A b‖ =
      |η| / D.s (Fin.cast (min_self n).symm i) := by
  have hsi : 0 < D.s (Fin.cast (min_self n).symm i) :=
    fullSVD_singularValues_pos_of_isUnit hSVD hA (Fin.cast (min_self n).symm i)
  have hsq : ‖exactSol A (b + η • colVec D.U i) - exactSol A b‖ ^ 2 =
      (|η| / D.s (Fin.cast (min_self n).symm i)) ^ 2 := by
    rw [norm_sq_exactSol_noise_fullSVD hSVD hA b (η • colVec D.U i)]
    have hterm : ∀ j : Fin n,
        (⟪colVec D.U j, η • colVec D.U i⟫_ℝ / D.s (Fin.cast (min_self n).symm j)) ^ 2 =
          if j = i then (|η| / D.s (Fin.cast (min_self n).symm i)) ^ 2 else 0 := fun j ↦ by
      rw [inner_smul_right, inner_colVec_colVec_of_mem_orthogonalGroup hSVD.1]
      by_cases hji : j = i
      · subst hji; simp [div_pow, sq_abs]
      · simp [hji]
    simp_rw [hterm]
    simp
  have hnonneg : 0 ≤ |η| / D.s (Fin.cast (min_self n).symm i) := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp hsq

end Papers.arxiv_2506_00702
