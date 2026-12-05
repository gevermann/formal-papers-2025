module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.RpcdReduction
public import Papers.arxiv_2505_23152.RpcdSmallSigma
public import Papers.arxiv_2505_23152.RpcdLargeSigma
public import Papers.arxiv_2505_23152.RcdStrongLowerBound
public import Papers.arxiv_2505_23152.GeneralAndNonAsymptotic

/-!
# RPCD Upper Bound (`thm:rpcdub`), Asymptotic Separation, and Non-Asymptotic Comparison

This module bridges the operator reduction of `RpcdReduction` with the polynomial and analytic
bounds of `RpcdPolynomials`, `RpcdSmallSigma`, and `RpcdLargeSigma` to prove Theorem 2
(`thm:rpcdub`) of `arXiv:2505.23152`, combines it with Theorem 3 (`thm:rcdlbpi`) from
`RcdStrongLowerBound` to establish strict asymptotic separation on $\mathcal{A}_\sigma$, and
instantiates the finite-epoch comparison of Appendix G (`GeneralAndNonAsymptotic`) unconditionally
for all $A \in \mathcal{A}_\sigma$.

## Main results

- `rpcdMat2x2_row0_sum_eq_T1Val`, `rpcdMat2x2_row1_sum_eq_T2Val`: exact identification of the
  two row sums of $M_{A_k}^{\mathrm{RPCD}}$ with $T_1(k, \sigma) / (k(k-1))$ and
  $T_2(k, \sigma) / (k(k-1))$.
- `T1_div_le_rpcd_threshold`, `T2_div_le_rpcd_threshold`, `rpcdMat2x2_rowSums_le_threshold`,
  `rpcdMat2x2_perronRoot_le_threshold`: uniform upper bounds across all $2 \le k \le n$ and
  $\sigma \in (0, 1]$.
- `rpcd_upper_bound` (`thm:rpcdub`): for every $A \in \mathcal{A}_\sigma$ and nonzero $x_0$,
  the epoch-wise RPCD asymptotic convergence rate exists and satisfies
  $L \le \max\{(1 - 1/n)^n, (1 - \sigma/n)^{2n}\}$.
- `rpcd_upper_bound_quadObj`: function-value counterpart (`sec3.tex:126-133` Remark).
- `rpcd_strictly_faster_than_rcd`: for every $A \in \mathcal{A}_\sigma$ with $\sigma \in (0, 1)$
  and Lebesgue-almost every initial point $x_0 \in \mathbb{R}^n$, the asymptotic epoch-wise
  convergence rate of RPCD is strictly smaller than that of RCD ($n$ iterations per epoch).
- `nonasymptotic_rpcd_upper_bound`, `nonasymptotic_rpcd_beats_rcd_full`,
  `nonasymptotic_rpcd_beats_rcd_ae`: instantiated finite-epoch bounds and superiority results for
  Appendix G (`secg.tex:70-115`).

## Source correspondence

Formalizes Theorem 2 (`thm:rpcdub`, `sec3.tex:65-72`), the completion of Appendix B.2
(`secb.tex:492-504, 663-669`), the function-value remark (`sec3.tex:126-133`), the strict
asymptotic separation (`sec3.tex:121-123`), and the completed non-asymptotic comparison
(`secg.tex:70-115`) of `arXiv:2505.23152`.

## Formalization Notes

See `README.md#formalization-notes` for the finite-epoch RCD prefactor refinement in
Appendix G (`secg.tex:66`).
-/

open scoped Matrix Matrix.Norms.Operator BigOperators

namespace Papers.arxiv_2505_23152

public section

/-! ### Bridging `RpcdReduction` and `RpcdPolynomials` -/

theorem rpcdAlpha_eq_alphaVal (n : ℕ) (σ : ℝ) :
    rpcdAlpha n σ = alphaVal n σ := by
  rw [rpcdAlpha_eq_sum, alphaVal_def]
  simp only [piL_def, maxEigPi_def]

theorem rpcdBeta_eq_betaVal (n : ℕ) (σ : ℝ) :
    rpcdBeta n σ = betaVal n σ := by
  rw [rpcdBeta_eq_sum, betaVal_def]
  simp only [piCMatrix_apply]

theorem rpcdGamma_eq_gammaVal (n : ℕ) (σ : ℝ) :
    rpcdGamma n σ = gammaVal n σ := by
  rw [rpcdGamma_eq_sum, gammaVal_def]
  simp only [piL_def, maxEigPi_def]

theorem rpcdDelta_eq_deltaVal (n : ℕ) (σ : ℝ) :
    rpcdDelta n σ = deltaVal n σ := by
  rw [rpcdDelta_eq_sum, deltaVal_def]

theorem rpcdMat2x2_row0_sum_eq_T1Val (n : ℕ) (σ : ℝ) :
    rpcdMat2x2 n σ 0 0 + rpcdMat2x2 n σ 0 1 = T1Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [rpcdMat2x2_row0_sum, rpcdAlpha_eq_alphaVal, rpcdBeta_eq_betaVal,
    rpcdGamma_eq_gammaVal, rpcdDelta_eq_deltaVal, T1Val_def]

theorem rpcdMat2x2_row1_sum_eq_T2Val (n : ℕ) (σ : ℝ) :
    rpcdMat2x2 n σ 1 0 + rpcdMat2x2 n σ 1 1 = T2Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [rpcdMat2x2_row1_sum, rpcdAlpha_eq_alphaVal, rpcdBeta_eq_betaVal,
    rpcdGamma_eq_gammaVal, rpcdDelta_eq_deltaVal, T2Val_def]

/-! ### Unified bounds across $\sigma \in (0, 1]$ (`eq:tau1`, `eq:tau2`) -/

/-- Unified inequality `eq:tau1` across all three regimes $(0, 3/5]$, $[3/5, 4/5]$, and $[4/5, 1]$
(`secb.tex:500, 663-669`). -/
theorem T1_div_le_rpcd_threshold {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    T1Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  by_cases h1 : σ ≤ 3 / 5
  · exact (caseI_T1_bound hk hkn ⟨hσ0, h1⟩).trans (le_max_right _ _)
  · by_cases h2 : σ ≤ 4 / 5
    · exact (caseII_T1_bound hk hkn ⟨le_of_not_ge h1, h2⟩).trans (le_max_left _ _)
    · exact (caseIII_T1_bound hk hkn ⟨le_of_not_ge h2, hσ1⟩).trans (le_max_left _ _)

/-- Unified inequality `eq:tau2` across all three regimes $(0, 3/5]$, $[3/5, 4/5]$, and $[4/5, 1]$
(`secb.tex:501, 663-669`). -/
theorem T2_div_le_rpcd_threshold {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    T2Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  by_cases h1 : σ ≤ 3 / 5
  · exact (caseI_T2_bound hk hkn ⟨hσ0, h1⟩).trans (le_max_right _ _)
  · by_cases h2 : σ ≤ 4 / 5
    · exact (caseII_T2_bound hk hkn ⟨le_of_not_ge h1, h2⟩).trans (le_max_left _ _)
    · exact (caseIII_T2_bound hk hkn ⟨le_of_not_ge h2, hσ1⟩).trans (le_max_left _ _)

/-- Maximum row sum ($\|M_{A_k}^{\mathrm{RPCD}}\|_\infty$) upper bound for all $2 \le k \le n$
and $\sigma \in (0, 1]$. -/
theorem rpcdMat2x2_rowSums_le_threshold {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
        (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  rw [rpcdMat2x2_row0_sum_eq_T1Val, rpcdMat2x2_row1_sum_eq_T2Val]
  exact max_le (T1_div_le_rpcd_threshold hk hkn hσ0 hσ1) (T2_div_le_rpcd_threshold hk hkn hσ0 hσ1)

/-- Spectral radius bound $\rho(M_{A_k}^{\mathrm{RPCD}}) \le \|M_{A_k}^{\mathrm{RPCD}}\|_\infty
\le \max\{(1 - 1/n)^n, (1 - \sigma/n)^{2n}\}$ (`secb.tex:494-497`). -/
theorem rpcdMat2x2_perronRoot_le_threshold {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (rpcdMat2x2 k σ).perronRoot ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  refine (perronRoot_le_opNorm (rpcdMat2x2 k σ)).trans ?_
  have hnn := rpcdMat2x2_nonneg hk hσ0 hσ1
  have hnorm : ‖rpcdMat2x2 k σ‖ ≤
      max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
          (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) := by
    rw [Matrix.linfty_opNorm_def]
    have hnn_max : 0 ≤ max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
        (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) :=
      le_trans (add_nonneg (hnn 0 0) (hnn 0 1)) (le_max_left _ _)
    set M : NNReal := ⟨max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
      (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1), hnn_max⟩
    change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖rpcdMat2x2 k σ i j‖₊ : NNReal) : ℝ) ≤
      (M : ℝ)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    change (∑ j : Fin 2, (‖rpcdMat2x2 k σ i j‖₊ : ℝ)) ≤ (M : ℝ)
    simp only [Fin.sum_univ_two, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hnn i 0),
      abs_of_nonneg (hnn i 1)]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact hnorm.trans (rpcdMat2x2_rowSums_le_threshold hk hkn hσ0 hσ1)

/-! ### Asymptotic RPCD upper bound (`thm:rpcdub`) and function-value counterpart -/

/-- Asymptotic RPCD upper bound (`thm:rpcdub`, `sec3.tex:65-72`): for every Hessian
$A \in \mathcal{A}_\sigma$ with $\sigma \in (0, 1]$ and every nonzero initial point
$x_0 \in \mathbb{R}^n$, the epoch-wise asymptotic convergence rate of RPCD exists and satisfies
$$\lim_{K \to \infty} \left(\frac{\mathbb{E}[\|x_K\|^2]}{\|x_0\|^2}\right)^{1/K}
\le \max\left\{\left(1 - \frac{1}{n}\right)^n, \left(1 - \frac{\sigma}{n}\right)^{2n}\right\}.$$ -/
theorem rpcd_upper_bound {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto
        (fun K : ℕ ↦ (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) ^ ((K : ℝ)⁻¹))
        Filter.atTop (nhds L) ∧
      L ≤ max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  rcases (mem_hessianClass_iff.mp hA) with ⟨A₀, hA₀, v, hv, rfl⟩
  rcases (mem_hessianClassPI_iff.mp hA₀) with ⟨k, hk2, hkn, rfl⟩
  obtain ⟨L, hL0, hlim, hLle⟩ := rpcd_asymp_rate_exists_and_le_rowSums hk2 hkn hσ0 hσ1 hv hx₀
  exact ⟨L, hL0, hlim, hLle.trans (rpcdMat2x2_rowSums_le_threshold hk2 hkn hσ0 hσ1)⟩

/-- Function-value counterpart of the asymptotic RPCD upper bound (`thm:rpcdub`,
`sec3.tex:126-133`): under the same hypotheses, the epoch-wise asymptotic convergence rate of
$\mathbb{E}[f(x_K)] / f(x_0)$ exists and satisfies the same upper bound
$\max\{(1 - 1/n)^n, (1 - \sigma/n)^{2n}\}$. -/
theorem rpcd_upper_bound_quadObj {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto
        (fun K : ℕ ↦ (rpcdExpQuad A A x₀ K / quadObj A x₀) ^ ((K : ℝ)⁻¹))
        Filter.atTop (nhds L) ∧
      L ≤ max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) := by
  have hn : 2 ≤ n := by
    rcases (mem_hessianClass_iff.mp hA) with ⟨_, hA₀, _, _, _⟩
    rcases (mem_hessianClassPI_iff.mp hA₀) with ⟨k, hk2, hkn, _⟩
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L, hL0, hlim, hLle⟩ := rpcd_upper_bound hσ0 hσ1 hA hx₀
  have hposA : A.PosDef := posDef_of_mem_hessianClass hσ0 hσ1 hA
  have huA : IsUnitDiag A := isUnitDiag_of_mem_hessianClass hA
  have hsig : sigmaParam A = σ := sigmaParam_of_mem_hessianClass hσ0 hσ1 hA
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := by positivity
  have hq0_pos : 0 < quadObj A x₀ := quadObj_pos_of_posDef hposA hx₀
  have hmax_pos : 0 < ((n : ℝ) - ((n : ℝ) - 1) * σ) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hc1_pos : 0 < (σ / 2) * ‖x₀‖ ^ 2 / quadObj A x₀ := by positivity
  have hc2_pos : 0 < (((n : ℝ) - ((n : ℝ) - 1) * σ) / 2) * ‖x₀‖ ^ 2 / quadObj A x₀ := by
    positivity
  have hbounds : ∀ K : ℕ,
      ((σ / 2) * ‖x₀‖ ^ 2 / quadObj A x₀) * (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) ≤
        rpcdExpQuad A A x₀ K / quadObj A x₀ ∧
      rpcdExpQuad A A x₀ K / quadObj A x₀ ≤
        ((((n : ℝ) - ((n : ℝ) - 1) * σ) / 2) * ‖x₀‖ ^ 2 / quadObj A x₀) *
          (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) := by
    intro K
    have hlow : (σ / 2) * rpcdExpNormSq A x₀ K ≤ rpcdExpQuad A A x₀ K := by
      rw [rpcdExpNormSq_def, rpcdExpQuad_def, unifExpect_def, unifExpect_def]
      rw [← mul_assoc, mul_comm (σ / 2), mul_assoc, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum fun ω _ ↦ by
          simpa [hsig] using (quadObj_bounds_of_isUnitDiag hposA huA (rpcdIterate A x₀ ω)).1
      · positivity
    have hhigh : rpcdExpQuad A A x₀ K ≤
        (((n : ℝ) - ((n : ℝ) - 1) * σ) / 2) * rpcdExpNormSq A x₀ K := by
      rw [rpcdExpNormSq_def, rpcdExpQuad_def, unifExpect_def, unifExpect_def]
      conv_rhs =>
        rw [← mul_assoc, mul_comm (((n : ℝ) - ((n : ℝ) - 1) * σ) / 2), mul_assoc, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum fun ω _ ↦ by
          simpa [hsig] using (quadObj_bounds_of_isUnitDiag hposA huA (rpcdIterate A x₀ ω)).2
      · positivity
    constructor
    · calc ((σ / 2) * ‖x₀‖ ^ 2 / quadObj A x₀) * (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2)
          = (σ / 2) * rpcdExpNormSq A x₀ K / quadObj A x₀ := by field_simp [hnorm_pos.ne']
        _ ≤ rpcdExpQuad A A x₀ K / quadObj A x₀ :=
            div_le_div_of_nonneg_right hlow hq0_pos.le
    · calc rpcdExpQuad A A x₀ K / quadObj A x₀
          ≤ (((n : ℝ) - ((n : ℝ) - 1) * σ) / 2) * rpcdExpNormSq A x₀ K / quadObj A x₀ :=
            div_le_div_of_nonneg_right hhigh hq0_pos.le
        _ = ((((n : ℝ) - ((n : ℝ) - 1) * σ) / 2) * ‖x₀‖ ^ 2 / quadObj A x₀) *
              (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) := by field_simp [hnorm_pos.ne']
  refine ⟨L, hL0, tendsto_rpow_inv_of_const_bounds hc1_pos hc2_pos
    (fun K ↦ div_nonneg (rpcdExpNormSq_nonneg A x₀ K) (sq_nonneg _))
    (fun K ↦ (hbounds K).1) (fun K ↦ (hbounds K).2) hlim, hLle⟩

/-! ### Strict asymptotic superiority of RPCD over RCD (`sec3.tex:121-123`) -/

/-- Combined asymptotic separation (`thm:rpcdub`, `thm:rcdlbpi`, `sec3.tex:121-123`): for every
$A \in \mathcal{A}_\sigma$ with $\sigma \in (0, 1)$, and for Lebesgue-almost every
initial point $x_0 \in \mathbb{R}^n$, the epoch-wise asymptotic convergence rate of RPCD is
strictly smaller than the $n$-step (one-epoch) asymptotic convergence rate of RCD. -/
theorem rpcd_strictly_faster_than_rcd {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ L_rpcd L_rcd : ℝ,
        Filter.Tendsto
          (fun K : ℕ ↦ (rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2) ^ ((K : ℝ)⁻¹))
          Filter.atTop (nhds L_rpcd) ∧
        Filter.Tendsto
          (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
          Filter.atTop (nhds L_rcd) ∧
        L_rpcd < L_rcd ^ n := by
  have hn : 2 ≤ n := by
    rcases (mem_hessianClass_iff.mp hA) with ⟨_, hA₀, _, _, _⟩
    rcases (mem_hessianClassPI_iff.mp hA₀) with ⟨k, hk2, hkn, _⟩
    omega
  filter_upwards [rcd_strong_lower_bound hσ0 hσ1.le hA] with x₀ ⟨hx₀, L_rcd, hlim_rcd, hLrcd⟩
  obtain ⟨L_rpcd, _, hlim_rpcd, hLrpcd⟩ := rpcd_upper_bound hσ0 hσ1.le hA hx₀
  refine ⟨hx₀, L_rpcd, L_rcd, hlim_rpcd, hlim_rcd, ?_⟩
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    have h2 : 0 ≤ (1 - σ) ^ 2 / (n : ℝ) := by positivity
    linarith
  have hgap := strict_gap_rcd_vs_rpcd_threshold hn hσ0 hσ1
  have hpow : (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ n ≤ L_rcd ^ n :=
    pow_le_pow_left₀ hbase_nn hLrcd n
  linarith

/-! ### Instantiated non-asymptotic finite-epoch bounds (`secg.tex:70-115`) -/

/-- Non-asymptotic RPCD upper bound across all $A \in \mathcal{A}_\sigma$ (`secg.tex:92, 99`):
for every $A \in \mathcal{A}_\sigma$ with $\sigma \in (0, 1]$, every $x_0 \neq 0$, and every
$K \in \mathbb{N}$,
$$\frac{\mathbb{E}[\|x_K^{\mathrm{RPCD}}\|^2]}{\|x_0\|^2}
\le \sqrt{2(n^2 + 1)} \left(\max\left\{\left(1 - \frac{1}{n}\right)^n,
\left(1 - \frac{\sigma}{n}\right)^{2n}\right\}\right)^K.$$ -/
theorem nonasymptotic_rpcd_upper_bound {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) (K : ℕ) :
    rpcdExpNormSq A x₀ K / ‖x₀‖ ^ 2 ≤
      Real.sqrt (2 * ((n : ℝ) ^ 2 + 1)) *
        (max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n))) ^ K := by
  rcases (mem_hessianClass_iff.mp hA) with ⟨A₀, hA₀, v, hv, rfl⟩
  rcases (mem_hessianClassPI_iff.mp hA₀) with ⟨k, hk2, hkn, rfl⟩
  have hMnn := rpcdMat2x2_nonneg hk2 hσ0 hσ1
  have hR_nn : 0 ≤ max (rpcdMat2x2 k σ 0 0 + rpcdMat2x2 k σ 0 1)
      (rpcdMat2x2 k σ 1 0 + rpcdMat2x2 k σ 1 1) :=
    le_trans (add_nonneg (hMnn 0 0) (hMnn 0 1)) (le_max_left _ _)
  have hup := (nonasymptotic_rpcd_upper_bound_rowSums hk2 hkn hσ0 hσ1 hv hx₀ K).2
  have hRle := rpcdMat2x2_rowSums_le_threshold hk2 hkn hσ0 hσ1
  exact hup.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_nn hRle K) (Real.sqrt_nonneg _))

/-- Uniform finite-epoch superiority of RPCD over RCD on full permutation-invariant Hessians
$A = (\sigma I_n + (1 - \sigma) \mathbf{1}\mathbf{1}^\top) \odot v v^\top$ (`secg.tex:94-115`):
there exists an initialization-independent epoch threshold $K_0$ such that for every $x_0 \neq 0$
and every $K \ge K_0$, $\mathbb{E}[\|x_K^{\mathrm{RPCD}}\|^2] <
\mathbb{E}[\|x_{nK}^{\mathrm{RCD}}\|^2]$. -/
theorem nonasymptotic_rpcd_beats_rcd_full {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {v : Fin n → ℝ} (hv : IsSignVec v) :
    ∃ K₀ : ℕ, ∀ (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ≠ 0 → ∀ K : ℕ, K₀ ≤ K →
      rpcdExpNormSq (piMatrix n σ ⊙ signFlipMat v) x₀ K <
        rcdExpNormSq (piMatrix n σ ⊙ signFlipMat v) x₀ (n * K) := by
  set R₁ := max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n))
  set R₂ := (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ n
  have hR₁_nn : 0 ≤ R₁ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn1 (by positivity))
    exact le_trans (pow_nonneg h1 n) (le_max_left _ _)
  have hgap : R₁ < R₂ := strict_gap_rcd_vs_rpcd_threshold hn hσ0 hσ1
  have hc₂_pos : 0 < Real.sqrt (2 * ((n : ℝ) ^ 2 + 1)) :=
    Real.sqrt_pos.mpr (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_epoch_threshold_of_lt zero_lt_one hc₂_pos hR₁_nn hgap
  have hmem : piMatrix n σ ⊙ signFlipMat v ∈ hessianClass n σ :=
    mem_hessianClass_iff.mpr ⟨piMatrix n σ,
      mem_hessianClassPI_iff.mpr ⟨n, hn, le_rfl, (blockPiMatrix_self n σ).symm⟩, v, hv, rfl⟩
  refine ⟨K₀, fun x₀ hx₀ K hK ↦ ?_⟩
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hup := nonasymptotic_rpcd_upper_bound hσ0 hσ1.le hmem hx₀ K
  have hlo := nonasymptotic_rcd_lower_bound_full hn σ hv hx₀ (n * K)
  rw [pow_mul] at hlo
  have hlt := hK₀ K hK
  rw [one_mul] at hlt
  exact (div_lt_div_iff_of_pos_right hnorm_pos).mp (lt_of_le_of_lt hup (lt_of_lt_of_le hlt hlo))

/-- Finite-epoch superiority of RPCD over RCD across the entire class $\mathcal{A}_\sigma$
(`secg.tex:94-115`): for every $A \in \mathcal{A}_\sigma$ with $\sigma \in (0, 1)$ and
Lebesgue-almost every initial point $x_0 \in \mathbb{R}^n$, there exists $K_0 \in \mathbb{N}$ such
that $\mathbb{E}[\|x_K^{\mathrm{RPCD}}\|^2] < \mathbb{E}[\|x_{nK}^{\mathrm{RCD}}\|^2]$ for all
$K \ge K_0$. -/
theorem nonasymptotic_rpcd_beats_rcd_ae {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
        rpcdExpNormSq A x₀ K < rcdExpNormSq A x₀ (n * K) := by
  rcases (mem_hessianClass_iff.mp hA) with ⟨A₀, hA₀, v, hv, rfl⟩
  rcases (mem_hessianClassPI_iff.mp hA₀) with ⟨k, hk2, hkn, rfl⟩
  have hrow := rpcdMat2x2_rowSums_le_threshold hk2 hkn hσ0 hσ1.le
  filter_upwards [nonasymptotic_rcd_block_prefactor_pos_ae (by omega) hkn] with x₀ ⟨hx₀, hpre⟩
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have htop : 0 < ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2 :=
    (div_pos_iff_of_pos_right hnorm_pos).mp hpre
  exact ⟨hx₀, nonasymptotic_rpcd_beats_rcd_of_rowSum_le hk2 hkn hσ0 hσ1 hv htop hrow⟩

end

end Papers.arxiv_2505_23152
