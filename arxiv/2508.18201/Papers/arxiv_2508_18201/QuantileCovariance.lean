module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2508_18201.Consistency

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# First-Stage Quantile Covariance Structure and Second-Stage Delta-Method Transfer

This module formalizes the first-stage quantile covariance structure (comparing independent-sample
diagonal quantile covariances with the shared-sample Bahadur–Mosteller covariance matrix, including
strict positive definiteness) and the second-stage scalar and multivariate Fréchet delta-method
asymptotic normality transfer theorems from Section 3.3 and Appendix A.4 of Braghadeesh
Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach: Towards
Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms:

1. **First-Stage Quantile Covariance Matrices (`tsDiagonalQuantileCov` vs. `tsFullQuantileCov`)**:
   Diagonal quantile covariance `tsDiagonalQuantileCov`, full shared-sample Bahadur–Mosteller
   quantile covariance `tsFullQuantileCov`, agreement on the diagonal and at $n = 1$, strict
   off-diagonal positivity for $n \ge 2$, shared-sample empirical CDF and inverse-CDF central limit
   theorems, positive semidefiniteness `posSemidef_tsFullQuantileCov`, and strict positive
   definiteness `posDef_tsFullQuantileCov`.
2. **Second-Stage Asymptotic Variance, Covariance, Fréchet Derivatives, and Transfer**:
   Scalar asymptotic variance `tsAsymptoticVariance` (`tsAsymptoticNNVariance`), multivariate
   asymptotic covariance `tsMultivariateAsymptoticCov` (`isSymm_tsMultivariateAsymptoticCov`,
   `posSemidef_tsMultivariateAsymptoticCov`, `posDef_tsMultivariateAsymptoticCov`), Fréchet
   derivatives `hasFDerivAt_secondStageModel` and `hasFDerivAt_multivariateSecondStageModel`, and
   general-first-stage asymptotic normality transfer theorems.

## Main declarations

- `Papers.«arxiv-2508.18201».tsDiagonalQuantileCov`, `Papers.«arxiv-2508.18201».tsFullQuantileCov`,
  `Papers.«arxiv-2508.18201».tsFullQuantileCov_offDiag_pos`,
  `Papers.«arxiv-2508.18201».tsFullQuantileCov_ne_tsDiagonalQuantileCov_of_two_le`,
  `Papers.«arxiv-2508.18201».posSemidef_tsFullQuantileCov`,
  `Papers.«arxiv-2508.18201».posDef_tsFullQuantileCov`
- `Papers.«arxiv-2508.18201».shared_sample_empiricalCdf_cov_pos`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_shared_sample_empiricalCdf_vec`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_shared_sample_invCdf_vec`
- `Papers.«arxiv-2508.18201».tsAsymptoticVariance`,
  `Papers.«arxiv-2508.18201».tsAsymptoticNNVariance`,
  `Papers.«arxiv-2508.18201».tsMultivariateAsymptoticCov`,
  `Papers.«arxiv-2508.18201».posDef_tsMultivariateAsymptoticCov`,
  `Papers.«arxiv-2508.18201».hasFDerivAt_secondStageModel`,
  `Papers.«arxiv-2508.18201».hasFDerivAt_multivariateSecondStageModel`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_twoStageEstimator_of_firstStage`,
  `Papers.«arxiv-2508.18201».isTSAsymptoticallyNormal_twoStageEstimator`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_multivariateTwoStageEstimator_of_firstStage`,
  `Papers.«arxiv-2508.18201».isTSMultivariateAsymptoticallyNormal_multivariateTwoStageEstimator`

## Source correspondence

- Section 3.3 (`\label{eq: Asdist of quantiles}`, `\label{eq:Ascov matrix quantiles}`,
  `\label{thm: Asymptotic normality}`, `\label{rem: Asymptotic normality}`,
  `main_rough.tex` lines 1188–1213) and Appendix A.4 (`\label{appendix: proof_thm_3}`,
  `\label{eq: asdist test sample quantiles}`, `main_rough.tex` lines 1641–1659).

## Formalization notes

See `README.md#formalization-notes` (`arXiv:2508.18201v1`): in Eqs. (27)–(28) (`main_rough.tex`
lines 1188–1198), `tsDiagonalQuantileCov` coincides with `tsFullQuantileCov` when $n = 1$
(`tsFullQuantileCov_fin_one_eq_tsDiagonalQuantileCov`) or on independent subsamples, whereas on a
shared i.i.d. sample with $n \ge 2$ and positive quantile densities the off-diagonal covariances
are strictly positive (`tsFullQuantileCov_offDiag_pos`,
`tsFullQuantileCov_ne_tsDiagonalQuantileCov_of_two_le`, `shared_sample_empiricalCdf_cov_pos`,
`tendstoInDistribution_shared_sample_invCdf_vec`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### Section 3.3: First-Stage Quantile Covariance Matrices (Diagonal vs. Shared-Sample) -/

/-- Diagonal quantile asymptotic covariance matrix
$\boldsymbol{\Sigma}_{\mathrm{diag}} = \mathrm{diag}(\gamma_k(1 - \gamma_k) / f_k^2)$. -/
def tsDiagonalQuantileCov (n : ℕ) (f_q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ quantileAsymptoticVar (quantileLevel n k) (f_q k)
/-- Unfolding of `tsDiagonalQuantileCov`. -/
theorem tsDiagonalQuantileCov_def (n : ℕ) (f_q : Fin n → ℝ) :
    tsDiagonalQuantileCov n f_q =
      Matrix.diagonal fun k ↦ quantileAsymptoticVar (quantileLevel n k) (f_q k) := rfl
/-- Diagonal entry $(k, k)$ of `tsDiagonalQuantileCov`. -/
@[simp, grind =]
theorem tsDiagonalQuantileCov_apply_self (n : ℕ) (f_q : Fin n → ℝ) (k : Fin n) :
    tsDiagonalQuantileCov n f_q k k = quantileAsymptoticVar (quantileLevel n k) (f_q k) :=
  Matrix.diagonal_apply_eq _ k
/-- Off-diagonal entry $(j, k)$ (`j ≠ k`) of `tsDiagonalQuantileCov` vanishes. -/
theorem tsDiagonalQuantileCov_apply_of_ne (n : ℕ) (f_q : Fin n → ℝ) {j k : Fin n} (h : j ≠ k) :
    tsDiagonalQuantileCov n f_q j k = 0 := Matrix.diagonal_apply_ne _ h
/-- `tsDiagonalQuantileCov` is symmetric. -/
theorem isSymm_tsDiagonalQuantileCov (n : ℕ) (f_q : Fin n → ℝ) :
    (tsDiagonalQuantileCov n f_q).IsSymm := Matrix.isSymm_diagonal _
/-- `tsDiagonalQuantileCov` is positive semidefinite for any `f_q : Fin n → ℝ`. -/
theorem posSemidef_tsDiagonalQuantileCov (n : ℕ) (f_q : Fin n → ℝ) :
    (tsDiagonalQuantileCov n f_q).PosSemidef :=
  Matrix.PosSemidef.diagonal fun k ↦
    quantileAsymptoticVar_nonneg ⟨(quantileLevel_pos n k).le, (quantileLevel_lt_one n k).le⟩ (f_q k)
/-- `tsDiagonalQuantileCov` is positive definite whenever `f_q k ≠ 0` for all `k : Fin n`. -/
theorem posDef_tsDiagonalQuantileCov (n : ℕ) {f_q : Fin n → ℝ} (hf : ∀ k, f_q k ≠ 0) :
    (tsDiagonalQuantileCov n f_q).PosDef :=
  Matrix.PosDef.diagonal fun k ↦ quantileAsymptoticVar_pos (quantileLevel_mem_Ioo n k) (hf k)
/-- Full shared-sample Bahadur–Mosteller quantile asymptotic covariance matrix with $(j, k)$ entry
$(\min(\gamma_j, \gamma_k) - \gamma_j \gamma_k) / (f_j f_k)$. -/
def tsFullQuantileCov (n : ℕ) (f_q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    (min (quantileLevel n j) (quantileLevel n k) -
      quantileLevel n j * quantileLevel n k) / (f_q j * f_q k)
/-- Unfolding of `tsFullQuantileCov`. -/
theorem tsFullQuantileCov_def (n : ℕ) (f_q : Fin n → ℝ) :
    tsFullQuantileCov n f_q = Matrix.of fun j k ↦
      (min (quantileLevel n j) (quantileLevel n k) -
        quantileLevel n j * quantileLevel n k) / (f_q j * f_q k) := rfl
/-- Entrywise evaluation of `tsFullQuantileCov`. -/
@[simp, grind =]
theorem tsFullQuantileCov_apply (n : ℕ) (f_q : Fin n → ℝ) (j k : Fin n) :
    tsFullQuantileCov n f_q j k =
      (min (quantileLevel n j) (quantileLevel n k) -
        quantileLevel n j * quantileLevel n k) / (f_q j * f_q k) := rfl
/-- `tsFullQuantileCov` is symmetric. -/
theorem isSymm_tsFullQuantileCov (n : ℕ) (f_q : Fin n → ℝ) :
    (tsFullQuantileCov n f_q).IsSymm := by
  ext j k; simp [Matrix.transpose_apply, min_comm, mul_comm]
/-- For $j \le k$ in `Fin n`, `tsFullQuantileCov n f_q j k = γ_j (1 - γ_k) / (f_j f_k)`. -/
theorem tsFullQuantileCov_apply_of_le (n : ℕ) (f_q : Fin n → ℝ) {j k : Fin n} (hjk : j ≤ k) :
    tsFullQuantileCov n f_q j k =
      quantileLevel n j * (1 - quantileLevel n k) / (f_q j * f_q k) := by
  rw [tsFullQuantileCov_apply, min_eq_left ((strictMono_quantileLevel n).monotone hjk)]; ring
/-- The diagonal entries $(k, k)$ of `tsFullQuantileCov` match `tsDiagonalQuantileCov`. -/
theorem tsFullQuantileCov_diag (n : ℕ) (f_q : Fin n → ℝ) (k : Fin n) :
    tsFullQuantileCov n f_q k k = tsDiagonalQuantileCov n f_q k k := by
  rw [tsFullQuantileCov_apply_of_le n f_q le_rfl, tsDiagonalQuantileCov_apply_self,
    quantileAsymptoticVar_apply, sq]
/-- When $n = 1$, `tsFullQuantileCov 1 f_q` is identical to `tsDiagonalQuantileCov 1 f_q`. -/
theorem tsFullQuantileCov_fin_one_eq_tsDiagonalQuantileCov (f_q : Fin 1 → ℝ) :
    tsFullQuantileCov 1 f_q = tsDiagonalQuantileCov 1 f_q := by
  ext j k; rw [Subsingleton.elim j k, tsFullQuantileCov_diag]
/-- Every entry $(j, k)$ of `tsFullQuantileCov n f_q` is strictly positive when
$f_q(j), f_q(k) > 0$. -/
theorem tsFullQuantileCov_entry_pos (n : ℕ) {f_q : Fin n → ℝ} (j k : Fin n)
    (hj : 0 < f_q j) (hk : 0 < f_q k) : 0 < tsFullQuantileCov n f_q j k := by
  rcases le_total j k with hjk | hkj
  · rw [tsFullQuantileCov_apply_of_le n f_q hjk]
    exact div_pos (mul_pos (quantileLevel_pos n j) (sub_pos.mpr (quantileLevel_lt_one n k)))
      (mul_pos hj hk)
  · rw [← (isSymm_tsFullQuantileCov n f_q).apply j k, tsFullQuantileCov_apply_of_le n f_q hkj]
    exact div_pos (mul_pos (quantileLevel_pos n k) (sub_pos.mpr (quantileLevel_lt_one n j)))
      (mul_pos hk hj)
/-- For distinct $j \ne k$ with $f_q(j), f_q(k) > 0$, `tsFullQuantileCov n f_q j k > 0` whereas
`tsDiagonalQuantileCov n f_q j k = 0`. -/
theorem tsFullQuantileCov_offDiag_pos (n : ℕ) {f_q : Fin n → ℝ} {j k : Fin n} (hjk : j ≠ k)
    (hj : 0 < f_q j) (hk : 0 < f_q k) :
    0 < tsFullQuantileCov n f_q j k ∧ tsDiagonalQuantileCov n f_q j k = 0 :=
  ⟨tsFullQuantileCov_entry_pos n j k hj hk, tsDiagonalQuantileCov_apply_of_ne n f_q hjk⟩
/-- For $n \ge 2$ and positive densities $f_q(k) > 0$,
`tsFullQuantileCov n f_q ≠ tsDiagonalQuantileCov n f_q`. -/
theorem tsFullQuantileCov_ne_tsDiagonalQuantileCov_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {f_q : Fin n → ℝ} (hf : ∀ k, 0 < f_q k) :
    tsFullQuantileCov n f_q ≠ tsDiagonalQuantileCov n f_q := by
  intro h_eq
  let j0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have hne : j0 ≠ k1 := by simp [j0, k1, Fin.ext_iff]
  obtain ⟨hpos, hzero⟩ := tsFullQuantileCov_offDiag_pos n hne (hf j0) (hf k1)
  rw [h_eq, hzero] at hpos; exact lt_irrefl 0 hpos

section SharedSampleQuantileCov
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integral_indicator_Iic_eq_cdf_map (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    (∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω) ∂P) = cdf (P.map Y) x := by
  have h_meas : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]⟩
  rw [← integral_map hY h_meas.aestronglyMeasurable]
  change (∫ u, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) u ∂(P.map Y)) = cdf (P.map Y) x
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]

private theorem inv_sqrt_mul_sub_eq_sqrt_mul {N : ℕ} (S c : ℝ) :
    (√(N : ℝ))⁻¹ * (S - (N : ℝ) * c) = √(N : ℝ) * ((N : ℝ)⁻¹ * S - c) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hsq : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    apply mul_left_cancel₀ hsqrt_ne
    calc √(N : ℝ) * ((√(N : ℝ))⁻¹ * (S - (N : ℝ) * c))
        = (√(N : ℝ) * (√(N : ℝ))⁻¹) * (S - (N : ℝ) * c) := by ring
      _ = S - (N : ℝ) * c := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
      _ = (N : ℝ) * ((N : ℝ)⁻¹ * S - c) := by rw [mul_sub, mul_inv_cancel_left₀ hN_pos.ne']
      _ = √(N : ℝ) * (√(N : ℝ) * ((N : ℝ)⁻¹ * S - c)) := by rw [← mul_assoc, hsq]

private theorem tendsto_sqrt_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

/-- **Shared-sample empirical CDF scaled covariance at quantile thresholds**:
$(N : \mathbb{R}) \cdot \mathrm{Cov}(F_N(q_j), F_N(q_k)) = \gamma_j (1 - \gamma_k) > 0$ for
$j \le k$. -/
theorem shared_sample_empiricalCdf_cov_pos (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j)) (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (n N : ℕ) [NeZero N] {q : Fin n → ℝ} (hq_mono : Monotone q)
    (hq_cdf : ∀ k : Fin n, cdf (P.map (Y 0)) (q k) = quantileLevel n k)
    {j k : Fin n} (hjk : j ≤ k) :
    (N : ℝ) * cov[fun ω ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q j),
        fun ω ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k); P] =
      quantileLevel n j * (1 - quantileLevel n k) ∧
    0 < (N : ℝ) * cov[fun ω ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q j),
        fun ω ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k); P] := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h_cov : (N : ℝ) * cov[fun ω ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q j),
        fun ω ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k); P] =
      quantileLevel n j * (1 - quantileLevel n k) := by
    rw [covariance_tsEmpiricalCdf P hY h_indep h_ident N (q j) (q k),
      mul_div_cancel₀ _ hN_ne, min_eq_left (hq_mono hjk), hq_cdf j, hq_cdf k]; ring
  exact ⟨h_cov,
    h_cov.symm ▸ mul_pos (quantileLevel_pos n j) (sub_pos.mpr (quantileLevel_lt_one n k))⟩

private theorem memLp_indicator_vec (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {n : ℕ} (q : Fin n → ℝ) :
    MemLp (fun ω ↦ WithLp.toLp 2
      (fun k : Fin n ↦ (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω))) 2 P := by
  have hX_meas : Measurable (fun ω ↦ WithLp.toLp 2
      (fun k : Fin n ↦ (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (measurable_const.indicator measurableSet_Iic).comp hY)
  refine MemLp.of_bound hX_meas.aestronglyMeasurable (Real.sqrt n) (ae_of_all _ fun ω ↦ ?_)
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  have hterm (k : Fin n) (_ : k ∈ Finset.univ) :
      ‖(Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω)‖ ^ 2 ≤ (1 : ℝ) := by
    by_cases hk : Y ω ≤ q k <;> simp [hk]
  simpa using Finset.sum_le_card_nsmul Finset.univ _ 1 hterm
/-- Covariance matrix of the sublevel indicator vector at monotone quantile thresholds `q` equals
`tsFullQuantileCov n (fun _ ↦ 1)`. -/
theorem covMatrix_indicator_vec_eq_tsFullQuantileCov (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (n : ℕ) {q : Fin n → ℝ} (hq_mono : Monotone q)
    (hq_cdf : ∀ k : Fin n, cdf (P.map Y) (q k) = quantileLevel n k) :
    TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2
      (fun k : Fin n ↦ (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω)))) =
      tsFullQuantileCov n (fun _ ↦ 1) := by
  have hX_Lp := memLp_indicator_vec P hY q
  ext j k
  rw [covMatrix_map_apply hX_Lp j k, tsFullQuantileCov_apply, mul_one, div_one]
  have hLp_i (r : Fin n) :
      MemLp (fun ω ↦ (Set.Iic (q r)).indicator (1 : ℝ → ℝ) (Y ω)) 2 P :=
    MemLp.of_bound
      (((measurable_const.indicator measurableSet_Iic).comp hY).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by by_cases h : Y ω ≤ q r <;> simp [h])
  rw [covariance_eq_sub (hLp_i j) (hLp_i k)]
  have hmul : (fun ω ↦ (Set.Iic (q j)).indicator (1 : ℝ → ℝ) (Y ω) *
        (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω)) =
      fun ω ↦ (Set.Iic (q (min j k))).indicator (1 : ℝ → ℝ) (Y ω) := by
    ext ω
    have hmin_q : min (q j) (q k) = q (min j k) := (hq_mono.map_min).symm
    rw [← hmin_q]
    by_cases hj : Y ω ≤ q j <;> by_cases hk : Y ω ≤ q k <;> simp [hj, hk]
  change (∫ ω, (Set.Iic (q j)).indicator (1 : ℝ → ℝ) (Y ω) *
      (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω) ∂P) -
    (∫ ω, (Set.Iic (q j)).indicator (1 : ℝ → ℝ) (Y ω) ∂P) *
      (∫ ω, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y ω) ∂P) = _
  rw [hmul, integral_indicator_Iic_eq_cdf_map P hY.aemeasurable (q (min j k)),
    integral_indicator_Iic_eq_cdf_map P hY.aemeasurable (q j),
    integral_indicator_Iic_eq_cdf_map P hY.aemeasurable (q k),
    hq_cdf (min j k), hq_cdf j, hq_cdf k, ((strictMono_quantileLevel n).monotone.map_min).symm]

private theorem eval_finsetSum_euclideanSpace {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction <;> simp [*]
/-- **Multivariate Central Limit Theorem for the Shared-Sample Empirical CDF Vector**. -/
theorem tendstoInDistribution_shared_sample_empiricalCdf_vec
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (h_indep : iIndepFun Y P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) {q : Fin n → ℝ} (hq_mono : Monotone q)
    (hq_cdf : ∀ k : Fin n, cdf (P.map (Y 0)) (q k) = quantileLevel n k) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (WithLp.toLp 2 (fun k : Fin n ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k)) -
        quantileLevelVec n))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n (fun _ ↦ 1))) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
    WithLp.toLp 2 (fun k : Fin n ↦ (Set.Iic (q k)).indicator (1 : ℝ → ℝ) u)
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_const.indicator measurableSet_Iic)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦ φ (Y i ω)
  have hX_Lp : MemLp (X 0) 2 P := memLp_indicator_vec P (hY 0) q
  have hX_cov : TauCeti.covMatrix (P.map (X 0)) = tsFullQuantileCov n (fun _ ↦ 1) :=
    covMatrix_indicator_vec_eq_tsFullQuantileCov P (hY 0) n hq_mono hq_cdf
  have hX_mean : ∫ ω, X 0 ω ∂P = quantileLevelVec n := by
    ext k
    have h_proj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (hX_Lp.integrable one_le_two)
    change ∫ ω, (X 0 ω).ofLp k ∂P = (∫ ω, X 0 ω ∂P).ofLp k at h_proj
    rw [← h_proj]
    exact (integral_indicator_Iic_eq_cdf_map P (hY 0).aemeasurable (q k)).trans (hq_cdf k)
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (tsFullQuantileCov n (fun _ ↦ 1))) (Z := id)
    (h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)) (fun i ↦ (h_ident i).comp hφ_meas)
    hX_Lp (hX_cov ▸ HasLaw.id)
  have h_eq : (fun (N : ℕ) ω ↦ (√(N : ℝ))⁻¹ •
        (∑ i ∈ Finset.range N, X i ω - (N : ℝ) • ∫ ω', X 0 ω' ∂P)) =
      fun (N : ℕ) ω ↦ √(N : ℝ) •
        (WithLp.toLp 2 (fun k : Fin n ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k)) -
          quantileLevelVec n) := by
    ext N ω k; rw [hX_mean]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, quantileLevelVec_apply,
      tsEmpiricalCdf_apply]
    rw [eval_finsetSum_euclideanSpace (Finset.range N) (fun i ↦ X i ω) k,
      ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y i ω)) N,
      inv_sqrt_mul_sub_eq_sqrt_mul]
  rwa [← h_eq]
/-- Factorization of `tsFullQuantileCov n f_q` by diagonal inverse-density scaling. -/
theorem tsFullQuantileCov_eq_diagonal_mul_mul_transpose (n : ℕ) (f_q : Fin n → ℝ) :
    tsFullQuantileCov n f_q =
      Matrix.diagonal (fun k ↦ (f_q k)⁻¹) * tsFullQuantileCov n (fun _ ↦ 1) *
        (Matrix.diagonal (fun k ↦ (f_q k)⁻¹))ᵀ := by
  ext j k
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    tsFullQuantileCov_apply, tsFullQuantileCov_apply, mul_one, div_one, div_eq_mul_inv, mul_inv]
  ring
/-- **Strict positive definiteness of the unit-density quantile covariance matrix**
`tsFullQuantileCov n (fun _ ↦ 1)`. -/
theorem posDef_tsFullQuantileCov_one (n : ℕ) : (tsFullQuantileCov n (fun _ ↦ 1)).PosDef := by
  let P : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have : P.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let q : Fin n → ℝ := fun k ↦ P.quantile (quantileLevel n k)
  have hq_cdf_id (k : Fin n) : cdf P (q k) = quantileLevel n k :=
    P.cdf_quantile_of_noAtoms (quantileLevel_pos n k) (quantileLevel_lt_one n k)
  have hq_strict : StrictMono q := fun j k hjk ↦
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
      (by rw [hq_cdf_id j, hq_cdf_id k]; exact strictMono_quantileLevel n hjk)
  have hq_cdf (k : Fin n) : cdf (P.map (id : ℝ → ℝ)) (q k) = quantileLevel n k := by
    rw [Measure.map_id]; exact hq_cdf_id k
  let X : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
    WithLp.toLp 2 (fun k : Fin n ↦ (Set.Iic (q k)).indicator (1 : ℝ → ℝ) u)
  have hX_Lp : MemLp X 2 P := memLp_indicator_vec P measurable_id q
  have hcov : TauCeti.covMatrix (P.map X) = tsFullQuantileCov n (fun _ ↦ 1) :=
    covMatrix_indicator_vec_eq_tsFullQuantileCov P measurable_id n hq_strict.monotone hq_cdf
  have hPSD : (tsFullQuantileCov n (fun _ ↦ 1)).PosSemidef := hcov ▸ posSemidef_covMatrix_map hX_Lp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian fun v hv ↦ ?_
  refine lt_of_le_of_ne' (hPSD.dotProduct_mulVec_nonneg v) fun hzero ↦ hv ?_
  by_contra hv_ne
  let u_vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let g : ℝ → ℝ := fun u ↦ ⟪u_vec, X u⟫
  have hg_Lp : MemLp g 2 P := (innerSL ℝ u_vec).comp_memLp' hX_Lp
  have hvar0 : Var[g; P] = 0 := by
    have hXm : AEMeasurable X P := hX_Lp.aestronglyMeasurable.aemeasurable
    have hmap : MemLp id 2 (P.map X) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX_Lp
    have hg_comp : g = (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪u_vec, z⟫) ∘ X := rfl
    rw [hg_comp, ← variance_map (by fun_prop) hXm, ← covariance_self (by fun_prop),
      ← covarianceBilin_apply_eq_cov hmap,
      TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmap u_vec u_vec, hcov]
    have h_inner : ⟪u_vec, (tsFullQuantileCov n (fun _ ↦ 1)).toEuclideanLin u_vec⟫ =
        star v ⬝ᵥ (tsFullQuantileCov n (fun _ ↦ 1) *ᵥ v) := by
      simp only [u_vec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, star_trivial, mul_comm]
    exact h_inner.trans hzero
  have hg_ae : ∀ᵐ u ∂P, g u = P[g] := ae_eq_integral_of_variance_eq_zero hg_Lp hvar0
  have hg_sum (u : ℝ) : g u = ∑ k : Fin n, v k * (Set.Iic (q k)).indicator (1 : ℝ → ℝ) u := by
    simp only [g, X, u_vec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have h_const {a b c : ℝ} (hab : a < b) (h_on : ∀ u ∈ Set.Ioo a b, g u = c) : c = P[g] := by
    have hpos : P (Set.Ioo a b) ≠ 0 := (isOpen_Ioo.measure_pos P (nonempty_Ioo.mpr hab)).ne'
    by_contra hne
    exact hpos (measure_mono_null (fun u hu ↦ show ¬ g u = P[g] from h_on u hu ▸ hne)
      (ae_iff.mp hg_ae))
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ v k ≠ 0
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  let r : Fin n := S.max' hS_ne
  have hr_ne : v r ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hv_gt {k : Fin n} (hrk : r < k) : v k = 0 := by
    by_contra hvk
    exact not_le_of_gt hrk (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩))
  have hm0 : 0 = P[g] := h_const (lt_add_one (q r)) fun u hu ↦ by
    rw [hg_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt k r with hkr | hrk
    · simp [not_le_of_gt ((hq_strict.monotone hkr).trans_lt hu.1)]
    · simp [hv_gt hrk]
  let a : ℝ := if h0 : 0 < r.1 then q ⟨r.1 - 1, by omega⟩ else q r - 1
  have ha_lt : a < q r := by
    dsimp only [a]; split_ifs with h0
    · exact hq_strict (Fin.mk_lt_of_lt_val (by omega))
    · linarith
  have hvr : v r = P[g] := h_const ha_lt fun u hu ↦ by
    rw [hg_sum, Finset.sum_eq_single r]
    · simp [hu.2.le]
    · intro k _ hkr
      rcases lt_or_gt_of_ne hkr with hlt | hgt
      · have hklt : k.1 < r.1 := hlt
        have h0 : 0 < r.1 := by omega
        have ha_eq : a = q ⟨r.1 - 1, by omega⟩ := by simp [a, h0]
        have hk_le : k ≤ ⟨r.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        simp [not_le_of_gt ((hq_strict.monotone hk_le).trans_lt (ha_eq ▸ hu.1))]
      · simp [hv_gt hgt]
    · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
  exact hr_ne (hvr.trans hm0.symm)
/-- `tsFullQuantileCov n f_q` is positive semidefinite for all `n : ℕ` and `f_q : Fin n → ℝ`. -/
theorem posSemidef_tsFullQuantileCov (n : ℕ) (f_q : Fin n → ℝ) :
    (tsFullQuantileCov n f_q).PosSemidef := by
  rw [tsFullQuantileCov_eq_diagonal_mul_mul_transpose n f_q]
  exact posSemidef_mul_mul_transpose (posDef_tsFullQuantileCov_one n).posSemidef
    (Matrix.diagonal fun k ↦ (f_q k)⁻¹)
/-- **Strict positive definiteness of `tsFullQuantileCov n f_q`** whenever `f_q k ≠ 0` for every
`k : Fin n`. -/
theorem posDef_tsFullQuantileCov (n : ℕ) {f_q : Fin n → ℝ} (hf : ∀ k, f_q k ≠ 0) :
    (tsFullQuantileCov n f_q).PosDef := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k ↦ (f_q k)⁻¹
  have hinj : Function.Injective D.mulVec := fun x y hxy ↦ funext fun k ↦ by
    have hk := congr_fun hxy k; simp only [D, Matrix.mulVec_diagonal] at hk
    exact mul_left_cancel₀ (inv_ne_zero (hf k)) hk
  have h1 := (posDef_tsFullQuantileCov_one n).conjTranspose_mul_mul_same (B := D) hinj
  have hD : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  rw [hD] at h1
  rw [tsFullQuantileCov_eq_diagonal_mul_mul_transpose n f_q, Matrix.diagonal_transpose]; exact h1
/-- **Shared-Sample Multivariate Inverse-CDF Vector Central Limit Theorem**. -/
theorem tendstoInDistribution_shared_sample_invCdf_vec
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (h_indep : iIndepFun Y P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (n : ℕ) {q f_q : Fin n → ℝ} {Q : ℝ → ℝ} (hq_mono : Monotone q)
    (hq_cdf : ∀ k : Fin n, cdf (P.map (Y 0)) (q k) = quantileLevel n k) (hQ_meas : Measurable Q)
    (hQ_deriv : ∀ k : Fin n, HasDerivAt Q (f_q k)⁻¹ (quantileLevel n k)) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (WithLp.toLp 2 (fun k : Fin n ↦ Q (tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k))) -
        WithLp.toLp 2 (fun k : Fin n ↦ Q (quantileLevel n k))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n f_q)) := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let g₀ : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun z k ↦ Q (z k)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦
    WithLp.toLp 2 (fun k : Fin n ↦ Q (z k))
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k ↦ (f_q k)⁻¹)
  have hg₀_fderiv : HasFDerivAt g₀
      (ContinuousLinearMap.pi fun k : Fin n ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (f_q k)⁻¹).comp
          (EuclideanSpace.proj (𝕜 := ℝ) k)) (quantileLevelVec n) :=
    hasFDerivAt_pi.mpr fun k ↦
      (hQ_deriv k).hasFDerivAt.comp (quantileLevelVec n)
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hg_fderiv : HasFDerivAt g
      (LinearMap.toContinuousLinearMap D.toEuclideanLin) (quantileLevelVec n) := by
    refine (e.hasFDerivAt.comp (quantileLevelVec n) hg₀_fderiv).congr_fderiv ?_
    ext v k; simp [D, e, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, mul_comm]
  have hg_meas : Measurable g :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦ hQ_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) k).measurable)
  have hgY_aem (N : ℕ) : AEMeasurable
      (fun ω ↦ g (WithLp.toLp 2
        (fun k : Fin n ↦ tsEmpiricalCdf (fun i : Fin N ↦ Y i ω) (q k)))) P :=
    hg_meas.comp_aemeasurable
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun k ↦
          (measurable_tsEmpiricalCdf (q k)).comp_aemeasurable
            (AEMeasurable.of_eval fun i ↦ (hY i).aemeasurable)))
  have h_cov_eq : D * tsFullQuantileCov n (fun _ ↦ 1) * Dᵀ = tsFullQuantileCov n f_q :=
    (tsFullQuantileCov_eq_diagonal_mul_mul_transpose n f_q).symm
  exact tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (posSemidef_tsFullQuantileCov n (fun _ ↦ 1)) tendsto_sqrt_natCast_atTop
    (tendstoInDistribution_shared_sample_empiricalCdf_vec P hY h_indep h_ident n hq_mono hq_cdf)
    HasLaw.id hgY_aem hg_fderiv (h_cov_eq ▸ HasLaw.id)
end SharedSampleQuantileCov

/-! ### Section 3.3 & Appendix A.4: Second-Stage Asymptotic Variance, Covariance, and Derivatives -/

section SecondStageCovariance
variable {n p d : ℕ}

/-- Scalar Two-Stage asymptotic variance
$\Sigma_{\mathrm{TS}} = \bar{\boldsymbol{\beta}}^\top \nabla \boldsymbol{J}(\boldsymbol{h}^{(0)})
\boldsymbol{\Sigma} \nabla \boldsymbol{J}(\boldsymbol{h}^{(0)})^\top \bar{\boldsymbol{\beta}}$. -/
def tsAsymptoticVariance (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  β_bar.ofLp ⬝ᵥ ((D_J * S_quant * D_Jᵀ) *ᵥ β_bar.ofLp)
/-- Function-level unfolding of `tsAsymptoticVariance`. -/
theorem tsAsymptoticVariance_def (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    tsAsymptoticVariance β_bar D_J S_quant =
      β_bar.ofLp ⬝ᵥ ((D_J * S_quant * D_Jᵀ) *ᵥ β_bar.ofLp) := rfl
/-- Pointwise evaluation of `tsAsymptoticVariance`. -/
@[simp, grind =]
theorem tsAsymptoticVariance_apply (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    tsAsymptoticVariance β_bar D_J S_quant =
      β_bar.ofLp ⬝ᵥ ((D_J * S_quant * D_Jᵀ) *ᵥ β_bar.ofLp) := rfl
/-- Quadratic-form identity for `tsAsymptoticVariance` via $D_J^\top \bar{\boldsymbol{\beta}}$. -/
theorem tsAsymptoticVariance_eq_dotProduct_mulVec (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    tsAsymptoticVariance β_bar D_J S_quant =
      (D_Jᵀ *ᵥ β_bar.ofLp) ⬝ᵥ (S_quant *ᵥ (D_Jᵀ *ᵥ β_bar.ofLp)) := by
  rw [tsAsymptoticVariance_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
/-- When `S_quant` is positive semidefinite, `tsAsymptoticVariance` is nonnegative. -/
theorem tsAsymptoticVariance_nonneg (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.PosSemidef) :
    0 ≤ tsAsymptoticVariance β_bar D_J S_quant := by
  rw [tsAsymptoticVariance_eq_dotProduct_mulVec]
  exact hS.dotProduct_mulVec_nonneg (D_Jᵀ *ᵥ β_bar.ofLp)
/-- When `S_quant` is positive definite and $D_J^\top \bar{\boldsymbol{\beta}} \ne 0$,
`tsAsymptoticVariance` is strictly positive. -/
theorem tsAsymptoticVariance_pos (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.PosDef) (hgrad : D_Jᵀ *ᵥ β_bar.ofLp ≠ 0) :
    0 < tsAsymptoticVariance β_bar D_J S_quant := by
  rw [tsAsymptoticVariance_eq_dotProduct_mulVec]; exact hS.dotProduct_mulVec_pos hgrad
/-- Nonnegative-real packaging `ℝ≥0` of `tsAsymptoticVariance`. -/
def tsAsymptoticNNVariance (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0 :=
  ⟨max 0 (tsAsymptoticVariance β_bar D_J S_quant), le_max_left _ _⟩
/-- Unfolding of `tsAsymptoticNNVariance`. -/
theorem tsAsymptoticNNVariance_def (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    tsAsymptoticNNVariance β_bar D_J S_quant =
      ⟨max 0 (tsAsymptoticVariance β_bar D_J S_quant), le_max_left _ _⟩ := rfl
/-- Coercion of `tsAsymptoticNNVariance` under `S_quant.PosSemidef`. -/
@[simp]
theorem coe_tsAsymptoticNNVariance_of_posSemidef (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.PosSemidef) :
    (tsAsymptoticNNVariance β_bar D_J S_quant : ℝ) = tsAsymptoticVariance β_bar D_J S_quant :=
  max_eq_right (tsAsymptoticVariance_nonneg β_bar D_J hS)
/-- Strict positivity of `tsAsymptoticNNVariance` when `S_quant.PosDef` and
$D_J^\top \bar{\boldsymbol{\beta}} \ne 0$. -/
theorem tsAsymptoticNNVariance_pos (β_bar : EuclideanSpace ℝ (Fin p))
    (D_J : Matrix (Fin p) (Fin n) ℝ) {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.PosDef) (hgrad : D_Jᵀ *ᵥ β_bar.ofLp ≠ 0) :
    0 < tsAsymptoticNNVariance β_bar D_J S_quant := by
  rw [← NNReal.coe_pos, coe_tsAsymptoticNNVariance_of_posSemidef β_bar D_J hS.posSemidef]
  exact tsAsymptoticVariance_pos β_bar D_J hS hgrad
/-- Multivariate Two-Stage asymptotic covariance matrix
$\boldsymbol{\Sigma}_{\mathrm{TS}} = \bar{\boldsymbol{B}}^\top (D_J \boldsymbol{\Sigma} D_J^\top)
\bar{\boldsymbol{B}}$. -/
def tsMultivariateAsymptoticCov (B_bar : Matrix (Fin p) (Fin d) ℝ)
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := B_barᵀ * (D_J * S_quant * D_Jᵀ) * B_bar
/-- Unfolding of `tsMultivariateAsymptoticCov`. -/
theorem tsMultivariateAsymptoticCov_def (B_bar : Matrix (Fin p) (Fin d) ℝ)
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    tsMultivariateAsymptoticCov B_bar D_J S_quant = B_barᵀ * (D_J * S_quant * D_Jᵀ) * B_bar := rfl
/-- Congruence factorization
$\boldsymbol{\Sigma}_{\mathrm{TS}} = (\bar{\boldsymbol{B}}^\top D_J) \boldsymbol{\Sigma}
(\bar{\boldsymbol{B}}^\top D_J)^\top$. -/
theorem tsMultivariateAsymptoticCov_eq_mul_mul_transpose (B_bar : Matrix (Fin p) (Fin d) ℝ)
    (D_J : Matrix (Fin p) (Fin n) ℝ) (S_quant : Matrix (Fin n) (Fin n) ℝ) :
    tsMultivariateAsymptoticCov B_bar D_J S_quant =
      (B_barᵀ * D_J) * S_quant * (B_barᵀ * D_J)ᵀ := by
  rw [tsMultivariateAsymptoticCov_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
/-- When `S_quant` is symmetric, `tsMultivariateAsymptoticCov` is symmetric. -/
theorem isSymm_tsMultivariateAsymptoticCov (B_bar : Matrix (Fin p) (Fin d) ℝ)
    (D_J : Matrix (Fin p) (Fin n) ℝ) {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.IsSymm) :
    (tsMultivariateAsymptoticCov B_bar D_J S_quant).IsSymm := by
  rw [tsMultivariateAsymptoticCov_eq_mul_mul_transpose, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, hS.eq]
  simp only [Matrix.mul_assoc]
/-- When `S_quant` is positive semidefinite, `tsMultivariateAsymptoticCov` is positive
semidefinite. -/
theorem posSemidef_tsMultivariateAsymptoticCov (B_bar : Matrix (Fin p) (Fin d) ℝ)
    (D_J : Matrix (Fin p) (Fin n) ℝ) {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.PosSemidef) :
    (tsMultivariateAsymptoticCov B_bar D_J S_quant).PosSemidef := by
  rw [tsMultivariateAsymptoticCov_eq_mul_mul_transpose]
  exact posSemidef_mul_mul_transpose hS (B_barᵀ * D_J)
/-- **Strict positive definiteness of `tsMultivariateAsymptoticCov`** when `S_quant` is positive
definite and $(D_J^\top \bar{\boldsymbol{B}})\mathrm{.mulVec}$ is injective. -/
theorem posDef_tsMultivariateAsymptoticCov {B_bar : Matrix (Fin p) (Fin d) ℝ}
    {D_J : Matrix (Fin p) (Fin n) ℝ} {S_quant : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_quant.PosDef) (hinj : Function.Injective (D_Jᵀ * B_bar).mulVec) :
    (tsMultivariateAsymptoticCov B_bar D_J S_quant).PosDef := by
  have h_eq : (D_Jᵀ * B_bar)ᴴ * S_quant * (D_Jᵀ * B_bar) =
      tsMultivariateAsymptoticCov B_bar D_J S_quant := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, tsMultivariateAsymptoticCov_def]
    simp only [Matrix.mul_assoc]
  exact h_eq ▸ hS.conjTranspose_mul_mul_same hinj
/-- Fréchet derivative of `secondStageModel J β_bar` at `h₀`. -/
theorem hasFDerivAt_secondStageModel {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {D_J : Matrix (Fin p) (Fin n) ℝ} {h₀ : EuclideanSpace ℝ (Fin n)}
    (β_bar : EuclideanSpace ℝ (Fin p))
    (hJ : HasFDerivAt J (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) h₀) :
    HasFDerivAt (secondStageModel J β_bar)
      (innerSL ℝ (WithLp.toLp 2 (D_Jᵀ *ᵥ β_bar.ofLp))) h₀ := by
  have h1 : HasFDerivAt (secondStageModel J β_bar)
      ((innerSL ℝ β_bar).comp (LinearMap.toContinuousLinearMap D_J.toEuclideanLin)) h₀ :=
    (innerSL ℝ β_bar).hasFDerivAt.comp h₀ hJ
  refine h1.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change ∑ r : Fin p, (D_J *ᵥ v.ofLp) r * β_bar.ofLp r =
    ∑ k : Fin n, v.ofLp k * (D_Jᵀ *ᵥ β_bar.ofLp) k
  have h_dot1 : (∑ r : Fin p, (D_J *ᵥ v.ofLp) r * β_bar.ofLp r) =
      β_bar.ofLp ⬝ᵥ (D_J *ᵥ v.ofLp) := by simp [dotProduct, mul_comm]
  have h_dot2 : (∑ k : Fin n, v.ofLp k * (D_Jᵀ *ᵥ β_bar.ofLp) k) =
      (D_Jᵀ *ᵥ β_bar.ofLp) ⬝ᵥ v.ofLp := by simp [dotProduct, mul_comm]
  rw [h_dot1, h_dot2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
/-- Fréchet derivative of `multivariateSecondStageModel J B_bar` at `h₀`. -/
theorem hasFDerivAt_multivariateSecondStageModel
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {D_J : Matrix (Fin p) (Fin n) ℝ} {h₀ : EuclideanSpace ℝ (Fin n)}
    (B_bar : Matrix (Fin p) (Fin d) ℝ)
    (hJ : HasFDerivAt J (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) h₀) :
    HasFDerivAt (multivariateSecondStageModel J B_bar)
      (LinearMap.toContinuousLinearMap (B_barᵀ * D_J).toEuclideanLin) h₀ := by
  let L_B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap B_barᵀ.toEuclideanLin
  have hcomp : multivariateSecondStageModel J B_bar = ⇑L_B ∘ J := by
    rw [multivariateSecondStageModel_def]; ext z k; simp [L_B, Matrix.toLpLin_apply]
  refine (hcomp ▸ L_B.hasFDerivAt.comp h₀ hJ).congr_fderiv
    (by ext v k; simp [L_B, Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
end SecondStageCovariance

/-! ### Section 3.3 & Appendix A.4: General-First-Stage Asymptotic Normality Transfer -/

section TwoStageNormalityTransfer
variable {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P] {Y₀ : ℕ → Ω → ℝ}
  {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
  {β_bar : EuclideanSpace ℝ (Fin p)} {B_bar : Matrix (Fin p) (Fin d) ℝ}
  {D_J : Matrix (Fin p) (Fin n) ℝ} {S_quant : Matrix (Fin n) (Fin n) ℝ}

/-- **Asymptotic Normality of the Scalar Two-Stage Estimator from First-Stage Convergence**:
$\sqrt{N}(\hat{\theta}_{\mathrm{TS}}(\boldsymbol{y}_N^{(0)}) - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \Sigma_{\mathrm{TS}}(\bar{\boldsymbol{\beta}}, D_J, \boldsymbol{\Sigma}))$. -/
theorem tendstoInDistribution_twoStageEstimator_of_firstStage
    (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) {θ₀ : ℝ} (hS : S_quant.PosSemidef)
    (h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 S_quant))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P.map (Y₀ 0))))
    (h_ident : secondStageModel J β_bar (targetQuantileVec n (P.map (Y₀ 0))) = θ₀) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (twoStageEstimator J β_bar (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P) (gaussianReal 0 (tsAsymptoticNNVariance β_bar D_J S_quant)) := by
  let grad : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (D_Jᵀ *ᵥ β_bar.ofLp)
  have hg_meas : Measurable (secondStageModel J β_bar) :=
    (continuous_const.inner continuous_id).measurable.comp hJ_meas
  have hgY (N : ℕ) : AEMeasurable
      (fun ω ↦ secondStageModel J β_bar (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω))) P :=
    (hg_meas.comp (measurable_firstStageCompression n)).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ hY₀ j)
  have hv_eq : (⟨grad.ofLp ⬝ᵥ S_quant.mulVec grad.ofLp,
      hS.dotProduct_mulVec_nonneg grad.ofLp⟩ : ℝ≥0) =
      tsAsymptoticNNVariance β_bar D_J S_quant := by
    apply NNReal.coe_injective
    rw [coe_tsAsymptoticNNVariance_of_posSemidef β_bar D_J hS,
      tsAsymptoticVariance_eq_dotProduct_mulVec]; rfl
  rw [← h_ident]
  exact tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    hS tendsto_sqrt_natCast_atTop h_first HasLaw.id hgY
    (hasFDerivAt_secondStageModel β_bar hJ_deriv) (hv_eq ▸ HasLaw.id)
/-- **`IsTSAsymptoticallyNormal` form of Scalar Two-Stage Asymptotic Normality**. -/
theorem isTSAsymptoticallyNormal_twoStageEstimator
    (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) {θ₀ : ℝ}
    (hS : S_quant.PosDef) (hgrad : D_Jᵀ *ᵥ β_bar.ofLp ≠ 0)
    (h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 S_quant))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P.map (Y₀ 0))))
    (h_ident : secondStageModel J β_bar (targetQuantileVec n (P.map (Y₀ 0))) = θ₀) :
    IsTSAsymptoticallyNormal P (fun _ y ↦ twoStageEstimator J β_bar y) Y₀ θ₀
      (tsAsymptoticNNVariance β_bar D_J S_quant) :=
  ⟨tsAsymptoticNNVariance_pos β_bar D_J hS hgrad,
    tendstoInDistribution_twoStageEstimator_of_firstStage P hY₀ hS.posSemidef
      h_first hJ_meas hJ_deriv h_ident⟩
/-- Specialization of `tendstoInDistribution_twoStageEstimator_of_firstStage` to
`tsDiagonalQuantileCov n f_q`. -/
theorem tendstoInDistribution_twoStageEstimator_diagonalCov
    (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) (f_q : Fin n → ℝ) {θ₀ : ℝ}
    (h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsDiagonalQuantileCov n f_q)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P.map (Y₀ 0))))
    (h_ident : secondStageModel J β_bar (targetQuantileVec n (P.map (Y₀ 0))) = θ₀) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (twoStageEstimator J β_bar (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (tsAsymptoticNNVariance β_bar D_J (tsDiagonalQuantileCov n f_q))) :=
  tendstoInDistribution_twoStageEstimator_of_firstStage P hY₀
    (posSemidef_tsDiagonalQuantileCov n f_q) h_first hJ_meas hJ_deriv h_ident
/-- Specialization of `tendstoInDistribution_twoStageEstimator_of_firstStage` to
`tsFullQuantileCov n f_q`. -/
theorem tendstoInDistribution_twoStageEstimator_fullCov
    (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) (f_q : Fin n → ℝ) {θ₀ : ℝ}
    (h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n f_q)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P.map (Y₀ 0))))
    (h_ident : secondStageModel J β_bar (targetQuantileVec n (P.map (Y₀ 0))) = θ₀) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (twoStageEstimator J β_bar (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (tsAsymptoticNNVariance β_bar D_J (tsFullQuantileCov n f_q))) :=
  tendstoInDistribution_twoStageEstimator_of_firstStage P hY₀
    (posSemidef_tsFullQuantileCov n f_q) h_first hJ_meas hJ_deriv h_ident
/-- **Multivariate Two-Stage Estimator Asymptotic Normality from First-Stage Convergence**:
$\sqrt{N}(\hat{\boldsymbol{\theta}}_{\mathrm{TS}}(\boldsymbol{y}_N^{(0)}) - \boldsymbol{\theta}_0)
\xrightarrow{d} \mathcal{N}(\boldsymbol{0},
\boldsymbol{\Sigma}_{\mathrm{TS}}(\bar{\boldsymbol{B}}, D_J, \boldsymbol{\Sigma}))$. -/
theorem tendstoInDistribution_multivariateTwoStageEstimator_of_firstStage
    (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) {θ₀ : EuclideanSpace ℝ (Fin d)} (hS : S_quant.PosSemidef)
    (h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 S_quant))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P.map (Y₀ 0))))
    (h_ident : multivariateSecondStageModel J B_bar (targetQuantileVec n (P.map (Y₀ 0))) = θ₀) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (multivariateTwoStageEstimator J B_bar (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (tsMultivariateAsymptoticCov B_bar D_J S_quant)) := by
  let L_B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap B_barᵀ.toEuclideanLin
  have hg_meas : Measurable (multivariateSecondStageModel J B_bar) := by
    have hcomp : multivariateSecondStageModel J B_bar = ⇑L_B ∘ J := by
      rw [multivariateSecondStageModel_def]; ext z k; simp [L_B, Matrix.toLpLin_apply]
    rw [hcomp]; exact L_B.measurable.comp hJ_meas
  have hgY (N : ℕ) : AEMeasurable (fun ω ↦ multivariateSecondStageModel J B_bar
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω))) P :=
    (hg_meas.comp (measurable_firstStageCompression n)).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ hY₀ j)
  have hcov_eq : (B_barᵀ * D_J) * S_quant * (B_barᵀ * D_J)ᵀ =
      tsMultivariateAsymptoticCov B_bar D_J S_quant :=
    (tsMultivariateAsymptoticCov_eq_mul_mul_transpose B_bar D_J S_quant).symm
  rw [← h_ident]
  exact tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hS tendsto_sqrt_natCast_atTop h_first HasLaw.id hgY
    (hasFDerivAt_multivariateSecondStageModel B_bar hJ_deriv) (hcov_eq ▸ HasLaw.id)
/-- **`IsTSMultivariateAsymptoticallyNormal` form of Multivariate Two-Stage Asymptotic
Normality**. -/
theorem isTSMultivariateAsymptoticallyNormal_multivariateTwoStageEstimator
    (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hS : S_quant.PosDef) (hinj : Function.Injective (D_Jᵀ * B_bar).mulVec)
    (h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 S_quant))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P.map (Y₀ 0))))
    (h_ident : multivariateSecondStageModel J B_bar (targetQuantileVec n (P.map (Y₀ 0))) = θ₀) :
    IsTSMultivariateAsymptoticallyNormal P
      (fun _ y ↦ multivariateTwoStageEstimator J B_bar y) Y₀ θ₀
      (tsMultivariateAsymptoticCov B_bar D_J S_quant) :=
  ⟨posDef_tsMultivariateAsymptoticCov hS hinj,
    tendstoInDistribution_multivariateTwoStageEstimator_of_firstStage P hY₀ hS.posSemidef
      h_first hJ_meas hJ_deriv h_ident⟩
end TwoStageNormalityTransfer

end Papers.arxiv_2508_18201

end
