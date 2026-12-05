module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2504_13727.AlignmentTheorem
public import Papers.arxiv_2504_13727.LinearDynamics
public import Papers.arxiv_2504_13727.LowRankSuppression
public import Papers.arxiv_2504_13727.RankOneModels
public import Papers.arxiv_2504_13727.StochasticSpectral

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Weakly vs. Strongly Low-Rank Networks and Input-Inherited Low-Dimensionality (`arXiv:2504.13727`)

Formalization of Appendix A (`\label{SuppComparison}`, lines 929–1017, Eq. `\label{EW0Ostojic}`),
Section 3.4 (line 456), Appendix D (line 1131), and Appendix F supplementary figures
`\label{SuppFigLowDimInput}` (lines 1387–1393) and `\label{SuppFigWeak}`–`\label{SuppFigWeak3}`
(lines 1507–1539) of Yue Wan and Robert Rosenbaum, *High-dimensional dynamics in low-dimensional
networks* (`arXiv:2504.13727`).

## Main declarations

* **Weakly low-rank outer-product scaling vs. strongly low-rank scaling**: `weakLowRankSum`,
  `weakLowRankSum_def`, `weakLowRankSum_apply`, `rank_weakLowRankSum_le`, `norm_vecMulVec`,
  `singularValues_zero_vecMulVec`, `singularValues_zero_weakLowRankSum_one`,
  `norm_weakLowRankSum_le`, `singularValues_weakLowRankSum_le`,
  `not_isStronglyLowRankSeq_of_norm_bdd`, `not_isStronglyLowRankSeq_weakLowRankSum`,
  `not_isStronglyLowRankSeq_weakLowRankSum_add`, `vecMulVec_vs_weakLowRankSum_scaling`,
  `exists_vecMulVec_vs_weakLowRankSum_scaling_witness`.
* **High-dimensional dynamics in weakly low-rank networks regardless of alignment**:
  `isUnit_and_singularValues_one_sub_of_norm_le`, `isHighDimCovarianceSeq_of_norm_le_lt_one`,
  `orthRankOneSVD_colV_transpose_mul_colU`, `orthRankOneCov_isLowDimCovarianceSeq_iff`,
  `orthRankOneCov_isHighDimCovarianceSeq_of_bdd`.
* **Sign-dependent amplification vs. suppression in symmetric rank-one networks**:
  `symmRankOne_steadyStateResponse_aligned`, `norm_symmRankOne_steadyStateResponse_aligned`,
  `symmRankOne_steadyStateResponse_orth`, `norm_symmRankOne_steadyStateResponse_orth`,
  `symmRankOne_pos_amplification`, `symmRankOne_perturbed_le_lt_one_isHighDimCovarianceSeq`,
  `symmRankOne_isHighDimCovarianceSeq_of_le_lt_one`, `symmRankOne_neg_suppression`,
  `strictAntiOn_symmRankOne_suppressionRatio_Ici`, `tendsto_symmRankOne_suppressionRatio_atBot`.
* **Input-inherited low-dimensional dynamics from low-rank input covariance**:
  `rank_quasiSteadyCov_le`, `rank_quasiSteadyCov_mul_transpose_le`,
  `rank_quasiSteadyCov_eq_of_isUnit`, `eigenvalues₀_quasiSteadyCov_pos_iff_lt_rank`,
  `eigenvalues₀_quasiSteadyCov_eq_zero_iff_rank_le`,
  `isLowDimCovarianceSeq_quasiSteadyCov_of_rank_le`,
  `isLowDimCovarianceSeq_quasiSteadyCov_of_isUnit_of_rank_eq`, `posSemidef_vecMulVec_self`,
  `symmRankOne_lowDimInput_inherits_lowDim_with_suppression`.

## Source correspondence

* Appendix A (`\label{SuppComparison}`, lines 960–972, 1015–1017), Eq. `\label{EW0Ostojic}`:
  `weakLowRankSum`, `rank_weakLowRankSum_le`, `norm_weakLowRankSum_le`,
  `singularValues_weakLowRankSum_le`, `not_isStronglyLowRankSeq_weakLowRankSum`,
  `vecMulVec_vs_weakLowRankSum_scaling`.
* Appendix A (line 985) and Appendix F Figure `\ref{SuppFigWeak3}` (lines 1532–1539):
  `isUnit_and_singularValues_one_sub_of_norm_le`, `isHighDimCovarianceSeq_of_norm_le_lt_one`,
  `orthRankOneCov_isHighDimCovarianceSeq_of_bdd`, `orthRankOneCov_isLowDimCovarianceSeq_iff`.
* Appendix A (lines 971, 985–993) and Appendix F Figures `\ref{SuppFigWeak}`,
  `\ref{SuppFigWeak2}`, `\ref{SuppFigscalec}` (lines 1507–1530):
  `symmRankOne_pos_amplification`, `symmRankOne_perturbed_le_lt_one_isHighDimCovarianceSeq`,
  `symmRankOne_neg_suppression`, `strictAntiOn_symmRankOne_suppressionRatio_Ici`,
  `tendsto_symmRankOne_suppressionRatio_atBot`.
* Section 3.4 (line 456), Appendix D (line 1131), and Appendix F Figure `\ref{SuppFigLowDimInput}`
  (lines 1387–1393): `rank_quasiSteadyCov_le`, `rank_quasiSteadyCov_mul_transpose_le`,
  `isLowDimCovarianceSeq_quasiSteadyCov_of_rank_le`,
  `symmRankOne_lowDimInput_inherits_lowDim_with_suppression`.

## Formalization Notes

* **Appendix A (line 1016)**: When comparing Thibeault et al.'s rank-perturbed Gaussian model to
  Ostojic et al.'s weakly low-rank networks, the prose states that Thibeault et al.'s low-rank
  part is defined by Eq. `\eqref{EW0Ostojic}` ($W_0 = N^{-1} \sum_{\mu=1}^r \mathbf{m}_\mu
  \mathbf{n}_\mu^T$) with entries of $\mathbf{m}$ having $\mathcal{O}(1/N)$ variance
  ($\|\mathbf{m}\| \sim \mathcal{O}(1)$) and entries of $\mathbf{n}$ having $\mathcal{O}(1)$
  variance ($\|\mathbf{n}\| \sim \mathcal{O}(\sqrt{N})$), claiming this yields $\mathcal{O}(1/N)$
  entry variance in $W_0$ and $\mathcal{O}(\sqrt{N})$ singular values. Because
  Eq. `\eqref{EW0Ostojic}` already divides by $N$, substituting those vectors into
  Eq. `\eqref{EW0Ostojic}` divides by $N$ a second time, giving $\mathcal{O}(1/N^3)$ entry variance
  and vanishing leading singular value $\|\mathbf{m}\|\,\|\mathbf{n}\| / N \sim
  \mathcal{O}(1/\sqrt{N}) \to 0$; the intended $\mathcal{O}(\sqrt{N})$ strongly low-rank scaling
  corresponds to the un-divided outer product $\mathbf{m}\mathbf{n}^T$, formalized in
  `vecMulVec_vs_weakLowRankSum_scaling` and `exists_vecMulVec_vs_weakLowRankSum_scaling_witness`.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2504_13727

section PrivateHelpers
private lemma inner_withLp_eq_dotProduct {N : ℕ} (a b : Fin N → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma norm_withLp_eq_one_of_dotProduct {N : ℕ} {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) :
    ‖WithLp.toLp 2 u‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_withLp_eq_dotProduct, hu]
  exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 u)])
private lemma toEuclideanLin_one_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]
private lemma toEuclideanLin_vecMulVec {N : ℕ} (a b : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (Matrix.vecMulVec a b).toEuclideanLin x = ⟪WithLp.toLp 2 b, x⟫_ℝ • WithLp.toLp 2 a := by
  ext i
  have hi : ⟪WithLp.toLp 2 b, x⟫_ℝ = b ⬝ᵥ x.ofLp := by
    simpa [WithLp.toLp_ofLp] using inner_withLp_eq_dotProduct b x.ofLp
  rw [hi]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, vecMulVec_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_toLp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma singularValues_le_opNorm_nat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    A.toEuclideanLin.singularValues k ≤ ‖A‖ :=
  LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg A) (fun x ↦ by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x) k
private lemma l2_opNorm_eq_singularValues_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  refine le_antisymm ?_ (singularValues_le_opNorm_nat A 0)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (A.toEuclideanLin.singularValues_nonneg 0) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  exact A.toEuclideanLin.norm_apply_le_singularValues_mul_norm (by simp)
private lemma isCompactSVD_zero_rank_zero (N : ℕ) :
    (⟨0, Fin.elim0, 0⟩ : CompactSVD N N 0).IsCompactSVD (0 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [CompactSVD.isCompactSVD_iff]
  exact ⟨by ext i; exact i.elim0, by ext i; exact i.elim0, fun k ↦ k.elim0,
    by ext; simp [CompactSVD.eval_apply]⟩
private lemma finrank_range_toEuclideanLin_eq_rank {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = A.rank := by
  let e : (Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
  have hcomp : A.toEuclideanLin = e.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.symm.toLinearMap := by
    ext x i; rfl
  rw [Matrix.rank, hcomp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ e.symm.range, LinearEquiv.finrank_map_eq]
private lemma symmRankOne_one_sub_norm_ge {N : ℕ} {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hc : m₀ ≤ 1 - c) (h1 : m₀ ≤ 1) (x : EuclideanSpace ℝ (Fin N)) :
    m₀ * ‖x‖ ≤ ‖(1 - c • Matrix.vecMulVec u u).toEuclideanLin x‖ := by
  let u₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  have hu₂ : ‖u₂‖ = 1 := norm_withLp_eq_one_of_dotProduct hu
  let αx : ℝ := ⟪u₂, x⟫_ℝ; let y : EuclideanSpace ℝ (Fin N) := x - αx • u₂
  have huy : ⟪u₂, y⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
    exact sub_self αx
  have hx_split : x = αx • u₂ + y := by simp [y]
  have hx_sq : ‖x‖ ^ 2 = αx ^ 2 + ‖y‖ ^ 2 := by
    conv_lhs => rw [hx_split]
    rw [norm_add_sq_real, real_inner_smul_left, huy, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hu₂, mul_one, sq_abs]
  have hact : (1 - c • Matrix.vecMulVec u u).toEuclideanLin x = ((1 - c) * αx) • u₂ + y := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
      toEuclideanLin_vecMulVec]
    change x - c • (αx • u₂) = ((1 - c) * αx) • u₂ + y
    rw [hx_split, smul_smul]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hact_sq : ‖(1 - c • Matrix.vecMulVec u u).toEuclideanLin x‖ ^ 2 =
      ((1 - c) * αx) ^ 2 + ‖y‖ ^ 2 := by
    rw [hact, norm_add_sq_real, real_inner_smul_left, huy, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hu₂, mul_one, sq_abs]
  refine (pow_le_pow_iff_left₀ (mul_nonneg hm₀ (norm_nonneg x)) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, hx_sq, hact_sq, mul_add, mul_pow]
  have hm₀_sq : m₀ ^ 2 ≤ 1 := by nlinarith
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₀ hc 2) (sq_nonneg αx))
    (by simpa using mul_le_mul_of_nonneg_right hm₀_sq (sq_nonneg ‖y‖))
end PrivateHelpers

/-! ### 1. Weakly Low-Rank Scaling vs. Strongly Low-Rank Scaling -/
section WeakLowRankScaling
/-- Normalized sum of `r` outer products `(N : ℝ)⁻¹ • ∑ μ : Fin r, vecMulVec (mVec μ) (nVec μ)`. -/
noncomputable def weakLowRankSum {N r : ℕ} (mVec nVec : Fin r → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := (N : ℝ)⁻¹ • ∑ μ : Fin r, Matrix.vecMulVec (mVec μ) (nVec μ)
/-- Definitional expansion of `weakLowRankSum`. -/
theorem weakLowRankSum_def {N r : ℕ} (mVec nVec : Fin r → Fin N → ℝ) :
    weakLowRankSum mVec nVec = (N : ℝ)⁻¹ • ∑ μ : Fin r, Matrix.vecMulVec (mVec μ) (nVec μ) := rfl
/-- Entrywise formula for `weakLowRankSum`. -/
@[simp, grind =] theorem weakLowRankSum_apply {N r : ℕ} (mVec nVec : Fin r → Fin N → ℝ)
    (i j : Fin N) : weakLowRankSum mVec nVec i j = (N : ℝ)⁻¹ * ∑ μ : Fin r, mVec μ i * nVec μ j :=
  by simp [weakLowRankSum_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- The matrix rank of `weakLowRankSum mVec nVec` is at most `r`. -/
theorem rank_weakLowRankSum_le {N r : ℕ} (mVec nVec : Fin r → Fin N → ℝ) :
    (weakLowRankSum mVec nVec).rank ≤ r := by
  let L : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun i μ ↦ (N : ℝ)⁻¹ * mVec μ i
  let R : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun μ j ↦ nVec μ j
  have hfac : weakLowRankSum mVec nVec = L * R := by
    ext i j; simp [L, R, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  exact hfac ▸ (Matrix.rank_mul_le_left L R).trans L.rank_le_width
/-- Euclidean operator norm of a rank-one outer product `vecMulVec m n`. -/
theorem norm_vecMulVec {N : ℕ} (m n : Fin N → ℝ) :
    ‖Matrix.vecMulVec m n‖ = ‖WithLp.toLp 2 m‖ * ‖WithLp.toLp 2 n‖ := by
  let m₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 m
  let n₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 n
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_vecMulVec, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm n₂ x) (norm_nonneg m₂)).trans_eq
      (by ring)
  · by_cases hn : n₂ = 0
    · change ‖m₂‖ * ‖n₂‖ ≤ _; rw [hn, norm_zero, mul_zero]; exact norm_nonneg _
    · have hn_pos : 0 < ‖n₂‖ := norm_pos_iff.mpr hn
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec m n)).le_opNorm n₂
      rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_vecMulVec, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hle
      exact le_of_mul_le_mul_right
        (by linarith [show ‖n₂‖ ^ 2 * ‖m₂‖ = ‖m₂‖ * ‖n₂‖ * ‖n₂‖ by ring]) hn_pos
/-- Leading singular value of `vecMulVec m n` equals `‖toLp 2 m‖ * ‖toLp 2 n‖`. -/
theorem singularValues_zero_vecMulVec {N : ℕ} (m n : Fin N → ℝ) :
    (Matrix.vecMulVec m n).toEuclideanLin.singularValues 0 =
      ‖WithLp.toLp 2 m‖ * ‖WithLp.toLp 2 n‖ := by
  rw [← l2_opNorm_eq_singularValues_zero, norm_vecMulVec]
/-- Leading singular value of a single-term `weakLowRankSum` equals `‖toLp 2 m‖ * ‖toLp 2 n‖ / N`.
-/
theorem singularValues_zero_weakLowRankSum_one {N : ℕ} (m n : Fin N → ℝ) :
    (weakLowRankSum (fun _ : Fin 1 ↦ m) (fun _ : Fin 1 ↦ n)).toEuclideanLin.singularValues 0 =
      ‖WithLp.toLp 2 m‖ * ‖WithLp.toLp 2 n‖ / (N : ℝ) := by
  have heq : weakLowRankSum (fun _ : Fin 1 ↦ m) (fun _ : Fin 1 ↦ n) =
      (N : ℝ)⁻¹ • Matrix.vecMulVec m n := by
    rw [weakLowRankSum_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [← l2_opNorm_eq_singularValues_zero, heq, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_vecMulVec, div_eq_inv_mul]
/-- Operator-norm bound on `weakLowRankSum mVec nVec` when each factor vector has Euclidean norm
bounded by `O(√N)`. -/
theorem norm_weakLowRankSum_le {N r : ℕ} {mVec nVec : Fin r → Fin N → ℝ} {C_m C_n : ℝ}
    (hCm : 0 ≤ C_m) (hCn : 0 ≤ C_n)
    (hm : ∀ μ : Fin r, ‖WithLp.toLp 2 (mVec μ)‖ ≤ C_m * Real.sqrt N)
    (hn : ∀ μ : Fin r, ‖WithLp.toLp 2 (nVec μ)‖ ≤ C_n * Real.sqrt N) :
    ‖weakLowRankSum mVec nVec‖ ≤ (r : ℝ) * C_m * C_n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [weakLowRankSum_def, Nat.cast_zero, _root_.inv_zero, zero_smul, norm_zero]; positivity
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    rw [weakLowRankSum_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * ‖∑ μ : Fin r, Matrix.vecMulVec (mVec μ) (nVec μ)‖
        ≤ (N : ℝ)⁻¹ * ∑ μ : Fin r, ‖Matrix.vecMulVec (mVec μ) (nVec μ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _μ : Fin r, (C_m * Real.sqrt N) * (C_n * Real.sqrt N) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ ↦ ?_)
            (inv_nonneg.mpr hN_pos.le)
          rw [norm_vecMulVec]; exact mul_le_mul (hm μ) (hn μ) (norm_nonneg _) (by positivity)
      _ = (N : ℝ)⁻¹ * ((r : ℝ) * (C_m * C_n * (Real.sqrt N * Real.sqrt N))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (r : ℝ) * C_m * C_n := by rw [hsq]; field_simp [hN_pos.ne']
/-- Uniform `O(1)` upper bound on every singular value of `weakLowRankSum mVec nVec` when each
factor vector has Euclidean norm bounded by `O(√N)`. -/
theorem singularValues_weakLowRankSum_le {N r : ℕ} {mVec nVec : Fin r → Fin N → ℝ} {C_m C_n : ℝ}
    (hCm : 0 ≤ C_m) (hCn : 0 ≤ C_n)
    (hm : ∀ μ : Fin r, ‖WithLp.toLp 2 (mVec μ)‖ ≤ C_m * Real.sqrt N)
    (hn : ∀ μ : Fin r, ‖WithLp.toLp 2 (nVec μ)‖ ≤ C_n * Real.sqrt N) (k : ℕ) :
    (weakLowRankSum mVec nVec).toEuclideanLin.singularValues k ≤ (r : ℝ) * C_m * C_n :=
  (singularValues_le_opNorm_nat _ k).trans (norm_weakLowRankSum_le hCm hCn hm hn)
/-- Any matrix sequence with eventually bounded Euclidean operator norm fails to be strongly
low-rank of any rank `r'`. -/
theorem not_isStronglyLowRankSeq_of_norm_bdd {W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    {B : ℝ} (hB : ∀ᶠ N in atTop, ‖W N‖ ≤ B) (r' : ℕ) : ¬ IsStronglyLowRankSeq r' W := by
  intro hstrong; rw [isStronglyLowRankSeq_iff_tendsto] at hstrong
  obtain ⟨hr', _, hdiv, _⟩ := hstrong
  obtain ⟨N, hNB, hNbig⟩ := (hB.and ((tendsto_atTop.mp (hdiv 0 hr')) (max B 0 + 1))).exists
  linarith [le_max_left B 0, (singularValues_le_opNorm_nat (W N) 0).trans hNB]
/-- A `1/N`-normalized outer-product sum with `O(√N)`-norm factor vectors is never strongly
low-rank for any target rank `r'`. -/
theorem not_isStronglyLowRankSeq_weakLowRankSum {r : ℕ}
    (mVec nVec : (N : ℕ) → Fin r → Fin N → ℝ) {C_m C_n : ℝ} (hCm : 0 ≤ C_m) (hCn : 0 ≤ C_n)
    (hm : ∀ᶠ N in atTop, ∀ μ : Fin r, ‖WithLp.toLp 2 (mVec N μ)‖ ≤ C_m * Real.sqrt N)
    (hn : ∀ᶠ N in atTop, ∀ μ : Fin r, ‖WithLp.toLp 2 (nVec N μ)‖ ≤ C_n * Real.sqrt N) (r' : ℕ) :
    ¬ IsStronglyLowRankSeq r' (fun N ↦ weakLowRankSum (mVec N) (nVec N)) :=
  not_isStronglyLowRankSeq_of_norm_bdd (B := (r : ℝ) * C_m * C_n)
    ((hm.and hn).mono fun _ ⟨hmN, hnN⟩ ↦ norm_weakLowRankSum_le hCm hCn hmN hnN) r'
/-- Adding an eventually operator-norm-bounded perturbation `W₁ N` to `weakLowRankSum` preserves
failure of `IsStronglyLowRankSeq` for every `r'`. -/
theorem not_isStronglyLowRankSeq_weakLowRankSum_add {r : ℕ}
    (mVec nVec : (N : ℕ) → Fin r → Fin N → ℝ) (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {C_m C_n ρ : ℝ} (hCm : 0 ≤ C_m) (hCn : 0 ≤ C_n)
    (hm : ∀ᶠ N in atTop, ∀ μ : Fin r, ‖WithLp.toLp 2 (mVec N μ)‖ ≤ C_m * Real.sqrt N)
    (hn : ∀ᶠ N in atTop, ∀ μ : Fin r, ‖WithLp.toLp 2 (nVec N μ)‖ ≤ C_n * Real.sqrt N)
    (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ) (r' : ℕ) :
    ¬ IsStronglyLowRankSeq r' (fun N ↦ weakLowRankSum (mVec N) (nVec N) + W₁ N) :=
  not_isStronglyLowRankSeq_of_norm_bdd (B := (r : ℝ) * C_m * C_n + ρ)
    ((hm.and (hn.and hW₁)).mono fun _ ⟨hmN, hnN, hW₁N⟩ ↦
      (norm_add_le _ _).trans (add_le_add (norm_weakLowRankSum_le hCm hCn hmN hnN) hW₁N)) r'
/-- Scaling contrast between un-divided outer products `vecMulVec (m N) (n N)` and `1/N`-divided
`weakLowRankSum` when `‖toLp 2 (m N)‖ = c_m > 0` and `‖toLp 2 (n N)‖ = c_n * √N > 0`: the
un-divided outer product has leading singular value `c_m * c_n * √N → +∞`
(`IsStronglyLowRankSeq 1`), whereas `weakLowRankSum` divides by `N` to give `c_m * c_n / √N → 0`. -/
theorem vecMulVec_vs_weakLowRankSum_scaling
    (m n : (N : ℕ) → Fin N → ℝ) {c_m c_n : ℝ} (hcm : 0 < c_m) (hcn : 0 < c_n)
    (hm : ∀ᶠ N in atTop, ‖WithLp.toLp 2 (m N)‖ = c_m)
    (hn : ∀ᶠ N in atTop, ‖WithLp.toLp 2 (n N)‖ = c_n * Real.sqrt N) :
    (∀ᶠ N in atTop, (Matrix.vecMulVec (m N) (n N)).toEuclideanLin.singularValues 0 =
        c_m * c_n * Real.sqrt N) ∧
    IsStronglyLowRankSeq 1 (fun N ↦ Matrix.vecMulVec (m N) (n N)) ∧
    (∀ᶠ N in atTop,
      (weakLowRankSum (fun _ : Fin 1 ↦ m N) (fun _ : Fin 1 ↦ n N)).toEuclideanLin.singularValues 0 =
        c_m * c_n / Real.sqrt N) ∧
    Tendsto (fun N ↦ (weakLowRankSum (fun _ : Fin 1 ↦ m N)
      (fun _ : Fin 1 ↦ n N)).toEuclideanLin.singularValues 0) atTop (𝓝 0) ∧
    (∀ r' : ℕ, ¬ IsStronglyLowRankSeq r'
      (fun N ↦ weakLowRankSum (fun _ : Fin 1 ↦ m N) (fun _ : Fin 1 ↦ n N))) := by
  have hsv_un : ∀ᶠ N in atTop,
      (Matrix.vecMulVec (m N) (n N)).toEuclideanLin.singularValues 0 = c_m * c_n * Real.sqrt N := by
    filter_upwards [hm, hn] with N hmN hnN; rw [singularValues_zero_vecMulVec, hmN, hnN]; ring
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hstrong : IsStronglyLowRankSeq 1 (fun N ↦ Matrix.vecMulVec (m N) (n N)) := by
    rw [isStronglyLowRankSeq_iff_tendsto]
    refine ⟨le_rfl, eventually_ge_atTop 1, fun k hk ↦ ?_, 0, le_rfl,
      Eventually.of_forall fun N j hj ↦ ?_⟩
    · obtain rfl : k = 0 := by omega
      exact (hsqrt_top.const_mul_atTop (mul_pos hcm hcn)).congr' (hsv_un.mono fun _ h ↦ h.symm)
    · have hrank : Module.finrank ℝ (LinearMap.range (Matrix.vecMulVec (m N) (n N)).toEuclideanLin)
          ≤ (j : ℕ) := by
        rw [finrank_range_toEuclideanLin_eq_rank]
        exact (Matrix.rank_vecMulVec_le (m N) (n N)).trans hj
      let T := (Matrix.vecMulVec (m N) (n N)).toEuclideanLin
      exact (T.singularValues_eq_zero_iff_le_finrank_range.mpr hrank).le
  have hsv_div : ∀ᶠ N in atTop,
      (weakLowRankSum (fun _ : Fin 1 ↦ m N) (fun _ : Fin 1 ↦ n N)).toEuclideanLin.singularValues 0 =
        c_m * c_n / Real.sqrt N := by
    filter_upwards [hm, hn, eventually_gt_atTop 0] with N hmN hnN hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [singularValues_zero_weakLowRankSum_one, hmN, hnN]
    calc c_m * (c_n * Real.sqrt N) / (N : ℝ)
        = c_m * (c_n * Real.sqrt N) / (Real.sqrt N * Real.sqrt N) := by
            rw [Real.mul_self_sqrt hN_pos.le]
      _ = c_m * c_n / Real.sqrt N := by field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
  have htend0 : Tendsto (fun N ↦ (weakLowRankSum (fun _ : Fin 1 ↦ m N)
      (fun _ : Fin 1 ↦ n N)).toEuclideanLin.singularValues 0) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (c_m * c_n) * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (c_m * c_n)
    exact h0.congr' (hsv_div.mono fun N hN ↦ by dsimp only; rw [hN, div_eq_mul_inv])
  refine ⟨hsv_un, hstrong, hsv_div, htend0, fun r' ↦ not_isStronglyLowRankSeq_of_norm_bdd (B := 1)
    (((tendsto_order.mp htend0).2 1 one_pos).mono fun N hN ↦ ?_) r'⟩
  rw [l2_opNorm_eq_singularValues_zero]; exact hN.le
/-- Concrete vector-sequence witness (`m N i = (√N)⁻¹`, `n N i = 1`) realizing the `O(√N)` vs.
`O(1/√N)` scaling divergence between `vecMulVec` and `weakLowRankSum`. -/
theorem exists_vecMulVec_vs_weakLowRankSum_scaling_witness :
    let m : (N : ℕ) → Fin N → ℝ := fun N _ ↦ (Real.sqrt N)⁻¹
    let n : (N : ℕ) → Fin N → ℝ := fun _ _ ↦ 1
    (∀ᶠ N in atTop, ‖WithLp.toLp 2 (m N)‖ = 1) ∧
    (∀ᶠ N in atTop, ‖WithLp.toLp 2 (n N)‖ = Real.sqrt N) ∧
    IsStronglyLowRankSeq 1 (fun N ↦ Matrix.vecMulVec (m N) (n N)) ∧
    Tendsto (fun N ↦ (weakLowRankSum (fun _ : Fin 1 ↦ m N)
      (fun _ : Fin 1 ↦ n N)).toEuclideanLin.singularValues 0) atTop (𝓝 0) := by
  intro m n
  have hm : ∀ᶠ N in atTop, ‖WithLp.toLp 2 (m N)‖ = 1 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : ‖WithLp.toLp 2 (m N)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [m, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_pow, Real.sq_sqrt hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 (m N))])
  have hn : ∀ᶠ N in atTop, ‖WithLp.toLp 2 (n N)‖ = 1 * Real.sqrt N :=
    Eventually.of_forall fun N ↦ (one_mul (Real.sqrt N)).symm ▸
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
        (by rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg N)]; simp [n])
  obtain ⟨_, hstrong, _, htend0, _⟩ := vecMulVec_vs_weakLowRankSum_scaling m n one_pos one_pos hm hn
  exact ⟨hm, hn.mono fun N h ↦ by simpa only [one_mul] using h, hstrong, htend0⟩
end WeakLowRankScaling

/-! ### 2. High-Dimensional Dynamics in Weakly Low-Rank Networks Regardless of Alignment -/
section WeakLowRankHighDim
/-- When `‖W‖ ≤ α < 1`, `1 - W` is invertible and all `N` singular values of `1 - W` lie in
`[1 - α, 1 + α]`. -/
theorem isUnit_and_singularValues_one_sub_of_norm_le {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {α : ℝ} (hα : α < 1) (hW : ‖W‖ ≤ α) :
    IsUnit (1 - W) ∧ ∀ k : ℕ, k < N →
      1 - α ≤ (1 - W).toEuclideanLin.singularValues k ∧
        (1 - W).toEuclideanLin.singularValues k ≤ 1 + α := by
  refine ⟨⟨Units.oneSub W (lt_of_le_of_lt hW hα), rfl⟩, fun k hk ↦ ?_⟩
  have hlo := singularValues_one_sub_add_ge_of_lt_sub_rank (isCompactSVD_zero_rank_zero N) W
    (m := k) (by omega)
  have hhi := singularValues_one_sub_add_le_of_rank_le (isCompactSVD_zero_rank_zero N) W
    (m := k) (Nat.zero_le k)
  rw [zero_add] at hlo hhi; exact ⟨by linarith, by linarith⟩
/-- Any network sequence with sub-unit operator norm `‖W N‖ ≤ α < 1` eventually has invertible
`1 - W N`, singular values uniformly trapped in `[1 - α, 1 + α]`, and high-dimensional isotropic
quasi-steady covariance `v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)` regardless of singular-vector
alignment. -/
theorem isHighDimCovarianceSeq_of_norm_le_lt_one
    (W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (v : ℕ → ℝ) {α : ℝ}
    (hα : α < 1) (hW : ∀ᶠ N in atTop, ‖W N‖ ≤ α) (hv : ∀ᶠ N in atTop, 0 < v N) :
    (∀ᶠ N in atTop, IsUnit (1 - W N)) ∧
      (∀ᶠ N in atTop, ∀ k : ℕ, k < N →
        1 - α ≤ (1 - W N).toEuclideanLin.singularValues k ∧
          (1 - W N).toEuclideanLin.singularValues k ≤ 1 + α) ∧
      IsHighDimCovarianceSeq (fun N ↦ isHermitian_smul_inv_mul_transpose (v N) (1 - W N)) := by
  have hboth := hW.mono fun N hWN ↦ isUnit_and_singularValues_one_sub_of_norm_le hα hWN
  refine ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2, ?_⟩
  rw [isHighDimCovarianceSeq_iff]; intro hlow
  have h0 := tendsto_last_singularValue_of_isLowDimCovarianceSeq
    (fun N ↦ (⟨0, Fin.elim0, 0⟩ : CompactSVD N N 0)) W W v
    (Eventually.of_forall fun N ↦ by simp [CompactSVD.eval_def])
    (Eventually.of_forall fun N ↦ by
      simpa [CompactSVD.eval_def] using isCompactSVD_zero_rank_zero N)
    hW (hboth.mono fun _ h ↦ h.1) hv hlow
  obtain ⟨N, hN1, hNsv, hNlt⟩ := ((eventually_gt_atTop 0).and ((hboth.mono fun _ h ↦ h.2).and
    ((tendsto_order.mp h0).2 (1 - α) (by linarith)))).exists
  linarith [(hNsv (N - 1) (by omega)).1]
/-- Vanishing singular-vector overlap `(orthRankOneSVD u v c).Vᵀ * (orthRankOneSVD u v c).U = 0`
for orthogonal vectors `u ⬝ᵥ v = 0`. -/
theorem orthRankOneSVD_colV_transpose_mul_colU {N : ℕ} {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0)
    (c : ℝ) : (orthRankOneSVD u v c).Vᵀ * (orthRankOneSVD u v c).U = 0 := by
  ext p q; fin_cases p; fin_cases q
  simp only [orthRankOneSVD_U, orthRankOneSVD_V, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.zero_apply]
  calc ∑ x : Fin N, v x * ((if 0 ≤ c then (1 : ℝ) else -1) * u x)
      = (if 0 ≤ c then (1 : ℝ) else -1) * (u ⬝ᵥ v) := by
          rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [huv, mul_zero]
/-- Necessary and sufficient condition for low-dimensional isotropic covariance in the orthogonal
non-normal rank-one model (`P = 0`): `orthRankOneCov (u N) (v N) (c N)` satisfies
`IsLowDimCovarianceSeq` if and only if `|c N| → +∞`. -/
theorem orthRankOneCov_isLowDimCovarianceSeq_iff
    (u v : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ)
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hv : ∀ᶠ N in atTop, v N ⬝ᵥ v N = 1)
    (huv : ∀ᶠ N in atTop, u N ⬝ᵥ v N = 0) :
    IsLowDimCovarianceSeq (fun N ↦ orthRankOneCov_isHermitian (u N) (v N) (c N)) ↔
      Tendsto (fun N ↦ |c N|) atTop atTop := by
  refine ⟨fun hlow ↦ ?_, orthRankOneCov_isLowDimCovarianceSeq u v c hu hv huv⟩
  rw [tendsto_atTop]; intro B; by_contra hnot; rw [Filter.not_eventually] at hnot
  let C : ℝ := max B 0; have hC0 : 0 ≤ C := le_max_right B 0
  rcases hlow with ⟨r, hr1, _, _, hratio⟩
  have hpos : 0 < (orthRankOneEigPlus C)⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le one_pos (one_le_orthRankOneEigPlus C))
  have hlim := (tendsto_order.mp (hratio 0 r hr1 le_rfl)).2 (orthRankOneEigPlus C)⁻¹ hpos
  have hfreq : ∃ᶠ N in atTop, |c N| ≤ C :=
    hnot.mono fun N hN ↦ (lt_of_not_ge hN).le.trans (le_max_left B 0)
  obtain ⟨N, hNB, hNu, hNv, hNuv, hNbig, hNlt⟩ :=
    (hfreq.and_eventually (hu.and (hv.and (huv.and ((eventually_gt_atTop (r + 1)).and
      hlim))))).exists
  have hrN : r < N := by omega
  have h0N : 0 < N := by omega
  rw [dite_eq_left_of_eq_true (eq_true ⟨hrN, h0N⟩)] at hNlt
  obtain ⟨hplus, _, hmid⟩ := orthRankOneCov_eigenvalues₀ hNu hNv hNuv (by omega) (c N)
  have heig0 : (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
      (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩) = orthRankOneEigPlus (c N) := by
    simpa using hplus
  have heigr : (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
      (Fin.cast (Fintype.card_fin N).symm ⟨r, hrN⟩) = 1 := by
    simpa using hmid r hr1 (by omega)
  rw [heig0, heigr, one_div] at hNlt
  have hle_plus : orthRankOneEigPlus (c N) ≤ orthRankOneEigPlus C := by
    rw [orthRankOneEigPlus_def, orthRankOneEigPlus_def]
    have hsq : c N ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (c N), ← sq_abs C]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg hC0]) 2
    have hsqrt : Real.sqrt (c N ^ 2 / 4 + 1) ≤ Real.sqrt (C ^ 2 / 4 + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul : |c N| * Real.sqrt (c N ^ 2 / 4 + 1) ≤ |C| * Real.sqrt (C ^ 2 / 4 + 1) :=
      mul_le_mul (by rwa [abs_of_nonneg hC0]) hsqrt (Real.sqrt_nonneg _) (abs_nonneg C)
    linarith
  linarith [inv_anti₀ (lt_of_lt_of_le one_pos (one_le_orthRankOneEigPlus (c N))) hle_plus]
/-- Even with identically zero singular-vector overlap (`P N = 0`), bounded non-normal rank-one
weights `|c N| ≤ C` (for any `C : ℝ`, however large) produce high-dimensional isotropic
steady-state covariance. -/
theorem orthRankOneCov_isHighDimCovarianceSeq_of_bdd
    (u v : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ) {C : ℝ}
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hv : ∀ᶠ N in atTop, v N ⬝ᵥ v N = 1)
    (huv : ∀ᶠ N in atTop, u N ⬝ᵥ v N = 0) (hc : ∀ᶠ N in atTop, |c N| ≤ C) :
    IsHighDimCovarianceSeq (fun N ↦ orthRankOneCov_isHermitian (u N) (v N) (c N)) := by
  rw [isHighDimCovarianceSeq_iff, orthRankOneCov_isLowDimCovarianceSeq_iff u v c hu hv huv]
  intro htop; obtain ⟨N, hNC, hNgt⟩ := (hc.and ((tendsto_atTop.mp htop) (C + 1))).exists; linarith
end WeakLowRankHighDim

/-! ### 3. Sign-Dependent Amplification vs. Suppression in Symmetric Rank-One Networks -/
section SignDependentSymmetricRankOne
/-- Exact steady-state response `(1 - c)⁻¹ • toLp 2 u` to an aligned input `toLp 2 u` in a
symmetric rank-one network `c • vecMulVec u u` (`u ⬝ᵥ u = 1`, `c ≠ 1`). -/
theorem symmRankOne_steadyStateResponse_aligned {N : ℕ} {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c ≠ 1) : steadyStateResponse (c • Matrix.vecMulVec u u) (WithLp.toLp 2 u) =
      (1 - c)⁻¹ • WithLp.toLp 2 u := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [steadyStateResponse_def, symmRankOne_one_sub_inv hu hc, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    toEuclideanLin_vecMulVec, inner_withLp_eq_dotProduct, hu, one_smul]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1c]; ring
/-- Norm `(1 - c)⁻¹` of the aligned steady-state response for `u ⬝ᵥ u = 1` and `c < 1`. -/
theorem norm_symmRankOne_steadyStateResponse_aligned {N : ℕ} {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c < 1) :
    ‖steadyStateResponse (c • Matrix.vecMulVec u u) (WithLp.toLp 2 u)‖ = (1 - c)⁻¹ := by
  rw [symmRankOne_steadyStateResponse_aligned hu hc.ne, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), norm_withLp_eq_one_of_dotProduct hu,
    mul_one]
/-- Exact steady-state response `toLp 2 w` to any orthogonal input `w` (`u ⬝ᵥ w = 0`) in a
symmetric rank-one network `c • vecMulVec u u` (`u ⬝ᵥ u = 1`, `c ≠ 1`). -/
theorem symmRankOne_steadyStateResponse_orth {N : ℕ} {u w : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (huw : u ⬝ᵥ w = 0) {c : ℝ} (hc : c ≠ 1) :
    steadyStateResponse (c • Matrix.vecMulVec u u) (WithLp.toLp 2 w) = WithLp.toLp 2 w := by
  rw [steadyStateResponse_def, symmRankOne_one_sub_inv hu hc, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    toEuclideanLin_vecMulVec, inner_withLp_eq_dotProduct, huw, zero_smul, smul_zero, add_zero]
/-- Unit steady-state response norm `1` for any unit input `w` orthogonal to `u` (`u ⬝ᵥ w = 0`,
`w ⬝ᵥ w = 1`, `c ≠ 1`). -/
theorem norm_symmRankOne_steadyStateResponse_orth {N : ℕ} {u w : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (huw : u ⬝ᵥ w = 0) (hw : w ⬝ᵥ w = 1) {c : ℝ} (hc : c ≠ 1) :
    ‖steadyStateResponse (c • Matrix.vecMulVec u u) (WithLp.toLp 2 w)‖ = 1 := by
  rw [symmRankOne_steadyStateResponse_orth hu huw hc, norm_withLp_eq_one_of_dotProduct hw]
/-- Positive-weight amplification regime (`0 < c < 1`): `W₀ = c • vecMulVec u u` has spectral
stability margin `1 - c`, amplifies unit aligned inputs (`‖steadyStateResponse W₀ u‖ = (1 - c)⁻¹`,
strictly above `1`), and exceeds the unit response to any orthogonal unit input `w`. -/
theorem symmRankOne_pos_amplification {N : ℕ} {u w : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (huw : u ⬝ᵥ w = 0) (hw : w ⬝ᵥ w = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let W₀ := c • Matrix.vecMulVec u u
    HasSpectralStabilityMargin W₀ (1 - c) ∧
      ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ = (1 - c)⁻¹ ∧
      1 < ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ ∧
      ‖steadyStateResponse W₀ (WithLp.toLp 2 w)‖ < ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ := by
  intro W₀
  have hmargin : HasSpectralStabilityMargin W₀ (1 - c) :=
    (symmRankOne_hasSpectralStabilityMargin_iff hu c (1 - c)).mpr
      ⟨by linarith, by linarith, fun _ ↦ by linarith⟩
  have hnorm_u := norm_symmRankOne_steadyStateResponse_aligned hu hc1
  have hnorm_w := norm_symmRankOne_steadyStateResponse_orth hu huw hw hc1.ne
  have hgt1 : 1 < (1 - c)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  exact ⟨hmargin, hnorm_u, hnorm_u ▸ hgt1, by rw [hnorm_w, hnorm_u]; exact hgt1⟩
/-- Perturbed symmetric rank-one networks `W N = c N • vecMulVec (u N) (u N) + W₁ N` with
`c N ≤ c_max < 1` and `‖W₁ N‖ ≤ ρ < min (1 - c_max) 1` eventually have invertible `1 - W N` and
high-dimensional isotropic covariance `(1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ`, covering both positive
amplifying weights (`0 < c_max < 1`) and negative suppressing weights. -/
theorem symmRankOne_perturbed_le_lt_one_isHighDimCovarianceSeq
    (u : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ) (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {c_max ρ : ℝ} (hc_lt : c_max < 1) (hρ : ρ < min (1 - c_max) 1)
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hc : ∀ᶠ N in atTop, c N ≤ c_max)
    (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ) :
    let W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ :=
      fun N ↦ c N • Matrix.vecMulVec (u N) (u N) + W₁ N
    (∀ᶠ N in atTop, IsUnit (1 - W N)) ∧
      IsHighDimCovarianceSeq (fun N ↦ isHermitian_inv_mul_transpose_self (1 - W N)) := by
  intro W; let m₀ : ℝ := min (1 - c_max) 1
  have hm₀_pos : 0 < m₀ := lt_min (by linarith) one_pos
  have hgap : 0 < m₀ - ρ := sub_pos.mpr hρ
  have hcoercive : ∀ {N : ℕ}, u N ⬝ᵥ u N = 1 → c N ≤ c_max → ‖W₁ N‖ ≤ ρ →
      ∀ x : EuclideanSpace ℝ (Fin N), (m₀ - ρ) * ‖x‖ ≤ ‖(1 - W N).toEuclideanLin x‖ := by
    intro N huN hcN hW₁N x
    have hW₀_ge := symmRankOne_one_sub_norm_ge huN (c := c N) hm₀_pos.le
      ((min_le_left _ _).trans (by linarith)) (min_le_right _ _) x
    have hW₁_le : ‖(W₁ N).toEuclideanLin x‖ ≤ ρ * ‖x‖ := by
      rw [← Matrix.toEuclideanCLM_apply]
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (W₁ N)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (by rwa [Matrix.l2_opNorm_toEuclideanCLM]) (norm_nonneg x))
    have hsub : (1 - W N).toEuclideanLin x =
        (1 - c N • Matrix.vecMulVec (u N) (u N)).toEuclideanLin x - (W₁ N).toEuclideanLin x := by
      simp only [W, sub_add_eq_sub_sub, map_sub, LinearMap.sub_apply]
    have htri := norm_add_le ((1 - W N).toEuclideanLin x) ((W₁ N).toEuclideanLin x)
    rw [hsub, sub_add_cancel, ← hsub] at htri; linarith [sub_mul m₀ ρ ‖x‖]
  have hunit_and_sv : ∀ᶠ N in atTop, IsUnit (1 - W N) ∧
      (0 < N → m₀ - ρ ≤ (1 - W N).toEuclideanLin.singularValues (N - 1)) := by
    filter_upwards [hu, hc, hW₁] with N huN hcN hW₁N
    have hinj : Function.Injective (1 - W N).toEuclideanLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      have hle := hcoercive huN hcN hW₁N x; rw [LinearMap.mem_ker.mp hx, norm_zero] at hle
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hgap)
    have hu_det : IsUnit (1 - W N) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
      obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have h0 : (1 - W N).toEuclideanLin (WithLp.toLp 2 v) = 0 := by ext i; exact congrFun hmv i
      exact hv (by simpa using congrArg WithLp.ofLp (hinj (h0.trans (map_zero _).symm)))
    refine ⟨hu_det, fun hNpos ↦ ?_⟩
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - W N)
    have hrank : ((N - 1 : ℕ) : Cardinal) <
        Module.rank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := by
      rw [rank_top, ← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.sub_lt hNpos one_pos
    have hsv := T.le_singularValue_of_lt_rank hrank fun x _ ↦ hcoercive huN hcN hW₁N x
    have heq := T.singularValue_eq_linearMap_singularValues (N - 1)
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at heq; rwa [heq] at hsv
  refine ⟨hunit_and_sv.mono fun _ h ↦ h.1, ?_⟩
  rw [isHighDimCovarianceSeq_iff]; intro hlow
  have hlow1 : IsLowDimCovarianceSeq
      (fun N ↦ isHermitian_smul_inv_mul_transpose (1 : ℝ) (1 - W N)) := by
    simpa [one_smul] using hlow
  have h0 := tendsto_last_singularValue_of_isLowDimCovarianceSeq
    (fun N ↦ symmRankOneSVD (u N) (c N)) W₁ W (fun _ ↦ 1)
    (Eventually.of_forall fun N ↦ by simp [W])
    (hu.mono fun N huN ↦ by simpa using isCompactSVD_symmRankOneSVD huN (c N))
    hW₁ (hunit_and_sv.mono fun _ h ↦ h.1) (Eventually.of_forall fun _ ↦ one_pos) hlow1
  obtain ⟨N, hNpos, hNsv, hNlt⟩ :=
    ((eventually_gt_atTop 0).and ((hunit_and_sv.mono fun _ h ↦ h.2).and
      ((tendsto_order.mp h0).2 (m₀ - ρ) hgap))).exists
  linarith [hNsv hNpos]
/-- Unperturbed specialization (`W₁ = 0`): for any `c_max < 1` and `c N ≤ c_max` eventually
(including `0 < c N ≤ c_max < 1`), the symmetric rank-one covariance
`(1 - c N • vecMulVec (u N) (u N))⁻¹ * ((1 - c N • vecMulVec (u N) (u N))⁻¹)ᵀ` is
high-dimensional. -/
theorem symmRankOne_isHighDimCovarianceSeq_of_le_lt_one
    (u : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ) {c_max : ℝ} (hc_lt : c_max < 1)
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hc : ∀ᶠ N in atTop, c N ≤ c_max) :
    IsHighDimCovarianceSeq
      (fun N ↦ isHermitian_inv_mul_transpose_self (1 - c N • Matrix.vecMulVec (u N) (u N))) := by
  simpa using (symmRankOne_perturbed_le_lt_one_isHighDimCovarianceSeq u c (fun _ ↦ 0) hc_lt
    (ρ := 0) (lt_min (by linarith) one_pos) hu hc (Eventually.of_forall fun _ ↦ by simp)).2
/-- Negative-weight suppression regime (`c < 0`): aligned unit inputs have steady-state norm
`(1 + |c|)⁻¹ < 1`, strictly smaller than the unit steady-state norm of any orthogonal unit input
`w`. -/
theorem symmRankOne_neg_suppression {N : ℕ} {u w : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (huw : u ⬝ᵥ w = 0) (hw : w ⬝ᵥ w = 1) {c : ℝ} (hc : c < 0) :
    let W₀ := c • Matrix.vecMulVec u u
    ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ = (1 + |c|)⁻¹ ∧
      ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ < 1 ∧
      ‖steadyStateResponse W₀ (WithLp.toLp 2 w)‖ = 1 ∧
      ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ < ‖steadyStateResponse W₀ (WithLp.toLp 2 w)‖ := by
  intro W₀; have hc1 : c < 1 := by linarith
  have hnorm_u : ‖steadyStateResponse W₀ (WithLp.toLp 2 u)‖ = (1 + |c|)⁻¹ := by
    rw [norm_symmRankOne_steadyStateResponse_aligned hu hc1, abs_of_neg hc]; ring_nf
  have hnorm_w := norm_symmRankOne_steadyStateResponse_orth hu huw hw hc1.ne
  have hlt1 : (1 + |c|)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [abs_pos.mpr hc.ne])
  exact ⟨hnorm_u, hnorm_u ▸ hlt1, hnorm_w, by rw [hnorm_u, hnorm_w]; exact hlt1⟩
/-- As the negative coupling magnitude `s = |c| ≥ 0` (`W₀ = (-s) • vecMulVec u u`) increases on
`[0, ∞)`, the aligned-to-orthogonal steady-state response norm ratio equals `(1 + s)⁻¹` and is
strictly decreasing on `[0, ∞)` (Appendix A line 971, Figure `SuppFigscalec`). -/
theorem strictAntiOn_symmRankOne_suppressionRatio_Ici {N : ℕ} {u w : Fin N → ℝ}
    (hu : u ⬝ᵥ u = 1) (huw : u ⬝ᵥ w = 0) (hw : w ⬝ᵥ w = 1) :
    (∀ s ∈ Set.Ici (0 : ℝ),
      ‖steadyStateResponse ((-s) • Matrix.vecMulVec u u) (WithLp.toLp 2 u)‖ /
        ‖steadyStateResponse ((-s) • Matrix.vecMulVec u u) (WithLp.toLp 2 w)‖ = (1 + s)⁻¹) ∧
      StrictAntiOn (fun s : ℝ ↦
        ‖steadyStateResponse ((-s) • Matrix.vecMulVec u u) (WithLp.toLp 2 u)‖ /
          ‖steadyStateResponse ((-s) • Matrix.vecMulVec u u) (WithLp.toLp 2 w)‖) (Set.Ici 0) := by
  have hformula : ∀ s ∈ Set.Ici (0 : ℝ),
      ‖steadyStateResponse ((-s) • Matrix.vecMulVec u u) (WithLp.toLp 2 u)‖ /
        ‖steadyStateResponse ((-s) • Matrix.vecMulVec u u) (WithLp.toLp 2 w)‖ = (1 + s)⁻¹ := by
    intro s hs
    have hs1 : -s < 1 := by linarith [Set.mem_Ici.mp hs]
    rw [norm_symmRankOne_steadyStateResponse_aligned hu hs1,
      norm_symmRankOne_steadyStateResponse_orth hu huw hw hs1.ne, div_one, sub_neg_eq_add]
  refine ⟨hformula, fun a ha b hb hab ↦ ?_⟩
  dsimp only
  rw [hformula a ha, hformula b hb]
  exact inv_strictAnti₀ (by linarith [Set.mem_Ici.mp ha]) (by linarith)
/-- Smooth transition from weak to strong suppression as `c → -∞`: the aligned-to-orthogonal
steady-state response ratio `(1 + |c|)⁻¹` tends to `0`. -/
theorem tendsto_symmRankOne_suppressionRatio_atBot {N : ℕ} {u w : Fin N → ℝ}
    (hu : u ⬝ᵥ u = 1) (huw : u ⬝ᵥ w = 0) (hw : w ⬝ᵥ w = 1) :
    Tendsto (fun c : ℝ ↦ (1 + |c|)⁻¹) atBot (𝓝 0) ∧
      Tendsto (fun c : ℝ ↦
        ‖steadyStateResponse (c • Matrix.vecMulVec u u) (WithLp.toLp 2 u)‖ /
          ‖steadyStateResponse (c • Matrix.vecMulVec u u) (WithLp.toLp 2 w)‖) atBot (𝓝 0) := by
  have hinv : Tendsto (fun c : ℝ ↦ (1 + |c|)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atBot 1 tendsto_abs_atBot_atTop)
  refine ⟨hinv, hinv.congr' ?_⟩
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with c hc
  obtain ⟨hnu, _, hnw, _⟩ := symmRankOne_neg_suppression hu huw hw hc
  rw [hnu, hnw, div_one]
end SignDependentSymmetricRankOne

/-! ### 4. Input-Inherited Low-Dimensional Dynamics from Low-Rank Input Covariance -/
section LowRankInputCovariance
/-- The rank of the quasi-steady output covariance `quasiSteadyCov W C_x` never exceeds the rank
of the input covariance `C_x`. -/
theorem rank_quasiSteadyCov_le {N : ℕ} (W C_x : Matrix (Fin N) (Fin N) ℝ) :
    (quasiSteadyCov W C_x).rank ≤ C_x.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
/-- For factored input covariance `C_x = W_x * W_xᵀ`, `(quasiSteadyCov W (W_x * W_xᵀ)).rank` is
at most `W_x.rank`. -/
theorem rank_quasiSteadyCov_mul_transpose_le {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (W_x : Matrix (Fin N) (Fin m) ℝ) : (quasiSteadyCov W (W_x * W_xᵀ)).rank ≤ W_x.rank :=
  (rank_quasiSteadyCov_le W (W_x * W_xᵀ)).trans (Matrix.rank_self_mul_transpose W_x).le
/-- When `1 - W` is invertible, `quasiSteadyCov W C_x` has the exact same rank as `C_x`. -/
theorem rank_quasiSteadyCov_eq_of_isUnit {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (1 - W)) (C_x : Matrix (Fin N) (Fin N) ℝ) :
    (quasiSteadyCov W C_x).rank = C_x.rank := by
  have hdet_inv : IsUnit ((1 - W)⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_nonsing_inv_iff).mpr hW)
  have hdet_invT : IsUnit (((1 - W)⁻¹)ᵀ).det := by rw [Matrix.det_transpose]; exact hdet_inv
  change ((1 - W)⁻¹ * C_x * ((1 - W)⁻¹)ᵀ).rank = C_x.rank
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet_invT,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet_inv]
private lemma rank_quasiSteadyFactor_eq {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {C_x : Matrix (Fin N) (Fin N) ℝ} (hCx : C_x.PosSemidef) :
    (quasiSteadyFactor W C_x).rank = (quasiSteadyCov W C_x).rank := by
  rw [← Matrix.rank_self_mul_transpose (quasiSteadyFactor W C_x),
    quasiSteadyFactor_mul_transpose W hCx]
/-- Positivity characterization for sorted eigenvalues of `quasiSteadyCov W C_x`: the `m`-th
eigenvalue (`m < N`) is strictly positive if and only if `m < (quasiSteadyCov W C_x).rank`. -/
theorem eigenvalues₀_quasiSteadyCov_pos_iff_lt_rank {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {C_x : Matrix (Fin N) (Fin N) ℝ} (hCx : C_x.PosSemidef) {m : ℕ} (hm : m < N) :
    0 < (posSemidef_quasiSteadyCov W hCx).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm ⟨m, hm⟩) ↔ m < (quasiSteadyCov W C_x).rank := by
  rw [eigenvalues₀_quasiSteadyCov_eq_sq_singularValues W hCx
    (Fin.cast (Fintype.card_fin N).symm ⟨m, hm⟩)]
  simp only [Fin.val_cast]
  rw [sq_pos_iff, ← LinearMap.singularValues_pos_iff_ne_zero,
    LinearMap.singularValues_pos_iff_lt_finrank_range,
    finrank_range_toEuclideanLin_eq_rank, rank_quasiSteadyFactor_eq W hCx]
/-- Vanishing characterization for sorted eigenvalues of `quasiSteadyCov W C_x`: the `m`-th
eigenvalue (`m < N`) is zero if and only if `(quasiSteadyCov W C_x).rank ≤ m`. -/
theorem eigenvalues₀_quasiSteadyCov_eq_zero_iff_rank_le {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {C_x : Matrix (Fin N) (Fin N) ℝ} (hCx : C_x.PosSemidef) {m : ℕ} (hm : m < N) :
    (posSemidef_quasiSteadyCov W hCx).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm ⟨m, hm⟩) = 0 ↔ (quasiSteadyCov W C_x).rank ≤ m := by
  rw [eigenvalues₀_quasiSteadyCov_eq_sq_singularValues W hCx
    (Fin.cast (Fintype.card_fin N).symm ⟨m, hm⟩)]
  simp only [Fin.val_cast]
  rw [sq_eq_zero_iff, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    finrank_range_toEuclideanLin_eq_rank, rank_quasiSteadyFactor_eq W hCx]
/-- Low-rank positive-semidefinite input covariance `(C_x N).rank ≤ r` induces low-dimensional
quasi-steady dynamics `IsLowDimCovarianceSeq` whenever the `(r - 1)`-th eigenvalue of
`quasiSteadyCov (W N) (C_x N)` is eventually positive, regardless of the symmetry or normality
of `W N`. -/
theorem isLowDimCovarianceSeq_quasiSteadyCov_of_rank_le {r : ℕ} (hr : 1 ≤ r)
    (W C_x : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (hrN : ∀ᶠ N in atTop, r < N)
    (hCx : ∀ N, (C_x N).PosSemidef) (hrank : ∀ᶠ N in atTop, (C_x N).rank ≤ r)
    (hpos : ∀ᶠ N in atTop, ∀ hr1 : r - 1 < N,
      0 < (posSemidef_quasiSteadyCov (W N) (hCx N)).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm ⟨r - 1, hr1⟩)) :
    IsLowDimCovarianceSeq (fun N ↦ (posSemidef_quasiSteadyCov (W N) (hCx N)).isHermitian) := by
  rw [isLowDimCovarianceSeq_iff]
  refine ⟨r, hr, hrN, ?_, fun k j hk hj ↦ tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [hrN, hpos] with N hNr hposN k hk hkr
    have hr1 : r - 1 < N := by omega
    have hle_fin : Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩ ≤
        Fin.cast (Fintype.card_fin N).symm ⟨r - 1, hr1⟩ := by
      rw [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast]; dsimp only; omega
    exact lt_of_lt_of_le (hposN hr1)
      ((posSemidef_quasiSteadyCov (W N) (hCx N)).isHermitian.eigenvalues₀_antitone hle_fin)
  · filter_upwards [hrank, eventually_gt_atTop j] with N hrankN hjN
    have hkN : k < N := by omega
    rw [dite_eq_left_of_eq_true (eq_true ⟨hjN, hkN⟩)]
    have hz := (eigenvalues₀_quasiSteadyCov_eq_zero_iff_rank_le (W N) (hCx N) hjN).mpr
      ((rank_quasiSteadyCov_le (W N) (C_x N)).trans (hrankN.trans hj))
    rw [hz, zero_div]
/-- Invertibility + exact input rank specialization: if `1 ≤ r`, `r < N` eventually,
`IsUnit (1 - W N)` eventually, and `(C_x N).rank = r` eventually, then
`quasiSteadyCov (W N) (C_x N)` satisfies `IsLowDimCovarianceSeq`. -/
theorem isLowDimCovarianceSeq_quasiSteadyCov_of_isUnit_of_rank_eq {r : ℕ} (hr : 1 ≤ r)
    (W C_x : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (hrN : ∀ᶠ N in atTop, r < N)
    (hCx : ∀ N, (C_x N).PosSemidef) (hW : ∀ᶠ N in atTop, IsUnit (1 - W N))
    (hrank : ∀ᶠ N in atTop, (C_x N).rank = r) :
    IsLowDimCovarianceSeq (fun N ↦ (posSemidef_quasiSteadyCov (W N) (hCx N)).isHermitian) := by
  refine isLowDimCovarianceSeq_quasiSteadyCov_of_rank_le hr W C_x hrN hCx
    (hrank.mono fun _ h ↦ h.le) ?_
  filter_upwards [hW, hrank] with N hWN hrankN hr1
  rw [eigenvalues₀_quasiSteadyCov_pos_iff_lt_rank (W N) (hCx N) hr1,
    rank_quasiSteadyCov_eq_of_isUnit hWN (C_x N), hrankN]; omega
/-- Every symmetric rank-one outer product `vecMulVec w w` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self {N : ℕ} (w : Fin N → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  let W_x : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun i _ ↦ w i
  have heq : Matrix.vecMulVec w w = W_x * W_xᴴ := by
    ext i j; simp [W_x, Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact heq ▸ Matrix.posSemidef_self_mul_conjTranspose W_x
private lemma rank_vecMulVec_self_eq_one {N : ℕ} {w : Fin N → ℝ} (hw : w ≠ 0) :
    (Matrix.vecMulVec w w).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le w w)
  by_contra hlt; have hr0 : (Matrix.vecMulVec w w).rank = 0 := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin N, w i ≠ 0 := Function.ne_iff.mp hw
  have hmem : w i • w ∈ LinearMap.range (Matrix.vecMulVec w w).mulVecLin :=
    ⟨Pi.single i 1, by ext k; simp [Matrix.vecMulVec_apply, mul_comm]⟩
  rw [Submodule.finrank_eq_zero.mp hr0, Submodule.mem_bot] at hmem
  exact hi ((smul_eq_zero.mp hmem).resolve_right hw)
/-- Symmetric rank-one network (`W N = c N • vecMulVec (u N) (u N)`, `c N ≤ 0`) driven by a
rank-one external input covariance `C_x N = vecMulVec (w_x N) (w_x N)` (`w_x N ≠ 0`): the output
quasi-steady covariance inherits rank-one low-dimensional dynamics (`IsLowDimCovarianceSeq`) even
though `W N` is symmetric, while aligned steady-state responses along `u N` continue to undergo
low-rank suppression of norm `(1 + |c N|)⁻¹`. -/
theorem symmRankOne_lowDimInput_inherits_lowDim_with_suppression
    (u w_x : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ) (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1)
    (hc : ∀ᶠ N in atTop, c N ≤ 0) (hwx : ∀ᶠ N in atTop, w_x N ≠ 0) :
    let W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ :=
      fun N ↦ c N • Matrix.vecMulVec (u N) (u N)
    IsLowDimCovarianceSeq (fun N ↦
        (posSemidef_quasiSteadyCov (W N) (posSemidef_vecMulVec_self (w_x N))).isHermitian) ∧
      (∀ᶠ N in atTop, ‖steadyStateResponse (W N) (WithLp.toLp 2 (u N))‖ = (1 + |c N|)⁻¹) := by
  intro W
  have hunit : ∀ᶠ N in atTop, IsUnit (1 - W N) := by
    filter_upwards [hu, hc] with N huN hcN
    exact (symmRankOne_isUnit_one_sub_iff huN (c N)).mpr (by linarith)
  refine ⟨isLowDimCovarianceSeq_quasiSteadyCov_of_isUnit_of_rank_eq (r := 1) le_rfl W
    (fun N ↦ Matrix.vecMulVec (w_x N) (w_x N)) (eventually_gt_atTop 1)
    (fun N ↦ posSemidef_vecMulVec_self (w_x N)) hunit
    (hwx.mono fun _ hwN ↦ rank_vecMulVec_self_eq_one hwN), ?_⟩
  filter_upwards [hu, hc] with N huN hcN
  rw [norm_symmRankOne_steadyStateResponse_aligned huN (by linarith), abs_of_nonpos hcN]; ring_nf
end LowRankInputCovariance

end Papers.arxiv_2504_13727
