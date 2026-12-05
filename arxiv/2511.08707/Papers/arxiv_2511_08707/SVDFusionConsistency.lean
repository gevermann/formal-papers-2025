module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuojun Tian, Mehdi Bennis, "Compositional
   Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective",
   arXiv:2511.08707 (v1), https://arxiv.org/abs/2511.08707v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2511_08707.SubspaceAlignment

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Section IV & Supplementary Materials (Part 2): Theorem 2 and Covariance Davis–Kahan Stability

Formalizes Step 4 and **Theorem 2** (`\label{t2}`, `Full.tex:265-284, 559-582`) together with its
$o_P(1)$ convergence-in-probability corollary, direct Algorithm 1 (`fusedBasis` and
`cdlMvpTrajectory`) consistency theorems, PSD covariance Davis–Kahan derivation (`Full.tex:246,
579-580`), the Case-1 proof-step counterexample for the unshifted Wedin ratio (`Full.tex:559-570`),
and a non-vacuous $d = 3, R = 2, N = 2$ witness in `Papers.arxiv_2511_08707` using TauCeti's
canonical Grassmann distance `Submodule.projectionGap` on `Matrix.colSubspace`
(`projectionGap_colSubspace_eq_spectralNorm`).

## Main declarations

* `Papers.arxiv_2511_08707.svdFusionConst`: stability constant $C(L, \beta, N) =
  2 \sqrt{2N} L / \beta$.
* `Papers.arxiv_2511_08707.theorem2_svd_fusion_explicit_bound`,
  `Papers.arxiv_2511_08707.theorem2_svd_fusion_wedin_gap_bound`,
  `Papers.arxiv_2511_08707.theorem2_svd_fusion_consistency`,
  `Papers.arxiv_2511_08707.theorem2_svd_fusion_exists_const`,
  `Papers.arxiv_2511_08707.theorem2_svd_fusion_consistency_in_probability`:
  Theorem 2 in explicit constant, shifted-gap factor-$1$, existential, and $o_P(1)$
  forms.
* `Papers.arxiv_2511_08707.theorem2_fusedBasis_consistency`,
  `Papers.arxiv_2511_08707.theorem2_cdlMvp_fusedBases_consistency`: direct Algorithm 1 wiring
  of Theorem 2 to `fusedBasis` and `cdlMvpTrajectory`.
* `Papers.arxiv_2511_08707.psdEigenvalue`, `Papers.arxiv_2511_08707.IsTopEigenbasis`,
  `Papers.arxiv_2511_08707.isTopEigenbasis_iff_isTopLeftSingularBasis`,
  `Papers.arxiv_2511_08707.projectionGap_colSubspace_le_two_mul_div_of_isTopLeftSingularBasis`,
  `Papers.arxiv_2511_08707.davis_kahan_cov_subspace_bound`,
  `Papers.arxiv_2511_08707.theorem2_svd_fusion_covariance_consistency`: Davis–Kahan covariance
  perturbation stability ($L = 2 / \mathrm{gap}$) and end-to-end consistency from covariance error
  $\Delta_i = \|\widehat{\bm{\Sigma}}_i - \bm{\Sigma}_i\|_2$.
* `Papers.arxiv_2511_08707.wedin_unshifted_ratio_refuted`: Case-1 counterexample refuting the
  factor-$1$ unshifted Wedin step at `Full.tex:559-570`.
* `Papers.arxiv_2511_08707.svd_fusion_consistency_witness`: nontrivial $d = 3, R = 2, N = 2$
  non-vacuity witness with positive Grassmann distance $3 / 5$.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_08707

/-! ### 1. Theorem 2: Consistency of SVD Fusion (`\label{t2}`, `Full.tex:265-280, 559-571`) -/

/-- The SVD fusion stability constant $C(L, \beta, N) = \frac{2 \sqrt{2N} L}{\beta}$ of Theorem 2
(`\label{t2}`, `Full.tex:272-277`). -/
noncomputable def svdFusionConst (L β : ℝ) (N : ℕ) : ℝ :=
  2 * Real.sqrt (2 * (N : ℝ)) * L / β

/-- Definitional expansion of `svdFusionConst`. -/
theorem svdFusionConst_def (L β : ℝ) (N : ℕ) :
    svdFusionConst L β N = 2 * Real.sqrt (2 * (N : ℝ)) * L / β := by rfl

/-- When $L > 0$, $\beta > 0$, and $N > 0$, the SVD fusion constant $C(L, \beta, N)$ is strictly
positive (`Full.tex:273`). -/
theorem svdFusionConst_pos {L β : ℝ} {N : ℕ} (hL : 0 < L) (hβ : 0 < β) (hN : 0 < N) :
    0 < svdFusionConst L β N := by
  rw [svdFusionConst_def]
  have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr hN)
  exact div_pos (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hN_pos)) hL) hβ

/-- **Theorem 2, Explicit Unaligned Rank-$R$ Wedin Bound** (`\label{t2}`, `Full.tex:265-277` and
`Full.tex:559-571`):
if $\sigma_R(\bm{M}) \ge \beta > 0$, $\|\sin\Theta(\widehat{\bm{U}}_i, \bm{U}_i^*)\|_2 \le
L \Delta_i$ with $\Delta_i \le \Delta_{\max}$ for all agents $i \in \{1, \dots, N\}$, and
$\widehat{\bm{U}}_{\mathrm{fuse}}$ is a top-$R$ left singular basis of
$\bm{B} = [\widehat{\bm{U}}_1, \dots, \widehat{\bm{U}}_N]$, then
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\widehat{\bm{U}}_{\mathrm{fuse}}), \mathcal{S}^*\right)
\le \frac{2 \sqrt{2N} L}{\beta} \cdot \Delta_{\max}.$$ -/
theorem theorem2_svd_fusion_explicit_bound {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
    (hU_hat : ∀ i : Fin N, (U_hat i).IsOrthonormalCols)
    {U_fuse : Matrix (Fin d) (Fin R) ℝ}
    (hU_fuse : Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) R U_fuse)
    {β L Δ_max : ℝ} {Δ : Fin N → ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
    (hL_nonneg : 0 ≤ L)
    (hstab : ∀ i : Fin N,
      (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤ L * Δ i)
    (hΔ_le : ∀ i : Fin N, Δ i ≤ Δ_max) :
    (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ≤
      (2 * Real.sqrt (2 * (N : ℝ)) * L / β) * Δ_max := by
  have hN : 0 < N := agent_count_pos_of_coverage hR hβ_pos hβ_le
  obtain ⟨Q, hQ, hpert⟩ :=
    exists_procrustes_aligned_sigmaFromCols_perturbation_bound
      hU_star hO hU_hat hN hL_nonneg hstab hΔ_le
  let O' : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ := fun i ↦ O i * Q i
  have hβ_le' : β ≤ (Matrix.sigmaFromCols O').singularValue (R - 1) := by
    rw [singularValue_sigmaFromCols_mul_orthogonal O (fun i ↦ (hQ i).2.1)]
    exact hβ_le
  have hrank : (U_star * Matrix.sigmaFromCols O').rank = R :=
    rank_mul_sigmaFromCols_eq_R hU_star hR hβ_pos hβ_le'
  have htop_star : Matrix.IsTopLeftSingularBasis (U_star * Matrix.sigmaFromCols O') R U_star :=
    isTopLeftSingularBasis_mul_sigmaFromCols hU_star hR hβ_pos hβ_le'
  have hwedin := Matrix.spectralNorm_proj_sub_le_two_mul_div hR hrank htop_star hU_fuse
  rw [Submodule.projectionGap_comm,
    projectionGap_colSubspace_eq_spectralNorm hU_star hU_fuse.1]
  have hσ_ge : β ≤ (U_star * Matrix.sigmaFromCols O').singularValue (R - 1) := by
    rw [singularValue_mul_sigmaFromCols hU_star]
    exact hβ_le'
  calc Matrix.spectralNorm (U_star * U_starᵀ - U_fuse * U_fuseᵀ)
      ≤ 2 * Matrix.spectralNorm (Matrix.sigmaFromCols U_hat - U_star * Matrix.sigmaFromCols O') /
          (U_star * Matrix.sigmaFromCols O').singularValue (R - 1) := hwedin
    _ ≤ 2 * (Real.sqrt (2 * (N : ℝ)) * L * Δ_max) / β :=
        div_le_div₀
          (mul_nonneg zero_le_two ((Matrix.spectralNorm_nonneg _).trans hpert))
          (mul_le_mul_of_nonneg_left hpert zero_le_two) hβ_pos hσ_ge
    _ = (2 * Real.sqrt (2 * (N : ℝ)) * L / β) * Δ_max := by ring

/-- **Theorem 2, Shifted-Gap Wedin Factor-$1$ Form** (`Full.tex:559-570`):
when $\sqrt{2N} L \Delta_{\max} < \beta$, `Matrix.wedin_sinTheta_bound` yields the factor-$1$ bound
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\widehat{\bm{U}}_{\mathrm{fuse}}), \mathcal{S}^*\right)
\le \frac{\sqrt{2N} L}{\beta - \sqrt{2N} L \Delta_{\max}} \cdot \Delta_{\max}.$$ -/
theorem theorem2_svd_fusion_wedin_gap_bound {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
    (hU_hat : ∀ i : Fin N, (U_hat i).IsOrthonormalCols)
    {U_fuse : Matrix (Fin d) (Fin R) ℝ}
    (hU_fuse : Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) R U_fuse)
    {β L Δ_max : ℝ} {Δ : Fin N → ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
    (hL_nonneg : 0 ≤ L)
    (hstab : ∀ i : Fin N,
      (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤ L * Δ i)
    (hΔ_le : ∀ i : Fin N, Δ i ≤ Δ_max)
    (hgap : Real.sqrt (2 * (N : ℝ)) * L * Δ_max < β) :
    (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ≤
      (Real.sqrt (2 * (N : ℝ)) * L / (β - Real.sqrt (2 * (N : ℝ)) * L * Δ_max)) * Δ_max := by
  have hN : 0 < N := agent_count_pos_of_coverage hR hβ_pos hβ_le
  obtain ⟨Q, hQ, hpert⟩ :=
    exists_procrustes_aligned_sigmaFromCols_perturbation_bound
      hU_star hO hU_hat hN hL_nonneg hstab hΔ_le
  let O' : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ := fun i ↦ O i * Q i
  have hβ_le' : β ≤ (Matrix.sigmaFromCols O').singularValue (R - 1) := by
    rw [singularValue_sigmaFromCols_mul_orthogonal O (fun i ↦ (hQ i).2.1)]
    exact hβ_le
  have htop_star : Matrix.IsTopLeftSingularBasis (U_star * Matrix.sigmaFromCols O') R U_star :=
    isTopLeftSingularBasis_mul_sigmaFromCols hU_star hR hβ_pos hβ_le'
  have hσR : (U_star * Matrix.sigmaFromCols O').singularValue R = 0 :=
    singularValue_R_mul_sigmaFromCols_eq_zero hU_star O'
  have hσ_ge : β ≤ (U_star * Matrix.sigmaFromCols O').singularValue (R - 1) := by
    rw [singularValue_mul_sigmaFromCols hU_star]
    exact hβ_le'
  have hgap_pos : 0 < β - Real.sqrt (2 * (N : ℝ)) * L * Δ_max := sub_pos.mpr hgap
  have hdenom_ge :
      β - Real.sqrt (2 * (N : ℝ)) * L * Δ_max ≤
        (U_star * Matrix.sigmaFromCols O').singularValue (R - 1) -
          (U_star * Matrix.sigmaFromCols O').singularValue R -
          Matrix.spectralNorm (Matrix.sigmaFromCols U_hat - U_star * Matrix.sigmaFromCols O') := by
    rw [hσR]
    linarith
  have hwedin := Matrix.wedin_sinTheta_bound hR htop_star hU_fuse
    (lt_of_lt_of_le hgap_pos hdenom_ge)
  rw [Submodule.projectionGap_comm,
    projectionGap_colSubspace_eq_spectralNorm hU_star hU_fuse.1]
  calc Matrix.spectralNorm (U_star * U_starᵀ - U_fuse * U_fuseᵀ)
      ≤ Matrix.spectralNorm (Matrix.sigmaFromCols U_hat - U_star * Matrix.sigmaFromCols O') /
          ((U_star * Matrix.sigmaFromCols O').singularValue (R - 1) -
            (U_star * Matrix.sigmaFromCols O').singularValue R -
            Matrix.spectralNorm
              (Matrix.sigmaFromCols U_hat - U_star * Matrix.sigmaFromCols O')) := hwedin
    _ ≤ (Real.sqrt (2 * (N : ℝ)) * L * Δ_max) /
          (β - Real.sqrt (2 * (N : ℝ)) * L * Δ_max) :=
        div_le_div₀ ((Matrix.spectralNorm_nonneg _).trans hpert) hpert hgap_pos hdenom_ge
    _ = (Real.sqrt (2 * (N : ℝ)) * L / (β - Real.sqrt (2 * (N : ℝ)) * L * Δ_max)) * Δ_max := by
        ring

/-- **Theorem 2: Consistency of SVD Fusion** (`\label{t2}`, `Full.tex:265-277`):
under non-degenerate subspace coverage $\sigma_R(\bm{M}) \ge \beta > 0$ and local spectral
stability $\|\sin\Theta(\widehat{\bm{U}}_i, \bm{U}_i^*)\|_2 \le L \Delta_i$ ($L > 0$), the
explicit constant $C = \mathrm{svdFusionConst}(L, \beta, N) > 0$ depending only on $(L, \beta, N)$
satisfies
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\widehat{\bm{U}}_{\mathrm{fuse}}), \mathcal{S}^*\right)
\le C \cdot \Delta_{\max}$$
whenever $\Delta_i \le \Delta_{\max}$ for all $i \in \{1, \dots, N\}$. -/
theorem theorem2_svd_fusion_consistency {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
    (hU_hat : ∀ i : Fin N, (U_hat i).IsOrthonormalCols)
    {U_fuse : Matrix (Fin d) (Fin R) ℝ}
    (hU_fuse : Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) R U_fuse)
    {β L Δ_max : ℝ} {Δ : Fin N → ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
    (hL_pos : 0 < L)
    (hstab : ∀ i : Fin N,
      (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤ L * Δ i)
    (hΔ_le : ∀ i : Fin N, Δ i ≤ Δ_max) :
    0 < svdFusionConst L β N ∧
      (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ≤
        svdFusionConst L β N * Δ_max := by
  have hN : 0 < N := agent_count_pos_of_coverage hR hβ_pos hβ_le
  refine ⟨svdFusionConst_pos hL_pos hβ_pos hN, ?_⟩
  rw [svdFusionConst_def]
  exact theorem2_svd_fusion_explicit_bound hU_star hO hU_hat hU_fuse hR hβ_pos hβ_le hL_pos.le
    hstab hΔ_le

/-- **Theorem 2, Existential Constant Form** (`\label{t2}`, `Full.tex:272-277`):
for fixed $N > 0$, $\beta > 0$, and $L > 0$, there exists a constant $C > 0$ depending only on
$(L, \beta, N)$ such that for every valid ambient dimension $d$, subspace rank $R \ge 1$, local
ranks $r_i$, orthonormal bases $\bm{U}^*$, $\bm{O}_i$, $\widehat{\bm{U}}_i$, and top-$R$ fused
basis $\widehat{\bm{U}}_{\mathrm{fuse}}$,
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\widehat{\bm{U}}_{\mathrm{fuse}}), \mathcal{S}^*\right)
\le C \cdot \max_{1 \le i \le N} \Delta_i.$$ -/
theorem theorem2_svd_fusion_exists_const (N : ℕ) (hN : 0 < N) {β L : ℝ}
    (hβ_pos : 0 < β) (hL_pos : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d R : ℕ} {r : Fin N → ℕ}
        {U_star : Matrix (Fin d) (Fin R) ℝ} (_ : U_star.IsOrthonormalCols)
        {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ}
        (_ : ∀ i : Fin N, (O i).IsOrthonormalCols)
        {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
        (_ : ∀ i : Fin N, (U_hat i).IsOrthonormalCols)
        {U_fuse : Matrix (Fin d) (Fin R) ℝ}
        (_ : Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) R U_fuse)
        (_ : 1 ≤ R) (_ : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
        (Δ : Fin N → ℝ),
        (∀ i : Fin N,
          (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤
            L * Δ i) →
        (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ≤
          C * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ Δ := by
  refine ⟨svdFusionConst L β N, svdFusionConst_pos hL_pos hβ_pos hN, ?_⟩
  intro d R r U_star hU_star O hO U_hat hU_hat U_fuse hU_fuse hR hβ_le Δ hstab
  exact (theorem2_svd_fusion_consistency hU_star hO hU_hat hU_fuse hR hβ_pos hβ_le hL_pos hstab
    (fun i ↦ Finset.le_sup' Δ (Finset.mem_univ i))).2

private theorem tendsto_finset_sum_zero {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : β)))
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem 2, Convergence in Probability ($o_P(1)$) Corollary** (`\label{t2}`,
`Full.tex:278-279`):
if for every agent $i \in \{1, \dots, N\}$ the estimation error $\Delta_n(i, \omega)$ converges to
$0$ in probability ($\Delta_i = o_P(1)$), then the Grassmann distance
$d_{\mathrm{Gr}}(\mathrm{range}(\widehat{\bm{U}}_{\mathrm{fuse}}^{(n)}(\omega)), \mathcal{S}^*)$
converges to $0$ in probability ($o_P(1)$). -/
theorem theorem2_svd_fusion_consistency_in_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {U_hat : ℕ → (i : Fin N) → Ω → Matrix (Fin d) (Fin (r i)) ℝ}
    (hU_hat : ∀ n i ω, (U_hat n i ω).IsOrthonormalCols)
    {U_fuse : ℕ → Ω → Matrix (Fin d) (Fin R) ℝ}
    (hU_fuse : ∀ n ω,
      Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols (fun i ↦ U_hat n i ω)) R (U_fuse n ω))
    {β L : ℝ} {Δ : ℕ → Fin N → Ω → ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
    (hL_pos : 0 < L)
    (hstab : ∀ n i ω,
      (Matrix.colSubspace (U_hat n i ω)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤
        L * Δ n i ω)
    (hΔ_prob : ∀ i : Fin N, ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun n ↦ μ {ω | δ ≤ |Δ n i ω|}) Filter.atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun n ↦ μ {ω | ε ≤
          (Matrix.colSubspace (U_fuse n ω)).projectionGap (Matrix.colSubspace U_star)})
        Filter.atTop (nhds 0) := by
  intro ε hε
  have hN : 0 < N := agent_count_pos_of_coverage hR hβ_pos hβ_le
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let C := svdFusionConst L β N
  have hC_pos : 0 < C := svdFusionConst_pos hL_pos hβ_pos hN
  let δ := ε / C
  have hδ_pos : 0 < δ := div_pos hε hC_pos
  have hsub : ∀ n : ℕ,
      {ω | ε ≤ (Matrix.colSubspace (U_fuse n ω)).projectionGap (Matrix.colSubspace U_star)} ⊆
        ⋃ i : Fin N, {ω | δ ≤ |Δ n i ω|} := by
    intro n ω hω
    change ε ≤ (Matrix.colSubspace (U_fuse n ω)).projectionGap (Matrix.colSubspace U_star) at hω
    rw [Set.mem_iUnion]
    let Δ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Δ n i ω|)
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin N ↦ |Δ n i ω|)
    have hΔ_le : ∀ i : Fin N, Δ n i ω ≤ Δ_max := fun i ↦
      (le_abs_self (Δ n i ω)).trans
        (Finset.le_sup' (fun j : Fin N ↦ |Δ n j ω|) (Finset.mem_univ i))
    have hbound := (theorem2_svd_fusion_consistency hU_star hO (fun i ↦ hU_hat n i ω)
      (hU_fuse n ω) hR hβ_pos hβ_le hL_pos (fun i ↦ hstab n i ω) hΔ_le).2
    have hε_le : ε ≤ C * |Δ n i_max ω| := by
      have h1 :
          (Matrix.colSubspace (U_fuse n ω)).projectionGap (Matrix.colSubspace U_star) ≤
            C * Δ_max := hbound
      have h2 : Δ_max = |Δ n i_max ω| := hi_max
      rw [h2] at h1
      exact hω.trans h1
    refine ⟨i_max, ?_⟩
    change δ ≤ |Δ n i_max ω|
    dsimp only [δ]
    rwa [div_le_iff₀' hC_pos]
  have hmeas_le : ∀ n : ℕ,
      μ {ω | ε ≤ (Matrix.colSubspace (U_fuse n ω)).projectionGap (Matrix.colSubspace U_star)} ≤
        ∑ i : Fin N, μ {ω | δ ≤ |Δ n i ω|} :=
    fun n ↦ (MeasureTheory.measure_mono (hsub n)).trans
      (MeasureTheory.measure_iUnion_fintype_le μ _)
  have hsum_tendsto :
      Filter.Tendsto (fun n ↦ ∑ i : Fin N, μ {ω | δ ≤ |Δ n i ω|}) Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ hΔ_prob i δ hδ_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun _ ↦ zero_le) hmeas_le

/-! ### 2. Direct Algorithm 1 Consistency Theorems (`fusedBasis` and `cdlMvpTrajectory`) -/

/-- **Theorem 2 specialized to Equation (4) (`fusedBasis`)**:
the explicit SVD fusion operator `fusedBasis U_hat hR_le` satisfies the Theorem 2 consistency
bound against $\mathcal{S}^* = \mathrm{range}(\bm{U}^*)$. -/
theorem theorem2_fusedBasis_consistency {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
    (hU_hat : ∀ i : Fin N, (U_hat i).IsOrthonormalCols)
    (hR_le : R ≤ d) {β L Δ_max : ℝ} {Δ : Fin N → ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
    (hL_pos : 0 < L)
    (hstab : ∀ i : Fin N,
      (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤ L * Δ i)
    (hΔ_le : ∀ i : Fin N, Δ i ≤ Δ_max) :
    0 < svdFusionConst L β N ∧
      (Matrix.colSubspace (fusedBasis U_hat hR_le)).projectionGap (Matrix.colSubspace U_star) ≤
        svdFusionConst L β N * Δ_max :=
  theorem2_svd_fusion_consistency hU_star hO hU_hat (isTopLeftSingularBasis_fusedBasis U_hat hR_le)
    hR hβ_pos hβ_le hL_pos hstab hΔ_le

/-- **Theorem 2 along Algorithm 1 (`cdlMvpTrajectory`)**:
at communication round $t + 1$ and class $k$, the fused basis `(traj (t + 1)).fusedBases k`
satisfies the Theorem 2 consistency bound against a target class-$k$ subspace $\mathcal{S}_k^* =
\mathrm{range}(\bm{U}_k^*)$ whenever agent local bases `(traj t).localBases i k` satisfy local
stability relative to $\bm{U}_k^* \bm{O}_i$. -/
theorem theorem2_cdlMvp_fusedBases_consistency
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d)
    (t : ℕ) (k : Fin K)
    {U_star : Matrix (Fin d) (Fin (P k)) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin (P k)) (Fin (p k)) ℝ}
    (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {β L Δ_max : ℝ} {Δ : Fin N → ℝ}
    (hPk : 1 ≤ P k) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (P k - 1))
    (hL_pos : 0 < L)
    (hstab : ∀ i : Fin N,
      (Matrix.colSubspace
          ((cdlMvpTrajectory net X θ₀ update hp hP t).localBases i k)).projectionGap
        (Matrix.colSubspace (U_star * O i)) ≤ L * Δ i)
    (hΔ_le : ∀ i : Fin N, Δ i ≤ Δ_max) :
    0 < svdFusionConst L β N ∧
      (Matrix.colSubspace
          ((cdlMvpTrajectory net X θ₀ update hp hP (t + 1)).fusedBases k)).projectionGap
        (Matrix.colSubspace U_star) ≤
        svdFusionConst L β N * Δ_max :=
  theorem2_svd_fusion_consistency hU_star hO
    (fun i ↦ cdlMvpTrajectory_localBases_orthonormal net X θ₀ update hp hP t i k)
    (cdlMvpTrajectory_fusedBases_isTopLeftSingularBasis net X θ₀ update hp hP t k)
    hPk hβ_pos hβ_le hL_pos hstab hΔ_le

/-! ### 3. PSD Covariance Davis–Kahan Theory (`Full.tex:246, 266-271, 579-580`) -/

/-- The $k$-th sorted eigenvalue (0-indexed, zero-padded for $k \ge d$) of a positive semidefinite
matrix $\bm{\Sigma} \in \mathbb{R}^{d \times d}$. -/
noncomputable def psdEigenvalue {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (k : ℕ) : ℝ :=
  if hk : k < d then
    hSigma.isHermitian.eigenvalues₀ ⟨k, hk.trans_eq (Fintype.card_fin d).symm⟩
  else 0

/-- Definitional expansion of `psdEigenvalue`. -/
theorem psdEigenvalue_def {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (k : ℕ) :
    psdEigenvalue hSigma k =
      if hk : k < d then
        hSigma.isHermitian.eigenvalues₀ ⟨k, hk.trans_eq (Fintype.card_fin d).symm⟩
      else 0 := by rfl

/-- Every `psdEigenvalue hSigma k` is nonnegative. -/
theorem psdEigenvalue_nonneg {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (k : ℕ) :
    0 ≤ psdEigenvalue hSigma k := by
  rw [psdEigenvalue_def]
  split_ifs with hk
  · exact hSigma.eigenvalues₀_nonneg ⟨k, hk.trans_eq (Fintype.card_fin d).symm⟩
  · exact le_rfl

/-- For a positive semidefinite matrix $\bm{\Sigma} \in \mathbb{R}^{d \times d}$ and $k < d$, the
$k$-th singular value $\sigma_k(\bm{\Sigma})$ coincides with the sorted eigenvalue
$\lambda_k(\bm{\Sigma})$. -/
theorem singularValue_eq_eigenvalues₀_of_posSemidef {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) {k : ℕ} (hk : k < d) :
    Sigma.singularValue k =
      hSigma.isHermitian.eigenvalues₀ ⟨k, hk.trans_eq (Fintype.card_fin d).symm⟩ := by
  let hHerm := hSigma.isHermitian
  let b := hHerm.eigenvectorBasis
  let π : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let kFin : Fin (Fintype.card (Fin d)) := ⟨k, hk.trans_eq (Fintype.card_fin d).symm⟩
  have hlin :
      Sigma.toEuclideanLin =
        Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal hHerm.eigenvalues) := by
    apply b.toBasis.ext
    intro j
    rw [b.coe_toBasis, Matrix.toLin_diagonal_apply_self]
    ext i
    exact congrFun (hHerm.mulVec_eigenvectorBasis j) i
  have hanti : Antitone fun j : Fin (Fintype.card (Fin d)) ↦ ‖hHerm.eigenvalues (π j)‖ := by
    intro a c hac
    dsimp only [π]
    rw [hHerm.eigenvalues_apply_equivOfCardEq a, hHerm.eigenvalues_apply_equivOfCardEq c,
      Real.norm_of_nonneg (hSigma.eigenvalues₀_nonneg a),
      Real.norm_of_nonneg (hSigma.eigenvalues₀_nonneg c)]
    exact hHerm.eigenvalues₀_antitone hac
  have hdiag := Matrix.singularValues_toLin_diagonal b hHerm.eigenvalues π hanti kFin
  rw [← hlin, ← Matrix.singularValue_def] at hdiag
  dsimp only [π] at hdiag
  rw [hdiag, hHerm.eigenvalues_apply_equivOfCardEq kFin]
  exact Real.norm_of_nonneg (hSigma.eigenvalues₀_nonneg kFin)

/-- For a positive semidefinite matrix $\bm{\Sigma} \in \mathbb{R}^{d \times d}$ and any $k \in
\mathbb{N}$, $\sigma_k(\bm{\Sigma}) = \mathrm{psdEigenvalue}(\bm{\Sigma}, k)$. -/
theorem singularValue_eq_psdEigenvalue_of_posSemidef {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (k : ℕ) :
    Sigma.singularValue k = psdEigenvalue hSigma k := by
  rw [psdEigenvalue_def]
  split_ifs with hk
  · exact singularValue_eq_eigenvalues₀_of_posSemidef hSigma hk
  · have hrk : Sigma.rank ≤ k :=
      ((Matrix.rank_le_card_height Sigma).trans_eq (Fintype.card_fin d)).trans (not_lt.mp hk)
    exact Matrix.singularValue_eq_zero_of_rank_le hrk

/-- `U : Matrix (Fin d) (Fin r) ℝ` is a **top-$r$ eigenbasis** of a positive semidefinite
covariance matrix $\bm{\Sigma} \in \mathbb{R}^{d \times d}$ if its columns are orthonormal,
$L = \mathrm{range}(\bm{U})$ is $\bm{\Sigma}$-invariant, the Rayleigh quotient on $L$ is at least
$\lambda_{r-1}(\bm{\Sigma})$ (for $r \ge 1$), and the Rayleigh quotient on $L^\perp$ is at most
$\lambda_r(\bm{\Sigma})$. -/
def IsTopEigenbasis {d r : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (U : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  U.IsOrthonormalCols ∧
  (∀ x ∈ LinearMap.range U.toEuclideanLin,
    Sigma.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
  (∀ x ∈ LinearMap.range U.toEuclideanLin,
    (if r = 0 then 0 else psdEigenvalue hSigma (r - 1)) * ‖x‖ ^ 2 ≤
      ⟪x, Sigma.toEuclideanLin x⟫_ℝ) ∧
  (∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
    ⟪y, Sigma.toEuclideanLin y⟫_ℝ ≤ psdEigenvalue hSigma r * ‖y‖ ^ 2)

/-- Definitional expansion of `IsTopEigenbasis`. -/
theorem isTopEigenbasis_def {d r : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (U : Matrix (Fin d) (Fin r) ℝ) :
    IsTopEigenbasis hSigma U ↔
      U.IsOrthonormalCols ∧
      (∀ x ∈ LinearMap.range U.toEuclideanLin,
        Sigma.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
      (∀ x ∈ LinearMap.range U.toEuclideanLin,
        (if r = 0 then 0 else psdEigenvalue hSigma (r - 1)) * ‖x‖ ^ 2 ≤
          ⟪x, Sigma.toEuclideanLin x⟫_ℝ) ∧
      (∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
        ⟪y, Sigma.toEuclideanLin y⟫_ℝ ≤ psdEigenvalue hSigma r * ‖y‖ ^ 2) :=
  Iff.rfl

private theorem toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem inner_toEuclideanLin_nonneg_of_posSemidef {d : ℕ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪x, Sigma.toEuclideanLin x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h : (Sigma.toEuclideanLin x).ofLp = Sigma *ᵥ x.ofLp :=
    funext fun i ↦ toEuclideanLin_coord Sigma x i
  rw [h, dotProduct_comm]
  exact hSigma.dotProduct_mulVec_nonneg x.ofLp

private theorem aeval_apply_of_apply_eq_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E →ₗ[ℝ] E} {v : E} {μ : ℝ} (hSv : S v = μ • v) (p : Polynomial ℝ) :
    Polynomial.aeval S p v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq, add_smul]
  | monomial n a =>
    have halg : ∀ y : E, (algebraMap ℝ (E →ₗ[ℝ] E) a) y = a • y := fun _ ↦ rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_apply_eq_comp, halg, mul_smul]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hSv, smul_smul, pow_succ']
      congr 1; ring

private theorem aeval_mem_of_invariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E →ₗ[ℝ] E} {L : Submodule ℝ E} (hS : ∀ x ∈ L, S x ∈ L) (p : Polynomial ℝ) :
    ∀ x ∈ L, Polynomial.aeval S p x ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro x hx
    simp only [map_add, LinearMap.add_apply]
    exact L.add_mem (ihp x hx) (ihq x hx)
  | monomial n a =>
    have halg : ∀ y : E, (algebraMap ℝ (E →ₗ[ℝ] E) a) y = a • y := fun _ ↦ rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    intro x hx
    rw [mul_apply_eq_comp, halg]
    refine L.smul_mem a ?_
    induction n generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (S x) (hS x hx)

private theorem isTopLeftSingularBasis_of_isTopEigenbasis {d r : ℕ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    {U : Matrix (Fin d) (Fin r) ℝ} (hEig : IsTopEigenbasis hSigma U) :
    Matrix.IsTopLeftSingularBasis Sigma r U := by
  rcases hEig with ⟨hU_orth, hinv, hlow_ray, hup_ray⟩
  have hT_symm : Sigma.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hSigma.isHermitian
  have hSigma_t : Sigmaᵀ = Sigma := by
    have h := hSigma.isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  refine ⟨hU_orth, ?_, ?_, ?_⟩
  · intro x hx
    rw [hSigma_t]
    have hmul :
        (Sigma * Sigma).toEuclideanLin x = Sigma.toEuclideanLin (Sigma.toEuclideanLin x) := by
      ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Sigma Sigma) i).symm
    rw [hmul]
    exact hinv _ (hinv x hx)
  · intro x hx
    rw [hSigma_t, singularValue_eq_psdEigenvalue_of_posSemidef hSigma]
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hray := hlow_ray x hx
        simp only [hr0, ↓reduceIte] at hray
        have hcs : ⟪x, Sigma.toEuclideanLin x⟫_ℝ ≤ ‖x‖ * ‖Sigma.toEuclideanLin x‖ :=
          real_inner_le_norm x (Sigma.toEuclideanLin x)
        have hle : ‖x‖ * (psdEigenvalue hSigma (r - 1) * ‖x‖) ≤
            ‖x‖ * ‖Sigma.toEuclideanLin x‖ := by
          linarith [hray, hcs, sq ‖x‖]
        exact (mul_le_mul_iff_right₀ hnorm_pos).mp hle
  · intro y hy
    rw [hSigma_t, singularValue_eq_psdEigenvalue_of_posSemidef hSigma]
    set μ := psdEigenvalue hSigma r
    have hμ_nn : 0 ≤ μ := psdEigenvalue_nonneg hSigma r
    by_cases hTy0 : Sigma.toEuclideanLin y = 0
    · rw [hTy0, norm_zero]
      exact mul_nonneg hμ_nn (norm_nonneg y)
    · have hy0 : y ≠ 0 := fun h ↦ hTy0 (by rw [h, map_zero])
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hTy_pos : 0 < ‖Sigma.toEuclideanLin y‖ := norm_pos_iff.mpr hTy0
      have hTy_orth : Sigma.toEuclideanLin y ∈ (LinearMap.range U.toEuclideanLin)ᗮ := by
        intro x hx
        rw [← hT_symm x y]
        exact hy _ (hinv x hx)
      let v : EuclideanSpace ℝ (Fin d) :=
        (‖y‖ / ‖Sigma.toEuclideanLin y‖) • Sigma.toEuclideanLin y
      have hv_orth : v ∈ (LinearMap.range U.toEuclideanLin)ᗮ := Submodule.smul_mem _ _ hTy_orth
      have hv_norm : ‖v‖ = ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hy_pos.le hTy_pos.le),
          div_mul_cancel₀ _ hTy_pos.ne']
      have hpol :
          4 * ⟪v, Sigma.toEuclideanLin y⟫_ℝ =
            ⟪v + y, Sigma.toEuclideanLin (v + y)⟫_ℝ - ⟪v - y, Sigma.toEuclideanLin (v - y)⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        have hsym : ⟪y, Sigma.toEuclideanLin v⟫_ℝ = ⟪v, Sigma.toEuclideanLin y⟫_ℝ := by
          rw [real_inner_comm, hT_symm]
        linarith [hsym]
      have hlhs : 4 * ⟪v, Sigma.toEuclideanLin y⟫_ℝ = 4 * ‖y‖ * ‖Sigma.toEuclideanLin y‖ := by
        dsimp only [v]
        rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
        have hne : ‖Sigma.toEuclideanLin y‖ ≠ 0 := hTy_pos.ne'
        field_simp [hne]
      have hsub_nn : 0 ≤ ⟪v - y, Sigma.toEuclideanLin (v - y)⟫_ℝ :=
        inner_toEuclideanLin_nonneg_of_posSemidef hSigma (v - y)
      have hadd_le : ⟪v + y, Sigma.toEuclideanLin (v + y)⟫_ℝ ≤ μ * ‖v + y‖ ^ 2 :=
        hup_ray (v + y) (Submodule.add_mem _ hv_orth hy)
      have hnorm_add : ‖v + y‖ ≤ 2 * ‖y‖ := by
        calc ‖v + y‖ ≤ ‖v‖ + ‖y‖ := norm_add_le v y
          _ = 2 * ‖y‖ := by rw [hv_norm, two_mul]
      have hnorm_add_sq : ‖v + y‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_add 2
        linarith [hsq]
      have h4_le : 4 * ‖y‖ * ‖Sigma.toEuclideanLin y‖ ≤ μ * (4 * ‖y‖ ^ 2) := by
        calc 4 * ‖y‖ * ‖Sigma.toEuclideanLin y‖
            = 4 * ⟪v, Sigma.toEuclideanLin y⟫_ℝ := hlhs.symm
          _ = ⟪v + y, Sigma.toEuclideanLin (v + y)⟫_ℝ -
                ⟪v - y, Sigma.toEuclideanLin (v - y)⟫_ℝ := hpol
          _ ≤ ⟪v + y, Sigma.toEuclideanLin (v + y)⟫_ℝ := sub_le_self _ hsub_nn
          _ ≤ μ * ‖v + y‖ ^ 2 := hadd_le
          _ ≤ μ * (4 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_add_sq hμ_nn
      have hmul : (4 * ‖y‖) * ‖Sigma.toEuclideanLin y‖ ≤ (4 * ‖y‖) * (μ * ‖y‖) := by
        linarith [h4_le]
      exact (mul_le_mul_iff_right₀ (by positivity)).mp hmul

private theorem isTopEigenbasis_of_isTopLeftSingularBasis {d r : ℕ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    {U : Matrix (Fin d) (Fin r) ℝ} (hSing : Matrix.IsTopLeftSingularBasis Sigma r U) :
    IsTopEigenbasis hSigma U := by
  rcases hSing with ⟨hU_orth, hinv_sq, hlow_norm, hup_norm⟩
  have hT_symm : Sigma.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hSigma.isHermitian
  have hSigma_t : Sigmaᵀ = Sigma := by
    have h := hSigma.isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let L := LinearMap.range U.toEuclideanLin
  have hTT_inv : ∀ x ∈ L, (Sigma.toEuclideanLin * Sigma.toEuclideanLin) x ∈ L := by
    intro x hx
    have hmul :
        (Sigma.toEuclideanLin * Sigma.toEuclideanLin) x = (Sigma * Sigmaᵀ).toEuclideanLin x := by
      rw [hSigma_t]
      ext i
      exact congrFun (Matrix.mulVec_mulVec x.ofLp Sigma Sigma) i
    rw [hmul]
    exact hinv_sq x hx
  have hinv : ∀ x ∈ L, Sigma.toEuclideanLin x ∈ L := by
    let eig := hSigma.isHermitian.eigenvalues
    let b := hSigma.isHermitian.eigenvectorBasis
    have hinj : ∀ i j : Fin d, eig i ^ 2 = eig j ^ 2 → eig i = eig j := fun i j hij ↦
      (sq_eq_sq₀ (hSigma.eigenvalues_nonneg i) (hSigma.eigenvalues_nonneg j)).mp hij
    obtain ⟨q, hq⟩ := (Polynomial.exists_eval_eq_iff (fun i ↦ eig i ^ 2) eig).mpr hinj
    have hT_eq :
        Polynomial.aeval (Sigma.toEuclideanLin * Sigma.toEuclideanLin) q =
          Sigma.toEuclideanLin := by
      apply b.toBasis.ext
      intro i
      rw [b.coe_toBasis]
      have hTi : Sigma.toEuclideanLin (b i) = eig i • b i := by
        ext j
        exact congrFun (hSigma.isHermitian.mulVec_eigenvectorBasis i) j
      have hTTi : (Sigma.toEuclideanLin * Sigma.toEuclideanLin) (b i) = eig i ^ 2 • b i := by
        rw [mul_apply_eq_comp, hTi, map_smul, hTi, smul_smul, sq]
      rw [aeval_apply_of_apply_eq_smul hTTi q, hq i, hTi]
    intro x hx
    rw [← hT_eq]
    exact aeval_mem_of_invariant hTT_inv q x hx
  refine ⟨hU_orth, hinv, ?_, ?_⟩
  · intro x hx
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, zero_mul]
      exact inner_toEuclideanLin_nonneg_of_posSemidef hSigma x
    · simp only [hr0, ↓reduceIte]
      set μ := psdEigenvalue hSigma (r - 1)
      let TL : L →ₗ[ℝ] L := Sigma.toEuclideanLin.restrict hinv
      have hTL_symm : TL.IsSymmetric := hT_symm.restrict_invariant hinv
      let nL := Module.finrank ℝ L
      let bL : OrthonormalBasis (Fin nL) ℝ L := hTL_symm.eigenvectorBasis rfl
      let evalL : Fin nL → ℝ := hTL_symm.eigenvalues rfl
      have hb_norm : ∀ i : Fin nL, ‖(bL i : EuclideanSpace ℝ (Fin d))‖ = 1 :=
        fun i ↦ bL.norm_eq_one i
      have heval_nn : ∀ i : Fin nL, 0 ≤ evalL i := fun i ↦ by
        have hinner : 0 ≤ ⟪(bL i : EuclideanSpace ℝ (Fin d)),
            Sigma.toEuclideanLin (bL i : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
          inner_toEuclideanLin_nonneg_of_posSemidef hSigma _
        have happly : Sigma.toEuclideanLin (bL i : EuclideanSpace ℝ (Fin d)) =
            evalL i • (bL i : EuclideanSpace ℝ (Fin d)) :=
          congrArg Subtype.val (hTL_symm.apply_eigenvectorBasis rfl i)
        rw [happly, inner_smul_right, real_inner_self_eq_norm_sq, hb_norm i,
          one_pow, mul_one] at hinner
        exact hinner
      have heval_ge : ∀ i : Fin nL, μ ≤ evalL i := fun i ↦ by
        have hlow := hlow_norm (bL i : EuclideanSpace ℝ (Fin d)) (bL i).2
        simp only [hr0, ↓reduceIte] at hlow
        rw [singularValue_eq_psdEigenvalue_of_posSemidef hSigma, hSigma_t] at hlow
        have happly : Sigma.toEuclideanLin (bL i : EuclideanSpace ℝ (Fin d)) =
            evalL i • (bL i : EuclideanSpace ℝ (Fin d)) :=
          congrArg Subtype.val (hTL_symm.apply_eigenvectorBasis rfl i)
        rw [happly, norm_smul, Real.norm_of_nonneg (heval_nn i), hb_norm i, mul_one] at hlow
        simpa only [mul_one] using hlow
      let xL : L := ⟨x, hx⟩
      have hinner_eq : ⟪x, Sigma.toEuclideanLin x⟫_ℝ = ⟪xL, TL xL⟫_ℝ := rfl
      rw [hinner_eq, ← bL.repr.inner_map_map xL (TL xL), PiLp.inner_apply]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin nL, ((bL.repr xL).ofLp i) ^ 2 := by
        have hnx : ‖x‖ = ‖bL.repr xL‖ := by
          change ‖xL‖ = ‖bL.repr xL‖
          exact (bL.repr.norm_map xL).symm
        rw [hnx, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hTL_symm.eigenvectorBasis_apply_self_apply rfl xL i]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
      dsimp only [evalL, bL] at heval_ge ⊢
      nlinarith [heval_ge i, sq_nonneg (((hTL_symm.eigenvectorBasis rfl).repr xL).ofLp i)]
  · intro y hy
    have hup := hup_norm y hy
    rw [hSigma_t, singularValue_eq_psdEigenvalue_of_posSemidef hSigma] at hup
    calc ⟪y, Sigma.toEuclideanLin y⟫_ℝ
        ≤ ‖y‖ * ‖Sigma.toEuclideanLin y‖ := real_inner_le_norm y _
      _ ≤ ‖y‖ * (psdEigenvalue hSigma r * ‖y‖) :=
          mul_le_mul_of_nonneg_left hup (norm_nonneg y)
      _ = psdEigenvalue hSigma r * ‖y‖ ^ 2 := by ring

/-- Equivalence between `IsTopEigenbasis hSigma U` and `Matrix.IsTopLeftSingularBasis Sigma r U`
for a positive semidefinite covariance matrix $\bm{\Sigma} \in \mathbb{R}^{d \times d}$. -/
theorem isTopEigenbasis_iff_isTopLeftSingularBasis {d r : ℕ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (U : Matrix (Fin d) (Fin r) ℝ) :
    IsTopEigenbasis hSigma U ↔ Matrix.IsTopLeftSingularBasis Sigma r U :=
  ⟨isTopLeftSingularBasis_of_isTopEigenbasis hSigma,
    isTopEigenbasis_of_isTopLeftSingularBasis hSigma⟩

private theorem colSubspace_eq_range_toEuclideanLin {m n : Type*}
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) :
    Matrix.colSubspace U = LinearMap.range U.toEuclideanLin := by
  ext v
  rw [Matrix.mem_colSubspace_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨WithLp.toLp 2 x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.ofLp, rfl⟩

/-- **Unconditional Wedin / Yu–Wang–Samworth factor-$2$ perturbation bound** for arbitrary-rank
matrices (`Full.tex:266-271, 579-580`):
if `U` and `U_hat` are top-$r$ left singular bases of `A` and `A_hat` with positive spectral gap
`0 < A.singularValue (r - 1) - A.singularValue r`, then unconditionally (with no small-noise
restriction),
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\bm{U}), \mathrm{range}(\widehat{\bm{U}})\right) \le
\frac{2 \, \|\widehat{\bm{A}} - \bm{A}\|_2}{\sigma_r(\bm{A}) - \sigma_{r+1}(\bm{A})}.$$ -/
theorem projectionGap_colSubspace_le_two_mul_div_of_isTopLeftSingularBasis
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A A_hat : Matrix m n ℝ} {r : ℕ} (hr : 1 ≤ r)
    {U U_hat : Matrix m (Fin r) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis A r U)
    (hU_hat : Matrix.IsTopLeftSingularBasis A_hat r U_hat)
    (hgap : 0 < A.singularValue (r - 1) - A.singularValue r) :
    (Matrix.colSubspace U).projectionGap (Matrix.colSubspace U_hat) ≤
      2 * Matrix.spectralNorm (A_hat - A) / (A.singularValue (r - 1) - A.singularValue r) := by
  set g := A.singularValue (r - 1) - A.singularValue r
  set e := Matrix.spectralNorm (A_hat - A)
  by_cases hsmall : e < g / 2
  · have hpos : 0 < g - e := by linarith
    have hwedin := Matrix.wedin_sinTheta_bound hr hU hU_hat hpos
    have hgap_eq :
        (Matrix.colSubspace U).projectionGap (Matrix.colSubspace U_hat) =
          Matrix.spectralNorm (U * Uᵀ - U_hat * U_hatᵀ) := by
      rw [Submodule.projectionGap_def, colSubspace_eq_range_toEuclideanLin,
        colSubspace_eq_range_toEuclideanLin,
        ← hU.1.toEuclideanLin_mul_transpose_eq_starProjection,
        ← hU_hat.1.toEuclideanLin_mul_transpose_eq_starProjection,
        Matrix.spectralNorm_def, map_sub, map_sub]
    rw [hgap_eq]
    refine hwedin.trans ?_
    have hden_ge : g / 2 ≤ g - e := by linarith
    calc e / (g - e) ≤ e / (g / 2) :=
          div_le_div_of_nonneg_left (Matrix.spectralNorm_nonneg _) (by positivity) hden_ge
      _ = 2 * e / g := by ring
  · have hlarge : g / 2 ≤ e := not_lt.mp hsmall
    have hle_one : (Matrix.colSubspace U).projectionGap (Matrix.colSubspace U_hat) ≤ 1 :=
      Submodule.projectionGap_le_one _ _
    have hone_le : 1 ≤ 2 * e / g := (one_le_div hgap).mpr (by linarith)
    exact hle_one.trans hone_le

/-- **Davis–Kahan Covariance Subspace Stability** (`Full.tex:246, 266-271, 579-580`):
if $\bm{U}$ and $\widehat{\bm{U}}$ are top-$r$ eigenbases of PSD covariance matrices
$\bm{\Sigma}, \widehat{\bm{\Sigma}} \in \mathbb{R}^{d \times d}$ with eigengap
$\lambda_{r-1}(\bm{\Sigma}) - \lambda_r(\bm{\Sigma}) \ge \mathrm{gap} > 0$, then
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\widehat{\bm{U}}), \mathrm{range}(\bm{U})\right) \le
\frac{2}{\mathrm{gap}} \, \|\widehat{\bm{\Sigma}} - \bm{\Sigma}\|_2.$$ -/
theorem davis_kahan_cov_subspace_bound {d r : ℕ}
    {Sigma Sigma_hat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma_hat : Sigma_hat.PosSemidef)
    {U U_hat : Matrix (Fin d) (Fin r) ℝ}
    (hEig : IsTopEigenbasis hSigma U) (hEig_hat : IsTopEigenbasis hSigma_hat U_hat)
    {gap : ℝ} (hr : 1 ≤ r) (hgap_pos : 0 < gap)
    (hgap_le : gap ≤ psdEigenvalue hSigma (r - 1) - psdEigenvalue hSigma r) :
    (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U) ≤
      (2 / gap) * Matrix.spectralNorm (Sigma_hat - Sigma) := by
  have hSing : Matrix.IsTopLeftSingularBasis Sigma r U :=
    (isTopEigenbasis_iff_isTopLeftSingularBasis hSigma U).mp hEig
  have hSing_hat : Matrix.IsTopLeftSingularBasis Sigma_hat r U_hat :=
    (isTopEigenbasis_iff_isTopLeftSingularBasis hSigma_hat U_hat).mp hEig_hat
  have hgap_sv : gap ≤ Sigma.singularValue (r - 1) - Sigma.singularValue r := by
    rwa [singularValue_eq_psdEigenvalue_of_posSemidef hSigma,
      singularValue_eq_psdEigenvalue_of_posSemidef hSigma]
  have hdk :=
    projectionGap_colSubspace_le_two_mul_div_of_isTopLeftSingularBasis hr hSing hSing_hat
      (lt_of_lt_of_le hgap_pos hgap_sv)
  rw [Submodule.projectionGap_comm]
  refine hdk.trans ?_
  calc 2 * Matrix.spectralNorm (Sigma_hat - Sigma) /
        (Sigma.singularValue (r - 1) - Sigma.singularValue r)
      ≤ 2 * Matrix.spectralNorm (Sigma_hat - Sigma) / gap :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _))
          hgap_pos hgap_sv
    _ = (2 / gap) * Matrix.spectralNorm (Sigma_hat - Sigma) := by ring

/-- **Theorem 2, End-to-End Covariance Consistency Form** (`\label{t2}`, `Full.tex:246, 265-277,
579-580`):
when each agent computes a top-$r_i$ eigenbasis $\widehat{\bm{U}}_i$ of its empirical PSD
covariance $\widehat{\bm{\Sigma}}_i$ (`Sigma_hat i`) with estimation error
$\Delta_i = \|\widehat{\bm{\Sigma}}_i - \bm{\Sigma}_i\|_2 \le \Delta_{\max}$, and each population
covariance $\bm{\Sigma}_i$ has top-$r_i$ eigenbasis $\bm{U}_i^* = \bm{U}^*\bm{O}_i$ with eigengap
at least $\mathrm{gap} > 0$, setting $L = 2 / \mathrm{gap}$ yields
$$d_{\mathrm{Gr}}\!\left(\mathrm{range}(\widehat{\bm{U}}_{\mathrm{fuse}}), \mathcal{S}^*\right)
\le \mathrm{svdFusionConst}(2 / \mathrm{gap}, \beta, N) \cdot \Delta_{\max}.$$ -/
theorem theorem2_svd_fusion_covariance_consistency {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {Sigma Sigma_hat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ i : Fin N, (Sigma i).PosSemidef)
    (hSigma_hat : ∀ i : Fin N, (Sigma_hat i).PosSemidef)
    {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
    (hEig_star : ∀ i : Fin N, IsTopEigenbasis (hSigma i) (U_star * O i))
    (hEig_hat : ∀ i : Fin N, IsTopEigenbasis (hSigma_hat i) (U_hat i))
    {U_fuse : Matrix (Fin d) (Fin R) ℝ}
    (hU_fuse : Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) R U_fuse)
    {β gap Δ_max : ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1))
    (hr : ∀ i : Fin N, 1 ≤ r i) (hgap_pos : 0 < gap)
    (hgap_le : ∀ i : Fin N,
      gap ≤ psdEigenvalue (hSigma i) (r i - 1) - psdEigenvalue (hSigma i) (r i))
    (hΔ_le : ∀ i : Fin N, Matrix.spectralNorm (Sigma_hat i - Sigma i) ≤ Δ_max) :
    0 < svdFusionConst (2 / gap) β N ∧
      (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ≤
        svdFusionConst (2 / gap) β N * Δ_max :=
  theorem2_svd_fusion_consistency hU_star hO (fun i ↦ (hEig_hat i).1) hU_fuse hR hβ_pos hβ_le
    (div_pos zero_lt_two hgap_pos)
    (fun i ↦ davis_kahan_cov_subspace_bound (hSigma i) (hSigma_hat i) (hEig_star i) (hEig_hat i)
      (hr i) hgap_pos (hgap_le i))
    hΔ_le

/-! ### 4. Case-1 Counterexample to Unshifted-Gap Factor-1 Wedin Step (`Full.tex:559-570`) -/

/-- **Case-1 Refutation of the Unshifted-Denominator Wedin Inequality (`Full.tex:559-570`)**:
with $\bm{B}^* = \mathrm{diag}(1, 0)$ ($\mathrm{gap}_\star = \sigma_1(\bm{B}^*) -
\sigma_2(\bm{B}^*) = 1$) and $\bm{B} = \mathrm{diag}(1/2, 3/5)$, the top-$1$ left singular spaces
satisfy $d_{\mathrm{Gr}}(\widehat{\mathcal{U}}, \mathcal{U}^*) = 1 > 3/5 = \|\bm{B} -
\bm{B}^*\|_2 / \mathrm{gap}_\star$, confirming that the unshifted-denominator Wedin step in
`Full.tex:559-570` requires the factor of $2$ established in `theorem2_svd_fusion_explicit_bound`
(or the shifted denominator $\beta - \sqrt{2N}L\Delta_{\max}$ in
`theorem2_svd_fusion_wedin_gap_bound`). -/
theorem wedin_unshifted_ratio_refuted :
    let B_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 1 else 0)
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 1 / 2 else 3 / 5)
    let U_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 1 else 0
    let U_hat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 0 else 1
    B_star.rank = 1 ∧
      Matrix.IsTopLeftSingularBasis B_star 1 U_star ∧
      Matrix.IsTopLeftSingularBasis B 1 U_hat ∧
      0 < B_star.singularValue 0 - B_star.singularValue 1 ∧
      Matrix.spectralNorm (B - B_star) / (B_star.singularValue 0 - B_star.singularValue 1) <
        (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) := by
  dsimp only
  let d_star : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let d_B : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 3 / 5
  let B_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d_star
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d_B
  let U_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 1 else 0
  let U_hat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 0 else 1
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsv_star0 : B_star.singularValue 0 = 1 := by
    have h := Matrix.singularValues_toLin_diagonal e d_star (Equiv.refl _)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d_star]) 0
    rw [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa [d_star] using h
  have hsv_star1 : B_star.singularValue 1 = 0 := by
    have h := Matrix.singularValues_toLin_diagonal e d_star (Equiv.refl _)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d_star]) 1
    rw [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa [d_star] using h
  have hBstar_rank : B_star.rank = 1 := by
    have h0 : 0 < B_star.rank := (Matrix.singularValue_pos_iff B_star 0).mp (by linarith)
    have h1 : B_star.rank ≤ 1 := not_lt.mp fun h ↦ by
      have hpos := (Matrix.singularValue_pos_iff B_star 1).mpr h
      linarith
    omega
  have hU_star_orth : U_star.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U_star, Matrix.mul_apply]
  have hU_hat_orth : U_hat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U_hat, Matrix.mul_apply, Fin.sum_univ_two]
  have htop_star : Matrix.IsTopLeftSingularBasis B_star 1 U_star := by
    rw [Matrix.isTopLeftSingularBasis_iff_of_rank_eq hBstar_rank]
    refine ⟨hU_star_orth, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_star, B_star, d_star, Matrix.mul_apply]
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
  have hsv_B0 : B.singularValue 0 = 3 / 5 := by
    have h := Matrix.singularValues_toLin_diagonal e d_B sw
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw, d_B]; norm_num) 0
    rw [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    dsimp only [B]
    simpa using h.trans (by simp [sw, d_B])
  have hsv_B1 : B.singularValue 1 = 1 / 2 := by
    have h := Matrix.singularValues_toLin_diagonal e d_B sw
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw, d_B]; norm_num) 1
    rw [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    dsimp only [B]
    simpa using h.trans (by simp [sw, d_B])
  have htop_hat : Matrix.IsTopLeftSingularBasis B 1 U_hat := by
    have hrange_eq : ∀ x ∈ LinearMap.range U_hat.toEuclideanLin, x.ofLp 0 = 0 := by
      rintro _ ⟨y, rfl⟩
      simp [toEuclideanLin_coord, U_hat, Matrix.mulVec, dotProduct]
    have horth_eq : ∀ y ∈ (LinearMap.range U_hat.toEuclideanLin)ᗮ, y.ofLp 1 = 0 := fun y hy ↦ by
      have hmem : U_hat.toEuclideanLin (EuclideanSpace.single 0 1) ∈
          LinearMap.range U_hat.toEuclideanLin := ⟨EuclideanSpace.single 0 1, rfl⟩
      have h0 := Submodule.inner_right_of_mem_orthogonal hmem hy
      simpa [PiLp.inner_apply, Fin.sum_univ_two, toEuclideanLin_coord, U_hat,
        Matrix.mulVec, dotProduct] using h0
    have hBt_mul : Bᵀ * B = Matrix.diagonal (fun i ↦ d_B i ^ 2) := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    have hBBt : B * Bᵀ = Matrix.diagonal (fun i ↦ d_B i ^ 2) := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    refine ⟨hU_hat_orth, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨WithLp.toLp 2 (fun _ ↦ (9 / 25 : ℝ) * x.ofLp 1), ?_⟩
      ext i
      rw [hBBt, toEuclideanLin_coord, toEuclideanLin_coord, Matrix.mulVec_diagonal]
      fin_cases i
      · dsimp [Matrix.mulVec, dotProduct, U_hat, d_B]; simp [hrange_eq x hx]
      · simp [U_hat, d_B, Matrix.mulVec, dotProduct,
          -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        ring
    · intro x hx
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hsv_B0]
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, toEuclideanLin_coord, toEuclideanLin_coord, Matrix.diagonal_transpose,
        Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      simp [Real.norm_eq_abs, mul_pow, sq_abs, hrange_eq x hx, d_B]
    · intro y hy
      rw [hsv_B1]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, toEuclideanLin_coord, toEuclideanLin_coord, Matrix.diagonal_transpose,
        Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      simp [Real.norm_eq_abs, mul_pow, sq_abs, horth_eq y hy, d_B]
  have hnorm_E : Matrix.spectralNorm (B - B_star) ≤ 3 / 5 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : ((B - B_star).toEuclideanLin x).ofLp 0 = -(1 / 2) * x.ofLp 0 := by
      rw [toEuclideanLin_coord]
      simp [B, B_star, d_B, d_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have h1 : ((B - B_star).toEuclideanLin x).ofLp 1 = (3 / 5) * x.ofLp 1 := by
      rw [toEuclideanLin_coord]
      simp [B, B_star, d_B, d_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hdist :
      (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) = 1 := by
    rw [projectionGap_colSubspace_eq_spectralNorm hU_hat_orth hU_star_orth]
    refine le_antisymm ?_ ?_
    · refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have h0 : ((U_hat * U_hatᵀ - U_star * U_starᵀ).toEuclideanLin x).ofLp 0 = -x.ofLp 0 := by
        rw [toEuclideanLin_coord]
        simp [U_hat, U_star, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      have h1 : ((U_hat * U_hatᵀ - U_star * U_starᵀ).toEuclideanLin x).ofLp 1 = x.ofLp 1 := by
        rw [toEuclideanLin_coord]
        simp [U_hat, U_star, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [h0, h1, neg_sq]
    · have hpt := Matrix.norm_toEuclideanLin_le_spectralNorm (U_hat * U_hatᵀ - U_star * U_starᵀ)
        (EuclideanSpace.single 0 (1 : ℝ))
      have hnorm_single : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp
      have hnorm_lhs :
          ‖(U_hat * U_hatᵀ - U_star * U_starᵀ).toEuclideanLin
            (EuclideanSpace.single 0 (1 : ℝ))‖ = 1 := by
        have hsq :
            ‖(U_hat * U_hatᵀ - U_star * U_starᵀ).toEuclideanLin
              (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [toEuclideanLin_coord, U_hat, U_star, Matrix.mulVec, dotProduct]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      rw [hnorm_lhs, hnorm_single, mul_one] at hpt
      exact hpt
  refine ⟨hBstar_rank, htop_star, htop_hat, by linarith, ?_⟩
  rw [hsv_star0, hsv_star1, sub_zero, div_one, hdist]
  linarith

/-! ### 5. Concrete Non-Vacuity Witness (`d = 3, R = 2, N = 2`) -/

/-- Concrete nontrivial $d = 3, R = 2, N = 2$ non-vacuity witness for **Theorem 2**
(`\label{t2}`, `Full.tex:265-277`) wired directly to `fusedBasis`:
with $r_i = 1$, $\bm{O}_0 = [1, 0]^\top$, $\bm{O}_1 = [0, 1]^\top$, $\widehat{\bm{U}}_0 =
[1, 0, 0]^\top$, $\widehat{\bm{U}}_1 = [0, 4/5, 3/5]^\top$, $\Delta = [0, 3/5]$, $L = 1$, and
$\beta = 1$, the coverage singular value satisfies $1 \le \sigma_2(\bm{M})$ and the fused basis
achieves strictly positive Grassmann error $d_{\mathrm{Gr}}(\mathrm{range}(\widehat{\bm{U}}_
{\mathrm{fuse}}), \mathcal{S}^*) = 3/5 \le \mathrm{svdFusionConst}(1, 1, 2) \cdot (3/5)$. -/
theorem svd_fusion_consistency_witness :
    let U_star : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun row col ↦ if row.1 = col.1 then 1 else 0
    let O : (i : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun i ↦ Matrix.of fun row _ ↦ if row = i then 1 else 0
    let U_hat : (i : Fin 2) → Matrix (Fin 3) (Fin 1) ℝ := fun i ↦
      if i = 0 then Matrix.of fun row _ ↦ if row = 0 then 1 else 0
      else Matrix.of fun row _ ↦ if row = 1 then 4 / 5 else if row = 2 then 3 / 5 else 0
    let Δ : Fin 2 → ℝ := ![0, 3 / 5]
    let U_fuse := fusedBasis (P_k := 2) U_hat (by decide)
    U_star.IsOrthonormalCols ∧
      (∀ i : Fin 2, (O i).IsOrthonormalCols) ∧
      (∀ i : Fin 2, (U_hat i).IsOrthonormalCols) ∧
      (1 : ℝ) ≤ (Matrix.sigmaFromCols O).singularValue 1 ∧
      (∀ i : Fin 2,
        (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤
          1 * Δ i) ∧
      (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) = 3 / 5 ∧
      0 < (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ∧
      (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) ≤
        svdFusionConst 1 1 2 * (3 / 5) := by
  dsimp only
  let U_star : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun row col ↦ if row.1 = col.1 then 1 else 0
  let O : (i : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun i ↦ Matrix.of fun row _ ↦ if row = i then 1 else 0
  let U_hat : (i : Fin 2) → Matrix (Fin 3) (Fin 1) ℝ := fun i ↦
    if i = 0 then Matrix.of fun row _ ↦ if row = 0 then 1 else 0
    else Matrix.of fun row _ ↦ if row = 1 then 4 / 5 else if row = 2 then 3 / 5 else 0
  let Δ : Fin 2 → ℝ := ![0, 3 / 5]
  let U_fuse := fusedBasis (P_k := 2) U_hat (by decide)
  have hU_star : U_star.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U_star, Matrix.mul_apply, Fin.sum_univ_three]
  have hO : ∀ i : Fin 2, (O i).IsOrthonormalCols := fun i ↦ by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b; fin_cases i <;>
      simp [O, Matrix.mul_apply]
  have hU_hat : ∀ i : Fin 2, (U_hat i).IsOrthonormalCols := fun i ↦ by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b; fin_cases i
    · simp [U_hat, Matrix.mul_apply]
    · simp [U_hat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hM_orth : (Matrix.sigmaFromCols O)ᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sigmaFromCols_apply, O]
  have hM_sv : (1 : ℝ) ≤ (Matrix.sigmaFromCols O).singularValue 1 := by
    have h1s : (1 : Matrix (Fin 2) (Fin 2) ℝ).singularValue 1 = 1 := by
      have hd := Matrix.singularValues_toLin_diagonal
        (EuclideanSpace.basisFun (Fin 2) ℝ) (fun _ ↦ (1 : ℝ)) (Equiv.refl _)
        (fun _ _ _ ↦ le_rfl) ⟨1, by decide⟩
      rw [Matrix.singularValue_def]
      simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.diagonal_one,
        norm_one] using hd
    have h := hM_orth.singularValue_mul_transpose_right (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    rw [Matrix.one_mul, Matrix.transpose_transpose, h1s] at h
    exact h.ge
  let Mdiff : Matrix (Fin 3) (Fin 3) ℝ :=
    U_hat 1 * (U_hat 1)ᵀ - (U_star * O 1) * (U_star * O 1)ᵀ
  have hMdiff_norm : Matrix.spectralNorm Mdiff = 3 / 5 := by
    have h0 : ∀ x : EuclideanSpace ℝ (Fin 3), (Mdiff.toEuclideanLin x).ofLp 0 = 0 := fun x ↦ by
      change (Mdiff *ᵥ x.ofLp) 0 = 0
      simp [Mdiff, U_hat, U_star, O, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two]
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 3),
        (Mdiff.toEuclideanLin x).ofLp 1 = -(9 / 25) * x.ofLp 1 + (12 / 25) * x.ofLp 2 :=
      fun x ↦ by
        change (Mdiff *ᵥ x.ofLp) 1 = _
        simp [Mdiff, U_hat, U_star, O, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_three, Fin.sum_univ_two, Function.swap]; ring
    have h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
        (Mdiff.toEuclideanLin x).ofLp 2 = (12 / 25) * x.ofLp 1 + (9 / 25) * x.ofLp 2 :=
      fun x ↦ by
        change (Mdiff *ᵥ x.ofLp) 2 = _
        simp [Mdiff, U_hat, U_star, O, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_three, Fin.sum_univ_two, Function.swap]; ring
    have hMdiff_le : Matrix.spectralNorm Mdiff ≤ 3 / 5 := by
      refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [h0 x, h1 x, h2 x]
      nlinarith [sq_nonneg (x.ofLp 0)]
    have hMdiff_ge : 3 / 5 ≤ Matrix.spectralNorm Mdiff := by
      have hpt := Matrix.norm_toEuclideanLin_le_spectralNorm Mdiff
        (EuclideanSpace.single 1 (1 : ℝ))
      have hlhs : ‖Mdiff.toEuclideanLin (EuclideanSpace.single 1 (1 : ℝ))‖ = 3 / 5 := by
        have hsq :
            ‖Mdiff.toEuclideanLin (EuclideanSpace.single 1 (1 : ℝ))‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
            h0 (EuclideanSpace.single 1 (1 : ℝ)), h1 (EuclideanSpace.single 1 (1 : ℝ)),
            h2 (EuclideanSpace.single 1 (1 : ℝ))]
          simp
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      simpa [hlhs] using hpt
    exact le_antisymm hMdiff_le hMdiff_ge
  have hstab :
      ∀ i : Fin 2,
        (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤
          1 * Δ i := fun i ↦ by
    fin_cases i
    · change
        (Matrix.colSubspace (U_hat 0)).projectionGap (Matrix.colSubspace (U_star * O 0)) ≤
          1 * Δ 0
      have heq : U_hat 0 = U_star * O 0 := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [U_hat, U_star, O, Matrix.mul_apply]
      rw [heq, Submodule.projectionGap_self]
      simp [Δ]
    · change
        (Matrix.colSubspace (U_hat 1)).projectionGap (Matrix.colSubspace (U_star * O 1)) ≤
          1 * Δ 1
      rw [projectionGap_colSubspace_eq_spectralNorm (hU_hat 1) (hU_star.mul (hO 1)),
        show Δ 1 = 3 / 5 by rfl, one_mul]
      exact hMdiff_norm.le
  let W : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if c = 0 then U_hat 0 r 0 else U_hat 1 r 0
  have hW_orth : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, U_hat, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hB_orth : (Matrix.sigmaFromCols U_hat).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    rcases a with ⟨ia, ja⟩; rcases b with ⟨ib, jb⟩
    fin_cases ja; fin_cases jb; fin_cases ia <;> fin_cases ib <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, U_hat]; norm_num
  have hB_rank : (Matrix.sigmaFromCols U_hat).rank = 2 := by
    rw [hB_orth.rank_eq_card, Fintype.card_sigma]; decide
  have htop_fuse : Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) 2 U_fuse :=
    isTopLeftSingularBasis_fusedBasis U_hat (by decide)
  have hfuse_prop := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hB_rank U_fuse).mp htop_fuse
  have hrange_fuse :
      Matrix.colSubspace U_fuse = Matrix.colSubspace (Matrix.sigmaFromCols U_hat) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      rw [Matrix.mem_colSubspace_iff] at hv ⊢
      rcases hv with ⟨x, rfl⟩
      refine ⟨(U_fuseᵀ * Matrix.sigmaFromCols U_hat) *ᵥ x, ?_⟩
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hfuse_prop.2]
    · rw [finrank_colSubspace_eq_rank, hB_rank,
        finrank_colSubspace_of_isOrthonormalCols hfuse_prop.1]
  have hrange_W :
      Matrix.colSubspace W = Matrix.colSubspace (Matrix.sigmaFromCols U_hat) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · have hWB : W * Wᵀ * Matrix.sigmaFromCols U_hat = Matrix.sigmaFromCols U_hat := by
        ext r c; rcases c with ⟨i, j⟩; fin_cases j; fin_cases i <;> fin_cases r <;>
          simp [W, U_hat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
      intro v hv
      rw [Matrix.mem_colSubspace_iff] at hv ⊢
      rcases hv with ⟨x, rfl⟩
      refine ⟨(Wᵀ * Matrix.sigmaFromCols U_hat) *ᵥ x, ?_⟩
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hWB]
    · rw [finrank_colSubspace_eq_rank, hB_rank,
        finrank_colSubspace_of_isOrthonormalCols hW_orth]
  have hW_diff : W * Wᵀ - U_star * U_starᵀ = Mdiff := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mdiff, W, U_hat, U_star, O, Matrix.mul_apply, Fin.sum_univ_two]
  have hdist :
      (Matrix.colSubspace U_fuse).projectionGap (Matrix.colSubspace U_star) = 3 / 5 := by
    rw [hrange_fuse, ← hrange_W, projectionGap_colSubspace_eq_spectralNorm hW_orth hU_star,
      hW_diff, hMdiff_norm]
  have hcons := (theorem2_fusedBasis_consistency hU_star hO hU_hat (by decide : 2 ≤ 3)
    (by decide) zero_lt_one hM_sv zero_lt_one hstab (Δ_max := 3 / 5)
    (fun i ↦ by fin_cases i <;> norm_num [Δ])).2
  exact ⟨hU_star, hO, hU_hat, hM_sv, hstab, hdist, by rw [hdist]; norm_num, hcons⟩

end Papers.arxiv_2511_08707
