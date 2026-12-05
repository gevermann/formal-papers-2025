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

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_13727.LinearDynamics

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Asymptotic Strong Low-Rank Structure, Low-Rank Suppression, and Sign Correction

Formalization of Sections 3.2 and 3.3 (`\label{SLRS}`, Eq. `\label{Exa}`,
lines 415–433), Appendix C, and the Appendix D sign correction
(`L1246`) of Yue Wan and Robert Rosenbaum, *High-dimensional dynamics in low-dimensional networks*
(`arXiv:2504.13727`).

## Main declarations

* **Asymptotic strong low-rank and covariance-dimensionality predicates**:
  `IsStronglyLowRankSeq`, `IsLowDimCovarianceSeq`,
  `IsHighDimCovarianceSeq`.
* **Compact SVD vector API and Weyl singular-value perturbation bounds**:
  `compactSVDColU`, `compactSVDColV`,
  `compactSVDInnerColU_of_isOrthonormalCols`,
  `compactSVDInnerColV_of_isOrthonormalCols`,
  `isCompactSVD_toEuclideanLin_colV`,
  `isCompactSVD_transpose_toEuclideanLin_colU`,
  `isCompactSVD_singularValues_lt_rank_ge_inf`,
  `isCompactSVD_singularValues_ge_rank_eq_zero`,
  `isCompactSVD_singularValues_add_ge_inf_sub_l2_opNorm`,
  `isCompactSVD_singularValues_add_le_l2_opNorm`,
  `isStronglyLowRankSeq_add_of_compactSVD`.
* **Low-rank suppression, low-rank cancellation, feedforward reversal, and sign correction**:
  `alignedSuppressionInput`, `suppressedSteadyState`,
  `one_sub_toEuclideanLin_suppressedSteadyState`,
  `steadyState_eq_suppressed_of_aligned`, `norm_suppressedSteadyState`,
  `norm_alignedSuppressionInput_sub_colU_le`,
  `abs_norm_alignedSuppressionInput_sub_one_le`,
  `tendsto_suppression_of_tendsto_singularValue`,
  `lowRank_cancellation_inner`, `feedforward_amplification_reversal`,
  `alignedSuppressionInput_sub_plusSign`,
  `orthogonal_rankOne_plusSign_not_suppressed`.
* **Non-vacuity and sharpness witnesses**:
  `exists_nonNormal_hasSpectralStabilityMargin_fin_two`,
  `exists_isStronglyLowRankSeq_rankOne_witness`,
  `exists_isLowDimCovarianceSeq_rankOne_witness`,
  `isHighDimCovarianceSeq_one`.

## Source correspondence

* Section 3.2 & Appendix C:
  `IsStronglyLowRankSeq`, `IsLowDimCovarianceSeq`,
  `IsHighDimCovarianceSeq`, `isStronglyLowRankSeq_add_of_compactSVD`.
* Section 3.3, Eq. `\label{Exa}`, lines 415–433:
  `alignedSuppressionInput`, `suppressedSteadyState`,
  `one_sub_toEuclideanLin_suppressedSteadyState`,
  `steadyState_eq_suppressed_of_aligned`, `norm_suppressedSteadyState`,
  `abs_norm_alignedSuppressionInput_sub_one_le`,
  `tendsto_suppression_of_tendsto_singularValue`,
  `lowRank_cancellation_inner`, `feedforward_amplification_reversal`.
* Appendix D sign correction (`L1246`):
  `alignedSuppressionInput_sub_plusSign`,
  `orthogonal_rankOne_plusSign_not_suppressed`,
  `exists_nonNormal_hasSpectralStabilityMargin_fin_two`.

## Formalization Notes

* **Section 2 (line 249)**: The prose states that for rank-one symmetric $W_0 = c \mathbf{u}
  \mathbf{u}^T$ with $c < 0$, $[I - W]^{-1}$ has a small singular value near $1/(1 - |c|)$. Because
  $c < 0$, $1 - c = 1 + |c|$, so the suppressed singular value is near $1/(1 + |c|)$ (not
  $1/(1 - |c|)$, which is negative for $|c| > 1$).
* **Appendix D (`L1246`, line 1246)**: The prose writes
  $\mathbf{x}_a = \mathbf{u}_k + (W_1 \mathbf{v}_k + \mathbf{v}_k)/\sigma_k$ and
  $\mathbf{x}_c = (W_1 \mathbf{v}_k + \mathbf{v}_k)/\sigma_k$ with $+ \mathbf{v}_k$ instead of
  $- \mathbf{v}_k$ as in Section 2 (line 316) and Eq. `\label{Exa}` (line 415). Formalized in
  `alignedSuppressionInput_sub_plusSign` and
  `orthogonal_rankOne_plusSign_not_suppressed`: in the orthogonal non-normal setting of
  Figure 2, the $+ \mathbf{v}_k$ sign yields a steady-state response of norm strictly greater than
  $2$ rather than $O(\sigma_k^{-1})$ suppression.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_13727

/-! ### 1. Strongly Low-Rank and Low-Dimensionality Asymptotic Predicates (`SuppStrong`) -/

section AsymptoticDefinitions

/-- A sequence of `N × N` real matrices `W N` is **strongly low-rank** with rank `r` if
`1 ≤ r`, `r ≤ N` eventually, the top `r` singular values diverge to
`+∞`, and all remaining singular values (`j ≥ r`) are uniformly bounded. -/
def IsStronglyLowRankSeq (r : ℕ) (W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  1 ≤ r ∧ (∀ᶠ N in atTop, r ≤ N) ∧
    (∀ k : ℕ, k < r →
      Tendsto
        (fun N ↦ if h : k < N then (toEuclideanLin (W N)).singularValues (⟨k, h⟩ : Fin N) else 0)
        atTop atTop) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ j : Fin N, r ≤ (j : ℕ) →
      (toEuclideanLin (W N)).singularValues j ≤ C)

/-- Definitional expansion of `IsStronglyLowRankSeq`. -/
theorem isStronglyLowRankSeq_def (r : ℕ) (W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) :
    IsStronglyLowRankSeq r W =
      (1 ≤ r ∧ (∀ᶠ N in atTop, r ≤ N) ∧
        (∀ k : ℕ, k < r →
          Tendsto
            (fun N ↦ if h : k < N then
              (toEuclideanLin (W N)).singularValues (⟨k, h⟩ : Fin N) else 0)
            atTop atTop) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ j : Fin N, r ≤ (j : ℕ) →
          (toEuclideanLin (W N)).singularValues j ≤ C)) := by rfl

/-- Characterization of `IsStronglyLowRankSeq`. -/
@[simp, grind =]
theorem isStronglyLowRankSeq_iff {r : ℕ} {W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ} :
    IsStronglyLowRankSeq r W ↔
      1 ≤ r ∧ (∀ᶠ N in atTop, r ≤ N) ∧
        (∀ k : ℕ, k < r →
          Tendsto
            (fun N ↦ if h : k < N then
              (toEuclideanLin (W N)).singularValues (⟨k, h⟩ : Fin N) else 0)
            atTop atTop) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ j : Fin N, r ≤ (j : ℕ) →
          (toEuclideanLin (W N)).singularValues j ≤ C) := by rfl

/-- Simplified form of `IsStronglyLowRankSeq` using `singularValues k` directly. -/
theorem isStronglyLowRankSeq_iff_tendsto {r : ℕ} {W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ} :
    IsStronglyLowRankSeq r W ↔
      1 ≤ r ∧ (∀ᶠ N in atTop, r ≤ N) ∧
        (∀ k : ℕ, k < r →
          Tendsto (fun N ↦ (toEuclideanLin (W N)).singularValues k) atTop atTop) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ j : Fin N, r ≤ (j : ℕ) →
          (toEuclideanLin (W N)).singularValues j ≤ C) := by
  rw [isStronglyLowRankSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hN ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun k hk ↦ tendsto_congr' ?_
  filter_upwards [hN] with N hNr
  have hkN : k < N := lt_of_lt_of_le hk hNr
  simp [hkN]

/-- A sequence of Hermitian covariance matrices `C N` exhibits **low-dimensional dynamics** if
there exists `r ≥ 1` (with `r < N` eventually) such that the leading
`r` eigenvalues are eventually strictly positive and `λ_j(C N) / λ_k(C N) → 0` as `N → ∞` for all
`k < r` and `r ≤ j`. -/
def IsLowDimCovarianceSeq {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ N, (C N).IsHermitian) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ (∀ᶠ N in atTop, r < N) ∧
    (∀ᶠ N in atTop, ∀ k : ℕ, (hk : k < N) → k < r →
      0 < (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩)) ∧
    (∀ k j : ℕ, k < r → r ≤ j →
      Tendsto
        (fun N ↦ if h : j < N ∧ k < N then
          (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, h.1⟩) /
            (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, h.2⟩) else 0)
        atTop (𝓝 0))

/-- Definitional expansion of `IsLowDimCovarianceSeq`. -/
theorem isLowDimCovarianceSeq_def {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ N, (C N).IsHermitian) :
    IsLowDimCovarianceSeq hC =
      (∃ r : ℕ, 1 ≤ r ∧ (∀ᶠ N in atTop, r < N) ∧
        (∀ᶠ N in atTop, ∀ k : ℕ, (hk : k < N) → k < r →
          0 < (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩)) ∧
        (∀ k j : ℕ, k < r → r ≤ j →
          Tendsto
            (fun N ↦ if h : j < N ∧ k < N then
              (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, h.1⟩) /
                (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, h.2⟩) else 0)
            atTop (𝓝 0))) := by rfl

/-- Characterization of `IsLowDimCovarianceSeq`. -/
@[simp, grind =]
theorem isLowDimCovarianceSeq_iff {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    {hC : ∀ N, (C N).IsHermitian} :
    IsLowDimCovarianceSeq hC ↔
      ∃ r : ℕ, 1 ≤ r ∧ (∀ᶠ N in atTop, r < N) ∧
        (∀ᶠ N in atTop, ∀ k : ℕ, (hk : k < N) → k < r →
          0 < (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩)) ∧
        (∀ k j : ℕ, k < r → r ≤ j →
          Tendsto
            (fun N ↦ if h : j < N ∧ k < N then
              (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, h.1⟩) /
                (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, h.2⟩) else 0)
            atTop (𝓝 0)) := by rfl

/-- A sequence of Hermitian covariance matrices `C N` exhibits **high-dimensional dynamics**
if it does not satisfy `IsLowDimCovarianceSeq`. -/
def IsHighDimCovarianceSeq {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ N, (C N).IsHermitian) : Prop :=
  ¬ IsLowDimCovarianceSeq hC

/-- Definitional expansion of `IsHighDimCovarianceSeq`. -/
theorem isHighDimCovarianceSeq_def {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ N, (C N).IsHermitian) :
    IsHighDimCovarianceSeq hC = ¬ IsLowDimCovarianceSeq hC := by rfl

/-- Characterization of `IsHighDimCovarianceSeq`. -/
@[simp, grind =]
theorem isHighDimCovarianceSeq_iff {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    {hC : ∀ N, (C N).IsHermitian} :
    IsHighDimCovarianceSeq hC ↔ ¬ IsLowDimCovarianceSeq hC := by rfl

end AsymptoticDefinitions

/-! ### 2. Compact SVD Vector API and Weyl Singular-Value Gap Lemmas -/

section CompactSVDHelpers

/-- The `k`-th left singular vector of `D` as a vector in `EuclideanSpace ℝ (Fin m)`. -/
def compactSVDColU {m n r : ℕ} (D : CompactSVD m n r) (k : Fin r) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ D.U i k)

/-- Definitional expansion of `compactSVDColU`. -/
theorem compactSVDColU_def {m n r : ℕ} (D : CompactSVD m n r) (k : Fin r) :
    compactSVDColU D k = WithLp.toLp 2 (fun i ↦ D.U i k) := by rfl

/-- Coordinate evaluation of `compactSVDColU`. -/
@[simp, grind =]
theorem compactSVDColU_apply {m n r : ℕ} (D : CompactSVD m n r) (k : Fin r) (i : Fin m) :
    compactSVDColU D k i = D.U i k := by rfl

/-- The `k`-th right singular vector of `D` as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def compactSVDColV {m n r : ℕ} (D : CompactSVD m n r) (k : Fin r) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ D.V j k)

/-- Definitional expansion of `compactSVDColV`. -/
theorem compactSVDColV_def {m n r : ℕ} (D : CompactSVD m n r) (k : Fin r) :
    compactSVDColV D k = WithLp.toLp 2 (fun j ↦ D.V j k) := by rfl

/-- Coordinate evaluation of `compactSVDColV`. -/
@[simp, grind =]
theorem compactSVDColV_apply {m n r : ℕ} (D : CompactSVD m n r) (k : Fin r) (j : Fin n) :
    compactSVDColV D k j = D.V j k := by rfl

private lemma inner_withLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = dotProduct u v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Left singular vectors of a matrix with orthonormal columns are orthonormal. -/
theorem compactSVDInnerColU_of_isOrthonormalCols {m n r : ℕ} {D : CompactSVD m n r}
    (hU : D.U.IsOrthonormalCols) (k₁ k₂ : Fin r) :
    ⟪compactSVDColU D k₁, compactSVDColU D k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
  have hgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hentry := congrFun (congrFun hgram k₁) k₂
  rw [compactSVDColU_def, compactSVDColU_def, inner_withLp_eq_dotProduct]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using hentry

/-- Right singular vectors of a matrix with orthonormal columns are orthonormal. -/
theorem compactSVDInnerColV_of_isOrthonormalCols {m n r : ℕ} {D : CompactSVD m n r}
    (hV : D.V.IsOrthonormalCols) (k₁ k₂ : Fin r) :
    ⟪compactSVDColV D k₁, compactSVDColV D k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 :=
  compactSVDInnerColU_of_isOrthonormalCols (D := D.transpose) hV k₁ k₂

/-- Orthonormality of left singular vectors in a compact SVD. -/
theorem isCompactSVD_inner_colU {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k₁ k₂ : Fin r) :
    ⟪compactSVDColU D k₁, compactSVDColU D k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 :=
  compactSVDInnerColU_of_isOrthonormalCols ((CompactSVD.isCompactSVD_def D A).1 hD).1 k₁ k₂

/-- Orthonormality of right singular vectors in a compact SVD. -/
theorem isCompactSVD_inner_colV {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k₁ k₂ : Fin r) :
    ⟪compactSVDColV D k₁, compactSVDColV D k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 :=
  compactSVDInnerColV_of_isOrthonormalCols ((CompactSVD.isCompactSVD_def D A).1 hD).2.1 k₁ k₂

/-- Unit norm of left singular vectors when `D.U.IsOrthonormalCols`. -/
theorem compactSVDNormColU_of_isOrthonormalCols {m n r : ℕ} {D : CompactSVD m n r}
    (hU : D.U.IsOrthonormalCols) (k : Fin r) : ‖compactSVDColU D k‖ = 1 := by
  have hsq : ‖compactSVDColU D k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, compactSVDInnerColU_of_isOrthonormalCols hU k k]
    simp
  exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (compactSVDColU D k)])

/-- Unit norm of right singular vectors when `D.V.IsOrthonormalCols`. -/
theorem compactSVDNormColV_of_isOrthonormalCols {m n r : ℕ} {D : CompactSVD m n r}
    (hV : D.V.IsOrthonormalCols) (k : Fin r) : ‖compactSVDColV D k‖ = 1 := by
  have hsq : ‖compactSVDColV D k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, compactSVDInnerColV_of_isOrthonormalCols hV k k]
    simp
  exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (compactSVDColV D k)])

/-- Euclidean action of `A` on the `k`-th right singular vector: `A (v_k) = s_k • u_k`. -/
theorem isCompactSVD_toEuclideanLin_colV {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k : Fin r) :
    A.toEuclideanLin (compactSVDColV D k) = D.s k • compactSVDColU D k := by
  ext i
  have hi := congrFun (hD.mulVec_col_V k) i
  simpa [compactSVDColU_apply, compactSVDColV_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply] using hi

/-- Euclidean action of `Aᵀ` on the `k`-th left singular vector: `Aᵀ (u_k) = s_k • v_k`. -/
theorem isCompactSVD_transpose_toEuclideanLin_colU {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k : Fin r) :
    Aᵀ.toEuclideanLin (compactSVDColU D k) = D.s k • compactSVDColV D k :=
  isCompactSVD_toEuclideanLin_colV hD.transpose k

private lemma sq_norm_sum_smul_of_orthonormal {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : Fin r → E} (hw : Orthonormal ℝ w) (c : Fin r → ℝ) :
    ‖∑ i : Fin r, c i • w i‖ ^ 2 = ∑ i : Fin r, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, hw.1 i, one_pow, mul_one, sq]
  · intro j _ hji
    rw [hw.2 hji.symm, mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- **Lower singular-value bound for a compact SVD**: if `1 ≤ r` and `D.IsCompactSVD W₀`, every
singular value `σ_k(W₀)` with `k < r` is at least `min_{i : Fin r} D.s i`. -/
theorem isCompactSVD_singularValues_lt_rank_ge_inf {N r : ℕ} (hr : 1 ≤ r)
    {D : CompactSVD N N r} {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀)
    {k : ℕ} (hk : k < r) :
    Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ D.s ≤
      (toEuclideanLin W₀).singularValues k := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty D.s
  have hm_nonneg : 0 ≤ m := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty D.s
    change 0 ≤ Finset.univ.inf' Finset.univ_nonempty D.s
    rw [hi₀]
    exact ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.1 i₀
  have hu_ortho : Orthonormal ℝ (compactSVDColU D) :=
    orthonormal_iff_ite.2 (compactSVDInnerColU_of_isOrthonormalCols
      ((CompactSVD.isCompactSVD_def D W₀).1 hD).1)
  have hv_ortho : Orthonormal ℝ (compactSVDColV D) :=
    orthonormal_iff_ite.2 (compactSVDInnerColV_of_isOrthonormalCols
      ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.1)
  let Vsub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ (Set.range (compactSVDColV D))
  have hdim : Module.finrank ℝ Vsub = r := by
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
  have hrank : (k : Cardinal) < Module.rank ℝ Vsub := by
    rw [← Module.finrank_eq_rank, hdim]
    exact_mod_cast hk
  have hcoercive : ∀ x ∈ Vsub, m * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) W₀ x‖ := by
    intro x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hnorm_x : ‖∑ i : Fin r, c i • compactSVDColV D i‖ ^ 2 = ∑ i : Fin r, c i ^ 2 :=
      sq_norm_sum_smul_of_orthonormal hv_ortho c
    have himg : toEuclideanCLM (𝕜 := ℝ) W₀ (∑ i : Fin r, c i • compactSVDColV D i) =
        ∑ i : Fin r, (c i * D.s i) • compactSVDColU D i := by
      rw [toEuclideanCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, isCompactSVD_toEuclideanLin_colV hD i, smul_smul]
    have hnorm_y : ‖toEuclideanCLM (𝕜 := ℝ) W₀ (∑ i : Fin r, c i • compactSVDColV D i)‖ ^ 2 =
        ∑ i : Fin r, (c i * D.s i) ^ 2 := by
      rw [himg]
      exact sq_norm_sum_smul_of_orthonormal hu_ortho (fun i ↦ c i * D.s i)
    have hsq_le : (m * ‖∑ i : Fin r, c i • compactSVDColV D i‖) ^ 2 ≤
        ‖toEuclideanCLM (𝕜 := ℝ) W₀ (∑ i : Fin r, c i • compactSVDColV D i)‖ ^ 2 := by
      rw [mul_pow, hnorm_x, hnorm_y, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow, mul_comm (m ^ 2) (c i ^ 2)]
      gcongr
      exact Finset.inf'_le D.s (Finset.mem_univ i)
    exact (pow_le_pow_iff_left₀ (mul_nonneg hm_nonneg (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).1 hsq_le
  have hval := (toEuclideanCLM (𝕜 := ℝ) W₀).le_singularValue_of_lt_rank hrank hcoercive
  have heq := (toEuclideanCLM (𝕜 := ℝ) W₀).singularValue_eq_linearMap_singularValues k
  rw [coe_toEuclideanCLM_eq_toEuclideanLin] at heq
  rwa [heq] at hval

/-- **Vanishing tail singular values for a compact SVD**: if `D.IsCompactSVD W₀` (with rank `r`),
every singular value `σ_j(W₀)` at index `j ≥ r` is zero. -/
theorem isCompactSVD_singularValues_ge_rank_eq_zero {N r : ℕ}
    {D : CompactSVD N N r} {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀)
    {j : ℕ} (hj : r ≤ j) :
    (toEuclideanLin W₀).singularValues j = 0 := by
  have hW₀ : W₀ = D.eval := ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.2
  have hrange : LinearMap.range (toEuclideanLin W₀) ≤
      LinearMap.range (toEuclideanLin D.U) := by
    rintro y ⟨x, rfl⟩
    rw [hW₀, CompactSVD.eval_def, Matrix.mul_assoc, toEuclideanLin_mul_apply]
    exact ⟨toEuclideanLin (Matrix.diagonal D.s * D.Vᵀ) x, rfl⟩
  have hfinrank : Module.finrank ℝ (LinearMap.range (toEuclideanLin W₀)) ≤ r := by
    calc Module.finrank ℝ (LinearMap.range (toEuclideanLin W₀))
        ≤ Module.finrank ℝ (LinearMap.range (toEuclideanLin D.U)) :=
          Submodule.finrank_mono hrange
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) :=
          LinearMap.finrank_range_le (toEuclideanLin D.U)
      _ = r := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have hnot_pos : ¬ 0 < (toEuclideanLin W₀).singularValues j := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
    omega
  exact le_antisymm (not_lt.1 hnot_pos) ((toEuclideanLin W₀).singularValues_nonneg j)

section WeylPerturbation

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_toEuclideanLin_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin A - toEuclideanLin B)‖ = ‖A - B‖ := by
  have hlin : toEuclideanLin A - toEuclideanLin B = toEuclideanLin (A - B) := (map_sub _ A B).symm
  rw [hlin, ← coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- **Weyl lower singular-value bound under bounded perturbation**: if `1 ≤ r` and
`D.IsCompactSVD W₀`, then for all `k < r`,
`min_{i : Fin r} D.s i - ‖W₁‖ ≤ (toEuclideanLin (W₀ + W₁)).singularValues k`. -/
theorem isCompactSVD_singularValues_add_ge_inf_sub_l2_opNorm {N r : ℕ} (hr : 1 ≤ r)
    {D : CompactSVD N N r} {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀)
    (W₁ : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (hk : k < r) :
    Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ D.s - ‖W₁‖ ≤
      (toEuclideanLin (W₀ + W₁)).singularValues k := by
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin W₀) (toEuclideanLin (W₀ + W₁)) k
  rw [l2_opNorm_toEuclideanLin_sub, show W₀ - (W₀ + W₁) = -W₁ by abel, norm_neg] at hweyl
  have hsub : (toEuclideanLin W₀).singularValues k -
      (toEuclideanLin (W₀ + W₁)).singularValues k ≤ ‖W₁‖ :=
    (le_abs_self _).trans hweyl
  linarith [isCompactSVD_singularValues_lt_rank_ge_inf hr hD hk]

/-- **Weyl upper tail singular-value bound under bounded perturbation**: if `D.IsCompactSVD W₀`,
then for all `j ≥ r`, `(toEuclideanLin (W₀ + W₁)).singularValues j ≤ ‖W₁‖`. -/
theorem isCompactSVD_singularValues_add_le_l2_opNorm {N r : ℕ}
    {D : CompactSVD N N r} {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀)
    (W₁ : Matrix (Fin N) (Fin N) ℝ) {j : ℕ} (hj : r ≤ j) :
    (toEuclideanLin (W₀ + W₁)).singularValues j ≤ ‖W₁‖ := by
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (W₀ + W₁)) (toEuclideanLin W₀) j
  rw [l2_opNorm_toEuclideanLin_sub, add_sub_cancel_left,
    isCompactSVD_singularValues_ge_rank_eq_zero hD hj,
    sub_zero, abs_of_nonneg ((toEuclideanLin (W₀ + W₁)).singularValues_nonneg j)] at hweyl
  exact hweyl

/-- **Strongly low-rank perturbation theorem**:
if `W N = (D N).eval + W₁ N` eventually, where `D N` is a rank-`r` compact SVD (`1 ≤ r`) whose
singular values all diverge to `+∞` and `‖W₁ N‖ ≤ C` eventually, then `W` is strongly low-rank of
rank `r`. -/
theorem isStronglyLowRankSeq_add_of_compactSVD {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hW₁ : ∃ C : ℝ, ∀ᶠ N in atTop, ‖W₁ N‖ ≤ C) :
    IsStronglyLowRankSeq r W := by
  obtain ⟨C, hC_bound⟩ := hW₁
  have hrN : ∀ᶠ N in atTop, r ≤ N := by
    filter_upwards [hD] with N hDN
    have hcard := ((CompactSVD.isCompactSVD_def (D N) (D N).eval).1 hDN).1.card_le
    simpa only [Fintype.card_fin] using hcard
  rw [isStronglyLowRankSeq_iff_tendsto]
  refine ⟨hr, hrN, fun k hk ↦ ?_, max C 0, le_max_right C 0, ?_⟩
  · have hinf_tendsto :
        Tendsto (fun N ↦ Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (D N).s) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      have hall : ∀ᶠ N in atTop, ∀ i : Fin r, b ≤ (D N).s i := by
        rw [eventually_all]
        intro i
        exact (tendsto_atTop.1 (hs i)) b
      rw [eventually_atTop] at hall
      obtain ⟨M, hM⟩ := hall
      refine ⟨M, fun N hNM ↦ ?_⟩
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_inf' ⟨⟨0, hr⟩, Finset.mem_univ (⟨0, hr⟩ : Fin r)⟩ (D N).s
      rw [hi₀]
      exact hM N hNM i₀
    have hsub_tendsto :
        Tendsto
          (fun N ↦ Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (D N).s - C) atTop atTop := by
      simpa only [sub_eq_add_neg] using hinf_tendsto.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hsub_tendsto
    filter_upwards [hW, hD, hC_bound] with N hWN hDN hW₁N
    rw [hWN]
    calc Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (D N).s - C
        ≤ Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (D N).s - ‖W₁ N‖ := by linarith
      _ ≤ (toEuclideanLin ((D N).eval + W₁ N)).singularValues k :=
          isCompactSVD_singularValues_add_ge_inf_sub_l2_opNorm hr hDN (W₁ N) hk
  · filter_upwards [hW, hD, hC_bound] with N hWN hDN hW₁N j hj
    rw [hWN]
    exact (isCompactSVD_singularValues_add_le_l2_opNorm hDN (W₁ N) hj).trans
      (hW₁N.trans (le_max_left C 0))

end WeylPerturbation

end CompactSVDHelpers

/-! ### 3. Low-Rank Suppression, Cancellation, Feedforward Reversal, and Sign Correction -/

section LowRankSuppression

open scoped Matrix.Norms.L2Operator

private lemma toEuclideanLin_one_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin v = v := by
  rw [← toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma toEuclideanCLM_nonsing_inv_mul_apply {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin N)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  rw [← toEuclideanCLM_apply, ← toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hA), map_one, one_apply_eq_self]

/-- The aligned suppression input `x_a = u_k + σ_k⁻¹ • (W₁ v_k - v_k)`.
-/
noncomputable def alignedSuppressionInput {N r : ℕ} (D : CompactSVD N N r)
    (W₁ : Matrix (Fin N) (Fin N) ℝ) (k : Fin r) : EuclideanSpace ℝ (Fin N) :=
  compactSVDColU D k + (D.s k)⁻¹ • (W₁.toEuclideanLin (compactSVDColV D k) - compactSVDColV D k)

/-- Definitional expansion of `alignedSuppressionInput`. -/
theorem alignedSuppressionInput_def {N r : ℕ} (D : CompactSVD N N r)
    (W₁ : Matrix (Fin N) (Fin N) ℝ) (k : Fin r) :
    alignedSuppressionInput D W₁ k =
      compactSVDColU D k +
        (D.s k)⁻¹ • (W₁.toEuclideanLin (compactSVDColV D k) - compactSVDColV D k) := by rfl

/-- Coordinatewise evaluation of `alignedSuppressionInput`. -/
@[simp, grind =]
theorem alignedSuppressionInput_apply {N r : ℕ} (D : CompactSVD N N r)
    (W₁ : Matrix (Fin N) (Fin N) ℝ) (k : Fin r) (i : Fin N) :
    alignedSuppressionInput D W₁ k i =
      D.U i k + (D.s k)⁻¹ * ((W₁ *ᵥ (fun j ↦ D.V j k)) i - D.V i k) := by
  simp [alignedSuppressionInput_def, compactSVDColU_apply, compactSVDColV_def,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The suppressed steady-state response `z_a = -(σ_k⁻¹ • v_k)`. -/
noncomputable def suppressedSteadyState {N r : ℕ} (D : CompactSVD N N r) (k : Fin r) :
    EuclideanSpace ℝ (Fin N) :=
  -((D.s k)⁻¹ • compactSVDColV D k)

/-- Definitional expansion of `suppressedSteadyState`. -/
theorem suppressedSteadyState_def {N r : ℕ} (D : CompactSVD N N r) (k : Fin r) :
    suppressedSteadyState D k = -((D.s k)⁻¹ • compactSVDColV D k) := by rfl

/-- Coordinatewise evaluation of `suppressedSteadyState`. -/
@[simp, grind =]
theorem suppressedSteadyState_apply {N r : ℕ} (D : CompactSVD N N r) (k : Fin r) (i : Fin N) :
    suppressedSteadyState D k i = -((D.s k)⁻¹ * D.V i k) := by
  simp [suppressedSteadyState_def, compactSVDColV_apply]

/-- Exact linear equation `(1 - (W₀ + W₁)) z_a = x_a` for the aligned suppression input and
suppressed steady state. -/
theorem one_sub_toEuclideanLin_suppressedSteadyState {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {k : Fin r} (hsk : D.s k ≠ 0) :
    (1 - (W₀ + W₁)).toEuclideanLin (suppressedSteadyState D k) =
      alignedSuppressionInput D W₁ k := by
  have hW₀ : W₀.toEuclideanLin (suppressedSteadyState D k) = -compactSVDColU D k := by
    rw [suppressedSteadyState_def, map_neg, map_smul, isCompactSVD_toEuclideanLin_colV hD k,
      smul_smul, inv_mul_cancel₀ hsk, one_smul]
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, map_add, LinearMap.add_apply, hW₀,
    suppressedSteadyState_def, alignedSuppressionInput_def, map_neg, map_smul, smul_sub]
  abel

/-- **Exact steady-state suppression identity**: when
`D.IsCompactSVD W₀`, `D.s k ≠ 0`, and `1 - (W₀ + W₁)` is invertible, `(1 - (W₀ + W₁)) z_a = x_a` and
`steadyStateResponse (W₀ + W₁) (alignedSuppressionInput D W₁ k) = suppressedSteadyState D k`. -/
theorem steadyState_eq_suppressed_of_aligned {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {k : Fin r} (hsk : D.s k ≠ 0) (hu : IsUnit (1 - (W₀ + W₁))) :
    (1 - (W₀ + W₁)).toEuclideanLin (suppressedSteadyState D k) = alignedSuppressionInput D W₁ k ∧
      steadyStateResponse (W₀ + W₁) (alignedSuppressionInput D W₁ k) =
        suppressedSteadyState D k := by
  have h1 := one_sub_toEuclideanLin_suppressedSteadyState hD W₁ hsk
  refine ⟨h1, ?_⟩
  rw [← h1, steadyStateResponse_def]
  exact toEuclideanCLM_nonsing_inv_mul_apply hu (suppressedSteadyState D k)

/-- Norm of the suppressed steady-state response: `‖z_a‖ = |D.s k|⁻¹`. -/
theorem norm_suppressedSteadyState {N r : ℕ} {D : CompactSVD N N r}
    (hV : D.V.IsOrthonormalCols) (k : Fin r) :
    ‖suppressedSteadyState D k‖ = |D.s k|⁻¹ := by
  rw [suppressedSteadyState_def, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
    compactSVDNormColV_of_isOrthonormalCols hV k, mul_one]

/-- Distance between the aligned suppression input `x_a` and the left singular vector `u_k`:
`‖x_a - u_k‖ ≤ (‖W₁‖ + 1) / |D.s k|`. -/
theorem norm_alignedSuppressionInput_sub_colU_le {N r : ℕ} {D : CompactSVD N N r}
    (hV : D.V.IsOrthonormalCols) (W₁ : Matrix (Fin N) (Fin N) ℝ) (k : Fin r) :
    ‖alignedSuppressionInput D W₁ k - compactSVDColU D k‖ ≤ (‖W₁‖ + 1) / |D.s k| := by
  rw [alignedSuppressionInput_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
    div_eq_mul_inv, mul_comm _ (|D.s k|⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg _))
  calc ‖W₁.toEuclideanLin (compactSVDColV D k) - compactSVDColV D k‖
      ≤ ‖W₁.toEuclideanLin (compactSVDColV D k)‖ + ‖compactSVDColV D k‖ := norm_sub_le _ _
    _ ≤ ‖W₁‖ * ‖compactSVDColV D k‖ + ‖compactSVDColV D k‖ := by
        gcongr
        rw [← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM W₁]
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖W₁‖ + 1 := by rw [compactSVDNormColV_of_isOrthonormalCols hV k, mul_one]

/-- Quantitative near-unit-norm bound for the aligned suppression input:
`|‖x_a‖ - 1| ≤ (‖W₁‖ + 1) / |D.s k|`. -/
theorem abs_norm_alignedSuppressionInput_sub_one_le {N r : ℕ} {D : CompactSVD N N r}
    (hU : D.U.IsOrthonormalCols) (hV : D.V.IsOrthonormalCols)
    (W₁ : Matrix (Fin N) (Fin N) ℝ) (k : Fin r) :
    |‖alignedSuppressionInput D W₁ k‖ - 1| ≤ (‖W₁‖ + 1) / |D.s k| := by
  calc |‖alignedSuppressionInput D W₁ k‖ - 1|
      = |‖alignedSuppressionInput D W₁ k‖ - ‖compactSVDColU D k‖| := by
          rw [compactSVDNormColU_of_isOrthonormalCols hU k]
    _ ≤ ‖alignedSuppressionInput D W₁ k - compactSVDColU D k‖ := abs_norm_sub_norm_le _ _
    _ ≤ (‖W₁‖ + 1) / |D.s k| := norm_alignedSuppressionInput_sub_colU_le hV W₁ k

/-- **Asymptotic low-rank suppression**: when `D N` has orthonormal
columns eventually, `(D N).s k → ∞`, and `‖W₁ N‖ ≤ C` eventually, the steady-state norm
`‖z_a‖ → 0`, the input norm `‖x_a‖ → 1`, and the misalignment `‖x_a - u_k‖ → 0`. -/
theorem tendsto_suppression_of_tendsto_singularValue {r : ℕ}
    (D : (N : ℕ) → CompactSVD N N r) (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (k : Fin r)
    (hU : ∀ᶠ N in atTop, (D N).U.IsOrthonormalCols)
    (hV : ∀ᶠ N in atTop, (D N).V.IsOrthonormalCols)
    (hs : Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hW₁ : ∃ C : ℝ, ∀ᶠ N in atTop, ‖W₁ N‖ ≤ C) :
    Tendsto (fun N ↦ ‖suppressedSteadyState (D N) k‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖alignedSuppressionInput (D N) (W₁ N) k‖) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ ‖alignedSuppressionInput (D N) (W₁ N) k - compactSVDColU (D N) k‖)
        atTop (𝓝 0) := by
  obtain ⟨C, hC_bound⟩ := hW₁
  have hinv : Tendsto (fun N ↦ |(D N).s k|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp hs)
  have hz_lim : Tendsto (fun N ↦ ‖suppressedSteadyState (D N) k‖) atTop (𝓝 0) := by
    refine hinv.congr' ?_
    filter_upwards [hV] with N hVN
    exact (norm_suppressedSteadyState hVN k).symm
  have hdiff_lim :
      Tendsto (fun N ↦ ‖alignedSuppressionInput (D N) (W₁ N) k - compactSVDColU (D N) k‖)
        atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun N ↦ (C + 1) * |(D N).s k|⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv.const_mul (C + 1)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
    filter_upwards [hV, hC_bound] with N hVN hW₁N
    have hle := norm_alignedSuppressionInput_sub_colU_le hVN (W₁ N) k
    rw [div_eq_mul_inv] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (abs_nonneg _)))
  have hx_lim : Tendsto (fun N ↦ ‖alignedSuppressionInput (D N) (W₁ N) k‖) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_lim
    filter_upwards [hU] with N hUN
    rw [Real.norm_eq_abs, ← compactSVDNormColU_of_isOrthonormalCols hUN k]
    exact abs_norm_sub_norm_le _ _
  exact ⟨hz_lim, hx_lim, hdiff_lim⟩

/-- **Low-rank cancellation**:
internal input `(W₀ + W₁) z_a` and external input `x_a` cancel in the direction of `u_k` to
leave `⟪u_k, z_a⟫`, while the low-rank internal component satisfies `⟪u_k, W₀ z_a⟫ = -1`, and the
net projection has magnitude at most `|D.s k|⁻¹`. -/
theorem lowRank_cancellation_inner {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {k : Fin r} (hsk : D.s k ≠ 0) :
    ⟪compactSVDColU D k, (W₀ + W₁).toEuclideanLin (suppressedSteadyState D k)⟫_ℝ +
        ⟪compactSVDColU D k, alignedSuppressionInput D W₁ k⟫_ℝ =
        ⟪compactSVDColU D k, suppressedSteadyState D k⟫_ℝ ∧
      ⟪compactSVDColU D k, W₀.toEuclideanLin (suppressedSteadyState D k)⟫_ℝ = -1 ∧
      |⟪compactSVDColU D k, (W₀ + W₁).toEuclideanLin (suppressedSteadyState D k)⟫_ℝ +
        ⟪compactSVDColU D k, alignedSuppressionInput D W₁ k⟫_ℝ| ≤ |D.s k|⁻¹ := by
  have h1 := one_sub_toEuclideanLin_suppressedSteadyState hD W₁ hsk
  have hfp : (W₀ + W₁).toEuclideanLin (suppressedSteadyState D k) +
      alignedSuppressionInput D W₁ k = suppressedSteadyState D k := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply] at h1
    exact eq_of_sub_eq_zero (by rw [← h1]; abel)
  have heq1 : ⟪compactSVDColU D k, (W₀ + W₁).toEuclideanLin (suppressedSteadyState D k)⟫_ℝ +
      ⟪compactSVDColU D k, alignedSuppressionInput D W₁ k⟫_ℝ =
      ⟪compactSVDColU D k, suppressedSteadyState D k⟫_ℝ := by
    rw [← inner_add_right, hfp]
  have hW₀z : W₀.toEuclideanLin (suppressedSteadyState D k) = -compactSVDColU D k := by
    rw [suppressedSteadyState_def, map_neg, map_smul, isCompactSVD_toEuclideanLin_colV hD k,
      smul_smul, inv_mul_cancel₀ hsk, one_smul]
  have heq2 : ⟪compactSVDColU D k, W₀.toEuclideanLin (suppressedSteadyState D k)⟫_ℝ = -1 := by
    rw [hW₀z, inner_neg_right, isCompactSVD_inner_colU hD k k]
    simp
  have hU : D.U.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).1
  have hV : D.V.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.1
  have hle : |⟪compactSVDColU D k, (W₀ + W₁).toEuclideanLin (suppressedSteadyState D k)⟫_ℝ +
      ⟪compactSVDColU D k, alignedSuppressionInput D W₁ k⟫_ℝ| ≤ |D.s k|⁻¹ := by
    rw [heq1]
    calc |⟪compactSVDColU D k, suppressedSteadyState D k⟫_ℝ|
        ≤ ‖compactSVDColU D k‖ * ‖suppressedSteadyState D k‖ := abs_real_inner_le_norm _ _
      _ = 1 * |D.s k|⁻¹ := by
          rw [compactSVDNormColU_of_isOrthonormalCols hU k, norm_suppressedSteadyState hV k]
      _ = |D.s k|⁻¹ := one_mul _
  exact ⟨heq1, heq2, hle⟩

/-- **Feedforward amplification reversal**: in a feedforward network
`z_ff = (W₀ + W₁) v_k`, inputs along the right singular vector `v_k` produce an amplified response
`‖z_ff‖ ≥ |D.s k| - ‖W₁‖` aligned with the left singular vector `u_k`
(`⟪u_k, z_ff⟫ = D.s k + ⟪u_k, W₁ v_k⟫`), reversing the `u_k`-to-`v_k` suppression of recurrent
dynamics. -/
theorem feedforward_amplification_reversal {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    (k : Fin r) :
    |D.s k| - ‖W₁‖ ≤ ‖(W₀ + W₁).toEuclideanLin (compactSVDColV D k)‖ ∧
      ⟪compactSVDColU D k, (W₀ + W₁).toEuclideanLin (compactSVDColV D k)⟫_ℝ =
        D.s k + ⟪compactSVDColU D k, W₁.toEuclideanLin (compactSVDColV D k)⟫_ℝ := by
  have hU : D.U.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).1
  have hV : D.V.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.1
  have hsplit : (W₀ + W₁).toEuclideanLin (compactSVDColV D k) =
      D.s k • compactSVDColU D k + W₁.toEuclideanLin (compactSVDColV D k) := by
    rw [map_add, LinearMap.add_apply, isCompactSVD_toEuclideanLin_colV hD k]
  have hnorm_le : |D.s k| - ‖W₁‖ ≤ ‖(W₀ + W₁).toEuclideanLin (compactSVDColV D k)‖ := by
    have htri : ‖D.s k • compactSVDColU D k‖ ≤
        ‖(W₀ + W₁).toEuclideanLin (compactSVDColV D k)‖ +
          ‖W₁.toEuclideanLin (compactSVDColV D k)‖ := by
      have hdiff : D.s k • compactSVDColU D k =
          (W₀ + W₁).toEuclideanLin (compactSVDColV D k) -
            W₁.toEuclideanLin (compactSVDColV D k) := by
        rw [hsplit]; abel
      rw [hdiff]
      exact norm_sub_le _ _
    have h1 : ‖D.s k • compactSVDColU D k‖ = |D.s k| := by
      rw [norm_smul, Real.norm_eq_abs, compactSVDNormColU_of_isOrthonormalCols hU k, mul_one]
    have h2 : ‖W₁.toEuclideanLin (compactSVDColV D k)‖ ≤ ‖W₁‖ := by
      rw [← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM W₁]
      simpa only [l2_opNorm_toEuclideanCLM, compactSVDNormColV_of_isOrthonormalCols hV k,
        mul_one] using (toEuclideanCLM (𝕜 := ℝ) W₁).le_opNorm (compactSVDColV D k)
    linarith
  have hinner : ⟪compactSVDColU D k, (W₀ + W₁).toEuclideanLin (compactSVDColV D k)⟫_ℝ =
      D.s k + ⟪compactSVDColU D k, W₁.toEuclideanLin (compactSVDColV D k)⟫_ℝ := by
    rw [hsplit, inner_add_right, real_inner_smul_right, isCompactSVD_inner_colU hD k k]
    simp
  exact ⟨hnorm_le, hinner⟩

/-- **Sign discrepancy witness for aligned suppression input**: replacing `- v_k` by `+ v_k`
shifts `alignedSuppressionInput` by `2 σ_k⁻¹ v_k`,
so `suppressedSteadyState D k` no longer satisfies `(1 - (W₀ + W₁)) z_a = x_plus` whenever
`D.s k ≠ 0`. -/
theorem alignedSuppressionInput_sub_plusSign {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {k : Fin r} (hsk : D.s k ≠ 0) :
    let x_plus : EuclideanSpace ℝ (Fin N) :=
      compactSVDColU D k + (D.s k)⁻¹ • (W₁.toEuclideanLin (compactSVDColV D k) + compactSVDColV D k)
    x_plus - alignedSuppressionInput D W₁ k = (2 * (D.s k)⁻¹) • compactSVDColV D k ∧
      (1 - (W₀ + W₁)).toEuclideanLin (suppressedSteadyState D k) ≠ x_plus := by
  intro x_plus
  have hdiff : x_plus - alignedSuppressionInput D W₁ k = (2 * (D.s k)⁻¹) • compactSVDColV D k := by
    simp only [x_plus, alignedSuppressionInput_def]
    rw [smul_add, smul_sub]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨hdiff, fun heq ↦ ?_⟩
  rw [one_sub_toEuclideanLin_suppressedSteadyState hD W₁ hsk] at heq
  have hzero : (2 * (D.s k)⁻¹) • compactSVDColV D k = 0 := by
    rw [← hdiff, ← heq, sub_self]
  have hv0 : compactSVDColV D k = 0 :=
    (smul_eq_zero.1 hzero).resolve_left (mul_ne_zero two_ne_zero (inv_ne_zero hsk))
  have hV : D.V.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.1
  have hnorm := compactSVDNormColV_of_isOrthonormalCols hV k
  rw [hv0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Non-normal orthogonal failure of the `+ v` sign**: for a rank-`1`
non-normal matrix `W₀` with `D.IsCompactSVD W₀`, `D.s 0 ≠ 0`, and orthogonal singular vectors
`⟪u, v⟫ = 0`, `W₀ ^ 2 = 0`, `1 - W₀` is invertible with `(1 - W₀)⁻¹ = 1 + W₀`, the corrected
input `alignedSuppressionInput D 0 0` has suppressed response of norm `|D.s 0|⁻¹`, whereas the
`+ v` input `u + (D.s 0)⁻¹ • v` produces response `2 • u + (D.s 0)⁻¹ • v` of norm
strictly greater than `2`. -/
theorem orthogonal_rankOne_plusSign_not_suppressed {N : ℕ} {D : CompactSVD N N 1}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (hs0 : D.s 0 ≠ 0)
    (horth : ⟪compactSVDColU D 0, compactSVDColV D 0⟫_ℝ = 0) :
    IsUnit (1 - W₀) ∧
      steadyStateResponse W₀ (alignedSuppressionInput D 0 0) = suppressedSteadyState D 0 ∧
      ‖steadyStateResponse W₀ (alignedSuppressionInput D 0 0)‖ = |D.s 0|⁻¹ ∧
      steadyStateResponse W₀ (compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0) =
        (2 : ℝ) • compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0 ∧
      2 < ‖steadyStateResponse W₀ (compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0)‖ := by
  have hV : D.V.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.1
  have hdot : (∑ j : Fin N, D.V j 0 * D.U j 0) = 0 := by
    simpa [PiLp.inner_apply, compactSVDColU_def, compactSVDColV_def] using horth
  have hW₀_sq : W₀ * W₀ = 0 := by
    rw [hD.eq_sum_smul_vecMulVec]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.zero_apply]
    calc ∑ k : Fin N, (D.s 0 * (D.U i 0 * D.V k 0)) * (D.s 0 * (D.U k 0 * D.V j 0))
        = (D.s 0 * D.s 0 * D.U i 0 * D.V j 0) * ∑ k : Fin N, D.V k 0 * D.U k 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = 0 := by rw [hdot, mul_zero]
  have hinv_mul : (1 - W₀) * (1 + W₀) = 1 := by
    calc (1 - W₀) * (1 + W₀) = 1 - W₀ * W₀ := by noncomm_ring
      _ = 1 := by rw [hW₀_sq, sub_zero]
  have hmul_inv : (1 + W₀) * (1 - W₀) = 1 := by
    calc (1 + W₀) * (1 - W₀) = 1 - W₀ * W₀ := by noncomm_ring
      _ = 1 := by rw [hW₀_sq, sub_zero]
  have hu : IsUnit (1 - W₀) := ⟨⟨1 - W₀, 1 + W₀, hinv_mul, hmul_inv⟩, rfl⟩
  have hu0 : IsUnit (1 - (W₀ + 0)) := by simpa only [add_zero] using hu
  have hcorr := (steadyState_eq_suppressed_of_aligned hD 0 hs0 hu0).2
  rw [add_zero] at hcorr
  have hW₀u : W₀.toEuclideanLin (compactSVDColU D 0) = 0 := by
    rw [hD.eq_sum_smul_vecMulVec]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, compactSVDColU_apply,
      WithLp.ofLp_toLp, PiLp.zero_apply]
    calc ∑ j : Fin N, D.s 0 * (D.U i 0 * D.V j 0) * D.U j 0
        = (D.s 0 * D.U i 0) * ∑ j : Fin N, D.V j 0 * D.U j 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = 0 := by rw [hdot, mul_zero]
  have hplus_eq :
      (1 - W₀).toEuclideanLin ((2 : ℝ) • compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0) =
        compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0 := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, map_add, map_smul,
      map_smul, hW₀u, isCompactSVD_toEuclideanLin_colV hD 0, smul_zero, zero_add, smul_smul,
      inv_mul_cancel₀ hs0, one_smul]
    module
  have hss_plus :
      steadyStateResponse W₀ (compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0) =
        (2 : ℝ) • compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0 := by
    rw [← hplus_eq, steadyStateResponse_def]
    exact toEuclideanCLM_nonsing_inv_mul_apply hu _
  have hnorm_sq :
      ‖(2 : ℝ) • compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0‖ ^ 2 =
        4 + (D.s 0)⁻¹ ^ 2 := by
    have hvu : ⟪compactSVDColV D 0, compactSVDColU D 0⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, hvu, horth,
      isCompactSVD_inner_colU hD 0 0, isCompactSVD_inner_colV hD 0 0, ↓reduceIte]
    ring
  have hgt4 :
      (2 : ℝ) ^ 2 < ‖(2 : ℝ) • compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0‖ ^ 2 := by
    rw [hnorm_sq]
    linarith [sq_pos_of_ne_zero (inv_ne_zero hs0)]
  have hgt2 :
      2 < ‖steadyStateResponse W₀ (compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0)‖ := by
    rw [hss_plus]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hgt4
  refine ⟨hu, hcorr, ?_, hss_plus, hgt2⟩
  rw [hcorr, norm_suppressedSteadyState hV 0]

end LowRankSuppression

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- **Non-normal rank-one witness (`Fin 2`)**: the strictly upper-triangular matrix
`W = 10 • e₀ e₁ᵀ` has spectral stability margin `1`, Hurwitz-stable `W - 1`, invertible `1 - W`,
compact SVD singular value `10`, suppressed response norm `1 / 10` for the corrected `- v` input,
and unsuppressed response norm `> 2` for the `+ v` input. -/
theorem exists_nonNormal_hasSpectralStabilityMargin_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 10 else 0
    let D : CompactSVD 2 2 1 :=
      ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, fun _ ↦ 10,
        Matrix.of fun j _ ↦ if j = 1 then 1 else 0⟩
    HasSpectralStabilityMargin W 1 ∧ (W - 1).IsHurwitzStable ∧ IsUnit (1 - W) ∧
      D.IsCompactSVD W ∧ ⟪compactSVDColU D 0, compactSVDColV D 0⟫_ℝ = 0 ∧
      ‖steadyStateResponse W (alignedSuppressionInput D 0 0)‖ = 1 / 10 ∧
      2 < ‖steadyStateResponse W (compactSVDColU D 0 + (D.s 0)⁻¹ • compactSVDColV D 0)‖ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 10 else 0
  let D : CompactSVD 2 2 1 :=
    ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, fun _ ↦ 10,
      Matrix.of fun j _ ↦ if j = 1 then 1 else 0⟩
  have hmargin : HasSpectralStabilityMargin W 1 := by
    rw [hasSpectralStabilityMargin_iff]
    refine ⟨one_pos, fun μ hμ ↦ ?_⟩
    have haeval : Polynomial.aeval μ W.charpoly = (W.map (algebraMap ℝ ℂ)).charpoly.eval μ := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
    obtain ⟨v, hv, hmv⟩ := hμ
    have h1 : μ * v 1 = 0 := by
      have hi := congrFun hmv 1
      simpa [W, Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hi
    have h0 : μ * v 0 - 10 * v 1 = 0 := by
      have hi := congrFun hmv 0
      simp only [W, Matrix.scalar_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.zero_apply] at hi
      norm_num at hi
      exact hi
    have hμ0 : μ = 0 := by
      rcases mul_eq_zero.1 h1 with rfl | hv1
      · rfl
      · have h0' : μ * v 0 = 0 := by simpa [hv1] using h0
        rcases mul_eq_zero.1 h0' with rfl | hv0
        · rfl
        · exfalso; apply hv; ext i; fin_cases i <;> assumption
    rw [hμ0]
    norm_num
  have hD : D.IsCompactSVD W := by
    rw [CompactSVD.isCompactSVD_iff]
    refine ⟨?_, ?_, fun _ ↦ by norm_num, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
    · ext i j
      rw [CompactSVD.eval_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      fin_cases i <;> fin_cases j <;> simp [W, D]
  have horth : ⟪compactSVDColU D 0, compactSVDColV D 0⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, D, compactSVDColU_apply, compactSVDColV_apply]
  obtain ⟨hu, _, hnorm_corr, _, hgt2⟩ :=
    orthogonal_rankOne_plusSign_not_suppressed hD (by norm_num) horth
  refine ⟨hmargin, hmargin.isHurwitzStable_sub_one, hu, hD, horth, ?_, hgt2⟩
  simpa [D] using hnorm_corr

private def rankOneCov (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (N : ℝ) else 0

private lemma rankOneCov_isHermitian (N : ℕ) : (rankOneCov N).IsHermitian := by
  ext i j
  simp only [rankOneCov, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]

private lemma rankOneCov_eigenvalues_gt_zero {N : ℕ} (hN : 1 ≤ N) :
    0 < (rankOneCov_isHermitian N).eigenvalues₀
      (Fin.cast (Fintype.card_fin N).symm ⟨0, hN⟩) := by
  have hmem : (N : ℝ) ∈ Set.range (rankOneCov_isHermitian N).eigenvalues := by
    rw [← (rankOneCov_isHermitian N).spectrum_real_eq_range_eigenvalues]
    have hv : (fun i : Fin N ↦ if i.1 = 0 then (1 : ℝ) else 0) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 ⟨0, hN⟩; simp at this
    have hmv : rankOneCov N *ᵥ (fun i : Fin N ↦ if i.1 = 0 then (1 : ℝ) else 0) =
        (N : ℝ) • (fun i : Fin N ↦ if i.1 = 0 then (1 : ℝ) else 0) := by
      ext i
      simp only [rankOneCov, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · by_cases hi : i.1 = 0 <;> simp [hi]
      · intro x _ hx; simp [show x.1 ≠ 0 from fun h ↦ hx (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hev : ((N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - rankOneCov N).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨_, hv, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmv, sub_self]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    simp [hev]
  obtain ⟨i₀, hi₀⟩ := hmem
  have hne : NeZero (Fintype.card (Fin N)) := ⟨by simp; omega⟩
  have h0eq : (0 : Fin (Fintype.card (Fin N))) = Fin.cast (Fintype.card_fin N).symm ⟨0, hN⟩ :=
    Fin.ext rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← h0eq]
  have hi₀' : (rankOneCov_isHermitian N).eigenvalues₀
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm i₀) = (N : ℝ) := hi₀
  have hle := (rankOneCov_isHermitian N).eigenvalues₀_antitone
    (Fin.zero_le ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm i₀))
  linarith

/-- **Non-vacuity witness for `IsStronglyLowRankSeq`**: the rank-1 sequence
`W N = (N : ℝ) • e₀ e₀ᵀ` (with `W 0 = 0`) satisfies `IsStronglyLowRankSeq 1 W` via
`isStronglyLowRankSeq_add_of_compactSVD`. -/
theorem exists_isStronglyLowRankSeq_rankOne_witness :
    let W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ :=
      fun N ↦ Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (N : ℝ) else 0
    IsStronglyLowRankSeq 1 W := by
  let D : (N : ℕ) → CompactSVD N N 1 := fun N ↦
    ⟨Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0, fun _ ↦ (N : ℝ),
      Matrix.of fun j _ ↦ if j.1 = 0 then 1 else 0⟩
  refine isStronglyLowRankSeq_add_of_compactSVD (hr := le_rfl) D (fun _ ↦ 0) ?_ ?_
    (fun _ ↦ tendsto_natCast_atTop_atTop)
    ⟨0, Eventually.of_forall fun N ↦ (norm_zero : ‖(0 : Matrix (Fin N) (Fin N) ℝ)‖ = 0).le⟩
  · filter_upwards [eventually_ge_atTop 1] with N _
    ext i j
    rw [Matrix.add_apply, Matrix.zero_apply, add_zero, CompactSVD.eval_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp only [D, Matrix.of_apply]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [CompactSVD.isCompactSVD_iff]
    have : NeZero N := ⟨by omega⟩
    refine ⟨?_, ?_, fun _ ↦ Nat.cast_nonneg N, rfl⟩
    · ext a b; fin_cases a; fin_cases b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp
      · intro x _ hx; simp [show x.1 ≠ 0 from fun h ↦ hx (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext a b; fin_cases a; fin_cases b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp
      · intro x _ hx; simp [show x.1 ≠ 0 from fun h ↦ hx (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Non-vacuity witness for `IsLowDimCovarianceSeq`**: the rank-1 Hermitian sequence
`C N = (N : ℝ) • e₀ e₀ᵀ` satisfies `IsLowDimCovarianceSeq`. -/
theorem exists_isLowDimCovarianceSeq_rankOne_witness :
    ∃ (C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (hC : ∀ N, (C N).IsHermitian),
      IsLowDimCovarianceSeq hC := by
  refine ⟨rankOneCov, rankOneCov_isHermitian, 1, le_rfl,
    eventually_gt_atTop 1, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN k hk hkr
    have hk0 : k = 0 := by omega
    subst hk0
    exact rankOneCov_eigenvalues_gt_zero hN
  · intro k j hk hj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max j 1)] with N hN
    have hjN : j < N := lt_of_le_of_lt (le_max_left j 1) hN
    have hkN : k < N := lt_of_lt_of_le hk (le_trans hj hjN.le)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hjN, hkN⟩)]
    have hrank : (rankOneCov N).rank ≤ 1 := by
      have hfac : rankOneCov N =
          (Matrix.of fun (i : Fin N) (_ : Fin 1) ↦ if i.1 = 0 then (N : ℝ) else 0) *
            (Matrix.of fun (_ : Fin 1) (j : Fin N) ↦ if j.1 = 0 then (1 : ℝ) else 0) := by
        ext i j
        simp only [rankOneCov, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.of_apply]
        by_cases hi : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;> simp [hi, hj0]
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans (by
        simpa [Fintype.card_fin] using (Matrix.of fun (i : Fin N) (_ : Fin 1) ↦
          if i.1 = 0 then (N : ℝ) else 0).rank_le_card_width)
    have hcard_nz : Fintype.card {i // (rankOneCov_isHermitian N).eigenvalues i ≠ 0} ≤ 1 :=
      (rankOneCov_isHermitian N).rank_eq_card_non_zero_eigs ▸ hrank
    have heig_j : (rankOneCov_isHermitian N).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩) = 0 := by
      by_contra hne
      have hk0 : k = 0 := by omega
      have hge1 : 1 ≤ j := by omega
      have h0N : 0 < N := by omega
      have h0_ne_j : (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩ :
          Fin (Fintype.card (Fin N))) ≠ Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast] at hv
        omega
      have h0pos : (rankOneCov_isHermitian N).eigenvalues₀
          (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩) ≠ 0 := by
        have hN1 : 1 ≤ N := by omega
        have hk0' : (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩ :
            Fin (Fintype.card (Fin N))) =
            Fin.cast (Fintype.card_fin N).symm ⟨0, hN1⟩ := Fin.ext rfl
        rw [hk0']
        exact (rankOneCov_eigenvalues_gt_zero hN1).ne'
      let e₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
      let a₀ : {i // (rankOneCov_isHermitian N).eigenvalues i ≠ 0} :=
        ⟨e₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩), by
          simpa [Matrix.IsHermitian.eigenvalues, e₀] using h0pos⟩
      let aⱼ : {i // (rankOneCov_isHermitian N).eigenvalues i ≠ 0} :=
        ⟨e₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩), by
          simpa [Matrix.IsHermitian.eigenvalues, e₀] using hne⟩
      have hne_sub : a₀ ≠ aⱼ := fun h ↦ h0_ne_j (e₀.injective (congrArg Subtype.val h))
      have hcard2 : 2 ≤ Fintype.card {i // (rankOneCov_isHermitian N).eigenvalues i ≠ 0} := by
        have hsub : ({a₀, aⱼ} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hne_sub, Finset.card_univ] at hc
      omega
    rw [heig_j, zero_div]

/-- **Sharpness witness for `IsHighDimCovarianceSeq`**: the isotropic identity covariance
sequence `C N = 1` satisfies `IsHighDimCovarianceSeq`. -/
theorem isHighDimCovarianceSeq_one :
    IsHighDimCovarianceSeq
      (fun N ↦ (Matrix.isHermitian_one : (1 : Matrix (Fin N) (Fin N) ℝ).IsHermitian)) := by
  rw [isHighDimCovarianceSeq_iff, isLowDimCovarianceSeq_iff]
  rintro ⟨r, hr, hrN, _, hlim⟩
  have h1 : Tendsto
      (fun N ↦ if h : r < N ∧ 0 < N then
        (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨r, h.1⟩) /
          (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨0, h.2⟩)
        else 0) atTop (𝓝 0) :=
    hlim 0 r (by omega) le_rfl
  have hconst1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [hrN] with N hNr
    have h0N : 0 < N := lt_trans (lt_of_lt_of_le Nat.zero_lt_one hr) hNr
    have hne : NeZero (Fintype.card (Fin N)) := ⟨by simp; omega⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨hNr, h0N⟩)]
    have heig (k : Fin (Fintype.card (Fin N))) :
        (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues₀ k = 1 := by
      have hmem := (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues_mem_spectrum_real
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k)
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hmem
      have hval : (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k) =
          (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues₀ k := by
        simp [Matrix.IsHermitian.eigenvalues]
      rw [hval] at hmem
      have hsub : (Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues₀ k •
          (1 : Matrix (Fin N) (Fin N) ℝ) - 1 =
          ((Matrix.isHermitian_one (n := Fin N) (α := ℝ)).eigenvalues₀ k - 1) •
            (1 : Matrix (Fin N) (Fin N) ℝ) := by
        rw [sub_smul, one_smul]
      rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero, not_not,
        pow_eq_zero_iff (by simp; omega : Fintype.card (Fin N) ≠ 0), sub_eq_zero] at hmem
      exact hmem
    rw [heig _, heig _, div_one]
  exact one_ne_zero (tendsto_nhds_unique hconst1 tendsto_const_nhds).symm

end Witnesses

end Papers.arxiv_2504_13727
