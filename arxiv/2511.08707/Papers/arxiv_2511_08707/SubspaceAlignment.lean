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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2511_08707.Algorithm
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

/-!
# Section IV & Supplementary Materials (Part 1): Subspace Alignment and Perturbation Steps

Formalizes the definitions preceding Theorem 2 (`Full.tex:238-264`) together with Steps 1–3 of
the proof of Theorem 2 (`Full.tex:533-557`) in Zhuojun Tian and Mehdi Bennis, *"Compositional
Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective"*
(`arXiv:2511.08707v1`) using canonical `PaperLib` and `TauCeti` carriers:

* `Matrix.colSubspace`, `Matrix.sigmaFromCols`, and `Matrix.mul_sigmaFromCols`: the column
  subspace $\mathrm{range}(\bm{U}) \subseteq \mathbb{R}^d$, coverage matrix $\bm{M} =
  [\bm{O}_1, \dots, \bm{O}_N]$, multi-agent concatenation $\bm{B} = [\widehat{\bm{U}}_1, \dots,
  \widehat{\bm{U}}_N]$, and population factorization $\bm{B}^* = \bm{U}^* \bm{M}$.
* `Submodule.projectionGap`: Grassmann distance
  $d_{\mathrm{Gr}}(\mathcal{S}, \mathcal{T}) = \|\bm{P}_{\mathcal{S}} - \bm{P}_{\mathcal{T}}\|_2$,
  coinciding with `Matrix.spectralNorm (U * Uᵀ - V * Vᵀ)` via
  `projectionGap_colSubspace_eq_spectralNorm`.
* **Step 1 (`Full.tex:535-540, 576-578`)**: singular spectrum (`singularValue_mul_sigmaFromCols`,
  `singularValue_R_mul_sigmaFromCols_eq_zero`), full rank (`rank_sigmaFromCols_eq_R`,
  `rank_mul_sigmaFromCols_eq_R`), and top-$R$ left singular subspace
  (`isTopLeftSingularBasis_mul_sigmaFromCols`) of $\bm{B}^* = \bm{U}^* \bm{M}$.
* **Step 2 (`Full.tex:542-547`)**: spectral norm bound
  $\|[\bm{E}_1, \dots, \bm{E}_N]\|_2 \le \sqrt{\sum_i \|\bm{E}_i\|_2^2} \le \sqrt{N} M_{\max}$
  (`spectralNorm_sigmaFromCols_le_sqrt_sum_sq`, `spectralNorm_sigmaFromCols_le_sqrt_mul_max`).
* **Step 3 (`Full.tex:548-557`)**: orthogonal Procrustes basis alignment
  $\|\widehat{\bm{U}}_i - \bm{U}_i^* \bm{Q}_i\|_2 \le \sqrt{2}\|\sin\Theta(\widehat{\bm{U}}_i,
  \bm{U}_i^*)\|_2$ (`exists_orthogonal_procrustes_spectralNorm_le`), block-diagonal invariance of
  $\sigma_k(\bm{M})$ (`singularValue_sigmaFromCols_mul_orthogonal`), and the combined aligned
  perturbation bound $\|\bm{B} - \bm{U}^*\bm{M}\bm{Q}_{\mathrm{diag}}\|_2 \le
  \sqrt{2N} L \Delta_{\max}$ (`exists_procrustes_aligned_sigmaFromCols_perturbation_bound`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_08707

/-! ### 1. Canonical Subspace and Perturbation Identities (`Full.tex:238-264`) -/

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

/-- The Euclidean dimension of `Matrix.colSubspace U` equals `U.rank`. -/
theorem finrank_colSubspace_eq_rank {d : ℕ} {ι : Type*} [Fintype ι]
    (U : Matrix (Fin d) ι ℝ) :
    Module.finrank ℝ (Matrix.colSubspace U) = U.rank := by
  classical
  rw [colSubspace_eq_range_toEuclideanLin, ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- For an orthonormal-column basis matrix $\bm{U}^* \in \mathbb{R}^{d \times R}$, the true global
discriminative subspace $\mathcal{S}^* = \mathrm{range}(\bm{U}^*)$ has dimension
$\dim(\mathcal{S}^*) = R$ (`Full.tex:239`). -/
theorem finrank_colSubspace_of_isOrthonormalCols {d R : ℕ} {U_star : Matrix (Fin d) (Fin R) ℝ}
    (hU : U_star.IsOrthonormalCols) :
    Module.finrank ℝ (Matrix.colSubspace U_star) = R := by
  rw [finrank_colSubspace_eq_rank, hU.rank_eq_card, Fintype.card_fin]

/-- Right multiplication can only shrink the column space:
$\mathrm{range}(\bm{U}^* \bm{O}_i) \subseteq \mathrm{range}(\bm{U}^*) = \mathcal{S}^*$
(`Full.tex:240`). -/
theorem colSubspace_mul_le {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix (Fin d) ι ℝ) (O : Matrix ι κ ℝ) :
    Matrix.colSubspace (U * O) ≤ Matrix.colSubspace U := by
  intro v hv
  rw [Matrix.mem_colSubspace_iff] at hv ⊢
  rcases hv with ⟨x, rfl⟩
  exact ⟨O *ᵥ x, by rw [Matrix.mulVec_mulVec]⟩

/-- Right multiplication by an orthogonal matrix $\bm{Q}$ (`Q * Qᵀ = 1`) preserves the column
space: $\mathrm{range}(\bm{U} \bm{Q}) = \mathrm{range}(\bm{U})$. -/
theorem colSubspace_mul_orthogonal_eq {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q * Qᵀ = 1) :
    Matrix.colSubspace (U * Q) = Matrix.colSubspace U := by
  refine le_antisymm (colSubspace_mul_le U Q) ?_
  calc Matrix.colSubspace U = Matrix.colSubspace (U * (Q * Qᵀ)) := by rw [hQ, Matrix.mul_one]
    _ = Matrix.colSubspace (U * Q * Qᵀ) := by rw [Matrix.mul_assoc]
    _ ≤ Matrix.colSubspace (U * Q) := colSubspace_mul_le (U * Q) Qᵀ

/-- The rank of the coverage matrix $\bm{M} = \mathrm{sigmaFromCols}(\bm{O}) \in
\mathbb{R}^{R \times r_{\mathrm{tot}}}$ is bounded above by the total local basis column count
$r_{\mathrm{tot}} = \sum_{i=1}^N r_i$ (`Full.tex:243-245`). -/
theorem rank_sigmaFromCols_le_total {N R : ℕ} {r : Fin N → ℕ}
    (O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ) :
    (Matrix.sigmaFromCols O).rank ≤ ∑ i : Fin N, r i :=
  (Matrix.rank_le_card_width (Matrix.sigmaFromCols O)).trans_eq (by simp)

/-- For orthonormal-column basis matrices $\bm{U} \in \mathbb{R}^{d \times r_1}$ and
$\bm{V} \in \mathbb{R}^{d \times r_2}$, the Grassmann distance `Submodule.projectionGap`
between their column spaces coincides with `Matrix.spectralNorm (U * Uᵀ - V * Vᵀ)`
(`Full.tex:261-262`). -/
theorem projectionGap_colSubspace_eq_spectralNorm {d r₁ r₂ : ℕ}
    {U : Matrix (Fin d) (Fin r₁) ℝ} {V : Matrix (Fin d) (Fin r₂) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (Matrix.colSubspace U).projectionGap (Matrix.colSubspace V) =
      Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) := by
  rw [Submodule.projectionGap_def, colSubspace_eq_range_toEuclideanLin,
    colSubspace_eq_range_toEuclideanLin,
    ← hU.toEuclideanLin_mul_transpose_eq_starProjection,
    ← hV.toEuclideanLin_mul_transpose_eq_starProjection,
    Matrix.spectralNorm_def, map_sub, map_sub]

/-! ### 2. Proof of Theorem 2, Step 1: Singular Spectrum and Top-$R$ Subspace of $\bm{B}^*$ -/

/-- **Step 1a** (`Full.tex:535-537`): since $\bm{U}^*$ has orthonormal columns, every singular
value of the ideal concatenation $\bm{B}^* = \bm{U}^* \bm{M}$ equals the corresponding singular
value of the coverage matrix $\bm{M}$. -/
theorem singularValue_mul_sigmaFromCols {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    (O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ) (k : ℕ) :
    (U_star * Matrix.sigmaFromCols O).singularValue k =
      (Matrix.sigmaFromCols O).singularValue k :=
  hU_star.singularValue_mul_left (Matrix.sigmaFromCols O) k

/-- The rank of the coverage matrix $\bm{M} \in \mathbb{R}^{R \times r_{\mathrm{tot}}}$ is at most
$R$. -/
theorem rank_sigmaFromCols_le {N R : ℕ} {r : Fin N → ℕ}
    (O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ) :
    (Matrix.sigmaFromCols O).rank ≤ R :=
  (Matrix.rank_le_card_height (Matrix.sigmaFromCols O)).trans_eq (Fintype.card_fin R)

/-- **Step 1b** (`Full.tex:538`): the $(R+1)$-th singular value (0-indexed index $R$) of the ideal
concatenation $\bm{B}^* = \bm{U}^* \bm{M}$ vanishes: $\sigma_{R+1}(\bm{B}^*) = 0$. -/
theorem singularValue_R_mul_sigmaFromCols_eq_zero {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    (O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ) :
    (U_star * Matrix.sigmaFromCols O).singularValue R = 0 := by
  rw [hU_star.singularValue_mul_left]
  exact Matrix.singularValue_eq_zero_of_rank_le (rank_sigmaFromCols_le O)

/-- **Step 1c** (`Full.tex:537-540, 576-578`): under the coverage assumption
$\sigma_R(\bm{M}) \ge \beta > 0$ (0-indexed
`(Matrix.sigmaFromCols O).singularValue (R - 1) ≥ β > 0`), the coverage matrix $\bm{M}$ has full
row rank $R$. -/
theorem rank_sigmaFromCols_eq_R {N R : ℕ} {r : Fin N → ℕ}
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} {β : ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1)) :
    (Matrix.sigmaFromCols O).rank = R := by
  have hlt : R - 1 < (Matrix.sigmaFromCols O).rank :=
    (Matrix.singularValue_pos_iff (Matrix.sigmaFromCols O) (R - 1)).mp
      (lt_of_lt_of_le hβ_pos hβ_le)
  have hle : (Matrix.sigmaFromCols O).rank ≤ R := rank_sigmaFromCols_le O
  omega

/-- Under the coverage assumption $1 \le R$ and $\sigma_R(\bm{M}) \ge \beta > 0$, the number of
agents satisfies $0 < N$. -/
theorem agent_count_pos_of_coverage {N R : ℕ} {r : Fin N → ℕ}
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} {β : ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1)) :
    0 < N := by
  by_contra hN
  have hN0 : N = 0 := by omega
  subst hN0
  have hrank0 : (Matrix.sigmaFromCols O).rank ≤ 0 := by
    calc (Matrix.sigmaFromCols O).rank ≤ Fintype.card (Σ i : Fin 0, Fin (r i)) :=
          Matrix.rank_le_card_width (Matrix.sigmaFromCols O)
      _ = 0 := by simp
  have hrankR := rank_sigmaFromCols_eq_R hR hβ_pos hβ_le
  omega

/-- **Step 1d** (`Full.tex:537-540, 576-578`): under the coverage assumption
$\sigma_R(\bm{M}) \ge \beta > 0$, the ideal concatenation $\bm{B}^* = \bm{U}^* \bm{M}$ has exact
rank $R$. -/
theorem rank_mul_sigmaFromCols_eq_R {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} {β : ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1)) :
    (U_star * Matrix.sigmaFromCols O).rank = R := by
  rw [hU_star.rank_mul_left, rank_sigmaFromCols_eq_R hR hβ_pos hβ_le]

/-- **Step 1e** (`Full.tex:540`): under the coverage assumption $\sigma_R(\bm{M}) \ge \beta > 0$,
$\bm{U}^*$ is a top-$R$ left singular basis of $\bm{B}^* = \bm{U}^* \bm{M}$, so the top-$R$ left
singular vectors of $\bm{B}^*$ span $\mathcal{S}^* = \mathrm{range}(\bm{U}^*)$. -/
theorem isTopLeftSingularBasis_mul_sigmaFromCols {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} {β : ℝ}
    (hR : 1 ≤ R) (hβ_pos : 0 < β)
    (hβ_le : β ≤ (Matrix.sigmaFromCols O).singularValue (R - 1)) :
    Matrix.IsTopLeftSingularBasis (U_star * Matrix.sigmaFromCols O) R U_star := by
  rw [Matrix.isTopLeftSingularBasis_iff_of_rank_eq
    (rank_mul_sigmaFromCols_eq_R hU_star hR hβ_pos hβ_le)]
  refine ⟨hU_star, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U_star, Matrix.isOrthonormalCols_iff.mp hU_star,
    Matrix.mul_one]

/-! ### 3. Proof of Theorem 2, Step 2: Concatenated Perturbation Spectral Norm Bound -/

/-- **Step 2a** (`Full.tex:542-545`): for any collection of per-agent perturbation matrices
$\bm{E}_i \in \mathbb{R}^{d \times r_i}$, the spectral norm of their horizontal concatenation
$\bm{E} = [\bm{E}_1, \dots, \bm{E}_N]$ satisfies
$$\|\bm{E}\|_2 \le \sqrt{\sum_{i=1}^N \|\bm{E}_i\|_2^2}.$$ -/
theorem spectralNorm_sigmaFromCols_le_sqrt_sum_sq {N d : ℕ} {r : Fin N → ℕ}
    (E : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ) :
    Matrix.spectralNorm (Matrix.sigmaFromCols E) ≤
      Real.sqrt (∑ i : Fin N, Matrix.spectralNorm (E i) ^ 2) := by
  refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
  let x_block : (i : Fin N) → EuclideanSpace ℝ (Fin (r i)) :=
    fun i ↦ WithLp.toLp 2 fun j ↦ x.ofLp ⟨i, j⟩
  have hdecomp :
      (Matrix.sigmaFromCols E).toEuclideanLin x =
        ∑ i : Fin N, (E i).toEuclideanLin (x_block i) := by
    have hsum_ofLp (s : Finset (Fin N)) (row : Fin d) :
        (∑ i ∈ s, (E i).toEuclideanLin (x_block i)).ofLp row =
          ∑ i ∈ s, ((E i).toEuclideanLin (x_block i)).ofLp row := by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    ext row
    rw [hsum_ofLp Finset.univ row]
    change (Matrix.sigmaFromCols E *ᵥ x.ofLp) row =
      ∑ i : Fin N, ((E i) *ᵥ (x_block i).ofLp) row
    simp only [Matrix.mulVec, dotProduct, Matrix.sigmaFromCols_apply, Fintype.sum_sigma]
    rfl
  have hnorm_sq : ∑ i : Fin N, ‖x_block i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hle_sum :
      ‖(Matrix.sigmaFromCols E).toEuclideanLin x‖ ≤
        ∑ i : Fin N, Matrix.spectralNorm (E i) * ‖x_block i‖ := by
    rw [hdecomp]
    refine (norm_sum_le Finset.univ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ Matrix.norm_toEuclideanLin_le_spectralNorm (E i) (x_block i)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖(Matrix.sigmaFromCols E).toEuclideanLin x‖ ^ 2
      ≤ (∑ i : Fin N, Matrix.spectralNorm (E i) * ‖x_block i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle_sum 2
    _ ≤ (∑ i : Fin N, Matrix.spectralNorm (E i) ^ 2) * (∑ i : Fin N, ‖x_block i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i ↦ Matrix.spectralNorm (E i)) (fun i ↦ ‖x_block i‖)
    _ = (Real.sqrt (∑ i : Fin N, Matrix.spectralNorm (E i) ^ 2) * ‖x‖) ^ 2 := by
        rw [hnorm_sq, mul_pow, Real.sq_sqrt
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg (Matrix.spectralNorm (E i)))]

/-- **Step 2b** (`Full.tex:544-546`): if $\|\bm{E}_i\|_2 \le M_{\max}$ for every agent
$i \in \{1, \dots, N\}$, then
$$\|[\bm{E}_1, \dots, \bm{E}_N]\|_2 \le \sqrt{N} \cdot M_{\max}.$$ -/
theorem spectralNorm_sigmaFromCols_le_sqrt_mul_max {N d : ℕ} {r : Fin N → ℕ}
    (E : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ) {M_max : ℝ}
    (hM_nonneg : 0 ≤ M_max) (hM : ∀ i : Fin N, Matrix.spectralNorm (E i) ≤ M_max) :
    Matrix.spectralNorm (Matrix.sigmaFromCols E) ≤ Real.sqrt (N : ℝ) * M_max := by
  refine (spectralNorm_sigmaFromCols_le_sqrt_sum_sq E).trans ?_
  have hsum : ∑ i : Fin N, Matrix.spectralNorm (E i) ^ 2 ≤ (N : ℝ) * M_max ^ 2 := by
    calc ∑ i : Fin N, Matrix.spectralNorm (E i) ^ 2
        ≤ ∑ _i : Fin N, M_max ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (Matrix.spectralNorm_nonneg (E i)) (hM i) 2
      _ = (N : ℝ) * M_max ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin N, Matrix.spectralNorm (E i) ^ 2)
      ≤ Real.sqrt ((N : ℝ) * M_max ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (N : ℝ) * Real.sqrt (M_max ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
    _ = Real.sqrt (N : ℝ) * M_max := by rw [Real.sqrt_sq hM_nonneg]

/-! ### 4. Proof of Theorem 2, Step 3: Orthogonal Procrustes Basis Alignment -/

private theorem rectDiagMatrix_square_eq_diagonal {r : ℕ} (σ : Fin (min r r) → ℝ) :
    Matrix.rectDiagMatrix σ =
      Matrix.diagonal (fun i : Fin r ↦ σ ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩) := by
  ext i j
  rw [Matrix.rectDiagMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

private theorem mul_diagonal_mul_transpose_apply {r : ℕ}
    (V : Matrix (Fin r) (Fin r) ℝ) (c : Fin r → ℝ) (i j : Fin r) :
    (V * Matrix.diagonal c * Vᵀ) i j = ∑ k : Fin r, V i k * c k * V j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private theorem mul_diagonal_mul_transpose_sub {r : ℕ}
    (V : Matrix (Fin r) (Fin r) ℝ) (c₁ c₂ : Fin r → ℝ) :
    V * Matrix.diagonal c₁ * Vᵀ - V * Matrix.diagonal c₂ * Vᵀ =
      V * Matrix.diagonal (fun k ↦ c₁ k - c₂ k) * Vᵀ := by
  ext i j
  simp only [Matrix.sub_apply, mul_diagonal_mul_transpose_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem mul_diagonal_mul_transpose_add {r : ℕ}
    (V : Matrix (Fin r) (Fin r) ℝ) (c₁ c₂ : Fin r → ℝ) :
    V * Matrix.diagonal c₁ * Vᵀ + V * Matrix.diagonal c₂ * Vᵀ =
      V * Matrix.diagonal (fun k ↦ c₁ k + c₂ k) * Vᵀ := by
  ext i j
  simp only [Matrix.add_apply, mul_diagonal_mul_transpose_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem norm_sq_eq_sum_diagonal_of_transpose_mul_self {d r : ℕ}
    (M : Matrix (Fin d) (Fin r) ℝ) {V : Matrix (Fin r) (Fin r) ℝ} (c : Fin r → ℝ)
    (hgram : Mᵀ * M = V * Matrix.diagonal c * Vᵀ) (x : EuclideanSpace ℝ (Fin r)) :
    ‖M.toEuclideanLin x‖ ^ 2 = ∑ k : Fin r, c k * ((Vᵀ.toEuclideanLin x).ofLp k) ^ 2 := by
  have h1 : ‖M.toEuclideanLin x‖ ^ 2 =
      ∑ j : Fin r, ∑ l : Fin r, x.ofLp j * (Mᵀ * M) j l * x.ofLp l := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ i : Fin d, (M *ᵥ x.ofLp) i * (M *ᵥ x.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, hgram]
  have h2 : ∀ k : Fin r,
      ((Vᵀ.toEuclideanLin x).ofLp k) ^ 2 =
        ∑ j : Fin r, ∑ l : Fin r, V j k * x.ofLp j * (V l k * x.ofLp l) := fun k ↦ by
    change ((Vᵀ *ᵥ x.ofLp) k) ^ 2 = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp only [mul_diagonal_mul_transpose_apply, h2, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Step 3: Orthogonal Procrustes Subspace Basis Alignment** (`Full.tex:548-553`):
for any two orthonormal-column matrices $\widehat{\bm{U}}, \bm{U}^* \in \mathbb{R}^{d \times r}$,
there exists an orthogonal matrix $\bm{Q} \in \mathbb{R}^{r \times r}$ (`Qᵀ * Q = 1` and
`Q * Qᵀ = 1`) such that $\mathrm{range}(\bm{U}^* \bm{Q}) = \mathrm{range}(\bm{U}^*)$ and
$$\|\widehat{\bm{U}} - \bm{U}^* \bm{Q}\|_2 \le \sqrt{2} \,
\|\sin\Theta(\widehat{\bm{U}}, \bm{U}^*)\|_2.$$ -/
theorem exists_orthogonal_procrustes_spectralNorm_le {d r : ℕ}
    {U_hat U_star : Matrix (Fin d) (Fin r) ℝ}
    (hU_hat : U_hat.IsOrthonormalCols) (hU_star : U_star.IsOrthonormalCols) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q.IsOrthonormalCols ∧
      Matrix.colSubspace (U_star * Q) = Matrix.colSubspace U_star ∧
      Matrix.spectralNorm (U_hat - U_star * Q) ≤
        Real.sqrt 2 * (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) := by
  obtain ⟨DU, DV, σ, hSVD, _⟩ := Matrix.exists_unitary_full_svd (U_starᵀ * U_hat)
  rcases (Matrix.isUnitaryFullSVD_iff).mp hSVD with ⟨hσ_nonneg, _, hSVD_eq⟩
  let DU_mat : Matrix (Fin r) (Fin r) ℝ := DU.1
  let DV_mat : Matrix (Fin r) (Fin r) ℝ := DV.1
  have hUtU : DU_matᵀ * DU_mat = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial DU_mat, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp DU.2
  have hUUt : DU_mat * DU_matᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial DU_mat, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp DU.2
  have hVtV : DV_matᵀ * DV_mat = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial DV_mat, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp DV.2
  have hVVt : DV_mat * DV_matᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial DV_mat, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp DV.2
  let s : Fin r → ℝ := fun i ↦ σ ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩
  have hs : ∀ i : Fin r, 0 ≤ s i := fun i ↦ hσ_nonneg _
  have hA : U_starᵀ * U_hat = DU_mat * Matrix.diagonal s * DV_matᵀ := by
    rw [hSVD_eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      rectDiagMatrix_square_eq_diagonal]
    rfl
  let Q : Matrix (Fin r) (Fin r) ℝ := DU_mat * DV_matᵀ
  have hQtQ : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc DU_matᵀ, hUtU, Matrix.one_mul, hVVt]
  have hQQt : Q * Qᵀ = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc DV_matᵀ, hVtV, Matrix.one_mul, hUUt]
  have hQ_orth : Q.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hQtQ
  have hUhat_t : U_hatᵀ * U_hat = 1 := Matrix.isOrthonormalCols_iff.mp hU_hat
  have hUstar_t : U_starᵀ * U_star = 1 := Matrix.isOrthonormalCols_iff.mp hU_star
  have hQtA : Qᵀ * (U_starᵀ * U_hat) = DV_mat * Matrix.diagonal s * DV_matᵀ := by
    dsimp only [Q]
    rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc DV_mat,
      ← Matrix.mul_assoc DU_matᵀ, ← Matrix.mul_assoc DU_matᵀ, hUtU, Matrix.one_mul,
      ← Matrix.mul_assoc]
  have hAtQ : (U_hatᵀ * U_star) * Q = DV_mat * Matrix.diagonal s * DV_matᵀ := by
    have htr := congrArg Matrix.transpose hQtA
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using htr
  have hV_one :
      (1 : Matrix (Fin r) (Fin r) ℝ) = DV_mat * Matrix.diagonal (fun _ ↦ 1) * DV_matᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
  have hdiff_gram :
      (U_hat - U_star * Q)ᵀ * (U_hat - U_star * Q) =
        DV_mat * Matrix.diagonal (fun k ↦ 2 * (1 - s k)) * DV_matᵀ := by
    have h1 : (U_hat - U_star * Q)ᵀ * (U_hat - U_star * Q) =
        U_hatᵀ * U_hat - (U_hatᵀ * U_star) * Q - Qᵀ * (U_starᵀ * U_hat) +
          Qᵀ * (U_starᵀ * U_star) * Q := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    rw [h1, hUhat_t, hUstar_t, Matrix.mul_one, hQtQ, hQtA, hAtQ, hV_one,
      mul_diagonal_mul_transpose_sub, mul_diagonal_mul_transpose_sub,
      mul_diagonal_mul_transpose_add]
    congr 2; ext k; ring
  have hAtA : (U_starᵀ * U_hat)ᵀ * (U_starᵀ * U_hat) =
      DV_mat * Matrix.diagonal (fun k ↦ s k ^ 2) * DV_matᵀ := by
    calc (U_starᵀ * U_hat)ᵀ * (U_starᵀ * U_hat)
        = (DV_mat * Matrix.diagonal s * DU_matᵀ) * (DU_mat * Matrix.diagonal s * DV_matᵀ) := by
          rw [hA]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = DV_mat * (Matrix.diagonal s * ((DU_matᵀ * DU_mat) * (Matrix.diagonal s * DV_matᵀ))) := by
          simp only [Matrix.mul_assoc]
      _ = DV_mat * (Matrix.diagonal s * Matrix.diagonal s) * DV_matᵀ := by
          rw [hUtU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = DV_mat * Matrix.diagonal (fun k ↦ s k ^ 2) * DV_matᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext k; ring
  let P_perp_Uhat : Matrix (Fin d) (Fin r) ℝ := (1 - U_star * U_starᵀ) * U_hat
  have hperp_gram :
      P_perp_Uhatᵀ * P_perp_Uhat =
        DV_mat * Matrix.diagonal (fun k ↦ 1 - s k ^ 2) * DV_matᵀ := by
    have h2 : P_perp_Uhatᵀ * P_perp_Uhat =
        U_hatᵀ * U_hat - (U_starᵀ * U_hat)ᵀ * (U_starᵀ * U_hat) := by
      dsimp only [P_perp_Uhat]
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
      have h3 : U_hatᵀ * (U_star * (U_starᵀ * (U_star * (U_starᵀ * U_hat)))) =
          U_hatᵀ * (U_star * (U_starᵀ * U_hat)) := by
        rw [← Matrix.mul_assoc U_starᵀ U_star, hUstar_t, Matrix.one_mul]
      rw [h3]
      abel
    rw [h2, hUhat_t, hAtA, hV_one, mul_diagonal_mul_transpose_sub]
  have hs_le_one : ∀ k : Fin r, 0 ≤ 1 - s k ^ 2 := fun k ↦ by
    let xk : EuclideanSpace ℝ (Fin r) := DV_mat.toEuclideanLin (EuclideanSpace.single k 1)
    have hVT_xk : DV_matᵀ.toEuclideanLin xk = EuclideanSpace.single k 1 := by
      dsimp only [xk]
      have hmul : DV_matᵀ.toEuclideanLin (DV_mat.toEuclideanLin (EuclideanSpace.single k 1)) =
          (DV_matᵀ * DV_mat).toEuclideanLin (EuclideanSpace.single k 1) := by
        ext i; exact congrFun (Matrix.mulVec_mulVec _ DV_matᵀ DV_mat) i
      rw [hmul, hVtV]
      ext i; exact congrFun (Matrix.one_mulVec _) i
    have hsq := norm_sq_eq_sum_diagonal_of_transpose_mul_self P_perp_Uhat
      (fun j ↦ 1 - s j ^ 2) hperp_gram xk
    rw [hVT_xk, Finset.sum_eq_single k] at hsq
    · have h1 : ((EuclideanSpace.single k (1 : ℝ)).ofLp k) ^ 2 = 1 := by simp
      rw [h1, mul_one] at hsq
      linarith [sq_nonneg ‖P_perp_Uhat.toEuclideanLin xk‖]
    · intro j _ hjk
      have h0 : (EuclideanSpace.single k (1 : ℝ)).ofLp j = 0 := by simp [hjk]
      rw [h0]; ring
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hP_eq : P_perp_Uhat = (U_hat * U_hatᵀ - U_star * U_starᵀ) * U_hat := by
    dsimp only [P_perp_Uhat]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U_hat, hUhat_t,
      Matrix.mul_one]
  have hP_norm : Matrix.spectralNorm P_perp_Uhat ≤
      (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) := by
    rw [hP_eq, projectionGap_colSubspace_eq_spectralNorm hU_hat hU_star]
    calc Matrix.spectralNorm ((U_hat * U_hatᵀ - U_star * U_starᵀ) * U_hat)
        ≤ Matrix.spectralNorm (U_hat * U_hatᵀ - U_star * U_starᵀ) *
            Matrix.spectralNorm U_hat := Matrix.spectralNorm_mul_le _ _
      _ ≤ Matrix.spectralNorm (U_hat * U_hatᵀ - U_star * U_starᵀ) * 1 :=
          mul_le_mul_of_nonneg_left hU_hat.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
      _ = Matrix.spectralNorm (U_hat * U_hatᵀ - U_star * U_starᵀ) := mul_one _
  refine ⟨Q, hQtQ, hQQt, hQ_orth, colSubspace_mul_orthogonal_eq U_star hQQt, ?_⟩
  have hgap_nn :
      0 ≤ (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) :=
    Submodule.projectionGap_nonneg _ _
  refine (Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hgap_nn)).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hgap_nn) (norm_nonneg _))).mp ?_
  rw [norm_sq_eq_sum_diagonal_of_transpose_mul_self (U_hat - U_star * Q)
    (fun k ↦ 2 * (1 - s k)) hdiff_gram x]
  have hsum_le :
      ∑ k : Fin r, 2 * (1 - s k) * ((DV_matᵀ.toEuclideanLin x).ofLp k) ^ 2 ≤
        2 * ∑ k : Fin r, (1 - s k ^ 2) * ((DV_matᵀ.toEuclideanLin x).ofLp k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsk_nn : 0 ≤ s k := hs k
    have hsk_sq : 0 ≤ 1 - s k ^ 2 := hs_le_one k
    have h1_sub_nn : 0 ≤ 1 - s k := by
      nlinarith [(show (1 - s k) * (1 + s k) = 1 - s k ^ 2 by ring)]
    nlinarith [mul_nonneg h1_sub_nn hsk_nn, sq_nonneg ((DV_matᵀ.toEuclideanLin x).ofLp k)]
  rw [← norm_sq_eq_sum_diagonal_of_transpose_mul_self P_perp_Uhat
    (fun k ↦ 1 - s k ^ 2) hperp_gram x] at hsum_le
  have hPx_le : ‖P_perp_Uhat.toEuclideanLin x‖ ≤
      (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) * ‖x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm P_perp_Uhat x).trans
      (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ∑ k : Fin r, 2 * (1 - s k) * ((DV_matᵀ.toEuclideanLin x).ofLp k) ^ 2
      ≤ 2 * ‖P_perp_Uhat.toEuclideanLin x‖ ^ 2 := hsum_le
    _ ≤ 2 * ((Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) *
          ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPx_le 2) zero_le_two
    _ = (Real.sqrt 2 *
          (Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) * ‖x‖) ^ 2 := by
        linear_combination
          -((Matrix.colSubspace U_hat).projectionGap (Matrix.colSubspace U_star) ^ 2 *
            ‖x‖ ^ 2) * hsq2

/-- If each $\bm{Q}_i \in \mathbb{R}^{r_i \times r_i}$ satisfies $\bm{Q}_i \bm{Q}_i^\top = \bm{I}$,
then $(\mathrm{blockDiagonal'}(\bm{Q}))^\top$ has orthonormal columns. -/
theorem isOrthonormalCols_transpose_blockDiagonal' {N : ℕ} {r : Fin N → ℕ}
    {Q : (i : Fin N) → Matrix (Fin (r i)) (Fin (r i)) ℝ}
    (hQ : ∀ i : Fin N, Q i * (Q i)ᵀ = 1) :
    (Matrix.blockDiagonal' Q)ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose, Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases h12 : i₁ = i₂
  · subst h12
    rw [Matrix.blockDiagonal'_apply_eq, hQ i₁, Matrix.one_apply, Matrix.one_apply]
    simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h12, Matrix.one_apply]
    simp [h12]

/-- Right-multiplying each local basis alignment $\bm{O}_i$ by an orthogonal matrix $\bm{Q}_i$
($\bm{Q}_i \bm{Q}_i^\top = \bm{I}$) leaves all singular values of the coverage matrix $\bm{M}$
invariant. -/
theorem singularValue_sigmaFromCols_mul_orthogonal {N R : ℕ} {r : Fin N → ℕ}
    (O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ)
    {Q : (i : Fin N) → Matrix (Fin (r i)) (Fin (r i)) ℝ}
    (hQ : ∀ i : Fin N, Q i * (Q i)ᵀ = 1) (k : ℕ) :
    (Matrix.sigmaFromCols (fun i ↦ O i * Q i)).singularValue k =
      (Matrix.sigmaFromCols O).singularValue k := by
  rw [← Matrix.sigmaFromCols_mul_blockDiagonal',
    ← Matrix.transpose_transpose (Matrix.blockDiagonal' Q),
    (isOrthonormalCols_transpose_blockDiagonal' hQ).singularValue_mul_transpose_right]

/-- Perturbation bound combining Steps 2 and 3 (`Full.tex:542-557`): given orthonormal-column bases
$\widehat{\bm{U}}_i, \bm{U}^*, \bm{O}_i$ satisfying the local spectral stability bound
$\|\sin\Theta(\widehat{\bm{U}}_i, \bm{U}^* \bm{O}_i)\|_2 \le L \Delta_i$ with $\Delta_i \le
\Delta_{\max}$, there exist orthogonal Procrustes alignment matrices $\bm{Q}_i \in O(r_i)$ such
that
$$\|[\widehat{\bm{U}}_1, \dots, \widehat{\bm{U}}_N] -
\bm{U}^* [\bm{O}_1\bm{Q}_1, \dots, \bm{O}_N\bm{Q}_N]\|_2 \le \sqrt{2N} \, L \, \Delta_{\max}.$$ -/
theorem exists_procrustes_aligned_sigmaFromCols_perturbation_bound {N d R : ℕ} {r : Fin N → ℕ}
    {U_star : Matrix (Fin d) (Fin R) ℝ} (hU_star : U_star.IsOrthonormalCols)
    {O : (i : Fin N) → Matrix (Fin R) (Fin (r i)) ℝ} (hO : ∀ i : Fin N, (O i).IsOrthonormalCols)
    {U_hat : (i : Fin N) → Matrix (Fin d) (Fin (r i)) ℝ}
    (hU_hat : ∀ i : Fin N, (U_hat i).IsOrthonormalCols)
    {L Δ_max : ℝ} {Δ : Fin N → ℝ} (hN : 0 < N) (hL_nonneg : 0 ≤ L)
    (hstab : ∀ i : Fin N,
      (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) ≤ L * Δ i)
    (hΔ_le : ∀ i : Fin N, Δ i ≤ Δ_max) :
    ∃ Q : (i : Fin N) → Matrix (Fin (r i)) (Fin (r i)) ℝ,
      (∀ i : Fin N, (Q i)ᵀ * Q i = 1 ∧ Q i * (Q i)ᵀ = 1 ∧ (Q i).IsOrthonormalCols) ∧
      Matrix.spectralNorm
        (Matrix.sigmaFromCols U_hat - U_star * Matrix.sigmaFromCols (fun i ↦ O i * Q i)) ≤
          Real.sqrt (2 * (N : ℝ)) * L * Δ_max := by
  have hQ_ex : ∀ i : Fin N, ∃ Qi : Matrix (Fin (r i)) (Fin (r i)) ℝ,
      Qiᵀ * Qi = 1 ∧ Qi * Qiᵀ = 1 ∧ Qi.IsOrthonormalCols ∧
      Matrix.colSubspace (U_star * O i * Qi) = Matrix.colSubspace (U_star * O i) ∧
      Matrix.spectralNorm (U_hat i - U_star * O i * Qi) ≤
        Real.sqrt 2 *
          (Matrix.colSubspace (U_hat i)).projectionGap (Matrix.colSubspace (U_star * O i)) :=
    fun i ↦ exists_orthogonal_procrustes_spectralNorm_le (hU_hat i) (hU_star.mul (hO i))
  choose Q hQ using hQ_ex
  refine ⟨Q, fun i ↦ ⟨(hQ i).1, (hQ i).2.1, (hQ i).2.2.1⟩, ?_⟩
  rw [Matrix.mul_sigmaFromCols, ← Matrix.sigmaFromCols_sub]
  have i₀ : Fin N := ⟨0, hN⟩
  have hLΔ_nonneg : 0 ≤ L * Δ_max :=
    (Submodule.projectionGap_nonneg (Matrix.colSubspace (U_hat i₀))
      (Matrix.colSubspace (U_star * O i₀))).trans
      ((hstab i₀).trans (mul_le_mul_of_nonneg_left (hΔ_le i₀) hL_nonneg))
  have hM_nonneg : 0 ≤ Real.sqrt 2 * (L * Δ_max) :=
    mul_nonneg (Real.sqrt_nonneg 2) hLΔ_nonneg
  have hEi : ∀ i : Fin N,
      Matrix.spectralNorm (U_hat i - U_star * (O i * Q i)) ≤ Real.sqrt 2 * (L * Δ_max) := by
    intro i
    rw [← Matrix.mul_assoc]
    refine ((hQ i).2.2.2.2).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((hstab i).trans (mul_le_mul_of_nonneg_left (hΔ_le i) hL_nonneg))
      (Real.sqrt_nonneg 2)
  refine (spectralNorm_sigmaFromCols_le_sqrt_mul_max
    (fun i ↦ U_hat i - U_star * (O i * Q i)) hM_nonneg hEi).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  ring

end Papers.arxiv_2511_08707
