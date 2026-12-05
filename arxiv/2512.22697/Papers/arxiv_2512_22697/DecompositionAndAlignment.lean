module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Subspace Decomposition and Procrustes Singular Subspace Alignment

This module proves the orthogonal three-subspace decomposition of the covariate space
$\mathbb{R}^p$, the minimal-$\ell_2$-norm least-squares characterization of the second-stage
estimator $\widehat{\beta} = \widecheck{P}^\dagger Y$, the Pythagorean decomposition of the
estimation error $\|\widehat{\beta} - \beta^*\|_2^2$, gauge invariance of canonical correlation
regression under orthogonal rotations, and the Procrustes singular-subspace perturbation bounds
derived from Wedin's $\sin \Theta$ theorem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.piRow_transpose`, `Papers.arxiv_2512_22697.piNull_transpose`,
  `Papers.arxiv_2512_22697.piPerp_transpose`, `Papers.arxiv_2512_22697.piRow_mul_piRow`,
  `Papers.arxiv_2512_22697.piNull_mul_piNull`, `Papers.arxiv_2512_22697.piPerp_mul_piPerp`,
  `Papers.arxiv_2512_22697.piRow_add_piNull_add_piPerp`: symmetry, idempotence, pairwise
  orthogonality, and partition-of-unity properties of
  $(\Pi_{\mathrm{row}}, \Pi_{\mathrm{null}}, \Pi_\perp)$.
* `Papers.arxiv_2512_22697.range_orthonormal_sandwich_transpose`,
  `Papers.arxiv_2512_22697.range_piRow_eq`, `Papers.arxiv_2512_22697.range_piNull_eq`,
  `Papers.arxiv_2512_22697.range_piPerp_eq`: exact Euclidean range characterizations of the
  three covariate projectors.
* `Papers.arxiv_2512_22697.minNormLeastSquares_residual_sq_eq`,
  `Papers.arxiv_2512_22697.minNormLeastSquares_norm_le_of_isLeastSquares`,
  `Papers.arxiv_2512_22697.piNull_minNormLeastSquares_eq_zero`,
  `Papers.arxiv_2512_22697.piPerp_minNormLeastSquares_eq_zero`,
  `Papers.arxiv_2512_22697.mse_pythagorean_decomposition`: minimal-norm least-squares optimality,
  estimator support in $\mathrm{Row}(\widecheck{P})$, and the three-term Pythagorean error
  identity.
* `Papers.arxiv_2512_22697.orthonormal_sandwich_gauge_invariant`,
  `Papers.arxiv_2512_22697.piRow_gauge_invariant`,
  `Papers.arxiv_2512_22697.exists_procrustes_alignment`,
  `Papers.arxiv_2512_22697.procrustes_perturbation_low_noise`,
  `Papers.arxiv_2512_22697.procrustes_perturbation_unconditional`: orthogonal gauge invariance
  and Procrustes singular-subspace perturbation bounds.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Section `\label{sec:theory}` (`4_upper.tex`, §4.2) and
Appendix (`A_proofs.tex`, §A.2–§A.3):
* Lemma `\label{lem:decomposition}` (`A_proofs.tex:16-82`, `4_upper.tex:40-52`):
  `piRow_transpose`, `piNull_transpose`, `piPerp_transpose`, `piRow_mul_piRow`,
  `piNull_mul_piNull`, `piPerp_mul_piPerp`, `piRow_mul_piNull`, `piRow_mul_piPerp`,
  `piNull_mul_piPerp`, `piRow_add_piNull_add_piPerp`, `range_orthonormal_sandwich_transpose`,
  `range_piRow_eq`, `range_piNull_eq`, `range_piPerp_eq`, `minNormLeastSquares_residual_sq_eq`,
  `minNormLeastSquares_eq_iff_exists_null`, `minNormLeastSquares_norm_le_of_isLeastSquares`,
  `piRow_minNormLeastSquares_eq`, `piNull_minNormLeastSquares_eq_zero`,
  `piPerp_minNormLeastSquares_eq_zero`, `mse_pythagorean_decomposition`,
  `ccrEstimator_mse_pythagorean_decomposition`.
* Subspace gauge invariance & Procrustes alignment (`A_proofs.tex:87-109`):
  `orthonormal_sandwich_gauge_invariant`, `piRow_gauge_invariant`, `exists_procrustes_alignment`.
* Lemma `\label{lem:Vk_Ul}` (`A_proofs.tex:111-120`):
  `procrustes_perturbation_low_noise`, `procrustes_perturbation_unconditional`.
-/

public section

namespace Papers.arxiv_2512_22697

open scoped InnerProductSpace Matrix

/-! ### Private Euclidean and Matrix Helpers -/

private theorem conjTranspose_real_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply]

private theorem mul_toEuclideanLin_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i; exact congrFun (Matrix.one_mulVec v.ofLp) i

private theorem sub_toEuclideanLin_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by ext i; simp

private theorem inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← conjTranspose_real_eq A, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

private theorem norm_single_one {r : ℕ} (i : Fin r) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private theorem sandwich_mul_sandwich {p k : ℕ} {V : Matrix (Fin p) (Fin k) ℝ}
    (hV : V.IsOrthonormalCols) (A B : Matrix (Fin k) (Fin k) ℝ) :
    (V * A * Vᵀ) * (V * B * Vᵀ) = V * (A * B) * Vᵀ := by
  calc (V * A * Vᵀ) * (V * B * Vᵀ) = V * (A * (Vᵀ * V) * B) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (A * B) * Vᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]

private theorem orthogonalGroup_transpose_mul_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ

private theorem orthogonalGroup_mul_transpose_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ

private theorem orthogonalGroup_transpose_isOrthonormalCols {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Qᵀ.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (by simpa using orthogonalGroup_mul_transpose_self hQ)

/-! ### 1. Covariate Space Orthogonal Projectors and Subspace Decomposition -/

@[simp] theorem piRow_transpose {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : (piRow V_k Δ)ᵀ = piRow V_k Δ := by
  rw [piRow_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, rowProj_transpose, Matrix.mul_assoc]

@[simp] theorem piNull_transpose {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : (piNull V_k Δ)ᵀ = piNull V_k Δ := by
  rw [piNull_def]; simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, rowProj_transpose, Matrix.mul_assoc]

@[simp] theorem piPerp_transpose {p k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ) :
    (piPerp V_k)ᵀ = piPerp V_k := by
  rw [piPerp_def]; simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem piRow_mul_piRow {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piRow V_k Δ * piRow V_k Δ = piRow V_k Δ := by
  rw [piRow_def, sandwich_mul_sandwich hVk, rowProj_mul_rowProj]

theorem piNull_mul_piNull {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piNull V_k Δ * piNull V_k Δ = piNull V_k Δ := by
  rw [piNull_def, sandwich_mul_sandwich hVk, show (1 - rowProj Δ) * (1 - rowProj Δ) = 1 - rowProj Δ
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, rowProj_mul_rowProj,
      sub_self, sub_zero]]

theorem piPerp_mul_piPerp {p k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) : piPerp V_k * piPerp V_k = piPerp V_k := by
  have hsq : (V_k * V_kᵀ) * (V_k * V_kᵀ) = V_k * V_kᵀ := by
    simpa only [Matrix.mul_one] using sandwich_mul_sandwich hVk 1 1
  rw [piPerp_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq,
    sub_self, sub_zero]

theorem piRow_mul_piNull {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piRow V_k Δ * piNull V_k Δ = 0 := by
  rw [piRow_def, piNull_def, sandwich_mul_sandwich hVk, Matrix.mul_sub, Matrix.mul_one,
    rowProj_mul_rowProj, sub_self, Matrix.mul_zero, Matrix.zero_mul]

theorem piNull_mul_piRow {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piNull V_k Δ * piRow V_k Δ = 0 := by
  rw [← piNull_transpose V_k Δ, ← piRow_transpose V_k Δ, ← Matrix.transpose_mul,
    piRow_mul_piNull hVk Δ, Matrix.transpose_zero]

theorem piRow_mul_piPerp {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piRow V_k Δ * piPerp V_k = 0 := by
  rw [piRow_def, piPerp_def, Matrix.mul_assoc, show V_kᵀ * (1 - V_k * V_kᵀ) = 0 by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hVk, Matrix.one_mul, sub_self], Matrix.mul_zero]

theorem piPerp_mul_piRow {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piPerp V_k * piRow V_k Δ = 0 := by
  rw [← piPerp_transpose V_k, ← piRow_transpose V_k Δ, ← Matrix.transpose_mul,
    piRow_mul_piPerp hVk Δ, Matrix.transpose_zero]

theorem piNull_mul_piPerp {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piNull V_k Δ * piPerp V_k = 0 := by
  rw [piNull_def, piPerp_def, Matrix.mul_assoc, show V_kᵀ * (1 - V_k * V_kᵀ) = 0 by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hVk, Matrix.one_mul, sub_self], Matrix.mul_zero]

theorem piPerp_mul_piNull {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    piPerp V_k * piNull V_k Δ = 0 := by
  rw [← piPerp_transpose V_k, ← piNull_transpose V_k Δ, ← Matrix.transpose_mul,
    piNull_mul_piPerp hVk Δ, Matrix.transpose_zero]

theorem piRow_add_piNull {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : piRow V_k Δ + piNull V_k Δ = V_k * V_kᵀ := by
  rw [piRow_def, piNull_def, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- Partition of unity $\Pi_{\mathrm{row}} + \Pi_{\mathrm{null}} + \Pi_\perp = I_p$. -/
theorem piRow_add_piNull_add_piPerp {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : piRow V_k Δ + piNull V_k Δ + piPerp V_k = 1 := by
  rw [piRow_add_piNull, piPerp_def, add_sub_cancel]

theorem spectralNorm_piRow_le_one {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    Matrix.spectralNorm (piRow V_k Δ) ≤ 1 :=
  spectralNorm_le_one_of_symm_idempotent (piRow_transpose V_k Δ) (piRow_mul_piRow hVk Δ)

theorem spectralNorm_piNull_le_one {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    Matrix.spectralNorm (piNull V_k Δ) ≤ 1 :=
  spectralNorm_le_one_of_symm_idempotent (piNull_transpose V_k Δ) (piNull_mul_piNull hVk Δ)

theorem spectralNorm_piPerp_le_one {p k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) : Matrix.spectralNorm (piPerp V_k) ≤ 1 :=
  spectralNorm_le_one_of_symm_idempotent (piPerp_transpose V_k) (piPerp_mul_piPerp hVk)

/-- Row space of $\widecheck{P} = \widetilde{U}_\ell \Delta V_k^\top$ equals
$\mathrm{Col}(V_k \Delta^\top) = V_k \mathrm{Col}(\Delta^\top)$. -/
theorem range_orthonormal_sandwich_transpose {n p ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    (hUW : U_W.IsOrthonormalCols) (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    LinearMap.range (U_W * Δ * V_kᵀ)ᵀ.toEuclideanLin =
      LinearMap.range (V_k * Δᵀ).toEuclideanLin ∧
    LinearMap.range (V_k * Δᵀ).toEuclideanLin =
      Submodule.map V_k.toEuclideanLin (LinearMap.range Δᵀ.toEuclideanLin) := by
  have htr : (U_W * Δ * V_kᵀ)ᵀ = (V_k * Δᵀ) * U_Wᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; rw [htr, mul_toEuclideanLin_apply]; exact ⟨U_Wᵀ.toEuclideanLin x, rfl⟩
  · rintro _ ⟨z, rfl⟩; refine ⟨U_W.toEuclideanLin z, ?_⟩
    rw [htr, mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply U_Wᵀ U_W,
      Matrix.isOrthonormalCols_iff.mp hUW, one_toEuclideanLin_apply]
  · ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨Δᵀ.toEuclideanLin z, ⟨z, rfl⟩,
        (mul_toEuclideanLin_apply V_k Δᵀ z).symm.trans hz⟩,
      fun ⟨_, ⟨z, rfl⟩, hy⟩ ↦ ⟨z, (mul_toEuclideanLin_apply V_k Δᵀ z).trans hy⟩⟩

/-- Range of $\Pi_{\mathrm{row}}$ equals $\mathrm{Col}(V_k \Delta^\top)$. -/
theorem range_piRow_eq {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    LinearMap.range (piRow V_k Δ).toEuclideanLin = LinearMap.range (V_k * Δᵀ).toEuclideanLin := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; rw [piRow_def, rowProj_eq_colProj_transpose, colProj_def,
      show V_k * (Δᵀ * Δᵀ.pinv) * V_kᵀ = (V_k * Δᵀ) * (Δᵀ.pinv * V_kᵀ) by simp [Matrix.mul_assoc],
      mul_toEuclideanLin_apply]
    exact ⟨(Δᵀ.pinv * V_kᵀ).toEuclideanLin x, rfl⟩
  · rintro _ ⟨z, rfl⟩; refine ⟨(V_k * Δᵀ).toEuclideanLin z, ?_⟩
    rw [← mul_toEuclideanLin_apply, piRow_def, show (V_k * rowProj Δ * V_kᵀ) * (V_k * Δᵀ) = V_k * Δᵀ
      by calc (V_k * rowProj Δ * V_kᵀ) * (V_k * Δᵀ)
          = V_k * (rowProj Δ * (V_kᵀ * V_k) * Δᵀ) := by simp only [Matrix.mul_assoc]
        _ = V_k * Δᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hVk, Matrix.mul_one, rowProj_eq_colProj_transpose,
              colProj_mul_self]]

/-- Range of $\Pi_{\mathrm{null}}$ equals $V_k \mathrm{Null}(\Delta)$. -/
theorem range_piNull_eq {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    LinearMap.range (piNull V_k Δ).toEuclideanLin =
      Submodule.map V_k.toEuclideanLin (LinearMap.ker Δ.toEuclideanLin) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; rw [piNull_def, Matrix.mul_assoc, mul_toEuclideanLin_apply]
    refine Submodule.mem_map.mpr ⟨((1 - rowProj Δ) * V_kᵀ).toEuclideanLin x, ?_, rfl⟩
    rw [LinearMap.mem_ker, ← mul_toEuclideanLin_apply, show Δ * ((1 - rowProj Δ) * V_kᵀ) = 0 by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, self_mul_rowProj, sub_self,
        Matrix.zero_mul], map_zero, LinearMap.zero_apply]
  · intro y hy; obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy; rw [LinearMap.mem_ker] at hz
    exact ⟨V_k.toEuclideanLin z, by rw [← mul_toEuclideanLin_apply, piNull_def,
      Matrix.mul_assoc _ V_kᵀ V_k, Matrix.isOrthonormalCols_iff.mp hVk, Matrix.mul_one,
      mul_toEuclideanLin_apply, map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply,
      rowProj_def, mul_toEuclideanLin_apply, hz, map_zero, sub_zero]⟩

/-- Range of $\Pi_\perp$ equals $\mathrm{span}(V_k)^\perp$. -/
theorem range_piPerp_eq {p k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) :
    LinearMap.range (piPerp V_k).toEuclideanLin = (LinearMap.range V_k.toEuclideanLin)ᗮ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨z, rfl⟩
    rw [piPerp_def, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_apply,
      show V_kᵀ * (1 - V_k * V_kᵀ) = 0 by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.isOrthonormalCols_iff.mp hVk, Matrix.one_mul, sub_self],
      map_zero, LinearMap.zero_apply, inner_zero_right]
  · intro y hy; rw [Submodule.mem_orthogonal] at hy
    have hVty : V_kᵀ.toEuclideanLin y = 0 := by
      ext j; have h0 := hy _ ⟨EuclideanSpace.single j 1, rfl⟩
      rw [inner_toEuclideanLin_transpose] at h0; simpa [EuclideanSpace.inner_single_left] using h0
    exact ⟨y, by rw [piPerp_def, map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply,
      mul_toEuclideanLin_apply, hVty, map_zero, sub_zero]⟩

/-! ### 2. Minimal-Norm Least-Squares Characterization and Pythagorean Decomposition -/

/-- Orthogonal decomposition of the least-squares objective around $\widehat{\beta}$. -/
theorem minNormLeastSquares_residual_sq_eq {n p : ℕ} (Pcheck : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    ‖Y - Pcheck.toEuclideanLin β‖ ^ 2 =
      ‖Y - Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y)‖ ^ 2 +
        ‖Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β)‖ ^ 2 := by
  have hsplit : Y - Pcheck.toEuclideanLin β =
      (Y - Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y)) +
        Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β) := by
    rw [map_sub]; abel
  have horth : ⟪Y - Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y),
      Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β)⟫_ℝ = 0 := by
    have hnorm_eq : Pcheckᵀ * Pcheck * Pcheck.pinv = Pcheckᵀ := by
      simpa only [conjTranspose_real_eq] using Matrix.conjTranspose_mul_self_mul_pinv Pcheck
    have hres : Y - Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y) =
        (1 - Pcheck * Pcheck.pinv).toEuclideanLin Y := by
      rw [sub_toEuclideanLin_apply, one_toEuclideanLin_apply, minNormLeastSquares_def,
        mul_toEuclideanLin_apply]
    rw [hres, real_inner_comm, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_apply,
      show Pcheckᵀ * (1 - Pcheck * Pcheck.pinv) = 0 by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hnorm_eq, sub_self],
      map_zero, LinearMap.zero_apply, inner_zero_right]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Least-squares optimality of $\widehat{\beta} = \widecheck{P}^\dagger Y$. -/
theorem minNormLeastSquares_isLeastSquares {n p : ℕ} (Pcheck : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    ‖Y - Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y)‖ ^ 2 ≤
      ‖Y - Pcheck.toEuclideanLin β‖ ^ 2 := by
  rw [minNormLeastSquares_residual_sq_eq Pcheck Y β]
  linarith [sq_nonneg ‖Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β)‖]

/-- Affine parameterization of all least-squares minimizers. -/
theorem minNormLeastSquares_eq_iff_exists_null {n p : ℕ} (Pcheck : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    (∀ γ : EuclideanSpace ℝ (Fin p),
        ‖Y - Pcheck.toEuclideanLin β‖ ^ 2 ≤ ‖Y - Pcheck.toEuclideanLin γ‖ ^ 2) ↔
      ∃ z : EuclideanSpace ℝ (Fin p),
        β = minNormLeastSquares Pcheck Y + (1 - rowProj Pcheck).toEuclideanLin z := by
  constructor
  · intro hmin
    have hle := hmin (minNormLeastSquares Pcheck Y)
    rw [minNormLeastSquares_residual_sq_eq Pcheck Y β] at hle
    have hzero : ‖Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β)‖ = 0 := by
      nlinarith [sq_nonneg ‖Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β)‖,
        norm_nonneg (Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y - β))]
    have hPeq : Pcheck.toEuclideanLin (β - minNormLeastSquares Pcheck Y) = 0 := by
      have h1 := norm_eq_zero.mp hzero; rw [map_sub] at h1 ⊢
      exact neg_eq_zero.mp (by simpa [neg_sub] using h1)
    refine ⟨β - minNormLeastSquares Pcheck Y, ?_⟩
    rw [sub_toEuclideanLin_apply, one_toEuclideanLin_apply, rowProj_def,
      mul_toEuclideanLin_apply, hPeq, map_zero, sub_zero, add_sub_cancel]
  · rintro ⟨z, rfl⟩ γ
    have hPβ : Pcheck.toEuclideanLin
          (minNormLeastSquares Pcheck Y + (1 - rowProj Pcheck).toEuclideanLin z) =
        Pcheck.toEuclideanLin (minNormLeastSquares Pcheck Y) := by
      rw [map_add, ← mul_toEuclideanLin_apply, Matrix.mul_sub, Matrix.mul_one, self_mul_rowProj,
        sub_self, map_zero, LinearMap.zero_apply, add_zero]
    rw [hPβ]; exact minNormLeastSquares_isLeastSquares Pcheck Y γ

/-- Minimal-$\ell_2$-norm property of $\widehat{\beta} = \widecheck{P}^\dagger Y$ among all
least-squares minimizers. -/
theorem minNormLeastSquares_norm_le_of_isLeastSquares {n p : ℕ} (Pcheck : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) {β : EuclideanSpace ℝ (Fin p)}
    (hLS : ∀ γ : EuclideanSpace ℝ (Fin p),
      ‖Y - Pcheck.toEuclideanLin β‖ ^ 2 ≤ ‖Y - Pcheck.toEuclideanLin γ‖ ^ 2) :
    ‖minNormLeastSquares Pcheck Y‖ ^ 2 + ‖β - minNormLeastSquares Pcheck Y‖ ^ 2 = ‖β‖ ^ 2 ∧
      ‖minNormLeastSquares Pcheck Y‖ ≤ ‖β‖ := by
  obtain ⟨z, rfl⟩ := (minNormLeastSquares_eq_iff_exists_null Pcheck Y β).mp hLS
  have horth : ⟪minNormLeastSquares Pcheck Y, (1 - rowProj Pcheck).toEuclideanLin z⟫_ℝ = 0 := by
    have hβhat : minNormLeastSquares Pcheck Y =
        (rowProj Pcheck).toEuclideanLin (minNormLeastSquares Pcheck Y) := by
      rw [minNormLeastSquares_def, ← mul_toEuclideanLin_apply, rowProj_mul_pinv]
    nth_rw 1 [hβhat]
    rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_apply,
      show (rowProj Pcheck)ᵀ * (1 - rowProj Pcheck) = 0 by
        rw [rowProj_transpose, Matrix.mul_sub, Matrix.mul_one, rowProj_mul_rowProj, sub_self],
      map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖minNormLeastSquares Pcheck Y‖ ^ 2 +
      ‖minNormLeastSquares Pcheck Y + (1 - rowProj Pcheck).toEuclideanLin z -
        minNormLeastSquares Pcheck Y‖ ^ 2 =
      ‖minNormLeastSquares Pcheck Y + (1 - rowProj Pcheck).toEuclideanLin z‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_add_sq_real, horth, mul_zero, add_zero]
  refine ⟨hpyth, nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_⟩
  linarith [sq_nonneg ‖minNormLeastSquares Pcheck Y + (1 - rowProj Pcheck).toEuclideanLin z -
    minNormLeastSquares Pcheck Y‖, sq ‖minNormLeastSquares Pcheck Y‖,
    sq ‖minNormLeastSquares Pcheck Y + (1 - rowProj Pcheck).toEuclideanLin z‖]

theorem rowProj_orthonormal_sandwich {n p ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : rowProj (U_W * Δ * V_kᵀ) = piRow V_k Δ := by
  rw [rowProj_def, pinv_orthonormal_sandwich hUW hVk Δ, piRow_def]
  calc (V_k * Δ.pinv * U_Wᵀ) * (U_W * Δ * V_kᵀ)
      = V_k * (Δ.pinv * (U_Wᵀ * U_W) * Δ) * V_kᵀ := by simp only [Matrix.mul_assoc]
    _ = V_k * rowProj Δ * V_kᵀ := by
        rw [Matrix.isOrthonormalCols_iff.mp hUW, Matrix.mul_one, rowProj_def]

theorem piRow_minNormLeastSquares_eq {n p ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    (piRow V_k Δ).toEuclideanLin (minNormLeastSquares (U_W * Δ * V_kᵀ) Y) =
      minNormLeastSquares (U_W * Δ * V_kᵀ) Y := by
  rw [← rowProj_orthonormal_sandwich hUW hVk Δ, minNormLeastSquares_def,
    ← mul_toEuclideanLin_apply, rowProj_mul_pinv]

theorem minNormLeastSquares_mem_range_row {n p ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    minNormLeastSquares (U_W * Δ * V_kᵀ) Y ∈ LinearMap.range (V_k * Δᵀ).toEuclideanLin := by
  rw [← range_piRow_eq hVk Δ]
  exact ⟨minNormLeastSquares (U_W * Δ * V_kᵀ) Y, piRow_minNormLeastSquares_eq hUW hVk Δ Y⟩

theorem piNull_minNormLeastSquares_eq_zero {n p ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    (piNull V_k Δ).toEuclideanLin (minNormLeastSquares (U_W * Δ * V_kᵀ) Y) = 0 := by
  rw [← piRow_minNormLeastSquares_eq hUW hVk Δ Y, ← mul_toEuclideanLin_apply,
    piNull_mul_piRow hVk Δ, map_zero, LinearMap.zero_apply]

theorem piPerp_minNormLeastSquares_eq_zero {n p ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    (piPerp V_k).toEuclideanLin (minNormLeastSquares (U_W * Δ * V_kᵀ) Y) = 0 := by
  rw [← piRow_minNormLeastSquares_eq hUW hVk Δ Y, ← mul_toEuclideanLin_apply,
    piPerp_mul_piRow hVk Δ, map_zero, LinearMap.zero_apply]

/-- **Pythagorean decomposition of squared estimation error**:
$\|\widehat{\beta} - \beta^*\|_2^2 = \|\Pi_{\mathrm{row}}(\widehat{\beta} - \beta^*)\|_2^2 +
\|(\Pi^*_{\mathrm{null}} - \Pi_{\mathrm{null}})\beta^*\|_2^2 +
\|(\Pi^*_\perp - \Pi_\perp)\beta^*\|_2^2$. -/
theorem mse_pythagorean_decomposition {n p q ℓ k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    {U_W : Matrix (Fin n) (Fin ℓ) ℝ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hDX : IsRankCompactSVD DX X) (hover : HasFullSubspaceOverlap DW.U DX.U)
    (hβ : IsBoundedMinNormTarget X β₀ βStar B)
    (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) (Y : EuclideanSpace ℝ (Fin n)) :
    let βhat := minNormLeastSquares (U_W * Δ * V_kᵀ) Y
    ‖βhat - βStar‖ ^ 2 =
      ‖(piRow V_k Δ).toEuclideanLin (βhat - βStar)‖ ^ 2 +
        ‖(piNullOracle DX DW - piNull V_k Δ).toEuclideanLin βStar‖ ^ 2 +
        ‖(piPerpOracle DX - piPerp V_k).toEuclideanLin βStar‖ ^ 2 := by
  intro βhat; set e := βhat - βStar
  set a := (piRow V_k Δ).toEuclideanLin e; set b := (piNull V_k Δ).toEuclideanLin e
  set c := (piPerp V_k).toEuclideanLin e
  have hsum : e = a + b + c := by
    have h1 := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.toEuclideanLin e)
      (piRow_add_piNull_add_piPerp V_k Δ)
    rw [one_toEuclideanLin_apply] at h1
    simpa only [a, b, c, map_add, LinearMap.add_apply] using h1.symm
  have hab : ⟪a, b⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_transpose, piRow_transpose, ← mul_toEuclideanLin_apply,
      piRow_mul_piNull hVk Δ, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hac : ⟪a, c⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_transpose, piRow_transpose, ← mul_toEuclideanLin_apply,
      piRow_mul_piPerp hVk Δ, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hbc : ⟪b, c⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_transpose, piNull_transpose, ← mul_toEuclideanLin_apply,
      piNull_mul_piPerp hVk Δ, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖e‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [hsum, norm_add_sq_real, norm_add_sq_real, inner_add_left, hab, hac, hbc]; ring
  have hb_eq : b = (piNullOracle DX DW - piNull V_k Δ).toEuclideanLin βStar := by
    dsimp only [b, e, βhat]
    rw [map_sub, piNull_minNormLeastSquares_eq_zero hUW hVk Δ Y, sub_toEuclideanLin_apply,
      piNullOracle_eq_zero DW hDX hover, map_zero, LinearMap.zero_apply]
  have hc_eq : c = (piPerpOracle DX - piPerp V_k).toEuclideanLin βStar := by
    dsimp only [c, e, βhat]
    rw [map_sub, piPerp_minNormLeastSquares_eq_zero hUW hVk Δ Y, sub_toEuclideanLin_apply,
      hβ.piPerpOracle_apply_eq_zero hDX]
  rw [hpyth, hb_eq, hc_eq]

/-- Specialization of the Pythagorean MSE decomposition to `ccrEstimator`. -/
theorem ccrEstimator_mse_pythagorean_decomposition {n p q ℓ k : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {U_X : Matrix (Fin n) (Fin k) ℝ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hDX : IsRankCompactSVD DX X) (hover : HasFullSubspaceOverlap DW.U DX.U)
    (hβ : IsBoundedMinNormTarget X β₀ βStar B)
    (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols)
    (Y : EuclideanSpace ℝ (Fin n)) :
    let Δ := weightedCorr U_W U_X A_L A_R
    let βhat := ccrEstimator U_W U_X V_k A_L A_R Y
    ‖βhat - βStar‖ ^ 2 =
      ‖(piRow V_k Δ).toEuclideanLin (βhat - βStar)‖ ^ 2 +
        ‖(piNullOracle DX DW - piNull V_k Δ).toEuclideanLin βStar‖ ^ 2 +
        ‖(piPerpOracle DX - piPerp V_k).toEuclideanLin βStar‖ ^ 2 := by
  intro Δ βhat
  have heq : βhat = minNormLeastSquares (U_W * Δ * V_kᵀ) Y := by
    rw [show βhat = ccrEstimator U_W U_X V_k A_L A_R Y from rfl, ccrEstimator_def,
      ccrRegressor_def, minNormLeastSquares_def]
  rw [heq]; exact mse_pythagorean_decomposition hDX hover hβ hUW hVk Δ Y

/-! ### 3. Gauge Invariance and Orthogonal Procrustes Singular Subspace Alignment -/

theorem isOrthonormalCols_mul_orthogonalGroup {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : (U * Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul]
  calc Qᵀ * Uᵀ * (U * Q) = Qᵀ * (Uᵀ * U) * Q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one,
                  orthogonalGroup_transpose_mul_self hQ]

private theorem rotate_sandwich_cancel {p k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    (V_k * Q) * (Qᵀ * M * Q) * (V_k * Q)ᵀ = V_k * M * V_kᵀ := by
  rw [Matrix.transpose_mul]
  calc V_k * Q * (Qᵀ * M * Q) * (Qᵀ * V_kᵀ)
      = V_k * (Q * Qᵀ) * M * (Q * Qᵀ) * V_kᵀ := by simp only [Matrix.mul_assoc]
    _ = V_k * M * V_kᵀ := by
        rw [orthogonalGroup_mul_transpose_self hQ, Matrix.mul_one, Matrix.mul_one]

/-- Orthogonal gauge invariance of $\widecheck{P} = \widetilde{U}_\ell \Delta V_k^\top$, rank, and
singular values under $(V_k Q_X, \widetilde{U}_\ell R_W, R_W^\top \Delta Q_X)$. -/
theorem orthonormal_sandwich_gauge_invariant {n p ℓ k : ℕ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ)
    {Q_X : Matrix (Fin k) (Fin k) ℝ} {R_W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hQX : Q_X ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hRW : R_W ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    let V_k' := V_k * Q_X; let U_W' := U_W * R_W; let Δ' := R_Wᵀ * Δ * Q_X
    U_W' * Δ' * V_k'ᵀ = U_W * Δ * V_kᵀ ∧ Δ'.rank = Δ.rank ∧
      (∀ i : ℕ, Δ'.singularValue i = Δ.singularValue i) ∧
      Matrix.spectralNorm Δ' = Matrix.spectralNorm Δ := by
  intro V_k' U_W' Δ'
  have hRWt := orthogonalGroup_transpose_isOrthonormalCols hRW
  have hQXt := orthogonalGroup_transpose_isOrthonormalCols hQX
  have hΔ' : Δ' = R_Wᵀ * (Δ * Q_Xᵀᵀ) := by
    simp only [Δ', Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨?_, ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [V_k', U_W', Δ']; rw [Matrix.transpose_mul]
    calc U_W * R_W * (R_Wᵀ * Δ * Q_X) * (Q_Xᵀ * V_kᵀ)
        = U_W * (R_W * R_Wᵀ) * Δ * (Q_X * Q_Xᵀ) * V_kᵀ := by simp only [Matrix.mul_assoc]
      _ = U_W * Δ * V_kᵀ := by
          rw [orthogonalGroup_mul_transpose_self hRW, orthogonalGroup_mul_transpose_self hQX,
            Matrix.mul_one, Matrix.mul_one]
  · rw [hΔ', hRWt.rank_mul_left, ← Matrix.rank_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQXt.rank_mul_left, Matrix.rank_transpose]
  · rw [hΔ', hRWt.singularValue_mul_left, hQXt.singularValue_mul_transpose_right]
  · rw [hΔ', hRWt.spectralNorm_mul_left, hQXt.spectralNorm_mul_transpose_right]

/-- Orthogonal gauge invariance of $\Pi_{\mathrm{row}}$, $\Pi_{\mathrm{null}}$, and $\Pi_\perp$. -/
theorem piRow_gauge_invariant {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ)
    {Q_X : Matrix (Fin k) (Fin k) ℝ} {R_W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hQX : Q_X ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hRW : R_W ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    piRow (V_k * Q_X) (R_Wᵀ * Δ * Q_X) = piRow V_k Δ ∧
      piNull (V_k * Q_X) (R_Wᵀ * Δ * Q_X) = piNull V_k Δ ∧
      piPerp (V_k * Q_X) = piPerp V_k := by
  have hrow : rowProj (R_Wᵀ * Δ * Q_X) = Q_Xᵀ * rowProj Δ * Q_X := by
    have hpinv : (R_Wᵀ * Δ * Q_X).pinv = Q_Xᵀ * Δ.pinv * R_W := by
      simpa only [Matrix.transpose_transpose] using pinv_orthonormal_sandwich
        (orthogonalGroup_transpose_isOrthonormalCols hRW)
        (orthogonalGroup_transpose_isOrthonormalCols hQX) Δ
    rw [rowProj_def, hpinv]
    calc (Q_Xᵀ * Δ.pinv * R_W) * (R_Wᵀ * Δ * Q_X)
        = Q_Xᵀ * (Δ.pinv * (R_W * R_Wᵀ) * Δ) * Q_X := by simp only [Matrix.mul_assoc]
      _ = Q_Xᵀ * rowProj Δ * Q_X := by
          rw [orthogonalGroup_mul_transpose_self hRW, Matrix.mul_one, rowProj_def]
  refine ⟨by rw [piRow_def, piRow_def, hrow, rotate_sandwich_cancel V_k _ hQX], ?_, ?_⟩
  · rw [piNull_def, piNull_def, hrow, show 1 - Q_Xᵀ * rowProj Δ * Q_X =
      Q_Xᵀ * (1 - rowProj Δ) * Q_X by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        orthogonalGroup_transpose_mul_self hQX], rotate_sandwich_cancel V_k _ hQX]
  · rw [piPerp_def, piPerp_def]
    simpa only [orthogonalGroup_transpose_mul_self hQX, Matrix.mul_one] using
      congrArg (1 - ·) (rotate_sandwich_cancel V_k 1 hQX)

private theorem spectralNorm_proj_sub_le_one {m r : ℕ} {U Uhat : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols) :
    Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤ 1 := by
  set P := U * Uᵀ; set Q := Uhat * Uhatᵀ
  have hP_sym : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP_idem : P * P = P := by simpa only [P, Matrix.mul_one] using sandwich_mul_sandwich hU 1 1
  have hQ_sym : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
  have hQ_idem : Q * Q = Q := by
    simpa only [Q, Matrix.mul_one] using sandwich_mul_sandwich hUhat 1 1
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]
  have hsplit : (P - Q).toEuclideanLin x = P.toEuclideanLin ((1 - Q).toEuclideanLin x) -
      (1 - P).toEuclideanLin (Q.toEuclideanLin x) := by
    rw [← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply, ← LinearMap.sub_apply, ← map_sub]
    congr 1; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel_nf
  have horth1 : ⟪P.toEuclideanLin ((1 - Q).toEuclideanLin x),
      (1 - P).toEuclideanLin (Q.toEuclideanLin x)⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_transpose, hP_sym, ← mul_toEuclideanLin_apply,
      show P * (1 - P) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self],
      map_zero, LinearMap.zero_apply, inner_zero_right]
  have horth2 : ⟪(1 - Q).toEuclideanLin x, Q.toEuclideanLin x⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, hQ_sym, ← mul_toEuclideanLin_apply,
      show Q * (1 - Q) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, hQ_idem, sub_self],
      map_zero, LinearMap.zero_apply, inner_zero_right]
  have hnormP : ‖P.toEuclideanLin ((1 - Q).toEuclideanLin x)‖ ≤ ‖(1 - Q).toEuclideanLin x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm P _).trans <|
      (mul_le_mul_of_nonneg_right hU.spectralNorm_mul_transpose_self_le_one
        (norm_nonneg _)).trans_eq (one_mul _)
  have hnorm1P : ‖(1 - P).toEuclideanLin (Q.toEuclideanLin x)‖ ≤ ‖Q.toEuclideanLin x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm (1 - P) _).trans <|
      (mul_le_mul_of_nonneg_right hU.spectralNorm_one_sub_mul_transpose_self_le_one
        (norm_nonneg _)).trans_eq (one_mul _)
  have hsq : ‖(P - Q).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx : (1 - Q).toEuclideanLin x + Q.toEuclideanLin x = x := by
      rw [← LinearMap.add_apply, ← map_add, sub_add_cancel, one_toEuclideanLin_apply]
    have hx_sq : ‖x‖ ^ 2 = ‖(1 - Q).toEuclideanLin x‖ ^ 2 + ‖Q.toEuclideanLin x‖ ^ 2 := by
      conv_lhs => rw [← hx]; rw [norm_add_sq_real, horth2, mul_zero, add_zero]
    rw [hsplit, norm_sub_sq_real, horth1, mul_zero, sub_zero, hx_sq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnormP 2)
      (pow_le_pow_left₀ (norm_nonneg _) hnorm1P 2)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa only [sq] using hsq)

private theorem spectralNorm_diagonal_le_of_nonneg {r : ℕ} {d : Fin r → ℝ} {M : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hM : 0 ≤ M) (hle : ∀ i, d i ≤ M) :
    Matrix.spectralNorm (Matrix.diagonal d) ≤ M := by
  refine (Matrix.spectralNorm_le_iff hM).mpr fun v ↦ ?_
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show ((Matrix.diagonal d).toEuclideanLin v).ofLp i = d i * v.ofLp i from
      Matrix.mulVec_diagonal d v.ofLp i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i) (hle i) 2) (sq_nonneg _)
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM (norm_nonneg v))
    (by simpa only [sq] using hsq)

/-- **Orthogonal Procrustes subspace alignment**: for any
$U, \widehat{U} \in \mathbb{R}^{m \times r}$ with orthonormal columns, there exists $Q \in O(r)$
satisfying both the exact cosine-sharpened bound
$\|U - \widehat{U} Q\|_2^2 (1 + \sqrt{1 - \|U U^\top - \widehat{U} \widehat{U}^\top\|_2^2}) \le
2 \|U U^\top - \widehat{U} \widehat{U}^\top\|_2^2$ and
$\|U - \widehat{U} Q\|_2 \le \sqrt{2} \|U U^\top - \widehat{U} \widehat{U}^\top\|_2$. -/
theorem exists_procrustes_alignment {m r : ℕ} {U Uhat : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols) :
    (1 - Uhat * Uhatᵀ) * U = (U * Uᵀ - Uhat * Uhatᵀ) * U ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ,
        Matrix.spectralNorm (U - Uhat * Q) ^ 2 ≤
          2 * Matrix.spectralNorm ((1 - Uhat * Uhatᵀ) * U) ^ 2 ∧
        Matrix.spectralNorm (U - Uhat * Q) ^ 2 *
          (1 + Real.sqrt (1 - Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ^ 2)) ≤
          2 * Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ^ 2 ∧
        Matrix.spectralNorm (U - Uhat * Q) ≤
          Real.sqrt 2 * Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hUhatUhat : Uhatᵀ * Uhat = 1 := Matrix.isOrthonormalCols_iff.mp hUhat
  have hproj_id : (1 - Uhat * Uhatᵀ) * U = (U * Uᵀ - Uhat * Uhatᵀ) * U := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᵀ U, hUtU,
      Matrix.mul_one]
  refine ⟨hproj_id, ?_⟩
  obtain ⟨D₀, hD₀⟩ := Matrix.exists_orderedThinSVD (Uhatᵀ * U)
  let D : Matrix.CompactSVD r r r := D₀.castRank (Nat.min_self r)
  obtain ⟨hDU, hDV, hDs_nn, hM_eq⟩ :=
    (Matrix.CompactSVD.isCompactSVD_def D (Uhatᵀ * U)).mp (hD₀.1.castRank (Nat.min_self r))
  have hDUtDU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hDU
  have hDVtDV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hDV
  have hDVDVt : D.V * D.Vᵀ = 1 := mul_eq_one_comm.mpr hDVtDV
  let Q : Matrix (Fin r) (Fin r) ℝ := D.U * D.Vᵀ
  have hQtQ : Qᵀ * Q = 1 := by
    dsimp only [Q]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc D.V * D.Uᵀ * (D.U * D.Vᵀ) = D.V * (D.Uᵀ * D.U) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDUtDU, Matrix.mul_one, hDVDVt]
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr (mul_eq_one_comm.mpr hQtQ)
  have hDs_le_one : ∀ i : Fin r, D.s i ≤ 1 := fun i ↦ by
    rw [show D.s i = (Uhatᵀ * U).singularValue i.1 by
      rw [Matrix.CompactSVD.castRank_s, Function.comp_apply, Matrix.singularValue_def]
      exact hD₀.singularValues_eq (Fin.cast (Nat.min_self r).symm i)]
    refine ((Uhatᵀ * U).singularValue_antitone (Nat.zero_le i.1)).trans ?_
    rw [Matrix.singularValue_zero_eq_spectralNorm]; refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul hUhat.spectralNorm_le_one hU.spectralNorm_le_one
      (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDVDVt1 : D.V * (1 : Matrix (Fin r) (Fin r) ℝ) * D.Vᵀ = 1 := by rw [Matrix.mul_one, hDVDVt]
  have hgram_diff : (U - Uhat * Q)ᵀ * (U - Uhat * Q) =
      D.V * Matrix.diagonal (fun i ↦ 2 * (1 - D.s i)) * D.Vᵀ := by
    have hMQ : (Uhatᵀ * U)ᵀ * Q = D.V * Matrix.diagonal D.s * D.Vᵀ := by
      dsimp only [Q]; rw [hM_eq, Matrix.CompactSVD.eval_def, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * D.Vᵀ)
          = D.V * (Matrix.diagonal D.s * (D.Uᵀ * D.U)) * D.Vᵀ := by simp only [Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal D.s * D.Vᵀ := by rw [hDUtDU, Matrix.mul_one]
    have hQM : Qᵀ * (Uhatᵀ * U) = D.V * Matrix.diagonal D.s * D.Vᵀ := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc] using congrArg Matrix.transpose hMQ
    calc (U - Uhat * Q)ᵀ * (U - Uhat * Q)
        = Uᵀ * U - (Uhatᵀ * U)ᵀ * Q - Qᵀ * (Uhatᵀ * U) + Qᵀ * (Uhatᵀ * Uhat) * Q := by
            simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel_nf
      _ = D.V * (1 - Matrix.diagonal D.s - Matrix.diagonal D.s + 1) * D.Vᵀ := by
            rw [hUtU, hUhatUhat, Matrix.mul_one, hQtQ, hMQ, hQM]
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, hDVDVt1]
      _ = D.V * Matrix.diagonal (fun i ↦ 2 * (1 - D.s i)) * D.Vᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]; ring
  have hgram_sin : ((1 - Uhat * Uhatᵀ) * U)ᵀ * ((1 - Uhat * Uhatᵀ) * U) =
      D.V * Matrix.diagonal (fun i ↦ 1 - D.s i ^ 2) * D.Vᵀ := by
    have hidem : (1 - Uhat * Uhatᵀ)ᵀ * (1 - Uhat * Uhatᵀ) = 1 - Uhat * Uhatᵀ := by
      have hsq : (Uhat * Uhatᵀ) * (Uhat * Uhatᵀ) = Uhat * Uhatᵀ := by
        simpa only [Matrix.mul_one] using sandwich_mul_sandwich hUhat 1 1
      rw [show (1 - Uhat * Uhatᵀ)ᵀ = 1 - Uhat * Uhatᵀ by
        simp [Matrix.transpose_sub, Matrix.transpose_mul],
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq, sub_self, sub_zero]
    have hMM : (Uhatᵀ * U)ᵀ * (Uhatᵀ * U) = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
      rw [hM_eq, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
          = D.V * (Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s) * D.Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
              rw [hDUtDU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 3; funext i; exact (sq (D.s i)).symm
    calc ((1 - Uhat * Uhatᵀ) * U)ᵀ * ((1 - Uhat * Uhatᵀ) * U)
        = Uᵀ * ((1 - Uhat * Uhatᵀ)ᵀ * (1 - Uhat * Uhatᵀ)) * U := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * U - (Uhatᵀ * U)ᵀ * (Uhatᵀ * U) := by
            rw [hidem]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
              Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D.V * (1 - Matrix.diagonal (fun i ↦ D.s i ^ 2)) * D.Vᵀ := by
            rw [hUtU, hMM]; simp only [Matrix.sub_mul, Matrix.mul_sub, hDVDVt1]
      _ = D.V * Matrix.diagonal (fun i ↦ 1 - D.s i ^ 2) * D.Vᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  set S_proj := Matrix.spectralNorm ((1 - Uhat * Uhatᵀ) * U)
  set S := Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ)
  have hS_proj_le_S : S_proj ≤ S := by
    dsimp only [S_proj, S]; rw [hproj_id]; exact (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul_of_nonneg_left hU.spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _)).trans_eq (mul_one _)
  have hS_le_one : S ≤ 1 := spectralNorm_proj_sub_le_one hU hUhat
  have h1_sub_sq_le : ∀ i : Fin r, 1 - D.s i ^ 2 ≤ S_proj ^ 2 := fun i ↦ by
    let e := D.V.toEuclideanLin (EuclideanSpace.single i 1)
    have he_norm : ‖e‖ = 1 := by rw [hDV.norm_toEuclideanLin, norm_single_one]
    have hval : ‖((1 - Uhat * Uhatᵀ) * U).toEuclideanLin e‖ ^ 2 = 1 - D.s i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose,
        ← mul_toEuclideanLin_apply, hgram_sin]; dsimp only [e]
      rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
        ← mul_toEuclideanLin_apply D.Vᵀ D.V, hDVtDV, one_toEuclideanLin_apply,
        inner_toEuclideanLin_transpose D.V, ← mul_toEuclideanLin_apply D.Vᵀ D.V,
        hDVtDV, one_toEuclideanLin_apply,
        show (Matrix.diagonal (fun j ↦ 1 - D.s j ^ 2)).toEuclideanLin (EuclideanSpace.single i 1) =
          (1 - D.s i ^ 2) • EuclideanSpace.single i 1 by
          ext j; by_cases hji : j = i <;> simp [hji, Matrix.mulVec_diagonal],
        inner_smul_right, real_inner_self_eq_norm_sq, norm_single_one, one_pow, mul_one]
    rw [← hval]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm ((1 - Uhat * Uhatᵀ) * U) e
    rw [he_norm, mul_one] at hle; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnorm_diff_sq : Matrix.spectralNorm (U - Uhat * Q) ^ 2 =
      Matrix.spectralNorm (Matrix.diagonal (fun i ↦ 2 * (1 - D.s i))) := by
    rw [← Matrix.spectralNorm_transpose_mul_self, hgram_diff, hDV.spectralNorm_mul_transpose_right,
      hDV.spectralNorm_mul_left]
  have hbnd1 : Matrix.spectralNorm (U - Uhat * Q) ^ 2 ≤ 2 * S_proj ^ 2 := by
    rw [hnorm_diff_sq]
    refine spectralNorm_diagonal_le_of_nonneg (fun i ↦ by linarith [hDs_le_one i])
      (by positivity) fun i ↦ by nlinarith [h1_sub_sq_le i, hDs_nn i, hDs_le_one i]
  have hbnd2 : Matrix.spectralNorm (U - Uhat * Q) ^ 2 * (1 + Real.sqrt (1 - S ^ 2)) ≤
      2 * S ^ 2 := by
    have hpos : 0 < 1 + Real.sqrt (1 - S ^ 2) := by linarith [Real.sqrt_nonneg (1 - S ^ 2)]
    rw [← le_div_iff₀ hpos, hnorm_diff_sq]
    refine spectralNorm_diagonal_le_of_nonneg (fun i ↦ by linarith [hDs_le_one i])
      (div_nonneg (by positivity) hpos.le) fun i ↦ ?_
    rw [le_div_iff₀ hpos]
    have hi := (h1_sub_sq_le i).trans
      (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hS_proj_le_S 2)
    have hcos : Real.sqrt (1 - S ^ 2) ≤ D.s i :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (hDs_nn i))
    have hfac := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt (1 - S ^ 2) ≤ 1 + D.s i by linarith)
      (show 0 ≤ 2 * (1 - D.s i) by linarith [hDs_le_one i])
    nlinarith
  have hbnd3 : Matrix.spectralNorm (U - Uhat * Q) ≤ Real.sqrt 2 * S := by
    have hsq : Matrix.spectralNorm (U - Uhat * Q) ^ 2 ≤ (Real.sqrt 2 * S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact hbnd1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hS_proj_le_S 2) zero_le_two)
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg 2)
      (Matrix.spectralNorm_nonneg _)) (by simpa only [sq] using hsq)
  exact ⟨Q, hQ_orth, hbnd1, hbnd2, hbnd3⟩

/-- Single-matrix low-noise Procrustes singular-subspace bound with exact constant $\sqrt{2}$ when
$\|H\|_2 \le \frac{1}{4} \sigma_r(A)$. -/
theorem procrustes_left_singular_low_noise {m d r : ℕ} {A H : Matrix (Fin m) (Fin d) ℝ}
    {U Uhat : Matrix (Fin m) (Fin r) ℝ} (hr : 1 ≤ r) (hArank : A.rank = r)
    (hU : Matrix.IsTopLeftSingularBasis A r U)
    (hUhat : Matrix.IsTopLeftSingularBasis (A + H) r Uhat)
    (hH : Matrix.spectralNorm H ≤ (1 / 4 : ℝ) * A.singularValue (r - 1)) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ, Matrix.spectralNorm (U - Uhat * Q) ≤
      Real.sqrt 2 * (Matrix.spectralNorm H / A.singularValue (r - 1)) := by
  set σ := A.singularValue (r - 1)
  have hσ_pos : 0 < σ := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hσr_zero : A.singularValue r = 0 := Matrix.singularValue_eq_zero_of_rank_le hArank.le
  have hdiff : A + H - A = H := add_sub_cancel_left A H
  have hwedin := Matrix.wedin_sinTheta_bound hr hU hUhat (by rw [hσr_zero, hdiff]; linarith)
  rw [hσr_zero, sub_zero, hdiff] at hwedin
  obtain ⟨_, Q, hQ_orth, _, htight, _⟩ := exists_procrustes_alignment hU.1 hUhat.1
  refine ⟨Q, hQ_orth, ?_⟩
  set S := Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ); set t := Matrix.spectralNorm H / σ
  have ht_nn : 0 ≤ t := div_nonneg (Matrix.spectralNorm_nonneg H) hσ_pos.le
  have ht_le : t ≤ 1 / 4 := (div_le_iff₀ hσ_pos).mpr hH
  have h1t_pos : 0 < 1 - t := by linarith
  have hS_le : S ≤ t / (1 - t) := hwedin.trans_eq <| by
    dsimp only [t, σ]; have hne : A.singularValue (r - 1) ≠ 0 := hσ_pos.ne'
    have hsub : A.singularValue (r - 1) - Matrix.spectralNorm H ≠ 0 := by linarith
    field_simp [hne, hsub]
  have hS_sq : S ^ 2 ≤ (t / (1 - t)) ^ 2 :=
    pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hS_le 2
  have hcos_ge : 1 ≤ (1 - t) ^ 2 * (1 + Real.sqrt (1 - S ^ 2)) := by
    have h1_sub_S2 : (1 - 2 * t) / (1 - t) ^ 2 ≤ 1 - S ^ 2 := by
      have h1 : 1 - (t / (1 - t)) ^ 2 = (1 - 2 * t) / (1 - t) ^ 2 := by
        field_simp [h1t_pos.ne']; ring
      linarith
    have hpoly : (2 * t - t ^ 2) ^ 2 ≤ (1 - t) ^ 2 * (1 - 2 * t) := by
      have hid : (1 - t) ^ 2 * (1 - 2 * t) - (2 * t - t ^ 2) ^ 2 =
          (1 - 4 * t) + t ^ 2 * (1 + 2 * t - t ^ 2) := by ring
      nlinarith
    have hsqrt_ge : 2 * t - t ^ 2 ≤ (1 - t) ^ 2 * Real.sqrt (1 - S ^ 2) := by
      have h1S_nn : 0 ≤ 1 - S ^ 2 := le_trans (div_nonneg (by linarith) (sq_nonneg _)) h1_sub_S2
      have hsq_cmp : (2 * t - t ^ 2) ^ 2 ≤ ((1 - t) ^ 2 * Real.sqrt (1 - S ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1S_nn, show ((1 - t) ^ 2) ^ 2 = (1 - t) ^ 4 by ring]
        have hm := mul_le_mul_of_nonneg_left h1_sub_S2 (by positivity : 0 ≤ (1 - t) ^ 4)
        have hsimp : (1 - t) ^ 4 * ((1 - 2 * t) / (1 - t) ^ 2) = (1 - t) ^ 2 * (1 - 2 * t) := by
          field_simp [h1t_pos.ne']
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        (by simpa only [sq] using hsq_cmp)
    linarith [show (1 - t) ^ 2 + (2 * t - t ^ 2) = 1 by ring]
  have hsq_bound : Matrix.spectralNorm (U - Uhat * Q) ^ 2 ≤ (Real.sqrt 2 * t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hmul := mul_le_mul_of_nonneg_left htight (sq_nonneg (1 - t))
    have hS2_mul : (1 - t) ^ 2 * (2 * S ^ 2) ≤ 2 * t ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hS_sq (by positivity : 0 ≤ 2 * (1 - t) ^ 2)
      have hsimp : 2 * (1 - t) ^ 2 * (t / (1 - t)) ^ 2 = 2 * t ^ 2 := by field_simp [h1t_pos.ne']
      linarith
    have hlow := mul_le_mul_of_nonneg_left hcos_ge (sq_nonneg (Matrix.spectralNorm (U - Uhat * Q)))
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg 2) ht_nn)
    (by simpa only [sq] using hsq_bound)

/-- **Procrustes singular-subspace perturbation bound** under low noise-to-signal ratio
($c_0 \le 1/4$). -/
theorem procrustes_perturbation_low_noise {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ} {c₀ : ℝ}
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hZX : IsTruncatedCompactSVD DXhat (X + H_X)) (hZW : IsTruncatedCompactSVD DWhat (W + H_W))
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hlow : HasLowNoiseToSignal X H_X W H_W k ℓ c₀) (hc₀ : c₀ ≤ 1 / 4) :
    (∃ Q_X ∈ Matrix.orthogonalGroup (Fin k) ℝ,
      Matrix.spectralNorm (DX.V - DXhat.V * Q_X) ≤
        Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1))) ∧
    (∃ R_W ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ,
      Matrix.spectralNorm (DW.U - DWhat.U * R_W) ≤
        Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) := by
  obtain ⟨_, hHX, hHW⟩ := hasLowNoiseToSignal_iff.mp hlow
  refine ⟨?_, procrustes_left_singular_low_noise hℓ hDW.rank_eq hDW.isTopLeftSingularBasis_U
    hZW.isTopLeftSingularBasis_U
    (hHW.trans (mul_le_mul_of_nonneg_right hc₀ (W.singularValue_nonneg _)))⟩
  have hXt_rank : Xᵀ.rank = k := by rw [Matrix.rank_transpose]; exact hDX.rank_eq
  have hHXt : Matrix.spectralNorm H_Xᵀ ≤ (1 / 4 : ℝ) * Xᵀ.singularValue (k - 1) := by
    rw [Matrix.spectralNorm_transpose, Matrix.singularValue_transpose]
    exact hHX.trans (mul_le_mul_of_nonneg_right hc₀ (X.singularValue_nonneg _))
  have hZXt : Matrix.IsTopLeftSingularBasis (Xᵀ + H_Xᵀ) k DXhat.V := by
    rw [← Matrix.transpose_add]; exact hZX.isTopLeftSingularBasis_V
  obtain ⟨Q_X, hQX, hbnd⟩ := procrustes_left_singular_low_noise hk hXt_rank
    hDX.isTopLeftSingularBasis_V hZXt hHXt
  rw [Matrix.spectralNorm_transpose, Matrix.singularValue_transpose] at hbnd
  exact ⟨Q_X, hQX, hbnd⟩

/-- Unconditional Procrustes singular-subspace perturbation bound for arbitrary $(H_X, H_W)$. -/
theorem procrustes_perturbation_unconditional {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hZX : IsTruncatedCompactSVD DXhat (X + H_X)) (hZW : IsTruncatedCompactSVD DWhat (W + H_W))
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∃ Q_X ∈ Matrix.orthogonalGroup (Fin k) ℝ,
      Matrix.spectralNorm (DX.V - DXhat.V * Q_X) ≤
        2 * Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1))) ∧
    (∃ R_W ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ,
      Matrix.spectralNorm (DW.U - DWhat.U * R_W) ≤
        2 * Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) := by
  refine ⟨?_, ?_⟩
  · have hXt_rank : Xᵀ.rank = k := by rw [Matrix.rank_transpose]; exact hDX.rank_eq
    have hproj := Matrix.spectralNorm_proj_sub_le_two_mul_div hk hXt_rank
      hDX.isTopLeftSingularBasis_V hZX.isTopLeftSingularBasis_V
    rw [Matrix.transpose_add, add_sub_cancel_left, Matrix.spectralNorm_transpose,
      Matrix.singularValue_transpose] at hproj
    obtain ⟨_, Q_X, hQX, _, _, hbnd⟩ := exists_procrustes_alignment
      hDX.isOrthonormalCols_V hZX.isOrthonormalCols_V
    exact ⟨Q_X, hQX, (hbnd.trans <|
      mul_le_mul_of_nonneg_left hproj (Real.sqrt_nonneg 2)).trans_eq (by ring)⟩
  · have hproj := Matrix.spectralNorm_proj_sub_le_two_mul_div hℓ hDW.rank_eq
      hDW.isTopLeftSingularBasis_U hZW.isTopLeftSingularBasis_U
    rw [add_sub_cancel_left] at hproj
    obtain ⟨_, R_W, hRW, _, _, hbnd⟩ := exists_procrustes_alignment
      hDW.isOrthonormalCols_U hZW.isOrthonormalCols_U
    exact ⟨R_W, hRW, (hbnd.trans <|
      mul_le_mul_of_nonneg_left hproj (Real.sqrt_nonneg 2)).trans_eq (by ring)⟩

end Papers.arxiv_2512_22697
