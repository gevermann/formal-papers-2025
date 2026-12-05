module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Ian P. Roberts, Wonjae Shin,
   "Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow
   Beamforming", arXiv:2512.22828 (v1), https://arxiv.org/abs/2512.22828v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Annihilator
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_22828.MleEstimation

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic

/-!
# Spatial-Smoothing Root-MUSIC and Complexity Comparison (`arXiv:2512.22828v1`, Subsection IV-C)

This module formalizes spatial-smoothing sample covariance rank recovery, noise-subspace
eigendecomposition, Root-MUSIC polynomial root extraction (Subsection IV-C, Eqs. (22)–(24)), and
algorithmic complexity comparisons (Remark 1) from Section IV of Park, Roberts, and Shin
(`arXiv:2512.22828v1`) under standard Lean axioms.

## Main declarations

- **Spatial-smoothing Root-MUSIC (Subsection IV-C)**: `singleSnapshotCov`,
  `rank_singleSnapshotCov_le`, `rank_singleSnapshotCov_eq_one`, `clippedSubvec`,
  `spatialSmoothedCov`, `spatialSmoothedCov_eq_smoothedGram`,
  `spatialSmoothedCov_subspace_recovery`, `exists_spatialSmoothedCov_eigendecomposition`,
  `noiseSubspace_annihilates_dopplerSteerVec_iff`, `paperRootMusicExpr`,
  `paperRootMusicExpr_ne_zero_of_e0_mem_range`, `holomorphicRootMusicPoly`,
  `holomorphicRootMusicPoly_eval_unit_circle`, `exists_root_holomorphicRootMusicPoly`,
  `dopplerFromRoot`, `angleFromRoot`, `dopplerFromRoot_dopplerNode`, `angleFromRoot_dopplerNode`,
  `rootMusic_exact_recovery`.
- **Complexity comparison & witnesses (Remark 1)**: `fftOps`, `rootMusicOps`, `mleOps`,
  `fftOps_le_rootMusicOps`, `rootMusicOps_lt_mleOps`, `fftOps_isBigO_rootMusicOps`,
  `rootMusicOps_isBigO_mleOps_of_grid_growth`, `const_rootMusicOps_isBigO_mleOps_in_K`,
  `not_rootMusicOps_isBigO_mleOps_fixed`, `simLink_complexity_ordering`,
  `paperRootMusicExpr_no_root_witness`, `spatialSmoothedCov_no_root_witness`.

## Source correspondence

- Subsection IV-C, Eqs. (22)–(24): `singleSnapshotCov` through
  `rootMusic_exact_recovery`, plus `paperRootMusicExpr_no_root_witness` and
  `spatialSmoothedCov_no_root_witness`.
- Section IV, Remark 1: `fftOps` through `simLink_complexity_ordering`.

## Formalization Notes

- Subsection IV-C, Eq. (24) (`\label{root-MUSIC_equation}`, `arXiv:2512.22828v1`): the compiled
  preprint writes `g(z) = a(z)^H E_n E_n^H a(z)` with `a(z) = [1, z, ..., z^{M-1}]^T` and calls
  `g(z)` the noise subspace polynomial whose `K` roots nearest the unit circle are extracted.
  Because `a(z)^H` conjugates `z`, `g(z) = ‖E_n^H a(z)‖^2` (`paperRootMusicExpr`) is real-valued
  and non-holomorphic rather than in `ℂ[z]`, vanishing iff `E_n^H a(z) = 0`; whenever
  `e_0 ∈ range E_n` (`1 ≤ M`), `g(z) ≠ 0` for all `z ∈ ℂ`
  (`paperRootMusicExpr_ne_zero_of_e0_mem_range`, `paperRootMusicExpr_no_root_witness`), including
  actual spatially smoothed noisy measurements such as `L = 4, M = 3, K = 2, y = ![0, 0, 1, 1]`
  (`spatialSmoothedCov_no_root_witness`). Replacing `a(z)^H` by `a(z⁻¹)^T` and multiplying by
  `z^{M-1}` gives the holomorphic polynomial `holomorphicRootMusicPoly E_n =
  Matrix.rootMusicPoly M (E_n * E_n^H)` of degree `≤ 2(M - 1)`, agreeing with `z^{M-1} g(z)` on
  `‖z‖ = 1` (`holomorphicRootMusicPoly_eval_unit_circle`), admitting complex roots for `2 ≤ M`,
  `K < M` (`exists_root_holomorphicRootMusicPoly`), and recovering exact angles in the noiseless
  regime (`rootMusic_exact_recovery`).
- Section IV, Remark 1 (`arXiv:2512.22828v1`): the remark lists `\mathcal{O}(L \log L)`,
  `\mathcal{O}(L^3)`, and `\mathcal{O}(N_{\mathrm{grid}}^K (L + K^3))` in ascending order. In
  the regime `L^2 < N_{\mathrm{grid}}^K`, when `L^2 ≤ N_{\mathrm{grid}}(L)^K`, or as `K → ∞`,
  Root-MUSIC is strictly cheaper than MLE (`rootMusicOps_lt_mleOps`,
  `rootMusicOps_isBigO_mleOps_of_grid_growth`, `const_rootMusicOps_isBigO_mleOps_in_K`), whereas
  for fixed `N_{\mathrm{grid}}, K` as `L → ∞`, `L^3 ∉ O(N_{\mathrm{grid}}^K (L + K^3))`
  (`not_rootMusicOps_isBigO_mleOps_fixed`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2512_22828

noncomputable section

/-! ### 1. Spatial-Smoothing Root-MUSIC Estimation (Subsection IV-C, Eqs. 22–24) -/

/-- Unsmoothed single-snapshot outer-product sample covariance `R_y = y y^H ∈ ℂ^{L × L}`. -/
def singleSnapshotCov {L : ℕ} (y : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.replicateCol (Fin 1) y * (Matrix.replicateCol (Fin 1) y)ᴴ

/-- Definitional unfolding of `singleSnapshotCov`. -/
theorem singleSnapshotCov_def {L : ℕ} (y : Fin L → ℂ) :
    singleSnapshotCov y = Matrix.replicateCol (Fin 1) y * (Matrix.replicateCol (Fin 1) y)ᴴ := rfl

/-- The single-snapshot covariance matrix `singleSnapshotCov y` is Hermitian. -/
theorem isHermitian_singleSnapshotCov {L : ℕ} (y : Fin L → ℂ) :
    (singleSnapshotCov y).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _

/-- The single-snapshot covariance matrix `singleSnapshotCov y` is positive semidefinite. -/
theorem posSemidef_singleSnapshotCov {L : ℕ} (y : Fin L → ℂ) :
    (singleSnapshotCov y).PosSemidef := by
  simpa [singleSnapshotCov] using
    Matrix.posSemidef_conjTranspose_mul_self (Matrix.replicateCol (Fin 1) y)ᴴ

/-- The single-snapshot covariance matrix `y y^H` always has rank at most `1`. -/
theorem rank_singleSnapshotCov_le {L : ℕ} (y : Fin L → ℂ) : (singleSnapshotCov y).rank ≤ 1 := by
  rw [singleSnapshotCov_def]
  have h1 := Matrix.rank_mul_le_right
    (Matrix.replicateCol (Fin 1) y) (Matrix.replicateCol (Fin 1) y)ᴴ
  have h2 : ((Matrix.replicateCol (Fin 1) y)ᴴ).rank ≤ 1 := by
    simpa using ((Matrix.replicateCol (Fin 1) y)ᴴ).rank_le_height
  exact h1.trans h2

/-- For any nonzero measurement vector `y ≠ 0`, `singleSnapshotCov y` has exact rank `1`. -/
theorem rank_singleSnapshotCov_eq_one {L : ℕ} {y : Fin L → ℂ} (hy : y ≠ 0) :
    (singleSnapshotCov y).rank = 1 := by
  have hle : (singleSnapshotCov y).rank ≤ 1 := rank_singleSnapshotCov_le y
  have hne : (singleSnapshotCov y).rank ≠ 0 := by
    intro hr0
    have hbot : LinearMap.range (singleSnapshotCov y).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hex : ∃ ℓ₀ : Fin L, y ℓ₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hy (funext hno)
    rcases hex with ⟨ℓ₀, hℓ₀⟩
    have hvec : singleSnapshotCov y *ᵥ Pi.single ℓ₀ 1 = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨Pi.single ℓ₀ 1, rfl⟩)
    have h00 := congr_fun hvec ℓ₀
    have hentry : (singleSnapshotCov y *ᵥ Pi.single ℓ₀ 1) ℓ₀ = y ℓ₀ * star (y ℓ₀) := by
      simp [singleSnapshotCov, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
    rw [hentry] at h00; exact hℓ₀ (star_mul_self_eq_zero.mp (by simpa [mul_comm] using h00))
  omega

/-- Clipped length-`M` measurement subvector `y_{i : i + M - 1}` for snapshot `i`. -/
def clippedSubvec (L M : ℕ) (y : Fin L → ℂ) (i : Fin (L - M + 1)) : Fin M → ℂ :=
  fun m ↦ if h : m.1 + i.1 < L then y ⟨m.1 + i.1, h⟩ else 0

/-- Definitional unfolding of `clippedSubvec`. -/
theorem clippedSubvec_def (L M : ℕ) (y : Fin L → ℂ) (i : Fin (L - M + 1)) :
    clippedSubvec L M y i = fun m ↦ if h : m.1 + i.1 < L then y ⟨m.1 + i.1, h⟩ else 0 := rfl

/-- Entrywise evaluation of `clippedSubvec`. -/
@[simp, grind =]
theorem clippedSubvec_apply (L M : ℕ) (y : Fin L → ℂ) (i : Fin (L - M + 1)) (m : Fin M) :
    clippedSubvec L M y i m = if h : m.1 + i.1 < L then y ⟨m.1 + i.1, h⟩ else 0 := rfl

/-- Entrywise evaluation of `clippedSubvec` when `m + i < L`. -/
theorem clippedSubvec_apply_of_lt {L M : ℕ} (y : Fin L → ℂ) {i : Fin (L - M + 1)}
    {m : Fin M} (h : m.1 + i.1 < L) :
    clippedSubvec L M y i m = y ⟨m.1 + i.1, h⟩ := dite_eq_left h

/-- When `M ≤ L`, `clippedSubvec L M y i m = y ⟨m.1 + i.1, _⟩` for all `i` and `m`. -/
theorem clippedSubvec_apply_of_le {L M : ℕ} (hML : M ≤ L) (y : Fin L → ℂ)
    (i : Fin (L - M + 1)) (m : Fin M) :
    clippedSubvec L M y i m = y ⟨m.1 + i.1, by omega⟩ :=
  clippedSubvec_apply_of_lt y (by omega)

/-- Spatial-smoothing covariance matrix
`R_y = ∑_{i = 0}^{L - M} y_{i : i + M - 1} y_{i : i + M - 1}^H ∈ ℂ^{M × M}`. -/
def spatialSmoothedCov (L M : ℕ) (y : Fin L → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ i : Fin (L - M + 1),
    Matrix.replicateCol (Fin 1) (clippedSubvec L M y i) *
      (Matrix.replicateCol (Fin 1) (clippedSubvec L M y i))ᴴ

/-- Definitional unfolding of `spatialSmoothedCov`. -/
theorem spatialSmoothedCov_def (L M : ℕ) (y : Fin L → ℂ) :
    spatialSmoothedCov L M y =
      ∑ i : Fin (L - M + 1),
        Matrix.replicateCol (Fin 1) (clippedSubvec L M y i) *
          (Matrix.replicateCol (Fin 1) (clippedSubvec L M y i))ᴴ := rfl

/-- Exact identification of `spatialSmoothedCov L M y` with `Matrix.smoothedGram L M y`. -/
theorem spatialSmoothedCov_eq_smoothedGram (L M : ℕ) (y : Fin L → ℂ) :
    spatialSmoothedCov L M y = Matrix.smoothedGram L M y := by
  ext a b; rw [spatialSmoothedCov_def, Matrix.smoothedGram_def, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.mul_apply, Matrix.hankelTrajectory_apply]

/-- The spatial-smoothing covariance matrix `spatialSmoothedCov L M y` is Hermitian. -/
theorem isHermitian_spatialSmoothedCov (L M : ℕ) (y : Fin L → ℂ) :
    (spatialSmoothedCov L M y).IsHermitian := by
  rw [spatialSmoothedCov_eq_smoothedGram]; exact Matrix.isHermitian_smoothedGram L M y

/-- The spatial-smoothing covariance matrix `spatialSmoothedCov L M y` is positive semidefinite. -/
theorem posSemidef_spatialSmoothedCov (L M : ℕ) (y : Fin L → ℂ) :
    (spatialSmoothedCov L M y).PosSemidef := by
  rw [spatialSmoothedCov_eq_smoothedGram]; exact Matrix.posSemidef_smoothedGram L M y

/-- Exact spatial-smoothing rank, signal-subspace range, and noise-kernel recovery. -/
theorem spatialSmoothedCov_subspace_recovery (p : SatelliteLink) {M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ p.L) (hKM : K ≤ M) (hK_snap : K ≤ p.L - M + 1)
    {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {s : Fin K → ℂ} (hs : ∀ k, s k ≠ 0) {y : Fin p.L → ℂ}
    (hy : y = (dopplerSteerMatrix p p.L θ).mulVec s) :
    (spatialSmoothedCov p.L M y).rank = K ∧
      LinearMap.range (spatialSmoothedCov p.L M y).mulVecLin =
        LinearMap.range (dopplerSteerMatrix p M θ).mulVecLin ∧
      ∀ u : Fin M → ℂ,
        spatialSmoothedCov p.L M y *ᵥ u = 0 ↔ (dopplerSteerMatrix p M θ)ᴴ *ᵥ u = 0 := by
  have hz := dopplerNode_comp_injective p hθ_fov hθ_inj hnyq
  rw [spatialSmoothedCov_eq_smoothedGram, hy, dopplerSteerMatrix_def, dopplerSteerMatrix_def]
  exact ⟨Matrix.rank_smoothedGram_eq hM hML hKM hK_snap hz hs,
    Matrix.range_smoothedGram_eq hM hML hKM hK_snap hz hs,
    Matrix.smoothedGram_mulVec_eq_zero_iff hM hML hKM hK_snap hz hs⟩

/-- Spectral eigendecomposition `R_y = E_s Λ_s E_s^H + E_n Λ_n E_n^H` of `spatialSmoothedCov`
into orthonormal signal-subspace and noise-subspace frames `E_s` and `E_n`. -/
theorem exists_spatialSmoothedCov_eigendecomposition (p : SatelliteLink) {M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ p.L) (hKM : K ≤ M) (hK_snap : K ≤ p.L - M + 1)
    {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {s : Fin K → ℂ} (hs : ∀ k, s k ≠ 0) {y : Fin p.L → ℂ}
    (hy : y = (dopplerSteerMatrix p p.L θ).mulVec s) :
    ∃ (E_s : Matrix (Fin M) (Fin K) ℂ) (Λ_s : Fin K → ℝ)
      (E_n : Matrix (Fin M) (Fin (M - K)) ℂ) (Λ_n : Fin (M - K) → ℝ),
      E_sᴴ * E_s = 1 ∧ E_nᴴ * E_n = 1 ∧ E_sᴴ * E_n = 0 ∧
      spatialSmoothedCov p.L M y =
        E_s * Matrix.diagonal (Complex.ofReal ∘ Λ_s) * E_sᴴ +
          E_n * Matrix.diagonal (Complex.ofReal ∘ Λ_n) * E_nᴴ ∧
      LinearMap.range E_s.mulVecLin =
        LinearMap.range (dopplerSteerMatrix p M θ).mulVecLin ∧
      LinearMap.range E_n.mulVecLin =
        LinearMap.ker (spatialSmoothedCov p.L M y).mulVecLin ∧
      (∀ k, Λ_s k ≠ 0) ∧ Λ_n = 0 := by
  have hsub := spatialSmoothedCov_subspace_recovery p hM hML hKM hK_snap hθ_fov hθ_inj hnyq hs hy
  obtain ⟨E_s, Λ_s, E_n, Λ_n, hEs, hEn, hEsn, hspec, hrange_s, hrange_n, hΛs, hΛn⟩ :=
    Matrix.exists_subspace_eigendecomposition (spatialSmoothedCov p.L M y)
      (isHermitian_spatialSmoothedCov p.L M y) hsub.1
  exact ⟨E_s, Λ_s, E_n, Λ_n, hEs, hEn, hEsn, hspec, hrange_s.trans hsub.2.1, hrange_n, hΛs, hΛn⟩

private lemma range_toEuclideanLin_eq_orthogonal_of_range_eq_ker_conjTranspose
    {M K N_n : ℕ} {A : Matrix (Fin M) (Fin K) ℂ} {E_n : Matrix (Fin M) (Fin N_n) ℂ}
    (hEn : LinearMap.range E_n.mulVecLin = LinearMap.ker Aᴴ.mulVecLin) :
    LinearMap.range (Matrix.toEuclideanLin E_n) =
      (LinearMap.range (Matrix.toEuclideanLin A))ᗮ := by
  ext u
  have hmem_En :
      u ∈ LinearMap.range (Matrix.toEuclideanLin E_n) ↔ u.ofLp ∈ LinearMap.range E_n.mulVecLin :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.ofLp, by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨WithLp.toLp 2 x, by
        apply WithLp.ofLp_injective; simpa [Matrix.toLpLin_apply] using hx⟩⟩
  have hmem_orth :
      u ∈ (LinearMap.range (Matrix.toEuclideanLin A))ᗮ ↔
        u.ofLp ∈ LinearMap.ker Aᴴ.mulVecLin := by
    rw [Submodule.mem_orthogonal]; refine ⟨fun hu ↦ ?_, fun hu y hy ↦ ?_⟩
    · rw [LinearMap.mem_ker]; change Aᴴ *ᵥ u.ofLp = 0; ext k
      have hk := hu (Matrix.toEuclideanLin A (WithLp.toLp 2 (Pi.single k 1)))
        ⟨WithLp.toLp 2 (Pi.single k 1), rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp] at hk
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
    · rcases hy with ⟨x, rfl⟩
      rw [LinearMap.mem_ker] at hu; change Aᴴ *ᵥ u.ofLp = 0 at hu
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
      have hdot : star x.ofLp ⬝ᵥ (Aᴴ *ᵥ u.ofLp) = 0 := by rw [hu, dotProduct_zero]
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul, Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm] at hdot ⊢
      rwa [Finset.sum_comm]
  rw [hmem_En, hmem_orth, hEn]

/-- Vandermonde annihilator characterization for the noise subspace (`K + 1 ≤ M`). -/
theorem noiseSubspace_annihilates_vandermondeVec_iff (p : SatelliteLink) {M K N_n : ℕ}
    (hKM : K + 1 ≤ M) {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta)
    (hθ_inj : Function.Injective θ) (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {E_n : Matrix (Fin M) (Fin N_n) ℂ}
    (hEn : LinearMap.range E_n.mulVecLin = LinearMap.ker (dopplerSteerMatrix p M θ)ᴴ.mulVecLin)
    (z : ℂ) :
    E_nᴴ *ᵥ Matrix.vandermondeVec M z = 0 ↔ ∃ k : Fin K, z = dopplerNode p (θ k) :=
  PaperLib.Matrix.noiseSubspace_conjTranspose_mulVec_vandermondeVec_eq_zero_iff hKM
    (dopplerNode_comp_injective p hθ_fov hθ_inj hnyq)
    (range_toEuclideanLin_eq_orthogonal_of_range_eq_ker_conjTranspose hEn) z

/-- Noise-subspace orthogonality `E_n^H f_M(θ_cand) = 0` holds for `θ_cand ∈ fov p.beta` iff
`θ_cand = θ k` for some `k : Fin K` (when `K + 1 ≤ M`). -/
theorem noiseSubspace_annihilates_dopplerSteerVec_iff (p : SatelliteLink) {M K N_n : ℕ}
    (hKM : K + 1 ≤ M) {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta)
    (hθ_inj : Function.Injective θ) (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {E_n : Matrix (Fin M) (Fin N_n) ℂ}
    (hEn : LinearMap.range E_n.mulVecLin = LinearMap.ker (dopplerSteerMatrix p M θ)ᴴ.mulVecLin)
    {θ_cand : ℝ} (hθ_cand : θ_cand ∈ fov p.beta) :
    E_nᴴ *ᵥ dopplerSteerVec p M θ_cand = 0 ↔ ∃ k : Fin K, θ_cand = θ k := by
  rw [dopplerSteerVec_def,
    noiseSubspace_annihilates_vandermondeVec_iff p hKM hθ_fov hθ_inj hnyq hEn]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, dopplerNode_injOn_fov p hnyq hθ_cand (hθ_fov k) hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, congrArg (dopplerNode p) hk⟩⟩

/-- Non-holomorphic conjugate-transpose quadratic expression `g(z) = a(z)^H E_n E_n^H a(z)` on
`ℂ`. -/
def paperRootMusicExpr {M N_n : ℕ} (E_n : Matrix (Fin M) (Fin N_n) ℂ) (z : ℂ) : ℂ :=
  star (Matrix.vandermondeVec M z) ⬝ᵥ ((E_n * E_nᴴ) *ᵥ Matrix.vandermondeVec M z)

/-- Definitional unfolding of `paperRootMusicExpr`. -/
theorem paperRootMusicExpr_def {M N_n : ℕ} (E_n : Matrix (Fin M) (Fin N_n) ℂ) (z : ℂ) :
    paperRootMusicExpr E_n z =
      star (Matrix.vandermondeVec M z) ⬝ᵥ ((E_n * E_nᴴ) *ᵥ Matrix.vandermondeVec M z) := rfl

/-- `paperRootMusicExpr E_n z` equals `∑ j, ‖(E_n^H a(z))_j‖²`. -/
theorem paperRootMusicExpr_eq_normSq {M N_n : ℕ} (E_n : Matrix (Fin M) (Fin N_n) ℂ) (z : ℂ) :
    paperRootMusicExpr E_n z =
      ∑ j : Fin N_n, (‖(E_nᴴ *ᵥ Matrix.vandermondeVec M z) j‖ ^ 2 : ℂ) := by
  let v := Matrix.vandermondeVec M z
  have hstar : star (E_nᴴ *ᵥ v) = star v ᵥ* E_n := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec E_nᴴ v
  have hdot : paperRootMusicExpr E_n z = star (E_nᴴ *ᵥ v) ⬝ᵥ (E_nᴴ *ᵥ v) := by
    rw [paperRootMusicExpr_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
  rw [hdot, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [RCLike.star_def] using RCLike.conj_mul ((E_nᴴ *ᵥ v) j)

/-- `paperRootMusicExpr E_n z = 0` if and only if `E_n^H a(z) = 0`. -/
theorem paperRootMusicExpr_eq_zero_iff {M N_n : ℕ} (E_n : Matrix (Fin M) (Fin N_n) ℂ) (z : ℂ) :
    paperRootMusicExpr E_n z = 0 ↔ E_nᴴ *ᵥ Matrix.vandermondeVec M z = 0 := by
  rw [paperRootMusicExpr_eq_normSq]; refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : ∑ j : Fin N_n, ‖(E_nᴴ *ᵥ Matrix.vandermondeVec M z) j‖ ^ 2 = 0 := by
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using congrArg Complex.re h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hre
  ext j; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hre j (Finset.mem_univ j)))

/-- General rootlessness of `paperRootMusicExpr`: whenever `1 ≤ M` and
`e_0 ∈ range E_n.mulVecLin`, `paperRootMusicExpr E_n z ≠ 0` for every `z : ℂ`. -/
theorem paperRootMusicExpr_ne_zero_of_e0_mem_range {M N_n : ℕ} (hM : 1 ≤ M)
    (E_n : Matrix (Fin M) (Fin N_n) ℂ)
    (he0 : Pi.single (⟨0, hM⟩ : Fin M) (1 : ℂ) ∈ LinearMap.range E_n.mulVecLin) (z : ℂ) :
    paperRootMusicExpr E_n z ≠ 0 := by
  intro hz; rw [paperRootMusicExpr_eq_zero_iff] at hz
  rcases he0 with ⟨u, hu⟩; rw [Matrix.mulVecLin_apply] at hu
  have hdot : star (Pi.single (⟨0, hM⟩ : Fin M) (1 : ℂ)) ⬝ᵥ Matrix.vandermondeVec M z = 0 :=
    calc star (Pi.single (⟨0, hM⟩ : Fin M) (1 : ℂ)) ⬝ᵥ Matrix.vandermondeVec M z
        = star (E_n *ᵥ u) ⬝ᵥ Matrix.vandermondeVec M z := by rw [hu]
      _ = (star u ᵥ* E_nᴴ) ⬝ᵥ Matrix.vandermondeVec M z := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (E_nᴴ *ᵥ Matrix.vandermondeVec M z) :=
          (Matrix.dotProduct_mulVec (star u) E_nᴴ _).symm
      _ = 0 := by rw [hz, dotProduct_zero]
  have h1 : star (Pi.single (⟨0, hM⟩ : Fin M) (1 : ℂ)) ⬝ᵥ Matrix.vandermondeVec M z = 1 := by
    simp [dotProduct, Matrix.vandermondeVec_apply, Pi.single_apply]
  exact one_ne_zero (h1.symm.trans hdot)

/-- Holomorphic root-MUSIC polynomial
`P(z) = z^{M - 1} a(z⁻¹)^T E_n E_n^H a(z) = Matrix.rootMusicPoly M (E_n * E_n^H) ∈ ℂ[z]`. -/
def holomorphicRootMusicPoly {M N_n : ℕ} (E_n : Matrix (Fin M) (Fin N_n) ℂ) : Polynomial ℂ :=
  PaperLib.Matrix.rootMusicPoly M (E_n * E_nᴴ)

/-- Definitional unfolding of `holomorphicRootMusicPoly`. -/
theorem holomorphicRootMusicPoly_def {M N_n : ℕ} (E_n : Matrix (Fin M) (Fin N_n) ℂ) :
    holomorphicRootMusicPoly E_n = PaperLib.Matrix.rootMusicPoly M (E_n * E_nᴴ) := rfl

/-- On `‖z‖ = 1`, `(holomorphicRootMusicPoly E_n).eval z = z^{M - 1} * paperRootMusicExpr E_n z`. -/
theorem holomorphicRootMusicPoly_eval_unit_circle {M N_n : ℕ}
    (E_n : Matrix (Fin M) (Fin N_n) ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (holomorphicRootMusicPoly E_n).eval z = z ^ (M - 1) * paperRootMusicExpr E_n z :=
  PaperLib.Matrix.eval_rootMusicPoly_of_norm_eq_one (E_n * E_nᴴ) hz

/-- For any isometric `M × (M - K)` noise frame `E_n` (`E_n^H E_n = 1`) with `2 ≤ M` and
`K < M`, `holomorphicRootMusicPoly E_n` admits at least one complex root. -/
theorem exists_root_holomorphicRootMusicPoly {M K : ℕ} (hM : 2 ≤ M) (hKM : K < M)
    {E_n : Matrix (Fin M) (Fin (M - K)) ℂ} (hEn : E_nᴴ * E_n = 1) :
    ∃ z : ℂ, (holomorphicRootMusicPoly E_n).IsRoot z :=
  PaperLib.Matrix.exists_root_rootMusicPoly_proj hM hKM hEn

/-- Doppler frequency estimate `f̂_D = (f_s / (2π)) arg(z)` extracted from a complex root `z`. -/
def dopplerFromRoot (p : SatelliteLink) (z : ℂ) : ℝ := (p.f_s / (2 * Real.pi)) * Complex.arg z

/-- Definitional unfolding of `dopplerFromRoot`. -/
theorem dopplerFromRoot_def (p : SatelliteLink) (z : ℂ) :
    dopplerFromRoot p z = (p.f_s / (2 * Real.pi)) * Complex.arg z := rfl

/-- Off-boresight angle estimate `θ̂ = angleFromDoppler p (dopplerFromRoot p z)` from root `z`. -/
def angleFromRoot (p : SatelliteLink) (z : ℂ) : ℝ := angleFromDoppler p (dopplerFromRoot p z)

/-- Definitional unfolding of `angleFromRoot`. -/
theorem angleFromRoot_def (p : SatelliteLink) (z : ℂ) :
    angleFromRoot p z = angleFromDoppler p (dopplerFromRoot p z) := rfl

/-- Under Nyquist sampling `2 α cos β < f_s`,
`dopplerFromRoot p (dopplerNode p θ) = dopplerFreq p θ` for every `θ ∈ fov p.beta`. -/
theorem dopplerFromRoot_dopplerNode (p : SatelliteLink) {θ : ℝ} (hθ : θ ∈ fov p.beta)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    dopplerFromRoot p (dopplerNode p θ) = dopplerFreq p θ := by
  let x : ℝ := 2 * Real.pi * (dopplerFreq p θ / p.f_s)
  have hnode : dopplerNode p θ = Complex.exp (x * Complex.I) := by
    rw [dopplerNode_def]; congr 1; push_cast [x]; ring
  have habs_x : |x| < Real.pi := by
    have h2 : 2 * |dopplerFreq p θ| < p.f_s := by linarith [abs_dopplerFreq_le p hθ]
    have hdiv : |dopplerFreq p θ| / p.f_s < 1 / 2 :=
      (div_lt_div_iff₀ p.f_s_pos zero_lt_two).mpr (by linarith)
    calc |x| = 2 * Real.pi * (|dopplerFreq p θ| / p.f_s) := by
          dsimp [x]; rw [abs_mul, abs_mul, abs_div, abs_of_pos zero_lt_two,
            abs_of_pos Real.pi_pos, abs_of_pos p.f_s_pos]
      _ < 2 * Real.pi * (1 / 2) := by gcongr
      _ = Real.pi := by ring
  have harg : Complex.arg (dopplerNode p θ) = x := by
    rw [abs_lt] at habs_x; rw [hnode, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨habs_x.1, by linarith⟩
  rw [dopplerFromRoot_def, harg]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; have hfs_ne : p.f_s ≠ 0 := p.f_s_pos.ne'
  dsimp [x]; field_simp

/-- Under Nyquist sampling `2 α cos β < f_s`, `angleFromRoot p (dopplerNode p θ) = θ` for every
`θ ∈ fov p.beta`. -/
theorem angleFromRoot_dopplerNode (p : SatelliteLink) {θ : ℝ} (hθ : θ ∈ fov p.beta)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    angleFromRoot p (dopplerNode p θ) = θ := by
  rw [angleFromRoot_def, dopplerFromRoot_dopplerNode p hθ hnyq, angleFromDoppler_dopplerFreq p hθ]

/-- Exact unit-circle root characterization and angle recovery for spatial-smoothing Root-MUSIC in
the noiseless regime (`K + 1 ≤ M ≤ p.L`, `K ≤ p.L - M + 1`, `2 α cos β < f_s`, `∀ k, s k ≠ 0`). -/
theorem rootMusic_exact_recovery (p : SatelliteLink) {M K : ℕ}
    (hML : M ≤ p.L) (hKM : K + 1 ≤ M) (hK_snap : K ≤ p.L - M + 1)
    {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {s : Fin K → ℂ} (hs : ∀ k, s k ≠ 0) {y : Fin p.L → ℂ}
    (hy : y = (dopplerSteerMatrix p p.L θ).mulVec s)
    {E_n : Matrix (Fin M) (Fin (M - K)) ℂ}
    (hEn : LinearMap.range E_n.mulVecLin =
      LinearMap.ker (spatialSmoothedCov p.L M y).mulVecLin) :
    (∀ z : ℂ,
      (‖z‖ = 1 ∧ (holomorphicRootMusicPoly E_n).IsRoot z) ↔
        ∃ k : Fin K, z = dopplerNode p (θ k)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → (holomorphicRootMusicPoly E_n).IsRoot z →
      ∃ k : Fin K, angleFromRoot p z = θ k) := by
  have hsub := spatialSmoothedCov_subspace_recovery p (by omega) hML (by omega) hK_snap
    hθ_fov hθ_inj hnyq hs hy
  have hker : LinearMap.ker (spatialSmoothedCov p.L M y).mulVecLin =
      LinearMap.ker (dopplerSteerMatrix p M θ)ᴴ.mulVecLin := by ext u; exact hsub.2.2 u
  have hEn_ker := hEn.trans hker
  have hiff : ∀ z : ℂ,
      (‖z‖ = 1 ∧ (holomorphicRootMusicPoly E_n).IsRoot z) ↔
        ∃ k : Fin K, z = dopplerNode p (θ k) := by
    intro z; refine ⟨fun ⟨hz_norm, hroot⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
      rw [Polynomial.IsRoot, holomorphicRootMusicPoly_eval_unit_circle E_n hz_norm,
        mul_eq_zero] at hroot
      exact (noiseSubspace_annihilates_vandermondeVec_iff p hKM hθ_fov hθ_inj hnyq hEn_ker z).mp
        ((paperRootMusicExpr_eq_zero_iff E_n z).mp (hroot.resolve_left (pow_ne_zero _ hz_ne)))
    · subst hk; refine ⟨norm_dopplerNode p (θ k), ?_⟩
      rw [Polynomial.IsRoot,
        holomorphicRootMusicPoly_eval_unit_circle E_n (norm_dopplerNode p (θ k)),
        mul_eq_zero, paperRootMusicExpr_eq_zero_iff]
      exact Or.inr ((noiseSubspace_annihilates_vandermondeVec_iff p hKM hθ_fov hθ_inj hnyq
        hEn_ker _).mpr ⟨k, rfl⟩)
  refine ⟨hiff, fun z hz_norm hroot ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (hiff z).mp ⟨hz_norm, hroot⟩
  exact ⟨k, angleFromRoot_dopplerNode p (hθ_fov k) hnyq⟩

/-! ### 2. Algorithm Complexity Comparison (Remark 1) & Errata Witnesses -/

/-- Operation-count model `L log L` for FFT-based estimation. -/
def fftOps (L : ℕ) : ℝ := (L : ℝ) * Real.log (L : ℝ)

/-- Definitional unfolding of `fftOps`. -/
theorem fftOps_def (L : ℕ) : fftOps L = (L : ℝ) * Real.log (L : ℝ) := rfl

/-- Operation-count model `L³` for spatial-smoothing Root-MUSIC estimation. -/
def rootMusicOps (L : ℕ) : ℝ := (L : ℝ) ^ 3

/-- Definitional unfolding of `rootMusicOps`. -/
theorem rootMusicOps_def (L : ℕ) : rootMusicOps L = (L : ℝ) ^ 3 := rfl

/-- Operation-count model `N_grid^K (L + K³)` for grid-search maximum likelihood estimation. -/
def mleOps (N_grid L K : ℕ) : ℝ := (N_grid : ℝ) ^ K * ((L : ℝ) + (K : ℝ) ^ 3)

/-- Definitional unfolding of `mleOps`. -/
theorem mleOps_def (N_grid L K : ℕ) :
    mleOps N_grid L K = (N_grid : ℝ) ^ K * ((L : ℝ) + (K : ℝ) ^ 3) := rfl

/-- Nonnegativity of `fftOps L` for all `L : ℕ`. -/
theorem fftOps_nonneg (L : ℕ) : 0 ≤ fftOps L := by
  rw [fftOps_def]; rcases eq_or_ne L 0 with rfl | hL
  · simp
  · exact mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))

/-- Nonnegativity of `rootMusicOps L` for all `L : ℕ`. -/
theorem rootMusicOps_nonneg (L : ℕ) : 0 ≤ rootMusicOps L := by rw [rootMusicOps_def]; positivity

/-- Nonnegativity of `mleOps N_grid L K` for all `N_grid L K : ℕ`. -/
theorem mleOps_nonneg (N_grid L K : ℕ) : 0 ≤ mleOps N_grid L K := by rw [mleOps_def]; positivity

/-- Non-asymptotic comparison `fftOps L ≤ rootMusicOps L` for all `1 ≤ L`. -/
theorem fftOps_le_rootMusicOps {L : ℕ} (hL : 1 ≤ L) : fftOps L ≤ rootMusicOps L := by
  rw [fftOps_def, rootMusicOps_def]
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog : Real.log (L : ℝ) ≤ (L : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hsq : Real.log (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Non-asymptotic comparison `rootMusicOps L < mleOps N_grid L K` when `1 ≤ L`, `L² < N_grid^K`. -/
theorem rootMusicOps_lt_mleOps {N_grid L K : ℕ} (hL : 1 ≤ L) (hgrid : L ^ 2 < N_grid ^ K) :
    rootMusicOps L < mleOps N_grid L K := by
  rw [rootMusicOps_def, mleOps_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hgrid_real : (L : ℝ) ^ 2 < (N_grid : ℝ) ^ K := by exact_mod_cast hgrid
  have h1 : (L : ℝ) ^ 3 < (N_grid : ℝ) ^ K * (L : ℝ) := by
    calc (L : ℝ) ^ 3 = (L : ℝ) ^ 2 * (L : ℝ) := by ring
      _ < (N_grid : ℝ) ^ K * (L : ℝ) := mul_lt_mul_of_pos_right hgrid_real hL_pos
  nlinarith [mul_le_mul_of_nonneg_left
    (by linarith [show (0 : ℝ) ≤ (K : ℝ) ^ 3 by positivity] : (L : ℝ) ≤ (L : ℝ) + (K : ℝ) ^ 3)
    (by positivity : (0 : ℝ) ≤ (N_grid : ℝ) ^ K)]

/-- Asymptotic Big-O comparison `fftOps =O[Filter.atTop] rootMusicOps` as `L → ∞`. -/
theorem fftOps_isBigO_rootMusicOps : fftOps =O[Filter.atTop] rootMusicOps := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (fftOps_nonneg L), Real.norm_of_nonneg (rootMusicOps_nonneg L), one_mul]
  exact fftOps_le_rootMusicOps hL

/-- Asymptotic Big-O comparison `rootMusicOps =O[Filter.atTop] (fun L ↦ mleOps (N_grid L) L K)`
whenever `L² ≤ N_grid(L)^K` eventually as `L → ∞`. -/
theorem rootMusicOps_isBigO_mleOps_of_grid_growth (N_grid : ℕ → ℕ) (K : ℕ)
    (hgrid : ∀ᶠ L in Filter.atTop, L ^ 2 ≤ (N_grid L) ^ K) :
    rootMusicOps =O[Filter.atTop] (fun L ↦ mleOps (N_grid L) L K) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [hgrid, Filter.eventually_ge_atTop 1] with L hL_grid _
  rw [Real.norm_of_nonneg (rootMusicOps_nonneg L), Real.norm_of_nonneg (mleOps_nonneg _ _ _),
    one_mul, rootMusicOps_def, mleOps_def]
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hgrid_real : (L : ℝ) ^ 2 ≤ (N_grid L : ℝ) ^ K := by exact_mod_cast hL_grid
  calc (L : ℝ) ^ 3 = (L : ℝ) ^ 2 * (L : ℝ) := by ring
    _ ≤ (N_grid L : ℝ) ^ K * (L : ℝ) := mul_le_mul_of_nonneg_right hgrid_real hL_nonneg
    _ ≤ (N_grid L : ℝ) ^ K * ((L : ℝ) + (K : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ (K : ℝ) ^ 3 by positivity])
          (by positivity)

/-- Exponential scaling in `K`: for fixed `1 ≤ N_grid` and `L`, `(fun _ ↦ rootMusicOps L)` is
`O(mleOps N_grid L K)` as `K → ∞`. -/
theorem const_rootMusicOps_isBigO_mleOps_in_K {N_grid L : ℕ} (hN : 1 ≤ N_grid) :
    (fun _ : ℕ ↦ rootMusicOps L) =O[Filter.atTop] (fun K ↦ mleOps N_grid L K) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨(L : ℝ) ^ 3, Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (rootMusicOps_nonneg L), Real.norm_of_nonneg (mleOps_nonneg _ _ _),
    rootMusicOps_def, mleOps_def]
  have hN_ge : (1 : ℝ) ≤ (N_grid : ℝ) ^ K := by exact_mod_cast Nat.one_le_pow K N_grid hN
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := by exact_mod_cast Nat.one_le_pow 3 K hK
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hK_ge : (1 : ℝ) ≤ (L : ℝ) + (K : ℝ) ^ 3 := by linarith
  have hprod : (1 : ℝ) ≤ (N_grid : ℝ) ^ K * ((L : ℝ) + (K : ℝ) ^ 3) := by nlinarith
  nlinarith [show (0 : ℝ) ≤ (L : ℝ) ^ 3 by positivity]

/-- Under univariate asymptotics `L → ∞` with fixed `N_grid` and `K`, `rootMusicOps L = L³` grows
faster than `mleOps N_grid L K = N_grid^K (L + K³)`. -/
theorem not_rootMusicOps_isBigO_mleOps_fixed (N_grid K : ℕ) :
    ¬ (rootMusicOps =O[Filter.atTop] (fun L ↦ mleOps N_grid L K)) := by
  rw [Asymptotics.isBigO_iff]; rintro ⟨c, hc⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hc
  let C : ℝ := (N_grid : ℝ) ^ K * (1 + (K : ℝ) ^ 3)
  let M : ℕ := max L₀ (max 1 (Nat.ceil (c * C) + 1))
  have hM_bound := hL₀ M (le_max_left _ _)
  rw [Real.norm_of_nonneg (rootMusicOps_nonneg M), Real.norm_of_nonneg (mleOps_nonneg _ _ _),
    rootMusicOps_def, mleOps_def] at hM_bound
  have hc_nonneg : 0 ≤ c := by
    have h1 := hL₀ (max L₀ 1) (le_max_left _ _)
    rw [Real.norm_of_nonneg (rootMusicOps_nonneg _),
      Real.norm_of_nonneg (mleOps_nonneg _ _ _)] at h1
    by_contra hlt; push Not at hlt
    have hm1 : (1 : ℝ) ≤ (max L₀ 1 : ℕ) := by exact_mod_cast le_max_right L₀ 1
    have hlhs : 0 < rootMusicOps (max L₀ 1) := by rw [rootMusicOps_def]; positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg hlt.le (mleOps_nonneg N_grid (max L₀ 1) K)]
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hmle_le : mleOps N_grid M K ≤ (M : ℝ) * C := by
    rw [mleOps_def]
    calc (N_grid : ℝ) ^ K * ((M : ℝ) + (K : ℝ) ^ 3)
        ≤ (N_grid : ℝ) ^ K * ((M : ℝ) * (1 + (K : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 3 by positivity])
            (by positivity)
      _ = (M : ℝ) * C := by dsimp [C]; ring
  have hM3 : (M : ℝ) ^ 3 ≤ (M : ℝ) * (c * C) := by nlinarith [mleOps_def N_grid M K]
  have hM2 : (M : ℝ) ^ 2 ≤ c * C := by nlinarith
  have hM_le : (M : ℝ) ≤ c * C := by nlinarith
  have hceil_real : (Nat.ceil (c * C) : ℝ) + 1 ≤ (M : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right L₀ _)
  linarith [Nat.le_ceil (c * C)]

/-- Verification of `fftOps L < rootMusicOps L < mleOps N_grid L K` on `simLink` (`L = 64`). -/
theorem simLink_complexity_ordering :
    fftOps simLink.L < rootMusicOps simLink.L ∧
      rootMusicOps simLink.L < mleOps 180 simLink.L 2 := by
  rw [simLink_L]
  refine ⟨?_, rootMusicOps_lt_mleOps (by omega) (by norm_num)⟩
  rw [fftOps_def, rootMusicOps_def]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))
  norm_num at hlog ⊢; nlinarith

/-- Concrete `2 × 1` orthonormal noise-subspace witness: for `M = 2, K = 1` and
`E_n = replicateCol (Fin 1) ![1, 0]`, `E_n^H E_n = 1` and `paperRootMusicExpr E_n z ≠ 0` for all
`z : ℂ` while `holomorphicRootMusicPoly E_n` has a complex root. -/
theorem paperRootMusicExpr_no_root_witness :
    let E_n : Matrix (Fin 2) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) ![1, 0]
    E_nᴴ * E_n = 1 ∧ (∀ z : ℂ, paperRootMusicExpr E_n z ≠ 0) ∧
      ∃ z : ℂ, (holomorphicRootMusicPoly E_n).IsRoot z := by
  intro E_n
  have hEn : E_nᴴ * E_n = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [E_n, Matrix.mul_apply, Fin.sum_univ_two]
  have he0 : Pi.single (⟨0, by omega⟩ : Fin 2) (1 : ℂ) ∈ LinearMap.range E_n.mulVecLin := by
    refine ⟨![1], ?_⟩; ext m; fin_cases m <;> simp [E_n, Matrix.mulVec, dotProduct]
  exact ⟨hEn, paperRootMusicExpr_ne_zero_of_e0_mem_range (by omega : 1 ≤ 2) E_n he0,
    exists_root_holomorphicRootMusicPoly (by omega : 2 ≤ 2) (by omega : 1 < 2) hEn⟩

/-- End-to-end spatial-smoothing covariance witness: for `L = 4, M = 3, K = 2` and noisy received
vector `y = ![0, 0, 1, 1]`, the spatially smoothed covariance `R_y = spatialSmoothedCov 4 3 y` has
exact rank `2` with `1`-dimensional noise kernel spanned by the orthonormal frame
`E_n = replicateCol (Fin 1) ![1, 0, 0]`, for which `paperRootMusicExpr E_n` has zero roots in `ℂ`
while `holomorphicRootMusicPoly E_n` admits a complex root. -/
theorem spatialSmoothedCov_no_root_witness :
    let y : Fin 4 → ℂ := ![0, 0, 1, 1]
    let R_y : Matrix (Fin 3) (Fin 3) ℂ := spatialSmoothedCov 4 3 y
    let E_n : Matrix (Fin 3) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) ![1, 0, 0]
    R_y.rank = 2 ∧
      E_nᴴ * E_n = 1 ∧
      LinearMap.range E_n.mulVecLin = LinearMap.ker R_y.mulVecLin ∧
      (∀ z : ℂ, paperRootMusicExpr E_n z ≠ 0) ∧
      ∃ z : ℂ, (holomorphicRootMusicPoly E_n).IsRoot z := by
  intro y R_y E_n
  have hRy_mul : ∀ u : Fin 3 → ℂ, R_y *ᵥ u = ![0, u 1 + u 2, u 2 + 2 * u 2 - u 2 + u 1] := by
    intro u; ext m
    fin_cases m <;>
      simp [R_y, spatialSmoothedCov_def, clippedSubvec_apply, y, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three];
      ring
  have hRy_ker : ∀ u : Fin 3 → ℂ, R_y *ᵥ u = 0 ↔ u 1 = 0 ∧ u 2 = 0 := by
    intro u
    rw [hRy_mul u]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have h1 : u 1 + u 2 = 0 := by simpa using congr_fun h 1
      have h2 : u 2 + 2 * u 2 - u 2 + u 1 = 0 := by simpa using congr_fun h 2
      exact ⟨by linear_combination 2 * h1 - h2, by linear_combination h2 - h1⟩
    · ext m; fin_cases m <;> simp [h1, h2]
  have hrange_En : LinearMap.range E_n.mulVecLin = LinearMap.ker R_y.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hRy_ker]
      simp [E_n, Matrix.mulVec, dotProduct]
    · intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hRy_ker] at hu
      refine ⟨![u 0], ?_⟩
      ext m; fin_cases m <;> simp [E_n, Matrix.mulVec, dotProduct, hu.1, hu.2]
  have hEn_orth : E_nᴴ * E_n = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [E_n, Matrix.mul_apply, Fin.sum_univ_three]
  have hEn_inj : Function.Injective E_n.mulVecLin := by
    intro a b hab
    have h0 := congr_fun hab 0
    ext i; fin_cases i
    simpa [E_n, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
  have hker_dim : Module.finrank ℂ (LinearMap.ker R_y.mulVecLin) = 1 := by
    rw [← hrange_En, LinearMap.finrank_range_of_inj hEn_inj, Module.finrank_fin_fun]
  have hrk : R_y.rank = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker R_y.mulVecLin
    rw [Module.finrank_fin_fun, hker_dim] at hrn
    change Module.finrank ℂ (LinearMap.range R_y.mulVecLin) = 2
    omega
  have he0 : Pi.single (⟨0, by omega⟩ : Fin 3) (1 : ℂ) ∈ LinearMap.range E_n.mulVecLin := by
    refine ⟨![1], ?_⟩; ext m; fin_cases m <;> simp [E_n, Matrix.mulVec, dotProduct]
  exact ⟨hrk, hEn_orth, hrange_En,
    paperRootMusicExpr_ne_zero_of_e0_mem_range (by omega : 1 ≤ 3) E_n he0,
    exists_root_holomorphicRootMusicPoly (by omega : 2 ≤ 3) (by omega : 2 < 3) hEn_orth⟩

end

end Papers.arxiv_2512_22828

end
