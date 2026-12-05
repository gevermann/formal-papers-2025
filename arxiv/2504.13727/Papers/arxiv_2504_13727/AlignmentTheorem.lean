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
public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_13727.LinearDynamics
public import Papers.arxiv_2504_13727.LowRankSuppression

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Alignment Theorem for Low-Dimensional Dynamics (`arXiv:2504.13727`)

Formalization of Section 3.4 and Appendix D of Yue Wan and Robert Rosenbaum,
*High-dimensional dynamics in low-dimensional networks* (`arXiv:2504.13727`).

## Main declarations

* **Covariance and singular-value bridge**:
  `isHermitian_inv_mul_transpose_self`, `isHermitian_smul_inv_mul_transpose`,
  `eigenvalues₀_inv_mul_transpose_self_eq_sq_singularValues`,
  `eigenvalues₀_inv_mul_transpose_self`,
  `singularValues_one_sub_add_ge_of_lt_sub_rank`,
  `singularValues_one_sub_add_le_of_rank_le`,
  `tendsto_last_singularValue_of_isLowDimCovarianceSeq`.
* **Alignment theorem and EP criterion**:
  `alignmentSingular_of_tendsto_last_singularValue_subseq`,
  `alignmentSingular_of_tendsto_last_singularValue`,
  `claimLDD_singular_overlap_of_isLowDimCovarianceSeq`,
  `claimLDD_highDimCovarianceSeq_of_singularValues_overlap`,
  `singularValues_colV_transpose_mul_colU_of_isEP`,
  `highDimCovarianceSeq_of_isEP`.
* **Orthogonal projection and right singular-vector steady-state identities**:
  `orthProj_one_sub_mulVec_eq`, `colV_transpose_mulVec_steadyState`.

## Source correspondence

* Section 3.4 & Appendix D:
  `tendsto_last_singularValue_of_isLowDimCovarianceSeq`,
  `alignmentSingular_of_tendsto_last_singularValue_subseq`,
  `alignmentSingular_of_tendsto_last_singularValue`,
  `claimLDD_singular_overlap_of_isLowDimCovarianceSeq`,
  `claimLDD_highDimCovarianceSeq_of_singularValues_overlap`,
  `singularValues_colV_transpose_mul_colU_of_isEP`,
  `highDimCovarianceSeq_of_isEP`,
  `orthProj_one_sub_mulVec_eq`, `colV_transpose_mulVec_steadyState`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_13727

/-! ### 1. Covariance and Singular-Value Bridge -/

section CovarianceSingularBridge

/-- For any square real matrix `A`, `A⁻¹ * (A⁻¹)ᵀ` is Hermitian. -/
theorem isHermitian_inv_mul_transpose_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (A⁻¹ * (A⁻¹)ᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_conjTranspose_self A⁻¹

/-- For any real scalar `v` and square real matrix `A`, `v • (A⁻¹ * (A⁻¹)ᵀ)` is Hermitian. -/
theorem isHermitian_smul_inv_mul_transpose {N : ℕ} (v : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (v • (A⁻¹ * (A⁻¹)ᵀ)).IsHermitian :=
  (isHermitian_inv_mul_transpose_self A).smul (IsSelfAdjoint.all v)

/-- The `k`-th sorted eigenvalue of `A⁻¹ * (A⁻¹)ᵀ` equals the square of the `k`-th singular value
of `A⁻¹`. -/
theorem eigenvalues₀_inv_mul_transpose_self_eq_sq_singularValues {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    (isHermitian_inv_mul_transpose_self A).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm k) =
      ((A⁻¹).toEuclideanLin.singularValues k) ^ 2 := by
  let B := A⁻¹
  let k₀ : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm k
  have hk_lt : (k : ℕ) < Fintype.card (Fin N) := by rw [Fintype.card_fin]; exact k.isLt
  have hlin : (B * Bᵀ).toEuclideanLin =
      B.toEuclideanLin ∘ₗ LinearMap.adjoint B.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial B,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint B,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (B * Bᴴ), map_mul,
      ContinuousLinearMap.toLinearMap_mul, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  have heig : (isHermitian_inv_mul_transpose_self A).eigenvalues₀ k₀ =
      B.toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvalues finrank_euclideanSpace k₀ := by
    simp only [Matrix.IsHermitian.eigenvalues₀]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hlin _ _ _) k₀
  rw [heig]
  exact (LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    B.toEuclideanLin finrank_euclideanSpace hk_lt).symm

/-- For an invertible square real matrix `A`, the `k`-th sorted eigenvalue of `A⁻¹ * (A⁻¹)ᵀ`
equals `((A.toEuclideanLin.singularValues (N - 1 - k))⁻¹) ^ 2`. -/
theorem eigenvalues₀_inv_mul_transpose_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A) (k : Fin N) :
    (isHermitian_inv_mul_transpose_self A).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm k) =
      ((A.toEuclideanLin.singularValues (N - 1 - (k : ℕ)))⁻¹) ^ 2 := by
  rw [eigenvalues₀_inv_mul_transpose_self_eq_sq_singularValues,
    Matrix.singularValues_inv_apply hA k, Fin.val_rev,
    show N - ((k : ℕ) + 1) = N - 1 - (k : ℕ) by omega]

section PerturbationBounds

open scoped Matrix.Norms.L2Operator

private lemma finrank_ker_and_orth_of_isCompactSVD {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) :
    N - r ≤ Module.finrank ℝ (LinearMap.ker W₀.toEuclideanLin) ∧
      Module.finrank ℝ (LinearMap.ker W₀.toEuclideanLin)ᗮ ≤ r := by
  have hW₀ : W₀ = D.eval := ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.2
  have hrange : LinearMap.range W₀.toEuclideanLin ≤ LinearMap.range D.U.toEuclideanLin := by
    rintro y ⟨x, rfl⟩
    rw [hW₀, CompactSVD.eval_def, Matrix.mul_assoc]
    have hmul : (D.U * (Matrix.diagonal D.s * D.Vᵀ)).toEuclideanLin x =
        D.U.toEuclideanLin ((Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin x) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul]; exact ⟨_, rfl⟩
  have hrank : Module.finrank ℝ (LinearMap.range W₀.toEuclideanLin) ≤ r :=
    (Submodule.finrank_mono hrange).trans
      ((LinearMap.finrank_range_le D.U.toEuclideanLin).trans_eq finrank_euclideanSpace_fin)
  have hrk := W₀.toEuclideanLin.finrank_range_add_finrank_ker
  have horth := (LinearMap.ker W₀.toEuclideanLin).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hrk horth
  exact ⟨by omega, by omega⟩

private lemma toEuclideanCLM_one_sub_add_apply {N : ℕ}
    {W₀ W₁ : Matrix (Fin N) (Fin N) ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : W₀.toEuclideanLin x = 0) :
    toEuclideanCLM (𝕜 := ℝ) (1 - (W₀ + W₁)) x = x - W₁.toEuclideanLin x := by
  rw [toEuclideanCLM_apply, map_sub, LinearMap.sub_apply,
    ← toEuclideanCLM_apply (1 : Matrix (Fin N) (Fin N) ℝ), map_one, one_apply_eq_self,
    map_add, LinearMap.add_apply, hx, zero_add]

/-- Lower bound on bulk singular values of `1 - (W₀ + W₁)`: when `W₀` has a rank-`r` compact
SVD, every singular value of `1 - (W₀ + W₁)` at index `m < N - r` is at least `1 - ‖W₁‖`. -/
theorem singularValues_one_sub_add_ge_of_lt_sub_rank {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {m : ℕ} (hm : m < N - r) :
    1 - ‖W₁‖ ≤ (1 - (W₀ + W₁)).toEuclideanLin.singularValues m := by
  let K := LinearMap.ker W₀.toEuclideanLin
  have hrank : (m : Cardinal) < Module.rank ℝ K := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast lt_of_lt_of_le hm (finrank_ker_and_orth_of_isCompactSVD hD).1
  let T := toEuclideanCLM (𝕜 := ℝ) (1 - (W₀ + W₁))
  have hcoercive : ∀ x ∈ K, (1 - ‖W₁‖) * ‖x‖ ≤ ‖T x‖ := by
    intro x hx
    have hW₁x : ‖W₁.toEuclideanLin x‖ ≤ ‖W₁‖ * ‖x‖ := by
      rw [← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM W₁]
      exact (toEuclideanCLM (𝕜 := ℝ) W₁).le_opNorm x
    have htri : ‖x‖ ≤ ‖x - W₁.toEuclideanLin x‖ + ‖W₁.toEuclideanLin x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - W₁.toEuclideanLin x) (W₁.toEuclideanLin x)
    dsimp only [T]
    rw [toEuclideanCLM_one_sub_add_apply hx]
    linarith [sub_mul 1 ‖W₁‖ ‖x‖]
  have hsv := T.le_singularValue_of_lt_rank hrank hcoercive
  have heq := T.singularValue_eq_linearMap_singularValues m
  rw [coe_toEuclideanCLM_eq_toEuclideanLin] at heq
  rwa [heq] at hsv

/-- Upper bound on tail singular values of `1 - (W₀ + W₁)`: when `W₀` has a rank-`r` compact
SVD, every singular value of `1 - (W₀ + W₁)` at index `m ≥ r` is at most `1 + ‖W₁‖`. -/
theorem singularValues_one_sub_add_le_of_rank_le {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {m : ℕ} (hm : r ≤ m) :
    (1 - (W₀ + W₁)).toEuclideanLin.singularValues m ≤ 1 + ‖W₁‖ := by
  let K := LinearMap.ker W₀.toEuclideanLin
  have hdim : Module.rank ℝ Kᗮ ≤ m := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (finrank_ker_and_orth_of_isCompactSVD hD).2.trans hm
  let T := toEuclideanCLM (𝕜 := ℝ) (1 - (W₀ + W₁))
  have hle := T.singularValue_le_nnnorm_comp_orthogonal hdim
  have hnorm : ‖T ∘L (Kᗮ)ᗮ.subtypeL‖ ≤ 1 + ‖W₁‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hxK : (x : EuclideanSpace ℝ (Fin N)) ∈ K := by
      simpa only [K, Submodule.orthogonal_orthogonal] using x.2
    have hW₁x : ‖W₁.toEuclideanLin (x : EuclideanSpace ℝ (Fin N))‖ ≤ ‖W₁‖ * ‖x‖ := by
      rw [← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM W₁]
      exact (toEuclideanCLM (𝕜 := ℝ) W₁).le_opNorm (x : EuclideanSpace ℝ (Fin N))
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    dsimp only [T]
    rw [toEuclideanCLM_one_sub_add_apply hxK]
    calc ‖(x : EuclideanSpace ℝ (Fin N)) - W₁.toEuclideanLin x‖
        ≤ ‖(x : EuclideanSpace ℝ (Fin N))‖ + ‖W₁.toEuclideanLin x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖W₁‖ * ‖x‖ := by gcongr; rfl
      _ = (1 + ‖W₁‖) * ‖x‖ := by ring
  have heq := T.singularValue_eq_linearMap_singularValues m
  rw [coe_toEuclideanCLM_eq_toEuclideanLin] at heq
  rw [← heq]
  exact (NNReal.coe_le_coe.2 hle).trans hnorm

/-- **Covariance-to-singular-value bridge**: if `W N = (D N).eval + W₁ N` with rank-`r` compact
SVD `(D N).IsCompactSVD (D N).eval`, `‖W₁ N‖ ≤ ρ`, `IsUnit (1 - W N)`, `0 < v N` eventually, and
`v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)` has low-dimensional covariance (`IsLowDimCovarianceSeq`),
then the smallest singular value of `1 - W N` vanishes as `N → ∞`. -/
theorem tendsto_last_singularValue_of_isLowDimCovarianceSeq {r : ℕ} {ρ : ℝ}
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (v : ℕ → ℝ) (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hunit : ∀ᶠ N in atTop, IsUnit (1 - W N))
    (hv : ∀ᶠ N in atTop, 0 < v N)
    {hC : ∀ N, (v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)).IsHermitian}
    (hlow : IsLowDimCovarianceSeq hC) :
    Tendsto (fun N ↦ (1 - W N).toEuclideanLin.singularValues (N - 1)) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ ρ := by obtain ⟨N, hN⟩ := hW₁.exists; exact (norm_nonneg (W₁ N)).trans hN
  rcases hlow with ⟨r', hr'1, hr'N, _, hratio⟩
  have hlim_ratio := hratio 0 r' (by omega) le_rfl
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hsv_pos : ∀ {N : ℕ}, IsUnit (1 - W N) → ∀ {m : ℕ}, m < N →
      0 < (1 - W N).toEuclideanLin.singularValues m := by
    intro N hNu m hm
    refine (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).1
      (fun x y hxy ↦ ?_) m (by rw [finrank_euclideanSpace_fin]; exact hm)
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hNu
    have hmul := congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 - W N)⁻¹ *ᵥ z.ofLp) hxy
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact WithLp.ofLp_injective 2 hmul
  have hsq_lim : Tendsto
      (fun N ↦ ((1 + ρ)⁻¹) ^ 2 * ((1 - W N).toEuclideanLin.singularValues (N - 1)) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_ratio
    filter_upwards [hW, hD, hW₁, hunit, hv, hr'N, eventually_ge_atTop (r + r' + 1)]
      with N hWN hDN hW₁N huN hvN hNr' hNbig
    have h0N : 0 < N := by omega
    rw [dite_eq_left_of_eq_true (eq_true ⟨hNr', h0N⟩)]
    have hsmul_r' : (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨r', hNr'⟩) =
        v N * (((1 - W N).toEuclideanLin.singularValues (N - 1 - r'))⁻¹) ^ 2 := by
      have hsm := Matrix.eigenvalues₀_smul_of_nonneg (isHermitian_inv_mul_transpose_self (1 - W N))
        hvN.le (Fin.cast (Fintype.card_fin N).symm ⟨r', hNr'⟩)
      rw [eigenvalues₀_inv_mul_transpose_self huN ⟨r', hNr'⟩] at hsm
      exact hsm
    have hsmul_0 : (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩) =
        v N * (((1 - W N).toEuclideanLin.singularValues (N - 1))⁻¹) ^ 2 := by
      have hsm := Matrix.eigenvalues₀_smul_of_nonneg (isHermitian_inv_mul_transpose_self (1 - W N))
        hvN.le (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩)
      rw [eigenvalues₀_inv_mul_transpose_self huN ⟨0, h0N⟩, Fin.val_mk, Nat.sub_zero] at hsm
      exact hsm
    have hm_pos := hsv_pos huN (by omega : N - 1 - r' < N)
    have hlast_pos := hsv_pos huN (by omega : N - 1 < N)
    have hm_le : (1 - W N).toEuclideanLin.singularValues (N - 1 - r') ≤ 1 + ρ := by
      rw [hWN]
      exact (singularValues_one_sub_add_le_of_rank_le hDN (W₁ N) (by omega)).trans (by linarith)
    have hinv_sq : ((1 + ρ)⁻¹) ^ 2 ≤
        (((1 - W N).toEuclideanLin.singularValues (N - 1 - r'))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hm_pos hm_le) 2
    rw [hsmul_r', hsmul_0]
    have heq : ((1 + ρ)⁻¹) ^ 2 * ((1 - W N).toEuclideanLin.singularValues (N - 1)) ^ 2 =
        (v N * ((1 + ρ)⁻¹) ^ 2) /
          (v N * (((1 - W N).toEuclideanLin.singularValues (N - 1))⁻¹) ^ 2) := by
      field_simp [hvN.ne', hlast_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sq hvN.le) (by positivity)
  have hsq0 : Tendsto (fun N ↦ ((1 - W N).toEuclideanLin.singularValues (N - 1)) ^ 2)
      atTop (𝓝 0) := by
    have hmul := hsq_lim.const_mul ((1 + ρ) ^ 2)
    rw [mul_zero] at hmul
    exact hmul.congr fun N ↦ by field_simp [h1ρ_pos.ne']
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq ((1 - W N).toEuclideanLin.singularValues_nonneg _)

end PerturbationBounds

end CovarianceSingularBridge

/-! ### 2. Complexification, Resolvent Analyticity, and Woodbury Helpers -/

section AlignmentHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_map_ofReal_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.map Complex.ofReal‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (x j).re
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (x j).im
  let fC := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A.map Complex.ofReal)
  let fR := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hx_sq : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u, v, Real.norm_eq_abs, sq_abs]; ring
  have hAx_sq : ‖fC x‖ ^ 2 = ‖fR u‖ ^ 2 + ‖fR v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (fC x i).re = fR u i := by
      change ((A.map Complex.ofReal *ᵥ x.ofLp) i).re = (A *ᵥ u.ofLp) i
      simp [Matrix.mulVec, dotProduct, u]
    have him : (fC x i).im = fR v i := by
      change ((A.map Complex.ofReal *ᵥ x.ofLp) i).im = (A *ᵥ v.ofLp) i
      simp [Matrix.mulVec, dotProduct, v]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hu : ‖fR u‖ ≤ ‖A‖ * ‖u‖ := by
    simpa only [fR, ← Matrix.l2_opNorm_def] using fR.le_opNorm u
  have hv : ‖fR v‖ ≤ ‖A‖ * ‖v‖ := by
    simpa only [fR, ← Matrix.l2_opNorm_def] using fR.le_opNorm v
  have hsq : ‖fC x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    calc ‖fC x‖ ^ 2 = ‖fR u‖ ^ 2 + ‖fR v‖ ^ 2 := hAx_sq
      _ ≤ (‖A‖ * ‖u‖) ^ 2 + (‖A‖ * ‖v‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      _ = (‖A‖ * ‖x‖) ^ 2 := by simp only [mul_pow, hx_sq]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma l2_opNorm_le_l2_opNorm_map_ofReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ ‖A.map Complex.ofReal‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let xC : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ (x j : ℂ)
  let fC := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A.map Complex.ofReal)
  let fR := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hx_norm : ‖xC‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [xC]
  have hAx_norm : ‖fC xC‖ = ‖fR x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : fC xC i = ((fR x i : ℝ) : ℂ) := by
      change (A.map Complex.ofReal *ᵥ xC.ofLp) i = (((A *ᵥ x.ofLp) i : ℝ) : ℂ)
      simp [Matrix.mulVec, dotProduct, xC]
    rw [hi]; simp
  rw [← hx_norm, ← hAx_norm]
  simpa only [fC, ← Matrix.l2_opNorm_def] using fC.le_opNorm xC

private lemma l2_opNorm_le_one_of_isOrthonormalCols {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) : ‖U‖ ≤ 1 := by
  have hmul : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isOrthonormalCols_iff.1 hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma isUnit_and_norm_inv_one_sub_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    {b : ℝ} (hb : b < 1) (hX : ‖X‖ ≤ b) :
    IsUnit (1 - X) ∧ ‖(1 - X)⁻¹‖ ≤ (1 - b)⁻¹ := by
  have hu : IsUnit (1 - X) := ⟨Units.oneSub X (lt_of_le_of_lt hX hb), rfl⟩
  have hmul : (1 - X) * (1 - X)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have heq : (1 - X)⁻¹ = 1 + X * (1 - X)⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul] at hmul
    exact eq_add_of_sub_eq hmul
  have hle : ‖(1 - X)⁻¹‖ ≤ 1 + ‖X‖ * ‖(1 - X)⁻¹‖ := by
    calc ‖(1 - X)⁻¹‖ = ‖(1 : Matrix (Fin N) (Fin N) ℂ) + X * (1 - X)⁻¹‖ := by rw [← heq]
      _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖X * (1 - X)⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖X‖ * ‖(1 - X)⁻¹‖ := add_le_add Matrix.l2_opNorm_one_le (Matrix.l2_opNorm_mul _ _)
  have hmul_le : ‖(1 - X)⁻¹‖ * (1 - b) ≤ 1 := by nlinarith [norm_nonneg (1 - X)⁻¹]
  have hpos : 0 < 1 - b := sub_pos.2 hb
  exact ⟨hu, by simpa only [one_mul] using (le_mul_inv_iff₀ hpos).2 hmul_le⟩

private lemma differentiableOn_finset_prod {n : ℕ} {f : Fin n → ℂ → ℂ} {s : Set ℂ}
    (hf : ∀ i : Fin n, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun z ↦ ∏ i : Fin n, f i z) s := by
  suffices h : ∀ t : Finset (Fin n), DifferentiableOn ℂ (fun z ↦ ∏ i ∈ t, f i z) s from
    h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simpa only [Finset.prod_insert hi] using (hf i).fun_mul ih

private lemma differentiableOn_matrix_det {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {s : Set ℂ}
    (hM : ∀ i j : Fin n, DifferentiableOn ℂ (fun z ↦ M z i j) s) :
    DifferentiableOn ℂ (fun z ↦ (M z).det) s := by
  have hsum : DifferentiableOn ℂ
      (fun z ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M z (σ i) i) s :=
    DifferentiableOn.fun_sum fun σ _ ↦
      (differentiableOn_const _).mul (differentiableOn_finset_prod fun i ↦ hM (σ i) i)
  exact hsum.congr fun z _ ↦ by simp [Matrix.det_apply']

private lemma differentiableOn_matrix_inv {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {s : Set ℂ}
    (hM : ∀ i j : Fin n, DifferentiableOn ℂ (fun z ↦ M z i j) s)
    (hunit : ∀ z ∈ s, IsUnit (M z)) :
    ∀ i j : Fin n, DifferentiableOn ℂ (fun z ↦ (M z)⁻¹ i j) s := by
  intro i j
  have hdet := differentiableOn_matrix_det hM
  have hadj : DifferentiableOn ℂ (fun z ↦ (M z).adjugate i j) s := by
    have hupd : DifferentiableOn ℂ
        (fun z ↦ ((M z).updateRow j (Pi.single i (1 : ℂ))).det) s := by
      refine differentiableOn_matrix_det fun a b ↦ ?_
      by_cases haj : a = j
      · subst haj; simp [Matrix.updateRow_self]
      · simpa [Matrix.updateRow_apply, haj] using hM a b
    exact hupd.congr fun z _ ↦ Matrix.adjugate_apply (M z) i j
  have hinv_eq : Set.EqOn (fun z ↦ (M z)⁻¹ i j)
      (fun z ↦ (M z).det⁻¹ * (M z).adjugate i j) s := fun z _ ↦ by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ((hdet.inv fun z hz ↦ ?_).mul hadj).congr hinv_eq
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (hunit z hz)).ne_zero

private lemma l2_opNorm_le_card_mul_entry_bound {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hX : ∀ i j : Fin r, ‖X i j‖ ≤ C) :
    ‖X‖ ≤ (r : ℝ) * C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X x‖ ^ 2 ≤
      ((r : ℝ) * C * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin r,
        ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X x) i‖ ^ 2 ≤
          C ^ 2 * (r : ℝ) * ‖x‖ ^ 2 := by
      intro i
      have hle : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X x) i‖ ≤
          C * ∑ j : Fin r, ‖x j‖ := by
        change ‖(X *ᵥ x.ofLp) i‖ ≤ C * ∑ j : Fin r, ‖x j‖
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hX i j) (norm_nonneg _)
      have hcs : (∑ j : Fin r, ‖x j‖) ^ 2 ≤ (r : ℝ) * ∑ j : Fin r, ‖x j‖ ^ 2 := by
        simpa [Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun j ↦ ‖x j‖)
      calc ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X x) i‖ ^ 2
          ≤ (C * ∑ j : Fin r, ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = C ^ 2 * (∑ j : Fin r, ‖x j‖) ^ 2 := by ring
        _ ≤ C ^ 2 * ((r : ℝ) * ∑ j : Fin r, ‖x j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
        _ = C ^ 2 * (r : ℝ) * ‖x‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]; ring
    calc ∑ i : Fin r, ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X x) i‖ ^ 2
        ≤ ∑ _i : Fin r, (C ^ 2 * (r : ℝ) * ‖x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((r : ℝ) * C * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma norm_adjugate_entry_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    {C : ℝ} (hA : ∀ i j : Fin r, ‖A i j‖ ≤ C) (i j : Fin r) :
    ‖A.adjugate i j‖ ≤ (Nat.factorial r : ℝ) * (max C 1) ^ r := by
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hperm : ∀ σ : Equiv.Perm (Fin r),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : Fin r, (A.updateRow j (Pi.single i (1 : ℂ))) (σ k) k‖ ≤ (max C 1) ^ r := by
    intro σ
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hsign, one_mul, norm_prod]
    have hfac : ∀ k : Fin r, ‖(A.updateRow j (Pi.single i (1 : ℂ))) (σ k) k‖ ≤ max C 1 := by
      intro k
      by_cases hkj : σ k = j
      · rw [hkj, Matrix.updateRow_self]
        by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.single_eq_of_ne hki, le_trans zero_le_one (le_max_right C 1)]
      · rw [Matrix.updateRow_apply, ite_eq_right hkj]
        exact (hA (σ k) k).trans (le_max_left C 1)
    calc ∏ k : Fin r, ‖(A.updateRow j (Pi.single i (1 : ℂ))) (σ k) k‖
        ≤ ∏ _k : Fin r, max C 1 := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hfac k
      _ = (max C 1) ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ σ : Equiv.Perm (Fin r),
        ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin r, (A.updateRow j (Pi.single i (1 : ℂ))) (σ k) k‖
      ≤ ∑ _σ : Equiv.Perm (Fin r), (max C 1) ^ r := Finset.sum_le_sum fun σ _ ↦ hperm σ
    _ = (Nat.factorial r : ℝ) * (max C 1) ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma isUnit_one_sub_smul_of_hasSpectralStabilityMargin {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ} (hd : HasSpectralStabilityMargin W d)
    {z : ℂ} (hz_norm : 2 / 3 < ‖z‖) (hz_dist : ‖z - 1‖ < d / 3) :
    IsUnit (1 - z • W.map Complex.ofReal) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hchar : Polynomial.aeval (z⁻¹) W.charpoly = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    ext i
    have hi := congrFun hmv i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
      Pi.zero_apply, Complex.coe_algebraMap]
    have hmul : z⁻¹ * (v i - z * (W.map Complex.ofReal *ᵥ v) i) = 0 := by rw [hi, mul_zero]
    rwa [mul_sub, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul] at hmul
  have hre : (z⁻¹).re ≤ 1 - d := hd.2 (z⁻¹) hchar
  have hgap : 1 - (z⁻¹).re ≤ ‖z - 1‖ / ‖z‖ := by
    have h1 : 1 - (z⁻¹).re = (1 - z⁻¹).re := by simp
    have h2 : 1 - z⁻¹ = (z - 1) / z := by field_simp [hz0]
    rw [h1]
    exact (Complex.re_le_norm _).trans_eq (by rw [h2, norm_div])
  have hlt : ‖z - 1‖ / ‖z‖ < d / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [hd.1, norm_nonneg (z - 1)]
  linarith [hd.1]

private lemma prod_singularValues_eq_abs_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    ∏ i : Fin r, A.toEuclideanLin.singularValues i = |A.det| := by
  have h1 := LinearMap.normDet_eq_prod_singularValues A.toEuclideanLin
  rw [LinearMap.normDet_eq_abs_det, LinearMap.det_toLpLin, finrank_euclideanSpace_fin] at h1
  rw [Fin.prod_univ_eq_prod_range, ← h1]

private lemma pow_last_singularValue_le_abs_det {r : ℕ} (hr : 1 ≤ r)
    (P : Matrix (Fin r) (Fin r) ℝ) :
    (P.toEuclideanLin.singularValues (r - 1)) ^ r ≤ |P.det| := by
  rw [← prod_singularValues_eq_abs_det P]
  have hpow : (P.toEuclideanLin.singularValues (r - 1)) ^ r =
      ∏ _i : Fin r, P.toEuclideanLin.singularValues (r - 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ LinearMap.singularValues_nonneg _ _)
    fun i _ ↦ P.toEuclideanLin.singularValues_antitone (by omega)

private lemma woodbury_split_ofReal {N r : ℕ} (D : CompactSVD N N r)
    {W W₁ : Matrix (Fin N) (Fin N) ℝ} (hW : W = D.eval + W₁)
    (hs : ∀ k : Fin r, (D.s k : ℝ) ≠ 0) (z : ℂ) :
    let UC := D.U.map Complex.ofReal
    let VC := D.V.map Complex.ofReal
    let W₁C := W₁.map Complex.ofReal
    let sC : Fin r → ℂ := fun k ↦ (D.s k : ℂ)
    1 - z • W.map Complex.ofReal = (1 - z • W₁C) + (-UC) * Matrix.diagonal sC * (z • VCᵀ) ∧
      IsUnit (Matrix.diagonal sC) ∧
      (Matrix.diagonal sC)⁻¹ + (z • VCᵀ) * (1 - z • W₁C)⁻¹ * (-UC) =
        Matrix.diagonal (fun k ↦ (sC k)⁻¹) - z • (VCᵀ * (1 - z • W₁C)⁻¹ * UC) := by
  intro UC VC W₁C sC
  let ofC := Complex.ofRealHom
  have hW_map : W.map Complex.ofReal = UC * Matrix.diagonal sC * VCᵀ + W₁C := by
    change W.map ofC = (D.U.map ofC) * Matrix.diagonal sC * (D.V.map ofC)ᵀ + W₁.map ofC
    rw [hW, Matrix.map_add ofC (map_add ofC), CompactSVD.eval_def, Matrix.map_mul,
      Matrix.map_mul, Matrix.diagonal_map (map_zero ofC), Matrix.transpose_map]
    rfl
  have hsplit : 1 - z • W.map Complex.ofReal =
      (1 - z • W₁C) + (-UC) * Matrix.diagonal sC * (z • VCᵀ) := by
    rw [hW_map, smul_add]
    simp only [Matrix.neg_mul, Matrix.mul_smul, smul_neg, sub_eq_add_neg]
    abel
  have hs_ne : ∀ k : Fin r, sC k ≠ 0 := fun k ↦ Complex.ofReal_ne_zero.2 (hs k)
  have hu_diag : IsUnit (Matrix.diagonal sC) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun k _ ↦ hs_ne k
  have hinv_diag : (Matrix.diagonal sC)⁻¹ = Matrix.diagonal (fun k ↦ (sC k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hs_ne i)]
    · simp [hij]
  have hcap : (Matrix.diagonal sC)⁻¹ + (z • VCᵀ) * (1 - z • W₁C)⁻¹ * (-UC) =
      Matrix.diagonal (fun k ↦ (sC k)⁻¹) - z • (VCᵀ * (1 - z • W₁C)⁻¹ * UC) := by
    rw [hinv_diag, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← sub_eq_add_neg]
  exact ⟨hsplit, hu_diag, hcap⟩

private noncomputable def alignmentRadius (ρ : ℝ) : ℝ :=
  if ρ = 0 then 2 else (1 + ρ⁻¹) / 2

private lemma alignmentRadius_props {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    1 < alignmentRadius ρ ∧ alignmentRadius ρ * ρ < 1 := by
  by_cases hρz : ρ = 0
  · simp [alignmentRadius, hρz]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have h1inv : 1 < ρ⁻¹ := (one_lt_inv₀ hρpos).2 hρ1
    refine ⟨?_, ?_⟩
    · simp only [alignmentRadius, hρz, ↓reduceIte]; linarith
    · simp only [alignmentRadius, hρz, ↓reduceIte]
      calc (1 + ρ⁻¹) / 2 * ρ = (ρ + 1) / 2 := by field_simp [hρpos.ne']
        _ < 1 := by linarith

private noncomputable def alignmentCap {r : ℕ} (D : (N : ℕ) → CompactSVD N N r)
    (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (N : ℕ) (z : ℂ) : Fin r → Fin r → ℂ :=
  fun i j ↦ (Matrix.diagonal (fun k ↦ ((D N).s k : ℂ)⁻¹) -
    z • (((D N).V.map Complex.ofReal)ᵀ * (1 - z • (W₁ N).map Complex.ofReal)⁻¹ *
      ((D N).U.map Complex.ofReal))) i j

private lemma alignment_case_det_ne_zero {r : ℕ}
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {R ρ d C0 : ℝ} (hRρ : R * ρ < 1) (hd0 : 0 < d)
    {φ ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hψ_top : Tendsto (φ ∘ ψ) atTop atTop)
    (hW : ∀ n, W (φ n) = (D (φ n)).eval + W₁ (φ n))
    (hs_ne : ∀ n (k : Fin r), (D (φ n)).s k ≠ 0)
    (hd : ∀ n, HasSpectralStabilityMargin (W (φ n)) d)
    (hsmall : Tendsto (fun n ↦ (1 - W (φ n)).toEuclideanLin.singularValues (φ n - 1)) atTop (𝓝 0))
    (hres_inv : ∀ n, IsUnit (1 - (1 : ℂ) • (W₁ (φ n)).map Complex.ofReal) ∧
      ‖(1 - (1 : ℂ) • (W₁ (φ n)).map Complex.ofReal)⁻¹‖ ≤ (1 - R * ρ)⁻¹)
    (hU_norm : ∀ n, ‖(D (φ n)).U.map Complex.ofReal‖ ≤ 1)
    (hV_norm : ∀ n, ‖((D (φ n)).V.map Complex.ofReal)ᵀ‖ ≤ 1)
    (hM1_entry : ∀ n (i j : Fin r), ‖alignmentCap D W₁ (φ n) 1 i j‖ ≤ C0)
    {g1 : ℂ} (hg1 : g1 ≠ 0)
    (hg1_conv : Tendsto (fun n ↦ (Matrix.of (alignmentCap D W₁ (φ (ψ n)) 1)).det) atTop (𝓝 g1)) :
    False := by
  have hRρ_pos : 0 < 1 - R * ρ := sub_pos.2 hRρ
  have hdet_lb : ∀ᶠ n in atTop,
      ‖g1‖ / 2 ≤ ‖(Matrix.of (alignmentCap D W₁ (φ (ψ n)) 1)).det‖ :=
    hg1_conv.norm.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.2 hg1)))
  let K0 : ℝ := (r : ℝ) * ((‖g1‖ / 2)⁻¹ * ((Nat.factorial r : ℝ) * (max C0 1) ^ r))
  let K1 : ℝ := (1 - R * ρ)⁻¹ + (1 - R * ρ)⁻¹ * 1 * K0 * 1 * (1 - R * ρ)⁻¹
  have hK1_pos : 0 < K1 := by positivity
  have hbound : ∀ᶠ n in atTop,
      K1⁻¹ ≤ (1 - W (φ (ψ n))).toEuclideanLin.singularValues (φ (ψ n) - 1) := by
    filter_upwards [hdet_lb, hψ_top (eventually_ge_atTop 1)] with n hdet_n hN1n
    have hN1 : 1 ≤ φ (ψ n) := hN1n
    let Mn := Matrix.of (alignmentCap D W₁ (φ (ψ n)) 1)
    have hMn_inv_norm : ‖Mn⁻¹‖ ≤ K0 :=
      l2_opNorm_le_card_mul_entry_bound _ (by positivity) fun i j ↦ by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
          norm_mul, norm_inv]
        have hg_half : 0 < ‖g1‖ / 2 := half_pos (norm_pos_iff.2 hg1)
        exact mul_le_mul (inv_anti₀ hg_half hdet_n)
          (norm_adjugate_entry_le Mn (hM1_entry (ψ n)) i j)
          (norm_nonneg _) (inv_nonneg.2 hg_half.le)
    obtain ⟨hsplit, hu_diag, hcap⟩ :=
      woodbury_split_ofReal (D (φ (ψ n))) (hW (ψ n)) (hs_ne (ψ n)) (1 : ℂ)
    have huW : IsUnit (1 - (1 : ℂ) • (W (φ (ψ n))).map Complex.ofReal) := by
      refine isUnit_one_sub_smul_of_hasSpectralStabilityMargin (hd (ψ n)) (by norm_num) ?_
      simpa using div_pos hd0 (by norm_num : (0 : ℝ) < 3)
    have hwood : (1 - (W (φ (ψ n))).map Complex.ofReal)⁻¹ =
        (1 - (1 : ℂ) • (W₁ (φ (ψ n))).map Complex.ofReal)⁻¹ -
          (1 - (1 : ℂ) • (W₁ (φ (ψ n))).map Complex.ofReal)⁻¹ *
            (-(D (φ (ψ n))).U.map Complex.ofReal) * Mn⁻¹ *
            ((1 : ℂ) • ((D (φ (ψ n))).V.map Complex.ofReal)ᵀ) *
            (1 - (1 : ℂ) • (W₁ (φ (ψ n))).map Complex.ofReal)⁻¹ := by
      rw [show 1 - (W (φ (ψ n))).map Complex.ofReal =
          1 - (1 : ℂ) • (W (φ (ψ n))).map Complex.ofReal from by rw [one_smul]]
      rw [hsplit] at huW ⊢
      rw [Matrix.woodbury_inv_eq_sub_of_isUnit (hres_inv (ψ n)).1 hu_diag huW, hcap]
      rfl
    have hinvC_norm : ‖(1 - (W (φ (ψ n))).map Complex.ofReal)⁻¹‖ ≤ K1 := by
      rw [hwood]
      refine (norm_sub_le _ _).trans (add_le_add (hres_inv (ψ n)).2 ?_)
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)).trans ?_
      have hres1 := (hres_inv (ψ n)).2
      have hU : ‖-((D (φ (ψ n))).U.map Complex.ofReal)‖ ≤ 1 := by
        rw [norm_neg]; exact hU_norm (ψ n)
      have hV : ‖(1 : ℂ) • ((D (φ (ψ n))).V.map Complex.ofReal)ᵀ‖ ≤ 1 := by
        rw [one_smul]; exact hV_norm (ψ n)
      gcongr
    have hmap_inv : ((1 - W (φ (ψ n)))⁻¹).map Complex.ofReal =
        (1 - (W (φ (ψ n))).map Complex.ofReal)⁻¹ := by
      let ofC := Complex.ofRealHom
      have h1W : IsUnit (1 - W (φ (ψ n))) := (hd (ψ n)).isUnit_one_sub
      change (ofC.mapMatrix (1 - W (φ (ψ n)))⁻¹) = (1 - ofC.mapMatrix (W (φ (ψ n))))⁻¹
      rw [← map_one ofC.mapMatrix, ← map_sub]
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h1W), map_one]
    have hreal_inv_norm : ‖(1 - W (φ (ψ n)))⁻¹‖ ≤ K1 :=
      (l2_opNorm_le_l2_opNorm_map_ofReal _).trans (by rw [hmap_inv]; exact hinvC_norm)
    have hsv_inv : ((1 - W (φ (ψ n))).toEuclideanLin.singularValues (φ (ψ n) - 1))⁻¹ =
        ‖(1 - W (φ (ψ n)))⁻¹‖ := by
      have h0 := Matrix.singularValues_inv_apply (hd (ψ n)).isUnit_one_sub
        (⟨0, hN1⟩ : Fin (φ (ψ n)))
      rw [show ((⟨0, hN1⟩ : Fin (φ (ψ n))).rev : ℕ) = φ (ψ n) - 1 by rw [Fin.val_rev]] at h0
      have hnorm0 : ((1 - W (φ (ψ n)))⁻¹).toEuclideanLin.singularValues 0 =
          ‖(1 - W (φ (ψ n)))⁻¹‖ := by
        rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
          ← Matrix.l2_opNorm_toEuclideanCLM]
        congr 1
      exact hnorm0 ▸ h0.symm
    rw [← hsv_inv] at hreal_inv_norm
    have hsv_pos : 0 < (1 - W (φ (ψ n))).toEuclideanLin.singularValues (φ (ψ n) - 1) := by
      by_contra hle0
      have heq0 : (1 - W (φ (ψ n))).toEuclideanLin.singularValues (φ (ψ n) - 1) = 0 :=
        le_antisymm (not_lt.1 hle0) (LinearMap.singularValues_nonneg _ _)
      have hdet0 := prod_singularValues_eq_abs_det (1 - W (φ (ψ n)))
      have hprod0 : ∏ i : Fin (φ (ψ n)),
          (1 - W (φ (ψ n))).toEuclideanLin.singularValues i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨φ (ψ n) - 1, by omega⟩ : Fin (φ (ψ n))))
          (by simpa using heq0)
      rw [hprod0] at hdet0
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (hd (ψ n)).isUnit_one_sub).ne_zero
        (abs_eq_zero.1 hdet0.symm)
    exact (inv_le_comm₀ hsv_pos hK1_pos).1 hreal_inv_norm
  have hle0 : K1⁻¹ ≤ 0 := ge_of_tendsto (hsmall.comp hψ.tendsto_atTop) hbound
  linarith [inv_pos.2 hK1_pos]

private lemma alignment_case_det_eq_zero {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {R δ ε : ℝ} (hR1 : 1 < R) (hδ : 0 < δ) (hε : 0 < ε)
    {φ ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hs : ∀ k : Fin r, Tendsto (fun n ↦ (D (φ n)).s k) atTop atTop)
    (hF_diff : ∀ n, DifferentiableOn ℂ (fun z i j ↦ (((D (φ n)).V.map Complex.ofReal)ᵀ *
      (1 - z • (W₁ (φ n)).map Complex.ofReal)⁻¹ * ((D (φ n)).U.map Complex.ofReal)) i j)
      (Metric.ball (0 : ℂ) R))
    (hM_diff : ∀ n, DifferentiableOn ℂ (alignmentCap D W₁ (φ n)) (Metric.ball (0 : ℂ) R))
    {M_inf : ℂ → Fin r → Fin r → ℂ}
    (hM_inf_diff : DifferentiableOn ℂ M_inf (Metric.ball (0 : ℂ) R))
    (hM_conv : TendstoLocallyUniformlyOn (fun n ↦ alignmentCap D W₁ (φ (ψ n))) M_inf atTop
      (Metric.ball (0 : ℂ) R))
    (hP_lb : ∀ n, ε ≤ ((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1))
    (hg_zero : ∀ z ∈ Metric.ball (1 : ℂ) δ, (Matrix.of (M_inf z)).det = 0) :
    False := by
  let D_R : Set ℂ := Metric.ball (0 : ℂ) R
  let g : ℂ → ℂ := fun z ↦ (Matrix.of (M_inf z)).det
  have hg_diff : DifferentiableOn ℂ g D_R := differentiableOn_matrix_det fun i j ↦
    differentiableOn_pi.1 (differentiableOn_pi.1 hM_inf_diff i) j
  have hg_DR_zero : Set.EqOn g 0 D_R :=
    (hg_diff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected
      (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR1)
      (Eventually.mono (Metric.ball_mem_nhds 1 hδ) hg_zero)
  have h0_DR : (0 : ℂ) ∈ D_R := Metric.mem_ball_self (by linarith)
  have hM_inf_0 : M_inf 0 = 0 := by
    have hconv0 : Tendsto (fun n ↦ alignmentCap D W₁ (φ (ψ n)) 0) atTop (𝓝 (M_inf 0)) :=
      hM_conv.tendsto_at h0_DR
    have hto0 : Tendsto (fun n ↦ alignmentCap D W₁ (φ (ψ n)) 0) atTop
        (𝓝 (0 : Fin r → Fin r → ℂ)) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      by_cases hij : i = j
      · subst hij
        have hr0 : Tendsto (fun n ↦ ((D (φ (ψ n))).s i)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp ((hs i).comp hψ.tendsto_atTop)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr0).congr fun n ↦ by
          simp [alignmentCap]
      · simp [alignmentCap, hij]
    exact tendsto_nhds_unique hconv0 hto0
  have hderiv_det : (Matrix.of (deriv M_inf 0)).det = 0 := by
    have hd0_diff : DifferentiableAt ℂ M_inf 0 :=
      hM_inf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_DR)
    have hdet_cont : ContinuousAt (fun z ↦ (Matrix.of (dslope M_inf 0 z)).det) 0 :=
      (Continuous.matrix_det (by fun_prop)).continuousAt.comp (continuousAt_dslope_same.2 hd0_diff)
    have heq0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (Matrix.of (dslope M_inf 0 z)).det = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0_DR),
        self_mem_nhdsWithin] with z hzDR hz0
      have hdsp : dslope M_inf 0 z = z⁻¹ • M_inf z := by
        rw [dslope_of_ne M_inf hz0, slope_def_module, sub_zero, hM_inf_0, sub_zero]
      have hmat : Matrix.of (dslope M_inf 0 z) = z⁻¹ • Matrix.of (M_inf z) := by
        ext i j; simp [hdsp]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, show (Matrix.of (M_inf z)).det = g z from rfl,
        show g z = 0 from hg_DR_zero hzDR, mul_zero]
    have hlim_zero := tendsto_const_nhds.congr' (heq0.mono fun _ h ↦ h.symm)
    have hlim_val : Tendsto (fun z ↦ (Matrix.of (dslope M_inf 0 z)).det) (𝓝[≠] (0 : ℂ))
        (𝓝 (Matrix.of (dslope M_inf 0 0)).det) :=
      hdet_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [dslope_same] using tendsto_nhds_unique hlim_val hlim_zero
  have hderiv_Mn : ∀ n, deriv (alignmentCap D W₁ (φ (ψ n))) 0 =
      fun i j ↦ -(((D (φ (ψ n))).Vᵀ * (D (φ (ψ n))).U) i j : ℂ) := by
    intro n
    let Fn (z : ℂ) : Fin r → Fin r → ℂ :=
      fun i j ↦ (((D (φ (ψ n))).V.map Complex.ofReal)ᵀ *
        (1 - z • (W₁ (φ (ψ n))).map Complex.ofReal)⁻¹ *
        ((D (φ (ψ n))).U.map Complex.ofReal)) i j
    have hFn_diff : ∀ i j : Fin r, DifferentiableAt ℂ (fun z ↦ Fn z i j) 0 := fun i j ↦
      (differentiableOn_pi.1 (differentiableOn_pi.1 (hF_diff (ψ n)) i) j).differentiableAt
        (Metric.isOpen_ball.mem_nhds h0_DR)
    have hM_has : HasDerivAt (alignmentCap D W₁ (φ (ψ n))) (fun i j ↦ -Fn 0 i j) 0 := by
      rw [hasDerivAt_pi]; intro i
      rw [hasDerivAt_pi]; intro j
      have hsmul := (hasDerivAt_id (0 : ℂ)).mul (hFn_diff i j).hasDerivAt
      simp only [id_eq, zero_mul, one_mul, add_zero] at hsmul
      have hsub := (hasDerivAt_const (0 : ℂ)
        ((Matrix.diagonal (fun k ↦ ((D (φ (ψ n))).s k : ℂ)⁻¹) :
          Matrix (Fin r) (Fin r) ℂ) i j)).sub hsmul
      have hf : (fun z ↦ alignmentCap D W₁ (φ (ψ n)) z i j) =
          (fun _ ↦ (Matrix.diagonal (fun k ↦ ((D (φ (ψ n))).s k : ℂ)⁻¹) :
            Matrix (Fin r) (Fin r) ℂ) i j) - id * (fun z ↦ Fn z i j) := by
        ext z; simp [alignmentCap, Fn]
      rw [hf]
      simpa only [zero_sub] using hsub
    rw [hM_has.deriv]
    ext i j
    simp only [Fn, zero_smul, sub_zero, inv_one, Matrix.mul_one, neg_inj]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hderiv_conv := (hM_conv.deriv (Eventually.of_forall fun n ↦ hM_diff (ψ n))
    Metric.isOpen_ball).tendsto_at h0_DR
  have hP_conv : Tendsto
      (fun n ↦ (((D (φ (ψ n))).Vᵀ * (D (φ (ψ n))).U).map Complex.ofReal).det)
      atTop (𝓝 0) := by
    have hmat_conv : Tendsto (fun n ↦ fun i j : Fin r ↦
        (((D (φ (ψ n))).Vᵀ * (D (φ (ψ n))).U) i j : ℂ)) atTop (𝓝 (-deriv M_inf 0)) :=
      hderiv_conv.neg.congr fun n ↦ by
        ext i j; simp [hderiv_Mn n]
    have hlim := (Continuous.matrix_det (by fun_prop) :
      Continuous (fun A : Fin r → Fin r → ℂ ↦ (Matrix.of A).det)).continuousAt.tendsto.comp
      hmat_conv
    have h0eq : (Matrix.of (-deriv M_inf 0)).det = 0 := by
      change (-Matrix.of (deriv M_inf 0)).det = 0
      rw [Matrix.det_neg, Fintype.card_fin, hderiv_det, mul_zero]
    rwa [h0eq] at hlim
  have habs_conv : Tendsto
      (fun n ↦ |((D (φ (ψ n))).Vᵀ * (D (φ (ψ n))).U).det|) atTop (𝓝 0) := by
    have hnrm := hP_conv.norm
    rw [norm_zero] at hnrm
    refine hnrm.congr fun n ↦ ?_
    change ‖(RingHom.mapMatrix Complex.ofRealHom
      ((D (φ (ψ n))).Vᵀ * (D (φ (ψ n))).U)).det‖ = _
    rw [← RingHom.map_det]
    simp
  have hε0 : ε ^ r ≤ 0 := ge_of_tendsto' habs_conv fun n ↦
    (pow_le_pow_left₀ hε.le (hP_lb (ψ n)) r).trans (pow_last_singularValue_le_abs_det hr _)
  linarith [pow_pos hε r]

private lemma alignment_contradiction_core {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {ρ d ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hd0 : 0 < d) (hε : 0 < ε)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hW : ∀ n, W (φ n) = (D (φ n)).eval + W₁ (φ n))
    (hD : ∀ n, (D (φ n)).IsCompactSVD (D (φ n)).eval)
    (hs : ∀ k : Fin r, Tendsto (fun n ↦ (D (φ n)).s k) atTop atTop)
    (hs_ge : ∀ n (k : Fin r), 1 ≤ (D (φ n)).s k)
    (hW₁ : ∀ n, ‖W₁ (φ n)‖ ≤ ρ)
    (hd : ∀ n, HasSpectralStabilityMargin (W (φ n)) d)
    (hsmall : Tendsto (fun n ↦ (1 - W (φ n)).toEuclideanLin.singularValues (φ n - 1))
      atTop (𝓝 0))
    (hP_lb : ∀ n, ε ≤ ((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1)) :
    False := by
  let R : ℝ := alignmentRadius ρ
  obtain ⟨hR1, hRρ⟩ := alignmentRadius_props hρ0 hρ1
  have hRρ_pos : 0 < 1 - R * ρ := sub_pos.2 hRρ
  let D_R : Set ℂ := Metric.ball (0 : ℂ) R
  let δ : ℝ := min (d / 3) (min (1 / 3) ((R - 1) / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  let Ω : Set ℂ := Metric.ball (1 : ℂ) δ
  have hΩ_sub : Ω ⊆ D_R := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzd : ‖z - 1‖ < (R - 1) / 2 := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hz_norm : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) 1
    rw [norm_one] at hz_norm
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let W₁C (n : ℕ) : Matrix (Fin (φ n)) (Fin (φ n)) ℂ := (W₁ (φ n)).map Complex.ofReal
  let UC (n : ℕ) : Matrix (Fin (φ n)) (Fin r) ℂ := (D (φ n)).U.map Complex.ofReal
  let VC (n : ℕ) : Matrix (Fin (φ n)) (Fin r) ℂ := (D (φ n)).V.map Complex.ofReal
  let M (n : ℕ) (z : ℂ) : Fin r → Fin r → ℂ := alignmentCap D W₁ (φ n) z
  have hres_inv : ∀ n, ∀ z ∈ D_R,
      IsUnit (1 - z • W₁C n) ∧ ‖(1 - z • W₁C n)⁻¹‖ ≤ (1 - R * ρ)⁻¹ := by
    intro n z hz
    have hzR : ‖z‖ < R := by simpa [D_R, Metric.mem_ball, dist_zero_right] using hz
    have hzW : ‖z • W₁C n‖ ≤ R * ρ := by
      rw [norm_smul]
      exact mul_le_mul hzR.le ((l2_opNorm_map_ofReal_le _).trans (hW₁ n)) (norm_nonneg _)
        (by linarith)
    exact isUnit_and_norm_inv_one_sub_le hRρ hzW
  have hres_diff : ∀ n (a b : Fin (φ n)),
      DifferentiableOn ℂ (fun z ↦ (1 - z • W₁C n)⁻¹ a b) D_R := fun n a b ↦
    differentiableOn_matrix_inv
      (fun i j ↦ (differentiableOn_const ((1 : Matrix (Fin (φ n)) (Fin (φ n)) ℂ) i j)).sub
        (differentiableOn_id.mul (differentiableOn_const (W₁C n i j))))
      (fun z hz ↦ (hres_inv n z hz).1) a b
  have hF_diff : ∀ n, DifferentiableOn ℂ
      (fun z i j ↦ ((VC n)ᵀ * (1 - z • W₁C n)⁻¹ * UC n) i j) D_R := by
    intro n
    rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j
    have hsum : DifferentiableOn ℂ
        (fun z ↦ ∑ a : Fin (φ n), ∑ b : Fin (φ n),
          (VC n b i) * ((1 - z • W₁C n)⁻¹ b a) * (UC n a j)) D_R :=
      DifferentiableOn.fun_sum fun a _ ↦ DifferentiableOn.fun_sum fun b _ ↦
        ((differentiableOn_const _).mul (hres_diff n b a)).mul (differentiableOn_const _)
    refine hsum.congr fun z _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hM_diff : ∀ n, DifferentiableOn ℂ (M n) D_R := by
    intro n
    rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j
    have hFi := differentiableOn_pi.1 (differentiableOn_pi.1 (hF_diff n) i) j
    exact (differentiableOn_const _).sub (differentiableOn_id.mul hFi)
  have hU_norm : ∀ n, ‖UC n‖ ≤ 1 := fun n ↦
    (l2_opNorm_map_ofReal_le _).trans
      (l2_opNorm_le_one_of_isOrthonormalCols ((CompactSVD.isCompactSVD_def _ _).1 (hD n)).1)
  have hV_norm : ∀ n, ‖(VC n)ᵀ‖ ≤ 1 := fun n ↦ by
    have hvt : (VC n)ᵀ = ((D (φ n)).Vᵀ).map Complex.ofReal := rfl
    rw [hvt]
    refine (l2_opNorm_map_ofReal_le _).trans ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_isOrthonormalCols ((CompactSVD.isCompactSVD_def _ _).1 (hD n)).2.1
  let C0 : ℝ := 1 + R * (1 - R * ρ)⁻¹
  have hC0 : 0 ≤ C0 := by positivity
  have hM_entry_bdd : ∀ n, ∀ z ∈ D_R, ∀ i j : Fin r, ‖M n z i j‖ ≤ C0 := by
    intro n z hz i j
    have hzR : ‖z‖ < R := by simpa [D_R, Metric.mem_ball, dist_zero_right] using hz
    have hdiag : ‖(Matrix.diagonal (fun k ↦ ((D (φ n)).s k : ℂ)⁻¹) :
        Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ 1 := by
      by_cases hij : i = j
      · subst hij
        have hsi : 0 ≤ (D (φ n)).s i := by linarith [hs_ge n i]
        simp only [Matrix.diagonal_apply_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hsi]
        exact inv_le_one_of_one_le₀ (hs_ge n i)
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hprod : ‖((VC n)ᵀ * (1 - z • W₁C n)⁻¹ * UC n) i j‖ ≤ (1 - R * ρ)⁻¹ :=
      (Matrix.norm_apply_le_l2_opNorm _ i j).trans <|
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <| by
            calc (‖(VC n)ᵀ‖ * ‖(1 - z • W₁C n)⁻¹‖) * ‖UC n‖
                ≤ (1 * (1 - R * ρ)⁻¹) * 1 := by
                  gcongr
                  · exact hV_norm n
                  · exact (hres_inv n z hz).2
                  · exact hU_norm n
              _ = (1 - R * ρ)⁻¹ := by ring
    calc ‖M n z i j‖
        ≤ ‖(Matrix.diagonal (fun k ↦ ((D (φ n)).s k : ℂ)⁻¹) : Matrix (Fin r) (Fin r) ℂ) i j‖ +
            ‖z * ((VC n)ᵀ * (1 - z • W₁C n)⁻¹ * UC n) i j‖ := norm_sub_le _ _
      _ ≤ 1 + R * (1 - R * ρ)⁻¹ := by
          rw [norm_mul]
          exact add_le_add hdiag (mul_le_mul hzR.le hprod (norm_nonneg _) (by linarith))
  have hM_bdd : TauCeti.IsLocallyBoundedOn M D_R :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := C0) fun n z hz ↦
      (pi_norm_le_iff_of_nonneg hC0).2 fun i ↦
        (pi_norm_le_iff_of_nonneg hC0).2 fun j ↦ hM_entry_bdd n z hz i j
  obtain ⟨ψ, M_inf, hψ, hM_inf_diff, hM_conv⟩ :=
    TauCeti.montel Metric.isOpen_ball hM_diff hM_bdd
  have hψ_top : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
  have hs_ne : ∀ n (k : Fin r), (D (φ n)).s k ≠ 0 := fun n k ↦ by linarith [hs_ge n k]
  have hdet_eq : ∀ n, ∀ z ∈ D_R,
      (1 - z • (W (φ n)).map Complex.ofReal).det =
        (1 - z • W₁C n).det * (Matrix.diagonal (fun k ↦ ((D (φ n)).s k : ℂ))).det *
          (Matrix.of (M n z)).det := by
    intro n z hz
    obtain ⟨hsplit, hu_diag, hcap⟩ := woodbury_split_ofReal (D (φ n)) (hW n) (hs_ne n) z
    rw [hsplit, Matrix.det_add_mul_mul_eq_mul_det (-UC n) (z • (VC n)ᵀ)
      (hres_inv n z hz).1 hu_diag, hcap]
    rfl
  have hdet_ne : ∀ n, ∀ z ∈ Ω, (Matrix.of (M (ψ n) z)).det ≠ 0 := by
    intro n z hz h0
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz1_d : ‖z - 1‖ < d / 3 := hz.trans_le (min_le_left _ _)
    have hz1_third : ‖z - 1‖ < 1 / 3 := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hz_lb : 2 / 3 < ‖z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - z‖ + ‖z‖ := by simpa using norm_add_le (1 - z) z
      rw [norm_one, norm_sub_rev] at htri; linarith
    have huW := isUnit_one_sub_smul_of_hasSpectralStabilityMargin (hd (ψ n)) hz_lb hz1_d
    have hdetW : (1 - z • (W (φ (ψ n))).map Complex.ofReal).det = 0 := by
      rw [hdet_eq (ψ n) z (hΩ_sub (by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz)),
        h0, mul_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 huW).ne_zero hdetW
  let g : ℂ → ℂ := fun z ↦ (Matrix.of (M_inf z)).det
  have hdet_diff : ∀ n, DifferentiableOn ℂ (fun z ↦ (Matrix.of (M (ψ n) z)).det) D_R := fun n ↦
    differentiableOn_matrix_det fun i j ↦
      differentiableOn_pi.1 (differentiableOn_pi.1 (hM_diff (ψ n)) i) j
  have hg_conv : TendstoLocallyUniformlyOn (fun n z ↦ (Matrix.of (M (ψ n) z)).det) g atTop D_R := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK hKc
    have hconvK := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).1
      hM_conv K hK hKc
    have himg : IsCompact (M_inf '' K) :=
      hKc.image_of_continuousOn (hM_inf_diff.continuousOn.mono hK)
    have hdet_cont : Continuous (fun A : Fin r → Fin r → ℂ ↦ (Matrix.of A).det) :=
      Continuous.matrix_det (by fun_prop)
    exact himg.comp_tendstoUniformlyOn (fun _ _ ↦ hdet_cont.continuousAt) hconvK
  have hhur := TauCeti.hurwitz Metric.isOpen_ball (convex_ball (1 : ℂ) δ).isPreconnected
    (Eventually.of_forall fun n ↦ (hdet_diff n).mono hΩ_sub) (hg_conv.mono hΩ_sub)
    (Eventually.of_forall hdet_ne).frequently
  rcases hhur with hg_ne | hg_zero
  · have h1_DR : (1 : ℂ) ∈ D_R := hΩ_sub (Metric.mem_ball_self hδ)
    exact alignment_case_det_ne_zero D W₁ W hRρ hd0 hψ hψ_top hW hs_ne hd hsmall
      (fun n ↦ hres_inv n 1 h1_DR) hU_norm hV_norm (fun n i j ↦ hM_entry_bdd n 1 h1_DR i j)
      (hg_ne 1 (Metric.mem_ball_self hδ)) (hg_conv.tendsto_at h1_DR)
  · exact alignment_case_det_eq_zero hr D W₁ hR1 hδ hε hψ hs hF_diff hM_diff hM_inf_diff hM_conv
      hP_lb hg_zero

end AlignmentHelpers

/-! ### 3. Main Alignment Theorem (`ClaimLDD` / `C2`) and Consequences -/

section AlignmentTheorem

open scoped Matrix.Norms.L2Operator

/-- **Alignment theorem along subsequences**: under rank-`r` (`1 ≤ r`) strongly low-rank
perturbation `W N = (D N).eval + W₁ N` with `(D N).s k → ∞`, `‖W₁ N‖ ≤ ρ < 1`, and uniform
spectral stability margin `d > 0`, if the smallest singular value of `1 - W (φ n)` vanishes along a
sequence `φ n → ∞`, then the smallest singular value of the alignment matrix
`P (φ n) = (D (φ n)).Vᵀ * (D (φ n)).U` also converges to `0`. -/
theorem alignmentSingular_of_tendsto_last_singularValue_subseq {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {ρ d : ℝ} (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hsmall : Tendsto (fun n ↦ (1 - W (φ n)).toEuclideanLin.singularValues (φ n - 1))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1))
      atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop,
      ε ≤ ((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    refine ⟨n, hnN, ?_⟩
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _)] using hdist
  obtain ⟨α, hα_mono, hα_lb⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hs_ge_ev : ∀ᶠ N in atTop, ∀ k : Fin r, 1 ≤ (D N).s k := by
    rw [eventually_all]
    intro k
    exact (tendsto_atTop.1 (hs k)) 1
  have hφ' : Tendsto (φ ∘ α) atTop atTop := hφ.comp hα_mono.tendsto_atTop
  have hall : ∀ᶠ n in atTop,
      W ((φ ∘ α) n) = (D ((φ ∘ α) n)).eval + W₁ ((φ ∘ α) n) ∧
      (D ((φ ∘ α) n)).IsCompactSVD (D ((φ ∘ α) n)).eval ∧
      (∀ k : Fin r, 1 ≤ (D ((φ ∘ α) n)).s k) ∧
      ‖W₁ ((φ ∘ α) n)‖ ≤ ρ ∧
      HasSpectralStabilityMargin (W ((φ ∘ α) n)) d :=
    hφ' (hW.and (hD.and (hs_ge_ev.and (hW₁.and hd))))
  rw [eventually_atTop] at hall
  obtain ⟨n₀, hn₀⟩ := hall
  let ψ : ℕ → ℕ := fun n ↦ (φ ∘ α) (n + n₀)
  have hψ : Tendsto ψ atTop atTop := hφ'.comp (tendsto_add_atTop_nat n₀)
  exact alignment_contradiction_core hr D W₁ W hρ0 hρ1 hd0 hε hψ
    (fun n ↦ (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).1)
    (fun n ↦ (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).2.1)
    (fun k ↦ (hs k).comp hψ)
    (fun n ↦ (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).2.2.1)
    (fun n ↦ (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).2.2.2.1)
    (fun n ↦ (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).2.2.2.2)
    (hsmall.comp (hα_mono.tendsto_atTop.comp (tendsto_add_atTop_nat n₀)))
    (fun n ↦ hα_lb (n + n₀))

/-- **Alignment theorem (full sequence)**: under rank-`r` (`1 ≤ r`) strongly low-rank perturbation
`W N = (D N).eval + W₁ N` with `(D N).s k → ∞`, `‖W₁ N‖ ≤ ρ < 1`, and uniform spectral stability
margin `d > 0`, if the smallest singular value of `1 - W N` converges to `0`, then the smallest
singular value of `P N = (D N).Vᵀ * (D N).U` converges to `0`. -/
theorem alignmentSingular_of_tendsto_last_singularValue {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {ρ d : ℝ} (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    (hsmall : Tendsto (fun N ↦ (1 - W N).toEuclideanLin.singularValues (N - 1)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues (r - 1)) atTop (𝓝 0) :=
  alignmentSingular_of_tendsto_last_singularValue_subseq hr D W₁ W hW hD hs hρ0 hρ1 hW₁ hd0 hd
    tendsto_id hsmall

/-- **Low-dimensional dynamics forces vanishing alignment overlap**: under rank-`r` (`1 ≤ r`)
strongly low-rank structure `W N = (D N).eval + W₁ N` with `(D N).s k → ∞`, `‖W₁ N‖ ≤ ρ < 1`,
uniform spectral stability margin `d > 0`, and `0 < v N` eventually, if the steady-state
covariance `v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)` exhibits low-dimensional dynamics, then the
smallest singular value of `P N = (D N).Vᵀ * (D N).U` converges to `0`. -/
theorem claimLDD_singular_overlap_of_isLowDimCovarianceSeq {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (v : ℕ → ℝ) {ρ d : ℝ} (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    (hv : ∀ᶠ N in atTop, 0 < v N)
    {hC : ∀ N, (v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)).IsHermitian}
    (hlow : IsLowDimCovarianceSeq hC) :
    Tendsto (fun N ↦ ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues (r - 1)) atTop (𝓝 0) := by
  have hunit : ∀ᶠ N in atTop, IsUnit (1 - W N) := hd.mono fun _ h ↦ h.isUnit_one_sub
  have hsmall :=
    tendsto_last_singularValue_of_isLowDimCovarianceSeq D W₁ W v hW hD hW₁ hunit hv hlow
  exact alignmentSingular_of_tendsto_last_singularValue hr D W₁ W hW hD hs hρ0 hρ1 hW₁ hd0 hd hsmall

/-- **Contrapositive alignment theorem for high-dimensional dynamics**: under rank-`r` (`1 ≤ r`)
strongly low-rank structure `W N = (D N).eval + W₁ N` with `(D N).s k → ∞`, `‖W₁ N‖ ≤ ρ < 1`,
uniform spectral stability margin `d > 0`, and `0 < v N` eventually, if the smallest singular
value of `P N = (D N).Vᵀ * (D N).U` stays uniformly bounded away from `0` eventually, then the
steady-state covariance exhibits high-dimensional dynamics. -/
theorem claimLDD_highDimCovarianceSeq_of_singularValues_overlap {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (v : ℕ → ℝ) {ρ d : ℝ} (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    (hv : ∀ᶠ N in atTop, 0 < v N)
    (hC : ∀ N, (v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)).IsHermitian)
    (hP : ∃ c > 0, ∀ᶠ N in atTop,
      c ≤ ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues (r - 1)) :
    IsHighDimCovarianceSeq hC := by
  rw [isHighDimCovarianceSeq_iff]
  intro hlow
  obtain ⟨c, hc0, hc⟩ := hP
  have hlim := claimLDD_singular_overlap_of_isLowDimCovarianceSeq hr D W₁ W v hW hD hs hρ0 hρ1 hW₁
    hd0 hd hv hlow
  have hle : c ≤ 0 := ge_of_tendsto hlim hc
  linarith

/-- For a compact SVD `D.IsCompactSVD W₀` with strictly nonzero singular values `D.s k ≠ 0`,
if `W₀` is an EP matrix, then the alignment matrix `P = D.Vᵀ * D.U` is orthogonal and all of its
singular values equal `1`. -/
theorem singularValues_colV_transpose_mul_colU_of_isEP {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (hs : ∀ k : Fin r, D.s k ≠ 0)
    (hEP : W₀.IsEP) :
    (D.Vᵀ * D.U)ᵀ * (D.Vᵀ * D.U) = 1 ∧
      ∀ k : Fin r, (D.Vᵀ * D.U).toEuclideanLin.singularValues k = 1 := by
  have hU : D.Uᵀ * D.U = 1 :=
    Matrix.isOrthonormalCols_iff.1 ((CompactSVD.isCompactSVD_def D W₀).1 hD).1
  have hV : D.Vᵀ * D.V = 1 :=
    Matrix.isOrthonormalCols_iff.1 ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.1
  have hW₀ : W₀ = D.U * Matrix.diagonal D.s * D.Vᵀ :=
    ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.2
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun k ↦ (D.s k)⁻¹
  have hDDinv : Matrix.diagonal D.s * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hs i)]
    · simp [hij]
  have hrangeW₀ : LinearMap.range W₀.mulVecLin = LinearMap.range D.U.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, hW₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact ⟨(Matrix.diagonal D.s * D.Vᵀ) *ᵥ x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨(D.V * Dinv) *ᵥ y, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hW₀, Matrix.mulVec_mulVec]
      have hmul : D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * Dinv) = D.U := by
        calc D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * Dinv)
            = D.U * (Matrix.diagonal D.s * ((D.Vᵀ * D.V) * Dinv)) := by simp only [Matrix.mul_assoc]
          _ = D.U := by rw [hV, Matrix.one_mul, hDDinv, Matrix.mul_one]
      rw [hmul]
  have hrangeW₀t : LinearMap.range W₀ᵀ.mulVecLin = LinearMap.range D.V.mulVecLin := by
    have hWt : W₀ᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
      rw [hW₀, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, hWt, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact ⟨(Matrix.diagonal D.s * D.Uᵀ) *ᵥ x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨(D.U * Dinv) *ᵥ y, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hWt, Matrix.mulVec_mulVec]
      have hmul : D.V * Matrix.diagonal D.s * D.Uᵀ * (D.U * Dinv) = D.V := by
        calc D.V * Matrix.diagonal D.s * D.Uᵀ * (D.U * Dinv)
            = D.V * (Matrix.diagonal D.s * ((D.Uᵀ * D.U) * Dinv)) := by simp only [Matrix.mul_assoc]
          _ = D.V := by rw [hU, Matrix.one_mul, hDDinv, Matrix.mul_one]
      rw [hmul]
  rw [Matrix.isEP_iff_range_eq_range_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    hrangeW₀, hrangeW₀t] at hEP
  have hVprojU : D.V * D.Vᵀ * D.U = D.U := by
    ext i j
    have hmem : (fun a ↦ D.U a j) ∈ LinearMap.range D.U.mulVecLin :=
      ⟨Pi.single j 1, by ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    rw [hEP] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hj : D.U *ᵥ Pi.single j (1 : ℝ) = fun a ↦ D.U a j := by
      ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hcol : (D.V * D.Vᵀ * D.U) *ᵥ Pi.single j 1 = D.U *ᵥ Pi.single j 1 := by
      calc (D.V * D.Vᵀ * D.U) *ᵥ Pi.single j 1
          = (D.V * D.Vᵀ) *ᵥ (D.U *ᵥ Pi.single j 1) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (D.V * D.Vᵀ) *ᵥ (D.V *ᵥ y) := by rw [hj, ← hy, Matrix.mulVecLin_apply]
        _ = (D.V * (D.Vᵀ * D.V)) *ᵥ y := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = D.V *ᵥ y := by rw [hV, Matrix.mul_one]
        _ = D.U *ᵥ Pi.single j 1 := by rw [← Matrix.mulVecLin_apply, hy, ← hj]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol i
  have hPtP : (D.Vᵀ * D.U)ᵀ * (D.Vᵀ * D.U) = 1 := by
    calc (D.Vᵀ * D.U)ᵀ * (D.Vᵀ * D.U)
        = (D.Uᵀ * D.V) * (D.Vᵀ * D.U) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = D.Uᵀ * (D.V * D.Vᵀ * D.U) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVprojU, hU]
  refine ⟨hPtP, fun k ↦ ?_⟩
  have hmemU : (D.Vᵀ * D.U) ∈ Matrix.unitaryGroup (Fin r) ℝ :=
    Matrix.mem_unitaryGroup_iff'.2
      (by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hPtP)
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (D.Vᵀ * D.U) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl)
    ⟨D.Vᵀ * D.U, hmemU⟩ 1 (by simp [Matrix.diagonal_one]) k

/-- **EP connectivity implies high-dimensional dynamics**: under rank-`r` (`1 ≤ r`) strongly
low-rank structure `W N = (D N).eval + W₁ N` with `(D N).s k → ∞`, `‖W₁ N‖ ≤ ρ < 1`, uniform
spectral stability margin `d > 0`, and `0 < v N` eventually, if `(D N).eval` is an EP matrix
eventually, then all singular values of `P N` equal `1` eventually and the steady-state covariance
exhibits high-dimensional dynamics. -/
theorem highDimCovarianceSeq_of_isEP {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (v : ℕ → ℝ) {ρ d : ℝ} (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    (hv : ∀ᶠ N in atTop, 0 < v N)
    (hEP : ∀ᶠ N in atTop, (D N).eval.IsEP)
    (hC : ∀ N, (v N • ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ)).IsHermitian) :
    IsHighDimCovarianceSeq hC := by
  have hs_ne : ∀ᶠ N in atTop, ∀ k : Fin r, (D N).s k ≠ 0 := by
    rw [eventually_all]
    intro k
    exact ((tendsto_atTop.1 (hs k)) 1).mono fun N hN ↦ by linarith
  have hP : ∃ c > 0, ∀ᶠ N in atTop,
      c ≤ ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues (r - 1) := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hD, hs_ne, hEP] with N hDN hsN hEPN
    exact (singularValues_colV_transpose_mul_colU_of_isEP hDN hsN hEPN).2 ⟨r - 1, by omega⟩ |>.ge
  exact claimLDD_highDimCovarianceSeq_of_singularValues_overlap hr D W₁ W v hW hD hs hρ0 hρ1
    hW₁ hd0 hd hv hC hP

/-- Orthogonal complement projection identity for steady states: when `D.IsCompactSVD W₀` and
`(1 - (W₀ + W₁)) *ᵥ z = x`, `(1 - D.U * D.Uᵀ) *ᵥ z = (1 - D.U * D.Uᵀ) *ᵥ (W₁ *ᵥ z + x)`. -/
theorem orthProj_one_sub_mulVec_eq {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    {z x : Fin N → ℝ} (hz : (1 - (W₀ + W₁)) *ᵥ z = x) :
    (1 - D.U * D.Uᵀ) *ᵥ z = (1 - D.U * D.Uᵀ) *ᵥ (W₁ *ᵥ z + x) := by
  have hU : D.Uᵀ * D.U = 1 :=
    Matrix.isOrthonormalCols_iff.1 ((CompactSVD.isCompactSVD_def D W₀).1 hD).1
  have hW₀ : W₀ = D.U * Matrix.diagonal D.s * D.Vᵀ :=
    ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.2
  have hproj_U : (1 - D.U * D.Uᵀ) * D.U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  have hproj_W₀ : (1 - D.U * D.Uᵀ) *ᵥ (W₀ *ᵥ z) = 0 := by
    rw [hW₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hproj_U,
      Matrix.zero_mulVec]
  have hz_eq : z = W₀ *ᵥ z + (W₁ *ᵥ z + x) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec] at hz
    have h := eq_add_of_sub_eq' hz
    rw [add_assoc] at h
    exact h
  calc (1 - D.U * D.Uᵀ) *ᵥ z
      = (1 - D.U * D.Uᵀ) *ᵥ (W₀ *ᵥ z + (W₁ *ᵥ z + x)) := by rw [← hz_eq]
    _ = (1 - D.U * D.Uᵀ) *ᵥ (W₀ *ᵥ z) + (1 - D.U * D.Uᵀ) *ᵥ (W₁ *ᵥ z + x) := Matrix.mulVec_add _ _ _
    _ = (1 - D.U * D.Uᵀ) *ᵥ (W₁ *ᵥ z + x) := by rw [hproj_W₀, zero_add]

/-- Right singular-vector projection identity for steady states: when `D.IsCompactSVD W₀`,
`∀ k, D.s k ≠ 0`, and `(1 - (W₀ + W₁)) *ᵥ z = x`,
`D.Vᵀ *ᵥ z = diagonal (fun k ↦ (D.s k)⁻¹) *ᵥ (D.Uᵀ *ᵥ z - D.Uᵀ *ᵥ (W₁ *ᵥ z + x))`. -/
theorem colV_transpose_mulVec_steadyState {N r : ℕ} {D : CompactSVD N N r}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (W₁ : Matrix (Fin N) (Fin N) ℝ)
    (hs : ∀ k : Fin r, D.s k ≠ 0) {z x : Fin N → ℝ} (hz : (1 - (W₀ + W₁)) *ᵥ z = x) :
    D.Vᵀ *ᵥ z = Matrix.diagonal (fun k ↦ (D.s k)⁻¹) *ᵥ (D.Uᵀ *ᵥ z - D.Uᵀ *ᵥ (W₁ *ᵥ z + x)) := by
  have hU : D.Uᵀ * D.U = 1 :=
    Matrix.isOrthonormalCols_iff.1 ((CompactSVD.isCompactSVD_def D W₀).1 hD).1
  have hW₀ : W₀ = D.U * Matrix.diagonal D.s * D.Vᵀ :=
    ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.2
  have hz_eq : W₀ *ᵥ z + (W₁ *ᵥ z + x) = z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec] at hz
    have h := eq_add_of_sub_eq' hz
    rw [add_assoc] at h
    exact h.symm
  have hUt_eq : Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ z) = D.Uᵀ *ᵥ z - D.Uᵀ *ᵥ (W₁ *ᵥ z + x) := by
    have hmul := congrArg (D.Uᵀ *ᵥ ·) hz_eq
    rw [Matrix.mulVec_add, hW₀, Matrix.mul_assoc, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc D.Uᵀ D.U, hU, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    exact eq_sub_of_add_eq hmul
  have hDinv : Matrix.diagonal (fun k ↦ (D.s k)⁻¹) * Matrix.diagonal D.s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hs i)]
    · simp [hij]
  rw [← hUt_eq, Matrix.mulVec_mulVec, hDinv, Matrix.one_mulVec]

end AlignmentTheorem

end Papers.arxiv_2504_13727
