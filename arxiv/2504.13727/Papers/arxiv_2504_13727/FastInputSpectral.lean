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

public import Papers.arxiv_2504_13727.AlignmentTheorem
public import Papers.arxiv_2504_13727.LowRankSuppression
public import Papers.arxiv_2504_13727.StochasticSpectral

import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dimensionality of Dynamics When Inputs Are Not Slowly Varying

Formalization of Appendix E (`\label{Sfast}`, lines 1253–1306, Eq. `\label{ECzfint}`) and
supplementary captions `SuppFigPSD` (`L1437`) and `SuppFigFastx` (`L1446`) of Yue Wan and Robert
Rosenbaum, *High-dimensional dynamics in low-dimensional networks* (`arXiv:2504.13727`), under
standard Lean axioms.

## Main declarations

* **Scalar frequency resolvent norm and isotropic zero-lag covariance**:
  `norm_sq_freqResolventFactor`, `norm_sq_inv_freqResolventFactor`, `fastInputCov`,
  `fastInputCov_def`, `fastInputCov_apply`, `isHermitian_fastInputCov`,
  `inner_fastInputCov_eq_integral`, `posSemidef_fastInputCov`, `conj_freqTransferMatrix`,
  `fastInputCov_map_ofReal_eq_paperIntegral`.
* **High-frequency resolvent regime and purely high-frequency high-dimensionality**:
  `isUnit_freqResolvent_of_norm_lt`, `norm_freqTransferMatrix_mul_conjTranspose_sub_inv_le`,
  `highFreq_fastInput_highDimCovarianceSeq`.
* **Low-frequency bandlimited alignment and orthogonal rank-one broadband regimes**:
  `eigenvalues₀_fastInputCov_ge_of_lt_sub_rank`, `exists_lowPass_cutoff_norm_freqTransferMatrix_le`,
  `lowPass_claimLDD_highDimCovarianceSeq`, `orthRankOne_fastInput_isLowDimCovarianceSeq`.
* **Multiscale rank-two EP intermediate-frequency resonance counterexample**:
  `fastResonancePSD`, `fastResonancePSD_def`, `fastResonancePSD_apply`,
  `integrable_fastResonancePSD`, `integral_fastResonancePSD`, `multiscaleEPMatrix`,
  `multiscaleEPMatrix_def`, `multiscaleEPMatrix_apply`, `multiscaleEPCompactSVD`,
  `multiscaleEPCompactSVD_def`, `isCompactSVD_multiscaleEPCompactSVD`, `isEP_multiscaleEPMatrix`,
  `hasSpectralStabilityMargin_multiscaleEPMatrix`, `isLowDimCovarianceSeq_multiscaleEPMatrix`,
  `multiscale_ep_fastInput_resonance_counterexample`.

## Source correspondence

* Appendix E (`\label{Sfast}`, L1253–1266), Eq. `\label{ECzfint}`, `SuppFigPSD` (`L1437`),
  `SuppFigFastx` (`L1446`): `norm_sq_freqResolventFactor`, `norm_sq_inv_freqResolventFactor`,
  `fastInputCov`, `isHermitian_fastInputCov`, `posSemidef_fastInputCov`,
  `conj_freqTransferMatrix`, `fastInputCov_map_ofReal_eq_paperIntegral`.
* Appendix E (`L1269`–`L1285`): `eigenvalues₀_fastInputCov_ge_of_lt_sub_rank`,
  `exists_lowPass_cutoff_norm_freqTransferMatrix_le`, `lowPass_claimLDD_highDimCovarianceSeq`.
* Appendix E (`L1288`–`L1297`): `isUnit_freqResolvent_of_norm_lt`,
  `norm_freqTransferMatrix_mul_conjTranspose_sub_inv_le`, `highFreq_fastInput_highDimCovarianceSeq`.
* Appendix E (`L1301`–`L1305`), `SuppFigFastx` (`L1446`):
  `orthRankOne_fastInput_isLowDimCovarianceSeq`, `multiscale_ep_fastInput_resonance_counterexample`.

## Formalization Notes

* **Appendix F (`SuppFigPSD` L1437, `SuppFigFastx` L1446)**: Both captions write
  $|r(f)|^2 = 1 / (1 + 4 \pi^2 f^2 \tau^2)$, whereas $r(f) = 1 - 2 \pi \tau f i$ (`L1266`)
  satisfies $|r(f)|^2 = 1 + 4 \pi^2 \tau^2 f^2$ (`norm_sq_freqResolventFactor`) and
  $|r(f)^{-1}|^2 = (1 + 4 \pi^2 \tau^2 f^2)^{-1}$ (`norm_sq_inv_freqResolventFactor`).
* **Appendix E (`L1301`–`L1305`)**: Lines 1303–1305 assert that when $\mathbf{x}(t)$ has power at
  both low and high frequencies, low-dimensional variability can only enter at low frequencies and
  Claim `\ref{ClaimLDD}` applies. For rank $r \ge 2$ with multiscale singular values, resonance at
  $2 \pi \tau f \approx \sqrt{\sigma_1 \sigma_2}$ produces rank-one low-dimensional dynamics even
  when all singular values of $P = V^T U$ equal $1$: for $W(N) = [[0, N^9], [-N, 0]] \oplus 0$
  ($W_1 = 0$, $\tau = (2\pi)^{-1}$, $c_x(f) = (1 + |f|)^{-3/2}$), `W` is strongly low-rank of
  rank $2$, EP, and Hurwitz stable with margin $1$, yet `fastInputCov` satisfies
  `IsLowDimCovarianceSeq` (`multiscale_ep_fastInput_resonance_counterexample`). The alignment
  conclusion holds for low-pass inputs (`lowPass_claimLDD_highDimCovarianceSeq`).
-/

@[expose] public section
open Filter Matrix MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2504_13727

section PrivateHelpers
private lemma eigenvalues₀_ge_of_le_finrank {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin N)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hV : (k : ℕ) + 1 ≤ Module.finrank ℝ V)
    {c : ℝ} (hc : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ) : c ≤ hA.eigenvalues₀ k := by
  obtain ⟨x, hxV, hx1, hle⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    hA).exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace k V hV
  have hc' := hc x hxV; rw [hx1, one_pow, mul_one] at hc'
  exact hc'.trans (by simpa [Matrix.IsHermitian.eigenvalues₀] using hle)
private lemma eigenvalues₀_le_of_sub_le_finrank {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin N)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hW : N - (k : ℕ) ≤ Module.finrank ℝ W)
    {c : ℝ} (hc : ∀ x ∈ W, ⟪A.toEuclideanLin x, x⟫_ℝ ≤ c * ‖x‖ ^ 2) : hA.eigenvalues₀ k ≤ c := by
  have hkN : (k : ℕ) < N := by simpa [Fintype.card_fin] using k.isLt
  obtain ⟨V, hVdim, hVge⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    hA).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
  have hsup := (Submodule.finrank_le (V ⊔ W)).trans_eq finrank_euclideanSpace_fin
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V W
  obtain ⟨⟨y, hyVW⟩, hy_ne⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := ↥(V ⊓ W))).1 (by omega)
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 fun h ↦ hy_ne (Subtype.ext h)
  let u : EuclideanSpace ℝ (Fin N) := ‖y‖⁻¹ • y
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hyn).le, inv_mul_cancel₀ hyn.ne']
  have h1 : hA.eigenvalues₀ k ≤ ⟪A.toEuclideanLin u, u⟫_ℝ := by
    simpa [Matrix.IsHermitian.eigenvalues₀] using hVge u (Submodule.smul_mem V _ hyVW.1) hu1
  have h2 := hc u (Submodule.smul_mem W _ hyVW.2); rw [hu1, one_pow, mul_one] at h2
  exact h1.trans h2
private lemma eigenvalues₀_ge_univ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card (Fin N))) {c : ℝ}
    (hc : ∀ x : EuclideanSpace ℝ (Fin N), c * ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ) :
    c ≤ hA.eigenvalues₀ k :=
  eigenvalues₀_ge_of_le_finrank hA k ⊤
    (by have h := k.isLt; rw [finrank_top, finrank_euclideanSpace_fin]; simp at h; omega)
    fun x _ ↦ hc x
private lemma eigenvalues₀_le_univ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card (Fin N))) {c : ℝ}
    (hc : ∀ x : EuclideanSpace ℝ (Fin N), ⟪A.toEuclideanLin x, x⟫_ℝ ≤ c * ‖x‖ ^ 2) :
    hA.eigenvalues₀ k ≤ c :=
  eigenvalues₀_le_of_sub_le_finrank hA k ⊤
    (by rw [finrank_top, finrank_euclideanSpace_fin]; omega) fun x _ ↦ hc x
private lemma isHighDimCovarianceSeq_of_ratio_pos {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ N, (C N).IsHermitian) (r₀ : ℕ) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ᶠ N in atTop, ∀ (h0 : 0 < N) (j : ℕ) (hj : j < N), j < N - r₀ →
      0 < (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, h0⟩) ∧
        c * (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, h0⟩) ≤
          (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hj⟩)) :
    IsHighDimCovarianceSeq hC := by
  rw [isHighDimCovarianceSeq_iff, isLowDimCovarianceSeq_iff]
  rintro ⟨r', hr'1, _, _, hlim⟩; have h0r := hlim 0 r' (by omega) le_rfl
  have hc_le : ∀ᶠ N in atTop, c ≤ if h : r' < N ∧ 0 < N then
      (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨r', h.1⟩) /
        (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, h.2⟩) else 0 := by
    filter_upwards [hlb, eventually_gt_atTop (r' + r₀)] with N hN hgt
    have hr'N : r' < N := by omega
    have h0N : 0 < N := by omega
    rw [dite_eq_left_of_eq_true (eq_true ⟨hr'N, h0N⟩)]
    exact (le_div_iff₀ (hN h0N r' hr'N (by omega)).1).2 (hN h0N r' hr'N (by omega)).2
  linarith [ge_of_tendsto h0r hc_le]
private lemma isLowDimCovarianceSeq_of_rankOne_bounds {C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ}
    (hC : ∀ N, (C N).IsHermitian) (a : ℕ → ℝ) (B : ℝ) (ha : Tendsto a atTop atTop)
    (hbd : ∀ᶠ N in atTop, ∀ (h0 : 0 < N),
      a N ≤ (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, h0⟩) ∧
        ∀ (j : ℕ) (hj : j < N), 1 ≤ j →
          0 ≤ (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hj⟩) ∧
            (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hj⟩) ≤ B) :
    IsLowDimCovarianceSeq hC := by
  refine ⟨1, le_rfl, eventually_gt_atTop 1, ?_, ?_⟩
  · filter_upwards [hbd, (tendsto_atTop.1 ha) 1] with N hN ha1 k hk hk1
    obtain rfl : k = 0 := by omega
    linarith [(hN hk).1]
  · intro k j hk hj; obtain rfl : k = 0 := by omega
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop ha : Tendsto (fun N ↦ B / a N) _ _)
    · filter_upwards [hbd, (tendsto_atTop.1 ha) 1, eventually_gt_atTop j] with N hN ha1 hjN
      have h0N : 0 < N := by omega
      rw [dite_eq_left_of_eq_true (eq_true ⟨hjN, h0N⟩)]
      exact div_nonneg ((hN h0N).2 j hjN hj).1 (by linarith [(hN h0N).1])
    · filter_upwards [hbd, (tendsto_atTop.1 ha) 1, eventually_gt_atTop j] with N hN ha1 hjN
      have h0N : 0 < N := by omega
      rw [dite_eq_left_of_eq_true (eq_true ⟨hjN, h0N⟩)]
      have ha_pos : 0 < a N := by linarith
      exact (div_le_div_of_nonneg_left ((hN h0N).2 j hjN hj).1 ha_pos (hN h0N).1).trans
        (div_le_div_of_nonneg_right ((hN h0N).2 j hjN hj).2 ha_pos.le)
private lemma l2_opNorm_smul_complex {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖c • A‖ = ‖c‖ * ‖A‖ := by
  rw [← l2_opNorm_toEuclideanCLM, map_smul, norm_smul, l2_opNorm_toEuclideanCLM]
private lemma norm_toComplex_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by rw [← Matrix.toComplex_real, Matrix.l2_opNorm_toComplex]
private lemma norm_toLp_complex_ofReal {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 (fun i : Fin N ↦ (x i : ℂ))‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
private lemma norm_toLp_mulVec_complex_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.l2_opNorm_def]; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm (WithLp.toLp 2 v)
private lemma l2_opNorm_inv_le_of_last_singularValue {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A) {ε : ℝ} (hε : 0 < ε)
    (hle : ε ≤ A.toEuclideanLin.singularValues (N - 1)) : ‖A⁻¹‖ ≤ ε⁻¹ := by
  have hinv_sv : (A⁻¹).toEuclideanLin.singularValues 0 ≤ ε⁻¹ := by
    have hsq := (eigenvalues₀_inv_mul_transpose_self_eq_sq_singularValues A ⟨0, hN⟩).symm.trans
      (eigenvalues₀_inv_mul_transpose_self hA ⟨0, hN⟩)
    simp only [Nat.sub_zero] at hsq
    exact (sq_eq_sq₀ ((A⁻¹).toEuclideanLin.singularValues_nonneg 0)
      (inv_nonneg.2 (A.toEuclideanLin.singularValues_nonneg _))).1 hsq ▸ inv_anti₀ hε hle
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hε.le) fun x ↦ ?_
  have hmem : x ∈ (A⁻¹).toEuclideanLin.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]; simp
  exact ((A⁻¹).toEuclideanLin.norm_apply_le_singularValues_mul_norm hmem).trans
    (mul_le_mul_of_nonneg_right hinv_sv (norm_nonneg x))
private lemma aeval_charpoly_eq_zero_iff_vec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    Polynomial.aeval μ A.charpoly = 0 ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
  rw [show Polynomial.aeval μ A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval μ by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap],
    Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
private lemma integrable_div_pow_freqResolvent {τ : ℝ} {c_x : ℝ → ℝ}
    (hcx : Integrable c_x volume) (m : ℕ) :
    Integrable (fun f : ℝ ↦ c_x f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2) ^ m) volume := by
  have hcont : Continuous fun f : ℝ ↦ ((1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2) ^ m)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun f ↦ pow_ne_zero m (by positivity)
  simpa [div_eq_mul_inv, mul_comm] using hcx.bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun f ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (by positivity) m))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (2 * Real.pi * τ * f)])))
private lemma conjTranspose_freqResolvent {N : ℕ} (τ f : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal)ᴴ =
      conj (freqResolventFactor τ f) • 1 - Wᵀ.map Complex.ofReal := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [RCLike.star_def]
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
private lemma conjResolvent_mulVec_conjTranspose_transfer {N : ℕ} {τ f : ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsUnit (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal)) (v : Fin N → ℂ) :
    conj (freqResolventFactor τ f) • ((freqTransferMatrix τ W f)ᴴ *ᵥ v) -
      Wᵀ.map Complex.ofReal *ᵥ ((freqTransferMatrix τ W f)ᴴ *ᵥ v) = v := by
  let R := freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal
  have hRR : Rᴴ * (freqTransferMatrix τ W f)ᴴ = 1 := by
    change Rᴴ * (R⁻¹)ᴴ = 1; rw [← Matrix.conjTranspose_mul,
      Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).1 hu), Matrix.conjTranspose_one]
  have hmv := congrArg (· *ᵥ v) hRR
  rwa [← Matrix.mulVec_mulVec, conjTranspose_freqResolvent, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hmv
private lemma conjTranspose_transfer_mulVec_eq {N : ℕ} {τ f : ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable) {w x : Fin N → ℂ}
    (h : conj (freqResolventFactor τ f) • w - Wᵀ.map Complex.ofReal *ᵥ w = x) :
    (freqTransferMatrix τ W f)ᴴ *ᵥ x = w := by
  let R := freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal
  have hu := (Matrix.isUnit_iff_isUnit_det R).1 (isUnit_freqResolvent_sub hW τ f)
  have hHR : (freqTransferMatrix τ W f)ᴴ * Rᴴ = 1 := by
    change (R⁻¹)ᴴ * Rᴴ = 1
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv R hu, Matrix.conjTranspose_one]
  have hRh : Rᴴ *ᵥ w = x := by
    rwa [conjTranspose_freqResolvent, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← hRh, Matrix.mulVec_mulVec, hHR, Matrix.one_mulVec]
private lemma freqResolventFactor_eq (τ f : ℝ) :
    freqResolventFactor τ f = 1 - 2 * (Real.pi : ℂ) * (τ : ℂ) * (f : ℂ) * Complex.I := rfl
end PrivateHelpers

/-! ### 1. Scalar Frequency Resolvent Norm and Isotropic Zero-Lag Covariance -/
section IsotropicZeroLagCovariance
variable {N : ℕ}

/-- Squared modulus of the scalar frequency resolvent factor `1 - 2 π τ f i`. -/
theorem norm_sq_freqResolventFactor (τ f : ℝ) :
    ‖freqResolventFactor τ f‖ ^ 2 = 1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2 := by
  have hre : (freqResolventFactor τ f).re = 1 := by rw [freqResolventFactor_eq]; simp
  have him : (freqResolventFactor τ f).im = -2 * Real.pi * τ * f := by
    rw [freqResolventFactor_eq]; simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring

/-- Squared modulus of the reciprocal scalar frequency resolvent factor `(1 - 2 π τ f i)⁻¹`. -/
theorem norm_sq_inv_freqResolventFactor (τ f : ℝ) :
    ‖(freqResolventFactor τ f)⁻¹‖ ^ 2 = (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)⁻¹ := by
  rw [norm_inv, inv_pow, norm_sq_freqResolventFactor]

private lemma one_le_norm_freqResolventFactor (τ f : ℝ) : 1 ≤ ‖freqResolventFactor τ f‖ := by
  nlinarith [norm_nonneg (freqResolventFactor τ f), norm_sq_freqResolventFactor τ f,
    sq_nonneg (2 * Real.pi * τ * f)]
private lemma freqResolventFactor_ne_zero (τ f : ℝ) : freqResolventFactor τ f ≠ 0 :=
  norm_ne_zero_iff.1 (by linarith [one_le_norm_freqResolventFactor τ f])

/-- Real zero-lag stationary covariance matrix under spatially independent identically distributed
inputs with scalar power spectral density `c_x`. -/
noncomputable def fastInputCov (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (c_x : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∫ f : ℝ, c_x f * ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j).re

/-- Unapplied definitional expansion of `fastInputCov`. -/
theorem fastInputCov_def (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (c_x : ℝ → ℝ) :
    fastInputCov τ W c_x = Matrix.of fun i j ↦
      ∫ f : ℝ, c_x f * ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j).re := rfl

/-- Entrywise evaluation of `fastInputCov`. -/
@[simp, grind =]
theorem fastInputCov_apply (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (c_x : ℝ → ℝ) (i j : Fin N) :
    fastInputCov τ W c_x i j =
      ∫ f : ℝ, c_x f * ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j).re := rfl

/-- Symmetry of `fastInputCov` for arbitrary time constant, connectivity, and scalar weight. -/
theorem isHermitian_fastInputCov (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (c_x : ℝ → ℝ) :
    (fastInputCov τ W c_x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, fastInputCov_apply]
  refine congrArg (integral volume) (funext fun f ↦ congrArg (c_x f * ·) ?_)
  have hH := Matrix.isHermitian_mul_conjTranspose_self (freqTransferMatrix τ W f)
  have hij : (freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) j i =
      star ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH j) i).symm
  rw [hij, RCLike.star_def, Complex.conj_re]

private lemma integrable_fastInputCov_complex_entry {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {c_x : ℝ → ℝ} (hcx : Integrable c_x volume) (i j : Fin N) :
    Integrable (fun f : ℝ ↦
      (c_x f : ℂ) * (freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j) volume := by
  have hH := continuous_freqTransferMatrix τ hW
  have h_el : ∀ a b : Fin N, Continuous fun f ↦ freqTransferMatrix τ W f a b :=
    fun a b ↦ hH.matrix_elem a b
  have hcont : Continuous fun f ↦ (freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop
  let B : ℝ := ∑ k : Fin N,
    (∫ v : ℝ, ‖causalGreenKernel τ W v i k‖) * (∫ v : ℝ, ‖causalGreenKernel τ W v j k‖)
  simpa [mul_comm] using (Complex.ofRealCLM.integrable_comp hcx).bdd_mul
    hcont.aestronglyMeasurable (c := B) (Filter.Eventually.of_forall fun f ↦ by
      rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Matrix.conjTranspose_apply, RCLike.star_def, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_freqTransferMatrix_entry_le hτ hW f i k)
        (norm_freqTransferMatrix_entry_le hτ hW f j k) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_freqTransferMatrix_entry_le hτ hW f i k)))
private lemma integrable_fastInputCov_entry {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {c_x : ℝ → ℝ} (hcx : Integrable c_x volume) (i j : Fin N) :
    Integrable (fun f : ℝ ↦
      c_x f * ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j).re) volume := by
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
    Complex.reCLM.integrable_comp (integrable_fastInputCov_complex_entry hτ hW hcx i j)
private lemma fastInputCov_quad_eq_sum {τ : ℝ} (W : Matrix (Fin N) (Fin N) ℝ)
    (c_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (f : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      c_x f * ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j).re * (x j * x i)) =
      c_x f * ‖WithLp.toLp 2 ((freqTransferMatrix τ W f)ᴴ *ᵥ fun i ↦ (x i : ℂ))‖ ^ 2 := by
  let H := freqTransferMatrix τ W f; let xC : Fin N → ℂ := fun i ↦ (x i : ℂ)
  have h1 : (∑ i, ∑ j, (H * Hᴴ) i j * (x j : ℂ) * (x i : ℂ)) =
      ∑ k, conj ((Hᴴ *ᵥ xC) k) * (Hᴴ *ᵥ xC) k := by
    have hL : (∑ i, ∑ j, (H * Hᴴ) i j * (x j : ℂ) * (x i : ℂ)) =
        ∑ i, ∑ j, ∑ k, H i k * conj (H j k) * (x j : ℂ) * (x i : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
    have hR : (∑ k, conj ((Hᴴ *ᵥ xC) k) * (Hᴴ *ᵥ xC) k) =
        ∑ k, ∑ i, ∑ j, H i k * conj (H j k) * (x j : ℂ) * (x i : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, xC, RCLike.star_def,
          map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hL.trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans hR.symm))
  have hre : (∑ i, ∑ j, ((H * Hᴴ) i j).re * (x j * x i)) =
      (∑ k, conj ((Hᴴ *ᵥ xC) k) * (Hᴴ *ᵥ xC) k).re := by rw [← h1]; simp [Complex.mul_re, mul_assoc]
  calc (∑ i, ∑ j, c_x f * ((H * Hᴴ) i j).re * (x j * x i))
      = c_x f * ∑ i, ∑ j, ((H * Hᴴ) i j).re * (x j * x i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c_x f * ‖WithLp.toLp 2 (Hᴴ *ᵥ xC)‖ ^ 2 := by
        rw [hre, EuclideanSpace.norm_sq_eq]; congr 1
        simp [mul_comm (conj _), Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
private lemma integrable_fastInputCov_quad {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {c_x : ℝ → ℝ} (hcx : Integrable c_x volume) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun f : ℝ ↦
      c_x f * ‖WithLp.toLp 2 ((freqTransferMatrix τ W f)ᴴ *ᵥ fun i ↦ (x i : ℂ))‖ ^ 2) volume :=
  (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_fastInputCov_entry hτ hW hcx i j).mul_const (x j * x i)).congr
    (Filter.Eventually.of_forall (fastInputCov_quad_eq_sum W c_x x))

/-- Quadratic form of `fastInputCov` as the frequency integral of `‖H(f)ᴴ x‖²`. -/
theorem inner_fastInputCov_eq_integral {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {c_x : ℝ → ℝ} (hcx : Integrable c_x volume) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪(fastInputCov τ W c_x).toEuclideanLin x, x⟫_ℝ =
      ∫ f : ℝ, c_x f * ‖WithLp.toLp 2 ((freqTransferMatrix τ W f)ᴴ *ᵥ fun i ↦ (x i : ℂ))‖ ^ 2 := by
  have hin : ⟪(fastInputCov τ W c_x).toEuclideanLin x, x⟫_ℝ = ∑ i : Fin N, ∑ j : Fin N,
      (∫ f : ℝ, c_x f * ((freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j).re) *
        (x j * x i) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      fastInputCov_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hin]; simp_rw [← integral_mul_const]
  rw [← Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
      (integrable_fastInputCov_entry hτ hW hcx i j).mul_const _,
    ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_fastInputCov_entry hτ hW hcx i j).mul_const _]
  exact integral_congr_ae (Filter.Eventually.of_forall (fastInputCov_quad_eq_sum W c_x x))

/-- Positive semidefiniteness of `fastInputCov` for Hurwitz-stable `W - 1` and nonnegative `c_x`. -/
theorem posSemidef_fastInputCov {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {c_x : ℝ → ℝ} (hcx : Integrable c_x volume) (hnn : ∀ f, 0 ≤ c_x f) :
    (fastInputCov τ W c_x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fastInputCov τ W c_x, fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (fastInputCov τ W c_x *ᵥ x) =
    ⟪(fastInputCov τ W c_x).toEuclideanLin (WithLp.toLp 2 x), WithLp.toLp 2 x⟫_ℝ by
      simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct],
    inner_fastInputCov_eq_integral hτ hW hcx (WithLp.toLp 2 x)]
  exact integral_nonneg fun f ↦ mul_nonneg (hnn f) (sq_nonneg _)

/-- Conjugate-symmetry identity `H(-f) = conj(H(f))` for the frequency transfer matrix. -/
theorem conj_freqTransferMatrix (τ f : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    freqTransferMatrix τ W (-f) = (freqTransferMatrix τ W f).map star := by
  let R : ℝ → Matrix (Fin N) (Fin N) ℂ := fun g ↦
    freqResolventFactor τ g • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal
  have hR : R (-f) = RingHom.mapMatrix (starRingEnd ℂ) (R f) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [R, freqResolventFactor_eq, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.map_apply, RingHom.mapMatrix_apply, smul_eq_mul, mul_one,
        Complex.ofReal_neg, map_sub, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    · simp [R, hij]
  have hinv : (RingHom.mapMatrix (starRingEnd ℂ) (R f))⁻¹ =
      RingHom.mapMatrix (starRingEnd ℂ) (R f)⁻¹ := by
    rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]; ext i j; simp
  change (R (-f))⁻¹ = (R f)⁻¹.map star; rw [hR, hinv]; rfl

/-- Complexified `fastInputCov` equals the complex frequency-domain covariance integral whenever
`W - 1` is Hurwitz stable and `c_x` is integrable and even. -/
theorem fastInputCov_map_ofReal_eq_paperIntegral {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    {c_x : ℝ → ℝ} (hcx : Integrable c_x volume) (heven : ∀ f, c_x (-f) = c_x f) :
    (fastInputCov τ W c_x).map Complex.ofReal = Matrix.of fun i j ↦
      ∫ f : ℝ,
        (freqTransferMatrix τ W f * ((c_x f : ℂ) • 1) * (freqTransferMatrix τ W f)ᴴ) i j := by
  ext i j; simp only [Matrix.map_apply, fastInputCov_apply, Matrix.of_apply]
  let G : ℝ → ℂ := fun f ↦
    (c_x f : ℂ) * (freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ) i j
  have hG_int : Integrable G volume := integrable_fastInputCov_complex_entry hτ hW hcx i j
  simp_rw [show ∀ f : ℝ, (freqTransferMatrix τ W f * ((c_x f : ℂ) • 1) *
      (freqTransferMatrix τ W f)ᴴ) i j = G f from fun f ↦ by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]]
  have hG_sym : ∀ f : ℝ, G (-f) = conj (G f) := fun f ↦ by
    dsimp only [G]; rw [heven f, conj_freqTransferMatrix τ f W, map_mul, Complex.conj_ofReal]
    congr 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  have him_zero : (∫ f : ℝ, (G f).im) = 0 := by
    have hneg := integral_neg_eq_self (fun f : ℝ ↦ (G f).im) volume
    rw [show (fun f : ℝ ↦ (G (-f)).im) = fun f : ℝ ↦ -(G f).im from
      funext fun f ↦ by rw [hG_sym f, Complex.conj_im], integral_neg] at hneg; linarith
  rw [← Complex.re_add_im (∫ f : ℝ, G f),
    show (∫ f : ℝ, G f).re = ∫ f : ℝ, (G f).re by
      simpa using (Complex.reCLM.integral_comp_comm hG_int).symm,
    show (∫ f : ℝ, G f).im = ∫ f : ℝ, (G f).im by
      simpa using (Complex.imCLM.integral_comp_comm hG_int).symm, him_zero]
  simp [G, Complex.mul_re]
end IsotropicZeroLagCovariance

/-! ### 2. High-Frequency Resolvent Regime and Purely High-Frequency High-Dimensionality -/
section HighFrequencyRegime

/-- Invertibility of `(1 - 2 π τ f i) I - W` at high frequencies where `‖W‖ < ‖1 - 2 π τ f i‖`. -/
theorem isUnit_freqResolvent_of_norm_lt {N : ℕ} {τ f : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (h : ‖W‖ < ‖freqResolventFactor τ f‖) :
    IsUnit (freqResolventFactor τ f • (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv0, hRv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hvlp_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.2 fun h0 ↦ hv0 (by
    ext i; exact congrArg (fun u : EuclideanSpace ℂ (Fin N) ↦ u i) h0)
  have hWv : W.map Complex.ofReal *ᵥ v = freqResolventFactor τ f • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hRv
    exact hRv.symm
  have hnorm_eq : ‖freqResolventFactor τ f‖ * ‖WithLp.toLp 2 v‖ =
      ‖WithLp.toLp 2 (W.map Complex.ofReal *ᵥ v)‖ := by rw [hWv, WithLp.toLp_smul, norm_smul]
  have hle := norm_toComplex_eq W ▸ norm_toLp_mulVec_complex_le (W.map Complex.ofReal) v; nlinarith

/-- Quantitative high-frequency operator-norm bound comparing `H(f) H(f)ᴴ` to the isotropic
multiple `(1 + 4 π² τ² f²)⁻¹ I` whenever `‖W‖ < ‖1 - 2 π τ f i‖`. -/
theorem norm_freqTransferMatrix_mul_conjTranspose_sub_inv_le {N : ℕ} {τ f : ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (h : ‖W‖ < ‖freqResolventFactor τ f‖) :
    ‖freqTransferMatrix τ W f * (freqTransferMatrix τ W f)ᴴ -
        ((1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)⁻¹ : ℂ) • 1‖ ≤
      ‖W‖ * (2 * ‖freqResolventFactor τ f‖ - ‖W‖) /
        ((1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2) * (‖freqResolventFactor τ f‖ - ‖W‖) ^ 2) := by
  let r := freqResolventFactor τ f; let WC := W.map Complex.ofReal
  let R := r • (1 : Matrix (Fin N) (Fin N) ℂ) - WC
  let H := freqTransferMatrix τ W f; let H₀ : Matrix (Fin N) (Fin N) ℂ := r⁻¹ • 1
  have hr0 : r ≠ 0 := freqResolventFactor_ne_zero τ f
  have hr_pos : 0 < ‖r‖ := (norm_nonneg W).trans_lt h
  have hsub_pos : 0 < ‖r‖ - ‖W‖ := sub_pos.2 h
  have hHR : H * R = 1 := Matrix.nonsing_inv_mul R
    ((Matrix.isUnit_iff_isUnit_det R).1 (isUnit_freqResolvent_of_norm_lt h))
  have hdiff : H - H₀ = r⁻¹ • (H * WC) := by
    have h1 : r • H - H * WC = 1 := by
      simpa [R, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hHR
    calc H - H₀ = r⁻¹ • (r • H - 1) := by rw [smul_sub, smul_smul, inv_mul_cancel₀ hr0, one_smul]
      _ = r⁻¹ • (H * WC) := by rw [← h1, sub_sub_cancel]
  have hH₀_le : ‖H₀‖ ≤ ‖r‖⁻¹ := by
    rw [l2_opNorm_smul_complex, norm_inv]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (inv_nonneg.2 hr_pos.le)).trans_eq
      (mul_one _)
  have hdiff_mul : ‖H - H₀‖ ≤ ‖r‖⁻¹ * (‖H‖ * ‖W‖) := by
    rw [hdiff, l2_opNorm_smul_complex, norm_inv]
    exact mul_le_mul_of_nonneg_left (norm_toComplex_eq W ▸ Matrix.l2_opNorm_mul H WC)
      (inv_nonneg.2 hr_pos.le)
  have hH_le : ‖H‖ ≤ (‖r‖ - ‖W‖)⁻¹ := by
    have hadd : ‖H‖ ≤ ‖H₀‖ + ‖H - H₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le H₀ (H - H₀)
    have h2 := mul_le_mul_of_nonneg_left (hadd.trans (add_le_add hH₀_le hdiff_mul)) hr_pos.le
    rw [mul_add, mul_inv_cancel₀ hr_pos.ne', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at h2
    exact inv_eq_one_div (‖r‖ - ‖W‖) ▸ (le_div_iff₀ hsub_pos).2 (by linarith)
  have hdiff_le : ‖H - H₀‖ ≤ ‖W‖ / (‖r‖ * (‖r‖ - ‖W‖)) :=
    (hdiff_mul.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hH_le (norm_nonneg W)) (inv_nonneg.2 hr_pos.le))).trans_eq
      (by field_simp [hr_pos.ne', hsub_pos.ne'])
  have hH₀_prod : H₀ * H₀ᴴ = ((1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)⁻¹ : ℂ) • 1 := by
    dsimp only [H₀]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, RCLike.star_def, map_inv₀, ← mul_inv, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, show ‖r‖ ^ 2 = _ from norm_sq_freqResolventFactor τ f]
    push_cast; rfl
  rw [← hH₀_prod, show H * Hᴴ - H₀ * H₀ᴴ = (H - H₀) * Hᴴ + H₀ * (H - H₀)ᴴ by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]; abel]
  have hb1 := (Matrix.l2_opNorm_mul (H - H₀) Hᴴ).trans (mul_le_mul hdiff_le
    (Matrix.l2_opNorm_conjTranspose H ▸ hH_le) (norm_nonneg _) (by positivity))
  have hb2 := (Matrix.l2_opNorm_mul H₀ (H - H₀)ᴴ).trans (mul_le_mul hH₀_le
    (Matrix.l2_opNorm_conjTranspose (H - H₀) ▸ hdiff_le) (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  rw [← norm_sq_freqResolventFactor τ f]
  change ‖W‖ / (‖r‖ * (‖r‖ - ‖W‖)) * (‖r‖ - ‖W‖)⁻¹ + ‖r‖⁻¹ * (‖W‖ / (‖r‖ * (‖r‖ - ‖W‖))) =
    ‖W‖ * (2 * ‖r‖ - ‖W‖) / (‖r‖ ^ 2 * (‖r‖ - ‖W‖) ^ 2)
  field_simp [hr_pos.ne', hsub_pos.ne']; ring

/-- Purely high-frequency inputs (`c_x N f = 0` whenever `‖1 - 2 π τ f i‖ < α ‖W N‖` with `1 < α`)
generate high-dimensional network covariance regardless of the structure of `W N`. -/
theorem highFreq_fastInput_highDimCovarianceSeq {τ α : ℝ} (hτ : 0 < τ) (hα : 1 < α)
    (W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (c_x : ℕ → ℝ → ℝ)
    (hW : ∀ᶠ N in atTop, (W N - 1).IsHurwitzStable)
    (hcx_int : ∀ᶠ N in atTop, Integrable (c_x N) volume)
    (hcx_nn : ∀ᶠ N in atTop, ∀ f, 0 ≤ c_x N f)
    (hsupp : ∀ᶠ N in atTop, ∀ f, ‖freqResolventFactor τ f‖ < α * ‖W N‖ → c_x N f = 0)
    (hpos : ∀ᶠ N in atTop, 0 < ∫ f : ℝ, c_x N f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)) :
    IsHighDimCovarianceSeq (fun N ↦ isHermitian_fastInputCov τ (W N) (c_x N)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1m : 0 < 1 - α⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hα)
  have h1p : 0 < 1 + α⁻¹ := by positivity
  let ratio : ℝ := ((1 - α⁻¹) / (1 + α⁻¹)) ^ 2
  refine isHighDimCovarianceSeq_of_ratio_pos
    (fun N ↦ isHermitian_fastInputCov τ (W N) (c_x N)) 0 (c := ratio) (by positivity) ?_
  filter_upwards [hW, hcx_int, hcx_nn, hsupp, hpos] with N hWN hcxN hnnN hsuppN hposN h0N j hjN _
  let Ihf : ℝ := ∫ f : ℝ, c_x N f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)
  have hg_int : Integrable (fun f ↦ c_x N f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)) volume := by
    simpa only [pow_one] using integrable_div_pow_freqResolvent (τ := τ) hcxN 1
  have hWt_norm : ‖(W N)ᵀ.map Complex.ofReal‖ = ‖W N‖ := by
    rw [norm_toComplex_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin N),
      ((1 + α⁻¹)⁻¹ ^ 2 * Ihf) * ‖x‖ ^ 2 ≤
          ⟪(fastInputCov τ (W N) (c_x N)).toEuclideanLin x, x⟫_ℝ ∧
        ⟪(fastInputCov τ (W N) (c_x N)).toEuclideanLin x, x⟫_ℝ ≤
          ((1 - α⁻¹)⁻¹ ^ 2 * Ihf) * ‖x‖ ^ 2 := by
    intro x; rw [inner_fastInputCov_eq_integral hτ hWN hcxN x]
    let xC : Fin N → ℂ := fun i ↦ (x i : ℂ)
    have hxC_norm : ‖WithLp.toLp 2 xC‖ = ‖x‖ := norm_toLp_complex_ofReal x
    have hpt : ∀ f : ℝ,
        (1 + α⁻¹)⁻¹ ^ 2 * ‖x‖ ^ 2 * (c_x N f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)) ≤
            c_x N f * ‖WithLp.toLp 2 ((freqTransferMatrix τ (W N) f)ᴴ *ᵥ xC)‖ ^ 2 ∧
          c_x N f * ‖WithLp.toLp 2 ((freqTransferMatrix τ (W N) f)ᴴ *ᵥ xC)‖ ^ 2 ≤
            (1 - α⁻¹)⁻¹ ^ 2 * ‖x‖ ^ 2 * (c_x N f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2)) := by
      intro f; rcases lt_or_ge ‖freqResolventFactor τ f‖ (α * ‖W N‖) with hlt | hge
      · simp [hsuppN f hlt]
      · let r := freqResolventFactor τ f; let w := (freqTransferMatrix τ (W N) f)ᴴ *ᵥ xC
        have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_freqResolventFactor τ f)
        have heq_w := conjResolvent_mulVec_conjTranspose_transfer
          (isUnit_freqResolvent_sub hWN τ f) xC
        have hWw_le := (hWt_norm ▸ norm_toLp_mulVec_complex_le _ w).trans
          (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hα0).2 hge) (norm_nonneg _))
        have hrw_norm : ‖WithLp.toLp 2 (conj r • w)‖ = ‖r‖ * ‖WithLp.toLp 2 w‖ := by
          rw [WithLp.toLp_smul, norm_smul, RCLike.norm_conj]
        have hx_le : ‖x‖ ≤ (1 + α⁻¹) * ‖r‖ * ‖WithLp.toLp 2 w‖ := by
          have htri := norm_sub_le (WithLp.toLp 2 (conj r • w))
            (WithLp.toLp 2 ((W N)ᵀ.map Complex.ofReal *ᵥ w))
          rw [← WithLp.toLp_sub, heq_w, hxC_norm, hrw_norm] at htri; linarith
        have hw_le : (1 - α⁻¹) * ‖r‖ * ‖WithLp.toLp 2 w‖ ≤ ‖x‖ := by
          have htri := norm_add_le (WithLp.toLp 2 (conj r • w - (W N)ᵀ.map Complex.ofReal *ᵥ w))
            (WithLp.toLp 2 ((W N)ᵀ.map Complex.ofReal *ᵥ w))
          rw [← WithLp.toLp_add, sub_add_cancel, hrw_norm, heq_w, hxC_norm] at htri; linarith
        have hden_eq := (norm_sq_freqResolventFactor τ f).symm
        have hlow_w : (1 + α⁻¹)⁻¹ * ‖x‖ / ‖r‖ ≤ ‖WithLp.toLp 2 w‖ := by
          rw [div_le_iff₀ hr_pos, inv_mul_le_iff₀ h1p]; linarith
        have hupp_w : ‖WithLp.toLp 2 w‖ ≤ (1 - α⁻¹)⁻¹ * ‖x‖ / ‖r‖ := by
          rw [le_div_iff₀ hr_pos, le_inv_mul_iff₀ h1m]; linarith
        exact ⟨(by rw [hden_eq]; ring : _ = c_x N f * ((1 + α⁻¹)⁻¹ * ‖x‖ / ‖r‖) ^ 2).trans_le
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow_w 2) (hnnN f)),
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hupp_w 2)
            (hnnN f)).trans_eq (by rw [hden_eq]; ring)⟩
    have hq_int := integrable_fastInputCov_quad hτ hWN hcxN x
    refine ⟨?_, (integral_mono hq_int (hg_int.const_mul _) fun f ↦ (hpt f).2).trans_eq
      (by rw [integral_const_mul]; ring)⟩
    calc ((1 + α⁻¹)⁻¹ ^ 2 * Ihf) * ‖x‖ ^ 2 = ((1 + α⁻¹)⁻¹ ^ 2 * ‖x‖ ^ 2) * Ihf := by ring
      _ = _ := by dsimp only [Ihf]; rw [← integral_const_mul]
      _ ≤ _ := integral_mono (hg_int.const_mul _) hq_int fun f ↦ (hpt f).1
  let hCN := isHermitian_fastInputCov τ (W N) (c_x N)
  let k0 : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩
  let kj : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩
  refine ⟨lt_of_lt_of_le (by positivity) (eigenvalues₀_ge_univ hCN k0 fun x ↦ (hquad x).1), ?_⟩
  calc ratio * hCN.eigenvalues₀ k0
      ≤ ratio * ((1 - α⁻¹)⁻¹ ^ 2 * Ihf) :=
        mul_le_mul_of_nonneg_left (eigenvalues₀_le_univ hCN k0 fun x ↦ (hquad x).2) (by positivity)
    _ = (1 + α⁻¹)⁻¹ ^ 2 * Ihf := by dsimp only [ratio]; field_simp [h1m.ne', h1p.ne']
    _ ≤ hCN.eigenvalues₀ kj := eigenvalues₀_ge_univ hCN kj fun x ↦ (hquad x).1
end HighFrequencyRegime

/-! ### 3. Low-Frequency Bandlimited Alignment and Orthogonal Rank-One Broadband Regimes -/
section LowPassAndRankOneBroadband

private lemma integrable_div_norm_freqResolvent_add_sq {τ ρ : ℝ} (hρ0 : 0 ≤ ρ) {c_x : ℝ → ℝ}
    (hcx : Integrable c_x volume) :
    Integrable (fun f : ℝ ↦ c_x f / (‖freqResolventFactor τ f‖ + ρ) ^ 2) volume := by
  have hrf_cont : Continuous fun f : ℝ ↦ freqResolventFactor τ f := by
    rw [funext (freqResolventFactor_eq τ)]; fun_prop
  have hcont : Continuous fun f : ℝ ↦ ((‖freqResolventFactor τ f‖ + ρ) ^ 2)⁻¹ :=
    Continuous.inv₀ (((continuous_norm.comp hrf_cont).add continuous_const).pow 2)
      fun f ↦ pow_ne_zero 2 (by linarith [one_le_norm_freqResolventFactor τ f])
  simpa [div_eq_mul_inv, mul_comm] using hcx.bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun f ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [one_le_norm_freqResolventFactor τ f])))

/-- Universal bulk lower bound on eigenvalues of `fastInputCov`: when `W = W₀ + W₁` with rank-`r`
compact SVD `D.IsCompactSVD W₀` and `‖W₁‖ ≤ ρ`, every eigenvalue at index `k < N - r` is bounded
below by `∫ f, c_x f / (‖freqResolventFactor τ f‖ + ρ) ^ 2` across all input frequencies. -/
theorem eigenvalues₀_fastInputCov_ge_of_lt_sub_rank {N r : ℕ} {τ ρ : ℝ} (hτ : 0 < τ)
    {D : CompactSVD N N r} {W₀ W₁ W : Matrix (Fin N) (Fin N) ℝ}
    (hW_eq : W = W₀ + W₁) (hD : D.IsCompactSVD W₀) (hW₁ : ‖W₁‖ ≤ ρ)
    (hW_st : (W - 1).IsHurwitzStable) {c_x : ℝ → ℝ} (hcx_int : Integrable c_x volume)
    (hcx_nn : ∀ f, 0 ≤ c_x f) (k : Fin (Fintype.card (Fin N))) (hk : (k : ℕ) < N - r) :
    (∫ f : ℝ, c_x f / (‖freqResolventFactor τ f‖ + ρ) ^ 2) ≤
      (isHermitian_fastInputCov τ W c_x).eigenvalues₀ k := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg W₁).trans hW₁
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (LinearMap.range D.V.toEuclideanLin)ᗮ
  have hdim_V : Module.finrank ℝ (LinearMap.range D.V.toEuclideanLin) ≤ r :=
    (LinearMap.finrank_range_le D.V.toEuclideanLin).trans_eq finrank_euclideanSpace_fin
  have horth_dim := (LinearMap.range D.V.toEuclideanLin).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at horth_dim
  have hW₀_eq : W₀ = D.U * Matrix.diagonal D.s * D.Vᵀ :=
    ((CompactSVD.isCompactSVD_def D W₀).1 hD).2.2.2
  have hW₁t_norm : ‖W₁ᵀ.map Complex.ofReal‖ ≤ ρ := by
    rwa [norm_toComplex_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose]
  refine eigenvalues₀_ge_of_le_finrank (isHermitian_fastInputCov τ W c_x) k S
    (by dsimp only [S]; omega) fun x hxS ↦ ?_
  have hVtx : D.Vᵀ *ᵥ x.ofLp = 0 := by
    ext j
    have hin0 : ⟪D.V.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)), x⟫_ℝ = 0 := hxS _ ⟨_, rfl⟩
    simpa [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Pi.single_apply, mul_comm] using hin0
  let xC : Fin N → ℂ := fun i ↦ (x i : ℂ); let xC_lp : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 xC
  rw [inner_fastInputCov_eq_integral hτ hW_st hcx_int x, ← integral_mul_const]
  refine integral_mono ((integrable_div_norm_freqResolvent_add_sq hρ0 hcx_int).mul_const _)
    (integrable_fastInputCov_quad hτ hW_st hcx_int x) fun f ↦ ?_
  let r_f := freqResolventFactor τ f; let w := (freqTransferMatrix τ W f)ᴴ *ᵥ xC
  let y : Fin N → ℂ := conj r_f • w - W₁ᵀ.map Complex.ofReal *ᵥ w
  have hy_eq : y = xC + W₀ᵀ.map Complex.ofReal *ᵥ w := by
    have heq := conjResolvent_mulVec_conjTranspose_transfer (isUnit_freqResolvent_sub hW_st τ f) xC
    have hWt : Wᵀ.map Complex.ofReal =
        W₀ᵀ.map Complex.ofReal + W₁ᵀ.map Complex.ofReal := by rw [hW_eq]; ext a b; simp
    rw [hWt, Matrix.add_mulVec] at heq
    ext i; have hi := congrFun heq i
    dsimp only [y, r_f, w, Pi.add_apply, Pi.sub_apply] at hi ⊢; linear_combination hi
  have horth_W₀ : ⟪xC_lp, WithLp.toLp 2 (W₀ᵀ.map Complex.ofReal *ᵥ w)⟫_ℂ = 0 := by
    have hW₀t_map : W₀ᵀ.map Complex.ofReal =
        D.V.map Complex.ofReal * (Matrix.diagonal D.s * D.Uᵀ).map Complex.ofReal := by
      rw [hW₀_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      ext a b; simp [Matrix.mul_apply]
    let z : Fin r → ℂ := (Matrix.diagonal D.s * D.Uᵀ).map Complex.ofReal *ᵥ w
    rw [show W₀ᵀ.map Complex.ofReal *ᵥ w = D.V.map Complex.ofReal *ᵥ z by
      rw [hW₀t_map, ← Matrix.mulVec_mulVec], PiLp.inner_apply]
    simp only [xC_lp, xC, RCLike.inner_apply, Complex.conj_ofReal, Matrix.mulVec, dotProduct,
      Matrix.map_apply, mul_comm _ (x _ : ℂ), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hl0 : (∑ i : Fin N, D.V i l * x i) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hVtx l
    calc (∑ i : Fin N, (x i : ℂ) * ((D.V i l : ℂ) * z l))
        = ((∑ i : Fin N, D.V i l * x i : ℝ) : ℂ) * z l := by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      _ = 0 := by rw [hl0]; simp
  have hin_y : ⟪xC_lp, WithLp.toLp 2 y⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hy_eq, WithLp.toLp_add, inner_add_right, horth_W₀, add_zero, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [xC_lp, xC, RCLike.inner_apply, Complex.conj_ofReal]
    simp [sq]
  have hy_norm : ‖WithLp.toLp 2 y‖ ≤ (‖r_f‖ + ρ) * ‖WithLp.toLp 2 w‖ := by
    dsimp only [y]; rw [WithLp.toLp_sub]; refine (norm_sub_le _ _).trans ?_
    rw [WithLp.toLp_smul, norm_smul, RCLike.norm_conj, add_mul]; gcongr
    exact (norm_toLp_mulVec_complex_le _ w).trans
      (mul_le_mul_of_nonneg_right hW₁t_norm (norm_nonneg _))
  have hx_le : ‖x‖ ≤ (‖r_f‖ + ρ) * ‖WithLp.toLp 2 w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · rw [← hx0]; positivity
    · have hcs := norm_inner_le_norm (𝕜 := ℂ) xC_lp (WithLp.toLp 2 y)
      rw [hin_y, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        norm_toLp_complex_ofReal, sq] at hcs
      exact (le_of_mul_le_mul_left hcs hx_pos).trans hy_norm
  have hdiv_le : ‖x‖ / (‖r_f‖ + ρ) ≤ ‖WithLp.toLp 2 w‖ :=
    (div_le_iff₀ (by linarith [one_le_norm_freqResolventFactor τ f])).2 (by linarith)
  calc c_x f / (‖r_f‖ + ρ) ^ 2 * ‖x‖ ^ 2 = c_x f * (‖x‖ / (‖r_f‖ + ρ)) ^ 2 := by rw [div_pow]; ring
    _ ≤ c_x f * ‖WithLp.toLp 2 w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le 2) (hcx_nn f)

/-- Uniform low-frequency transfer-matrix norm bound when the alignment matrix `Vᵀ U` has smallest
singular value uniformly bounded away from zero. -/
theorem exists_lowPass_cutoff_norm_freqTransferMatrix_le {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {τ ρ d : ℝ} (hτ : 0 < τ) (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    (hP : ∃ c₀ > 0, ∀ᶠ N in atTop,
      c₀ ≤ ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues (r - 1)) :
    ∃ f₀ M : ℝ, 0 < f₀ ∧ 0 < M ∧
      ∀ᶠ N in atTop, ∀ f ∈ Set.Icc (-f₀) f₀, ‖freqTransferMatrix τ (W N) f‖ ≤ M := by
  let f_sv : ℕ → ℝ := fun N ↦ (1 - W N).toEuclideanLin.singularValues (N - 1)
  have hε_ex : ∃ ε₀ > 0, ∀ᶠ N in atTop, ε₀ ≤ f_sv N := by
    by_contra hnot; push Not at hnot
    have hfreq : ∀ k M : ℕ, ∃ N ≥ M, f_sv N < ((k : ℝ) + 1)⁻¹ :=
      fun k ↦ by simpa [frequently_atTop] using hnot ((k : ℝ) + 1)⁻¹ (by positivity)
    let step : ℕ → ℕ → ℕ := fun k M ↦ Classical.choose (hfreq k M)
    have hstep : ∀ k M : ℕ, M ≤ step k M ∧ f_sv (step k M) < ((k : ℝ) + 1)⁻¹ :=
      fun k M ↦ Classical.choose_spec (hfreq k M)
    let φ : ℕ → ℕ := Nat.rec (step 0 0) fun n prev ↦ step (n + 1) (prev + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hstep (n + 1) (φ n + 1)).1
    have hφ_small : ∀ n : ℕ, f_sv (φ n) ≤ ((n : ℝ) + 1)⁻¹ := by
      rintro (_ | n); · exact (hstep 0 0).2.le
      · exact_mod_cast (hstep (n + 1) (φ n + 1)).2.le
    have hfn_nn : ∀ N : ℕ, 0 ≤ f_sv N := fun N ↦ (1 - W N).toEuclideanLin.singularValues_nonneg _
    have hsmall : Tendsto (fun n ↦ f_sv (φ n)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ hfn_nn (φ n)) hφ_small (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    have hP0 := alignmentSingular_of_tendsto_last_singularValue_subseq hr D W₁ W hW hD hs hρ0 hρ1
      hW₁ hd0 hd hφ_mono.tendsto_atTop hsmall
    obtain ⟨c₀, hc₀, hc₀_ev⟩ := hP; linarith [ge_of_tendsto hP0 (hφ_mono.tendsto_atTop hc₀_ev)]
  obtain ⟨ε₀, hε₀, hε_ev⟩ := hε_ex
  let M₀ : ℝ := ε₀⁻¹; have hM₀ : 0 < M₀ := inv_pos.2 hε₀; let f₀ : ℝ := (4 * Real.pi * τ * M₀)⁻¹
  refine ⟨f₀, 2 * M₀, by positivity, by positivity, ?_⟩
  filter_upwards [hε_ev, hd, eventually_ge_atTop 1] with N hεN hdN hN1 f hf
  have h1u : IsUnit (1 - W N) := hdN.isUnit_one_sub
  have hinv_le : ‖(1 - W N)⁻¹‖ ≤ M₀ := l2_opNorm_inv_le_of_last_singularValue hN1 h1u hε₀ hεN
  have hq_le : 2 * Real.pi * |τ * f| * ‖(1 - W N)⁻¹‖ ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hτ]
    calc 2 * Real.pi * (τ * |f|) * ‖(1 - W N)⁻¹‖ ≤ 2 * Real.pi * (τ * f₀) * M₀ := by
          gcongr; exact abs_le.2 hf
      _ = 1 / 2 := by dsimp only [f₀]; field_simp [Real.pi_ne_zero, hτ.ne', hM₀.ne']; ring
  exact (norm_freqTransferMatrix_le_of_lt h1u
    (isUnit_freqResolvent_sub hdN.isHurwitzStable_sub_one τ f) (by linarith)).trans
    ((div_le_div₀ hM₀.le hinv_le (by norm_num : (0 : ℝ) < 1 - 1 / 2) (by linarith)).trans_eq
      (by ring))

/-- Low-pass bandlimited alignment criterion: when the smallest singular value of `Vᵀ U` stays
bounded away from zero, there exists a positive cutoff frequency `f₀ > 0` such that any sequence of
integrable nonnegative spectral densities supported on `[-f₀, f₀]` with positive total power yields
high-dimensional network dynamics (`IsHighDimCovarianceSeq`). -/
theorem lowPass_claimLDD_highDimCovarianceSeq {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    {τ ρ d : ℝ} (hτ : 0 < τ) (hW : ∀ᶠ N in atTop, W N = (D N).eval + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (D N).eval)
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ)
    (hd0 : 0 < d) (hd : ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d)
    (hP : ∃ c₀ > 0, ∀ᶠ N in atTop,
      c₀ ≤ ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues (r - 1)) :
    ∃ f₀ > 0, ∀ c_x : ℕ → ℝ → ℝ,
      (∀ᶠ N in atTop, Integrable (c_x N) volume) → (∀ᶠ N in atTop, ∀ f, 0 ≤ c_x N f) →
      (∀ᶠ N in atTop, ∀ f, f₀ < |f| → c_x N f = 0) → (∀ᶠ N in atTop, 0 < ∫ f : ℝ, c_x N f) →
      IsHighDimCovarianceSeq (fun N ↦ isHermitian_fastInputCov τ (W N) (c_x N)) := by
  obtain ⟨f₀, M, hf₀, hM, hH_ev⟩ := exists_lowPass_cutoff_norm_freqTransferMatrix_le hr D W₁ W
    hτ hW hD hs hρ0 hρ1 hW₁ hd0 hd hP
  refine ⟨f₀, hf₀, fun c_x hcx_int hcx_nn hsupp hpos ↦ ?_⟩
  let B₀ : ℝ := (Real.sqrt (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f₀ ^ 2) + ρ) ^ 2
  have hB₀ : 0 < B₀ := sq_pos_of_pos (by positivity)
  refine isHighDimCovarianceSeq_of_ratio_pos
    (fun N ↦ isHermitian_fastInputCov τ (W N) (c_x N)) r (c := (M ^ 2 * B₀)⁻¹) (by positivity) ?_
  filter_upwards [hW, hD, hW₁, hd, hH_ev, hcx_int, hcx_nn, hsupp, hpos] with
    N hWN hDN hW₁N hdN hHN hcxN hnnN hsuppN hposN h0N j hjN hjr
  have hst : (W N - 1).IsHurwitzStable := hdN.isHurwitzStable_sub_one
  let hCN := isHermitian_fastInputCov τ (W N) (c_x N)
  let k0 : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩
  let kj : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩
  have hlow_int : B₀⁻¹ * (∫ f : ℝ, c_x N f) ≤
      ∫ f : ℝ, c_x N f / (‖freqResolventFactor τ f‖ + ρ) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hcxN.const_mul _) (integrable_div_norm_freqResolvent_add_sq hρ0 hcxN)
      fun f ↦ ?_
    rcases lt_or_ge f₀ |f| with hout | hin; · simp [hsuppN f hout]
    have hr_le : ‖freqResolventFactor τ f‖ ≤ Real.sqrt (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f₀ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_freqResolventFactor]; refine Real.sqrt_le_sqrt ?_
      have hfsq : f ^ 2 ≤ f₀ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg f) hin 2
      nlinarith [sq_nonneg (2 * Real.pi * τ)]
    have hrρ_pos : 0 < (‖freqResolventFactor τ f‖ + ρ) ^ 2 :=
      pow_pos (by linarith [one_le_norm_freqResolventFactor τ f]) 2
    rw [div_eq_mul_inv, mul_comm B₀⁻¹]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ hrρ_pos (pow_le_pow_left₀ (by positivity) (by linarith) 2)) (hnnN f)
  have hj_ge := hlow_int.trans (eigenvalues₀_fastInputCov_ge_of_lt_sub_rank hτ hWN hDN hW₁N hst
    hcxN hnnN kj (by simpa [kj] using hjr))
  have h0_ge := hj_ge.trans (hCN.eigenvalues₀_antitone
    (show k0 ≤ kj from Fin.le_def.2 (by dsimp [k0, kj]; exact Nat.zero_le j)))
  have h0_le : hCN.eigenvalues₀ k0 ≤ M ^ 2 * (∫ f : ℝ, c_x N f) := by
    refine eigenvalues₀_le_univ hCN k0 fun x ↦ ?_
    rw [inner_fastInputCov_eq_integral hτ hst hcxN x]
    refine (integral_mono (integrable_fastInputCov_quad hτ hst hcxN x)
      (hcxN.mul_const (M ^ 2 * ‖x‖ ^ 2)) fun f ↦ ?_).trans_eq (by rw [integral_mul_const]; ring)
    rcases lt_or_ge f₀ |f| with hout | hin; · simp [hsuppN f hout]
    have h1 := norm_toLp_mulVec_complex_le (freqTransferMatrix τ (W N) f)ᴴ fun i ↦ (x i : ℂ)
    rw [Matrix.l2_opNorm_conjTranspose, norm_toLp_complex_ofReal] at h1
    have hw_le := h1.trans (mul_le_mul_of_nonneg_right (hHN f (abs_le.1 hin)) (norm_nonneg x))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le 2)
      (hnnN f)).trans_eq (by ring)
  refine ⟨lt_of_lt_of_le (by positivity) h0_ge, ?_⟩
  calc (M ^ 2 * B₀)⁻¹ * hCN.eigenvalues₀ k0
      ≤ (M ^ 2 * B₀)⁻¹ * (M ^ 2 * ∫ f : ℝ, c_x N f) :=
        mul_le_mul_of_nonneg_left h0_le (by positivity)
    _ = B₀⁻¹ * ∫ f : ℝ, c_x N f := by field_simp [hM.ne', hB₀.ne']
    _ ≤ hCN.eigenvalues₀ kj := hj_ge

/-- Non-normal orthogonal rank-one broadband low-dimensionality: for `W N = c N • u N v Nᵀ` with
orthonormal `u N ⊥ v N` and `|c N| → ∞`, any integrable nonnegative scalar spectral density `c_x`
with `0 < ∫ c_x` produces rank-one low-dimensional covariance (`IsLowDimCovarianceSeq`). -/
theorem orthRankOne_fastInput_isLowDimCovarianceSeq {τ : ℝ} (hτ : 0 < τ)
    (u v : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ) (W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (hW : ∀ᶠ N in atTop, W N = c N • Matrix.vecMulVec (u N) (v N))
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hv : ∀ᶠ N in atTop, v N ⬝ᵥ v N = 1)
    (horth : ∀ᶠ N in atTop, u N ⬝ᵥ v N = 0) (hc : Tendsto (fun N ↦ |c N|) atTop atTop)
    {c_x : ℝ → ℝ} (hcx_int : Integrable c_x volume) (hcx_nn : ∀ f, 0 ≤ c_x f)
    (hcx_pos : 0 < ∫ f : ℝ, c_x f) :
    IsLowDimCovarianceSeq (fun N ↦ isHermitian_fastInputCov τ (W N) c_x) := by
  let g₂ : ℝ → ℝ := fun f ↦ c_x f / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2) ^ 2
  let I₂ : ℝ := ∫ f : ℝ, g₂ f
  have hI₂_int : Integrable g₂ volume := integrable_div_pow_freqResolvent (τ := τ) hcx_int 2
  have hg_nn : 0 ≤ g₂ := fun f ↦ div_nonneg (hcx_nn f) (by positivity)
  have hI₂_pos : 0 < I₂ := by
    rcases lt_or_eq_of_le (integral_nonneg hg_nn) with hlt | heq; · exact hlt
    have hae := (integral_eq_zero_iff_of_nonneg hg_nn hI₂_int).1 heq.symm
    have hcx_ae : c_x =ᵐ[volume] 0 := hae.mono fun f hf ↦
      (div_eq_zero_iff.1 hf).resolve_right (pow_ne_zero 2 (by positivity))
    linarith [integral_eq_zero_of_ae hcx_ae]
  have hsq_top : Tendsto (fun N ↦ (c N) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hc).congr fun N ↦ sq_abs (c N)
  refine isLowDimCovarianceSeq_of_rankOne_bounds
    (fun N ↦ isHermitian_fastInputCov τ (W N) c_x)
    (fun N ↦ (c N) ^ 2 * I₂) (∫ f : ℝ, c_x f) (hsq_top.atTop_mul_const hI₂_pos) ?_
  filter_upwards [hW, hu, hv, horth] with N hWN huN hvN horthN h0N
  have hvuN : v N ⬝ᵥ u N = 0 := by rwa [dotProduct_comm]
  have hst : (W N - 1).IsHurwitzStable := by
    refine HasSpectralStabilityMargin.isHurwitzStable_sub_one (d := 1) ⟨one_pos, fun μ hμ ↦ ?_⟩
    obtain ⟨z, hz0, hWz⟩ := (aeval_charpoly_eq_zero_iff_vec (W N) μ).1 hμ
    have hWsq : W N * W N = 0 := by
      rw [hWN, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have huv0 : Matrix.vecMulVec (u N) (v N) * Matrix.vecMulVec (u N) (v N) = 0 := by
        ext a b; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
        calc ∑ k : Fin N, u N a * v N k * (u N k * v N b)
            = u N a * v N b * (v N ⬝ᵥ u N) := by
              simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hvuN, mul_zero]
      rw [huv0, smul_zero]
    have hWC_sq : (W N).map (algebraMap ℝ ℂ) * (W N).map (algebraMap ℝ ℂ) = 0 := by
      change RingHom.mapMatrix (algebraMap ℝ ℂ) (W N) *
        RingHom.mapMatrix (algebraMap ℝ ℂ) (W N) = 0; rw [← map_mul, hWsq, map_zero]
    have hμsq : μ ^ 2 • z = 0 := by
      rw [sq, mul_smul, ← hWz, ← Matrix.mulVec_smul, ← hWz, Matrix.mulVec_mulVec, hWC_sq,
        Matrix.zero_mulVec]
    have hμ0 : μ = 0 := by
      by_contra hne; apply hz0; ext i
      exact (mul_eq_zero.1 (congrFun hμsq i)).resolve_left (pow_ne_zero 2 hne)
    simp [hμ0]
  have hWt_mul : ∀ y : Fin N → ℂ, (W N)ᵀ.map Complex.ofReal *ᵥ y =
      ((c N : ℂ) * ∑ j : Fin N, (u N j : ℂ) * y j) • fun i ↦ (v N i : ℂ) := fun y ↦ by
    ext k; simp only [hWN, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let hCN := isHermitian_fastInputCov τ (W N) c_x
  let k0 : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩
  let uLP : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (u N)
  have hu_norm : ‖uLP‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using huN
  have hu_ne : uLP ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hu_norm; norm_num at hu_norm
  have h0_lb : (c N) ^ 2 * I₂ ≤ hCN.eigenvalues₀ k0 := by
    refine eigenvalues₀_ge_of_le_finrank hCN k0 (Submodule.span ℝ {uLP})
      (by simp [k0, finrank_span_singleton hu_ne]) fun x hx ↦ ?_
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [inner_fastInputCov_eq_integral hτ hst hcx_int (t • uLP), norm_smul, mul_pow, hu_norm,
      mul_one, Real.norm_eq_abs, sq_abs]
    calc (c N) ^ 2 * I₂ * t ^ 2 = ∫ f : ℝ, (c N) ^ 2 * t ^ 2 * g₂ f := by
          dsimp only [I₂]; rw [mul_right_comm, ← integral_const_mul]
      _ ≤ _ := integral_mono (hI₂_int.const_mul _)
          (integrable_fastInputCov_quad hτ hst hcx_int (t • uLP)) fun f ↦ ?_
    let cr := conj (freqResolventFactor τ f)
    have hcr0 : cr ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).2 (freqResolventFactor_ne_zero τ f)
    let a : ℂ := cr⁻¹ * (t : ℂ); let b : ℂ := (c N : ℂ) * cr⁻¹ ^ 2 * (t : ℂ)
    let w₀ : Fin N → ℂ := fun i ↦ a * (u N i : ℂ) + b * (v N i : ℂ)
    have hw_eq : (freqTransferMatrix τ (W N) f)ᴴ *ᵥ (fun i ↦ ((t • uLP) i : ℂ)) = w₀ := by
      refine conjTranspose_transfer_mulVec_eq hst ?_
      have hdot : (∑ j : Fin N, (u N j : ℂ) * w₀ j) = a := by
        have h1 : (∑ j : Fin N, (u N j : ℂ) * w₀ j) =
            a * ((u N ⬝ᵥ u N : ℝ) : ℂ) + b * ((u N ⬝ᵥ v N : ℝ) : ℂ) := by
          simp only [w₀, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
            mul_add, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
            (Finset.sum_congr rfl fun _ _ ↦ by ring)
        rw [h1, huN, horthN]; simp
      change cr • w₀ - (W N)ᵀ.map Complex.ofReal *ᵥ w₀ = _
      rw [hWt_mul w₀, hdot]; ext i
      simp only [w₀, a, b, uLP, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; field_simp [hcr0]; ring
    let vLP : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ (v N i : ℂ)
    have hv_norm : ‖vLP‖ = 1 := by
      rw [norm_toLp_complex_ofReal (WithLp.toLp 2 (v N)),
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct, sq] using hvN
    have hin_v : ⟪vLP, WithLp.toLp 2 w₀⟫_ℂ = b := by
      rw [PiLp.inner_apply]
      have h1 : (∑ i : Fin N, ⟪vLP i, (WithLp.toLp 2 w₀) i⟫_ℂ) =
          a * ((v N ⬝ᵥ u N : ℝ) : ℂ) + b * ((v N ⬝ᵥ v N : ℝ) : ℂ) := by
        simp only [vLP, w₀, RCLike.inner_apply, Complex.conj_ofReal, dotProduct,
          Complex.ofReal_sum, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
          (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [h1, hvuN, hvN]; simp
    have hb_le : ‖b‖ ^ 2 ≤ ‖WithLp.toLp 2 w₀‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) vLP (WithLp.toLp 2 w₀)
      rw [hin_v, hv_norm, one_mul] at hcs
      exact pow_le_pow_left₀ (norm_nonneg b) hcs 2
    have hb_sq : ‖b‖ ^ 2 = (c N) ^ 2 * t ^ 2 / (1 + 4 * Real.pi ^ 2 * τ ^ 2 * f ^ 2) ^ 2 := by
      dsimp only [b, cr]; rw [norm_mul, norm_mul, norm_pow, norm_inv, RCLike.norm_conj,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, ← pow_mul, inv_pow,
        show ‖freqResolventFactor τ f‖ ^ (2 * 2) = (‖freqResolventFactor τ f‖ ^ 2) ^ 2 by ring,
        norm_sq_freqResolventFactor]; ring
    rw [hw_eq]; exact (by dsimp only [g₂]; rw [hb_sq]; ring : _ = c_x f * ‖b‖ ^ 2).trans_le
      (mul_le_mul_of_nonneg_left hb_le (hcx_nn f))
  refine ⟨h0_lb, fun j hjN hj1 ↦ ?_⟩
  let kj : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩
  have hj_nn : 0 ≤ hCN.eigenvalues₀ kj := eigenvalues₀_ge_univ hCN kj fun x ↦ by
    rw [zero_mul, inner_fastInputCov_eq_integral hτ hst hcx_int x]
    exact integral_nonneg fun f ↦ mul_nonneg (hcx_nn f) (sq_nonneg _)
  let W_sub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (Submodule.span ℝ {uLP})ᗮ
  have hW_dim : N - j ≤ Module.finrank ℝ W_sub := by
    have horth_dim := (Submodule.span ℝ {uLP}).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu_ne] at horth_dim
    dsimp only [W_sub]; omega
  refine ⟨hj_nn, eigenvalues₀_le_of_sub_le_finrank hCN kj W_sub (by simpa [kj] using hW_dim)
    fun x hx ↦ ?_⟩
  have hudot : u N ⬝ᵥ x.ofLp = 0 := by
    simpa [PiLp.inner_apply, uLP, dotProduct, mul_comm] using
      (hx uLP (Submodule.subset_span (Set.mem_singleton uLP)) : ⟪uLP, x⟫_ℝ = 0)
  rw [inner_fastInputCov_eq_integral hτ hst hcx_int x, ← integral_mul_const]
  refine integral_mono (integrable_fastInputCov_quad hτ hst hcx_int x) (hcx_int.mul_const _)
    fun f ↦ ?_
  let cr := conj (freqResolventFactor τ f)
  have hcr0 : cr ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).2 (freqResolventFactor_ne_zero τ f)
  have hw_eq : (freqTransferMatrix τ (W N) f)ᴴ *ᵥ (fun i ↦ (x i : ℂ)) =
      cr⁻¹ • (fun i ↦ (x i : ℂ)) := by
    refine conjTranspose_transfer_mulVec_eq hst ?_
    have hdot0 : (∑ j : Fin N, (u N j : ℂ) * (cr⁻¹ * (x j : ℂ))) = 0 := by
      calc (∑ j : Fin N, (u N j : ℂ) * (cr⁻¹ * (x j : ℂ)))
          = cr⁻¹ * ((u N ⬝ᵥ x.ofLp : ℝ) : ℂ) := by
            simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hudot]; simp
    rw [hWt_mul, smul_smul, mul_inv_cancel₀ hcr0, one_smul]; simp [hdot0]
  have hw_le : ‖WithLp.toLp 2 ((freqTransferMatrix τ (W N) f)ᴴ *ᵥ
      fun i ↦ (x i : ℂ))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hw_eq, WithLp.toLp_smul, norm_smul, norm_inv, RCLike.norm_conj, norm_toLp_complex_ofReal,
      mul_pow, inv_pow, norm_sq_freqResolventFactor]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (2 * Real.pi * τ * f)]))
  exact mul_le_mul_of_nonneg_left hw_le (hcx_nn f)
end LowPassAndRankOneBroadband

/-! ### 4. Multiscale Rank-Two EP Intermediate-Frequency Resonance Counterexample -/
section MultiscaleEPResonance

/-- Positive even integrable broadband power spectral density `((1 + |f|) √(1 + |f|))⁻¹`. -/
noncomputable def fastResonancePSD (f : ℝ) : ℝ := ((1 + |f|) * Real.sqrt (1 + |f|))⁻¹

/-- Unapplied definitional expansion of `fastResonancePSD`. -/
theorem fastResonancePSD_def :
    fastResonancePSD = fun f : ℝ ↦ ((1 + |f|) * Real.sqrt (1 + |f|))⁻¹ := rfl

/-- Evaluation of `fastResonancePSD`. -/
@[simp, grind =]
theorem fastResonancePSD_apply (f : ℝ) :
    fastResonancePSD f = ((1 + |f|) * Real.sqrt (1 + |f|))⁻¹ := rfl

private lemma fastResonancePSD_pos (f : ℝ) : 0 < fastResonancePSD f := by
  rw [fastResonancePSD_apply]; positivity
private lemma fastResonancePSD_neg (f : ℝ) : fastResonancePSD (-f) = fastResonancePSD f := by
  simp [fastResonancePSD_apply]
private lemma fastResonancePSD_Ioi_integrable_and_integral :
    IntegrableOn fastResonancePSD (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), fastResonancePSD t) = 2 := by
  let F : ℝ → ℝ := fun t ↦ -2 * (Real.sqrt (1 + t))⁻¹
  let g : ℝ → ℝ := fun t ↦ ((1 + t) * Real.sqrt (1 + t))⁻¹
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (g x) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [mem_Ici.1 hx]
    have hs0 : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.2 hx1).ne'
    refine ((((hasDerivAt_id' x).const_add 1).sqrt hx1.ne').inv hs0 |>.const_mul (-2)).congr_deriv
      (by dsimp only [g]; rw [Real.sq_sqrt hx1.le]; field_simp [hs0, hx1.ne'])
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_const_nhds.add_atTop tendsto_id))).const_mul (-2)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' hd (fun t ht ↦ by
    have : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    dsimp only [g]; positivity) hlim
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), fastResonancePSD t = g t :=
    fun t ht ↦ by simp [fastResonancePSD_apply, g, abs_of_pos (mem_Ioi.1 ht)]
  refine ⟨hg_int.congr_fun (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hg_int hlim

/-- Integrability of `fastResonancePSD` over `ℝ`. -/
theorem integrable_fastResonancePSD : Integrable fastResonancePSD volume := by
  have hIoi := fastResonancePSD_Ioi_integrable_and_integral.1
  have hIio : IntegrableOn (fun x ↦ fastResonancePSD (-x)) (Iio (0 : ℝ)) :=
    (by simpa only [neg_zero] using hIoi :
      IntegrableOn fastResonancePSD (Ioi (-(0 : ℝ)))).comp_neg_Iio
  rw [show (fun x ↦ fastResonancePSD (-x)) = fastResonancePSD from funext fastResonancePSD_neg]
    at hIio
  exact integrableOn_univ.1 (by simpa only [Iic_union_Ioi] using
    (Iff.mpr integrableOn_Iic_iff_integrableOn_Iio hIio).union hIoi)

/-- Exact total variance `∫ f, fastResonancePSD f = 4`. -/
theorem integral_fastResonancePSD : (∫ f : ℝ, fastResonancePSD f) = 4 := by
  rw [← integral_add_compl measurableSet_Ioi integrable_fastResonancePSD,
    fastResonancePSD_Ioi_integrable_and_integral.2, compl_Ioi, integral_Iic_eq_integral_Iio]
  have hind : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator fastResonancePSD (-x)) =
      (Iio (0 : ℝ)).indicator fastResonancePSD := funext fun x ↦ by
    by_cases hx : x < 0
    · rw [indicator_of_mem (neg_pos.2 hx), indicator_of_mem hx, fastResonancePSD_neg]
    · rw [indicator_of_notMem (by simp; linarith), indicator_of_notMem hx]
  have hneg := integral_neg_eq_self ((Ioi (0 : ℝ)).indicator fastResonancePSD) volume
  rw [hind, integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi,
    fastResonancePSD_Ioi_integrable_and_integral.2] at hneg; linarith

/-- Multiscale skew-block rank-two matrix `[[0, N^9], [-N, 0]] ⊕ 0_{N - 2}`. -/
def multiscaleEPMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then (N : ℝ) ^ 9 else if i.1 = 1 ∧ j.1 = 0 then -(N : ℝ) else 0

/-- Unapplied definitional expansion of `multiscaleEPMatrix`. -/
theorem multiscaleEPMatrix_def (N : ℕ) : multiscaleEPMatrix N = Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then (N : ℝ) ^ 9 else if i.1 = 1 ∧ j.1 = 0 then -(N : ℝ) else 0 := rfl

/-- Entrywise evaluation of `multiscaleEPMatrix`. -/
@[simp, grind =]
theorem multiscaleEPMatrix_apply (N : ℕ) (i j : Fin N) : multiscaleEPMatrix N i j =
    if i.1 = 0 ∧ j.1 = 1 then (N : ℝ) ^ 9 else if i.1 = 1 ∧ j.1 = 0 then -(N : ℝ) else 0 := rfl

/-- Explicit rank-two compact SVD of `multiscaleEPMatrix N` with singular values `N^9` and `N`. -/
def multiscaleEPCompactSVD (N : ℕ) : CompactSVD N N 2 :=
  ⟨Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0,
   fun k ↦ if k.1 = 0 then (N : ℝ) ^ 9 else (N : ℝ),
   Matrix.of fun j k ↦
     if k.1 = 0 then (if j.1 = 1 then 1 else 0) else (if j.1 = 0 then -1 else 0)⟩

/-- Definitional expansion of `multiscaleEPCompactSVD`. -/
theorem multiscaleEPCompactSVD_def (N : ℕ) : multiscaleEPCompactSVD N =
    ⟨Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0,
     fun k ↦ if k.1 = 0 then (N : ℝ) ^ 9 else (N : ℝ),
     Matrix.of fun j k ↦
       if k.1 = 0 then (if j.1 = 1 then 1 else 0) else (if j.1 = 0 then -1 else 0)⟩ := rfl

/-- For `N ≥ 2`, `multiscaleEPCompactSVD N` is a valid compact SVD of `multiscaleEPMatrix N`. -/
theorem isCompactSVD_multiscaleEPCompactSVD {N : ℕ} (hN : 2 ≤ N) :
    (multiscaleEPCompactSVD N).IsCompactSVD (multiscaleEPMatrix N) := by
  rw [CompactSVD.isCompactSVD_iff]
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  refine ⟨?_, ?_, fun k ↦ by fin_cases k <;> simp [multiscaleEPCompactSVD], ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, multiscaleEPCompactSVD, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_add i₀ i₁ hi01 (fun x _ ⟨hx0, hx1⟩ ↦ by
      fin_cases a <;> simp [show x.1 ≠ 0 from fun h ↦ hx0 (Fin.ext h),
        show x.1 ≠ 1 from fun h ↦ hx1 (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    fin_cases a <;> fin_cases b <;> simp [i₀, i₁]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, multiscaleEPCompactSVD, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_add i₀ i₁ hi01 (fun x _ ⟨hx0, hx1⟩ ↦ by
      fin_cases a <;> simp [show x.1 ≠ 0 from fun h ↦ hx0 (Fin.ext h),
        show x.1 ≠ 1 from fun h ↦ hx1 (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    fin_cases a <;> fin_cases b <;> simp [i₀, i₁]
  · ext i j; rw [CompactSVD.eval_apply, Fin.sum_univ_two]
    simp only [multiscaleEPMatrix_apply, multiscaleEPCompactSVD, Matrix.of_apply, Fin.val_zero,
      Fin.val_one, ↓reduceIte]
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
      by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;> simp [hi0, hi1, hj0, hj1]

/-- For `N ≥ 2`, `multiscaleEPMatrix N` is an EP matrix (`range W = range Wᵀ`). -/
theorem isEP_multiscaleEPMatrix {N : ℕ} (hN : 2 ≤ N) : (multiscaleEPMatrix N).IsEP := by
  rw [Matrix.isEP_iff_range_eq_range_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  let d₁ : Fin N → ℝ := fun j ↦ if j.1 = 0 then -((N : ℝ) ^ 8) else -((N : ℝ)⁻¹ ^ 8)
  let d₂ : Fin N → ℝ := fun j ↦ if j.1 = 0 then -((N : ℝ)⁻¹ ^ 8) else -((N : ℝ) ^ 8)
  have hWT : multiscaleEPMatrix N * Matrix.diagonal d₁ = (multiscaleEPMatrix N)ᵀ := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
      (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq]
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
      by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;>
      simp [multiscaleEPMatrix_apply, d₁, hi0, hi1, hj0, hj1] <;> field_simp [hN0]
  have hW : (multiscaleEPMatrix N)ᵀ * Matrix.diagonal d₂ = multiscaleEPMatrix N := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
      (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq]
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
      by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;>
      simp [multiscaleEPMatrix_apply, d₂, hi0, hi1, hj0, hj1] <;> field_simp [hN0]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; exact ⟨Matrix.diagonal d₂ *ᵥ x, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hW]⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨Matrix.diagonal d₁ *ᵥ x, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hWT]⟩

/-- Uniform spectral stability margin `d = 1` for `multiscaleEPMatrix N` (all eigenvalues have real
part `0`). -/
theorem hasSpectralStabilityMargin_multiscaleEPMatrix (N : ℕ) :
    HasSpectralStabilityMargin (multiscaleEPMatrix N) 1 := by
  refine ⟨one_pos, fun μ hμ ↦ ?_⟩
  obtain ⟨v, hv0, hWv⟩ := (aeval_charpoly_eq_zero_iff_vec (multiscaleEPMatrix N) μ).1 hμ
  rcases lt_or_ge N 2 with hlt | hN2
  · have hW0 : (multiscaleEPMatrix N).map (algebraMap ℝ ℂ) = 0 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [multiscaleEPMatrix_apply, show i ≠ 1 by omega, show j ≠ 1 by omega]
    rw [hW0, Matrix.zero_mulVec] at hWv
    have hμ0 : μ = 0 := by
      by_contra hne; apply hv0; ext i
      exact (mul_eq_zero.1 (congrFun hWv.symm i)).resolve_left hne
    simp [hμ0]
  · let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
    have heq0 : (N : ℂ) ^ 9 * v i₁ = μ * v i₀ := by
      have h0 := congrFun hWv i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, multiscaleEPMatrix_apply, i₀,
        Pi.smul_apply, smul_eq_mul, true_and] at h0
      rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ by
        simp [show j.1 ≠ 1 from fun h ↦ hj (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h0; simpa [i₁] using h0
    have heq1 : -(N : ℂ) * v i₀ = μ * v i₁ := by
      have h1 := congrFun hWv i₁
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, multiscaleEPMatrix_apply, i₁,
        one_ne_zero, true_and, Pi.smul_apply, smul_eq_mul] at h1
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by
        simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h1; simpa [i₀] using h1
    by_cases hv01 : v i₀ = 0 ∧ v i₁ = 0
    · have hμ0 : μ = 0 := by
        by_contra hne; apply hv0; ext k
        by_cases hk0 : k = i₀; · exact hk0 ▸ hv01.1
        by_cases hk1 : k = i₁; · exact hk1 ▸ hv01.2
        have hk := congrFun hWv k
        have hzero : ((multiscaleEPMatrix N).map (algebraMap ℝ ℂ) *ᵥ v) k = 0 := by
          simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_eq_zero fun j _ ↦ by
            simp [multiscaleEPMatrix_apply, show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h),
              show k.1 ≠ 1 from fun h ↦ hk1 (Fin.ext h)]
        rw [hzero] at hk; exact (mul_eq_zero.1 hk.symm).resolve_left hne
      simp [hμ0]
    · have hprod0 : (μ ^ 2 + (N : ℂ) ^ 10) * v i₀ = 0 := by
        linear_combination μ * heq0.symm - (N : ℂ) ^ 9 * heq1
      have hprod1 : (μ ^ 2 + (N : ℂ) ^ 10) * v i₁ = 0 := by
        linear_combination μ * heq1.symm + (N : ℂ) * heq0
      let a : ℝ := (N : ℝ) ^ 10
      have hsq : μ ^ 2 = -(a : ℂ) := eq_neg_of_add_eq_zero_left (by
        dsimp [a]; push_cast; by_contra hne
        exact hv01 ⟨(mul_eq_zero.1 hprod0).resolve_left hne,
          (mul_eq_zero.1 hprod1).resolve_left hne⟩)
      have him0 : μ.re * μ.im + μ.im * μ.re = 0 := by
        simpa [sq, Complex.mul_im] using congrArg Complex.im hsq
      have hre_neg : μ.re * μ.re - μ.im * μ.im = -a := by
        simpa [sq, Complex.mul_re] using congrArg Complex.re hsq
      have him_ne : μ.im ≠ 0 := fun him ↦ by
        have ha_pos : 0 < a := by dsimp [a]; positivity
        nlinarith [sq_nonneg μ.re]
      rcases mul_eq_zero.1 (show (2 * μ.re) * μ.im = 0 by linarith) with h2re | hbad
      · linarith
      · exact absurd hbad him_ne

/-- Rank-one low-dimensionality (`IsLowDimCovarianceSeq`) of `fastInputCov` for `multiscaleEPMatrix`
at time constant `(2 π)⁻¹` under the positive broadband spectral density `fastResonancePSD`. -/
theorem isLowDimCovarianceSeq_multiscaleEPMatrix :
    IsLowDimCovarianceSeq (fun N ↦
      isHermitian_fastInputCov (2 * Real.pi)⁻¹ (multiscaleEPMatrix N) fastResonancePSD) := by
  let τ₀ : ℝ := (2 * Real.pi)⁻¹; have hτ₀ : 0 < τ₀ := by positivity
  have ha_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) / 400) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine isLowDimCovarianceSeq_of_rankOne_bounds
    (fun N ↦ isHermitian_fastInputCov τ₀ (multiscaleEPMatrix N) fastResonancePSD)
    (fun N ↦ Real.sqrt (N : ℝ) / 400) 8 ha_top ?_
  filter_upwards [eventually_ge_atTop 2] with N hN2 h0N
  have hst : (multiscaleEPMatrix N - 1).IsHurwitzStable :=
    (hasSpectralStabilityMargin_multiscaleEPMatrix N).isHurwitzStable_sub_one
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let s₁ : ℝ := (N : ℝ) ^ 9; let s₂ : ℝ := (N : ℝ)
  have hr_eq : ∀ f : ℝ, freqResolventFactor τ₀ f = 1 - (f : ℂ) * Complex.I := fun f ↦ by
    simp only [freqResolventFactor_eq, τ₀]; push_cast; field_simp [Real.pi_ne_zero]
  have hcramer : ∀ (f : ℝ) (x : EuclideanSpace ℝ (Fin N)),
      let w := (freqTransferMatrix τ₀ (multiscaleEPMatrix N) f)ᴴ *ᵥ fun i ↦ (x i : ℂ)
      let rbar : ℂ := 1 + (f : ℂ) * Complex.I
      let dbar : ℂ := ((s₁ * s₂ + 1 - f ^ 2 : ℝ) : ℂ) + ((2 * f : ℝ) : ℂ) * Complex.I
      dbar * w i₀ = rbar * (x i₀ : ℂ) - (s₂ : ℂ) * (x i₁ : ℂ) ∧
        dbar * w i₁ = (s₁ : ℂ) * (x i₀ : ℂ) + rbar * (x i₁ : ℂ) ∧
        ∀ k : Fin N, k ≠ i₀ → k ≠ i₁ → rbar * w k = (x k : ℂ) := by
    intro f x w rbar dbar
    have heq := conjResolvent_mulVec_conjTranspose_transfer
      (isUnit_freqResolvent_sub hst τ₀ f) (fun i ↦ (x i : ℂ))
    have hcr : conj (freqResolventFactor τ₀ f) = rbar := by rw [hr_eq f]; simp [rbar]
    have hWt : ∀ k : Fin N, ((multiscaleEPMatrix N)ᵀ.map Complex.ofReal *ᵥ w) k =
        if k.1 = 0 then -(s₂ : ℂ) * w i₁ else if k.1 = 1 then (s₁ : ℂ) * w i₀ else 0 := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
        multiscaleEPMatrix_apply]
      rw [Finset.sum_eq_add i₀ i₁ hi01 (fun j _ ⟨hj0, hj1⟩ ↦ by
        simp [show j.1 ≠ 0 from fun h ↦ hj0 (Fin.ext h),
          show j.1 ≠ 1 from fun h ↦ hj1 (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hk0 : k.1 = 0 <;> by_cases hk1 : k.1 = 1 <;> simp [hk0, hk1, i₀, i₁, s₁, s₂]
    have h0 : rbar * w i₀ + (s₂ : ℂ) * w i₁ = (x i₀ : ℂ) := by
      have h := congrFun heq i₀; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcr] at h
      change rbar * w i₀ - ((multiscaleEPMatrix N)ᵀ.map Complex.ofReal *ᵥ w) i₀ = (x i₀ : ℂ) at h
      rw [hWt i₀] at h; simpa [i₀, sub_neg_eq_add] using h
    have h1 : -(s₁ : ℂ) * w i₀ + rbar * w i₁ = (x i₁ : ℂ) := by
      have h := congrFun heq i₁; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcr] at h
      change rbar * w i₁ - ((multiscaleEPMatrix N)ᵀ.map Complex.ofReal *ᵥ w) i₁ = (x i₁ : ℂ) at h
      rw [hWt i₁] at h; simpa [i₁, sub_eq_add_neg, add_comm] using h
    have hdbar_eq : rbar * rbar + (s₁ : ℂ) * (s₂ : ℂ) = dbar := by
      dsimp only [rbar, dbar]; push_cast
      calc (1 + (f : ℂ) * Complex.I) * (1 + (f : ℂ) * Complex.I) + (s₁ : ℂ) * (s₂ : ℂ)
          = 1 + 2 * (f : ℂ) * Complex.I + (f : ℂ) ^ 2 * Complex.I ^ 2 + (s₁ : ℂ) * (s₂ : ℂ) := by
            ring
        _ = _ := by rw [Complex.I_sq]; ring
    refine ⟨by rw [← hdbar_eq]; linear_combination rbar * h0 - (s₂ : ℂ) * h1,
      by rw [← hdbar_eq]; linear_combination (s₁ : ℂ) * h0 + rbar * h1, fun k hk0 hk1 ↦ ?_⟩
    have h := congrFun heq k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcr] at h
    change rbar * w k - ((multiscaleEPMatrix N)ᵀ.map Complex.ofReal *ᵥ w) k = (x k : ℂ) at h
    rw [hWt k] at h
    simpa [show k.1 ≠ 0 from fun h0 ↦ hk0 (Fin.ext h0),
      show k.1 ≠ 1 from fun h1 ↦ hk1 (Fin.ext h1)] using h
  have hdbar_norm_sq : ∀ f : ℝ,
      ‖(((s₁ * s₂ + 1 - f ^ 2 : ℝ) : ℂ) + ((2 * f : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2 := fun f ↦ by
    let u : ℝ := s₁ * s₂ + 1 - f ^ 2; let v : ℝ := 2 * f
    change ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = u ^ 2 + 4 * f ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [v]; ring
  have hdbar_pos : ∀ f : ℝ, 0 < (s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2 := fun f ↦ by
    rcases eq_or_ne f 0 with rfl | hf0
    · have h1 : 0 < s₁ * s₂ + 1 := by dsimp [s₁, s₂]; positivity
      nlinarith
    · have h2 : 0 < 4 * f ^ 2 := by positivity
      positivity
  let hCN := isHermitian_fastInputCov τ₀ (multiscaleEPMatrix N) fastResonancePSD
  let k0 : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single i₀ 1)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [e₀, hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have h0_lb : Real.sqrt (N : ℝ) / 400 ≤ hCN.eigenvalues₀ k0 := by
    refine eigenvalues₀_ge_of_le_finrank hCN k0 (Submodule.span ℝ {e₀})
      (by simp [k0, finrank_span_singleton he₀_ne]) fun x hx ↦ ?_
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [inner_fastInputCov_eq_integral hτ₀ hst integrable_fastResonancePSD (t • e₀),
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    let m : ℝ := (N : ℝ) ^ 5
    have hq_int := integrable_fastInputCov_quad hτ₀ hst integrable_fastResonancePSD (t • e₀)
    refine le_trans ?_ (setIntegral_le_integral (s := Icc m (m + 1)) hq_int
      (Filter.Eventually.of_forall fun f ↦ mul_nonneg (fastResonancePSD_pos f).le (sq_nonneg _)))
    rw [← show (∫ _f in Icc m (m + 1), Real.sqrt (N : ℝ) / 400 * t ^ 2) =
      Real.sqrt (N : ℝ) / 400 * t ^ 2 by simp]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hq_int.integrableOn
      measurableSet_Icc fun f hf ↦ ?_
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hm_ge1 : 1 ≤ m := one_le_pow₀ (by linarith)
    have hf_pos : 0 < f := lt_of_lt_of_le (by linarith) hf.1
    have hmsq : s₁ * s₂ = m ^ 2 := by dsimp [s₁, s₂, m]; ring
    have hf_sq_ge : m ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ (by linarith) hf.1 2
    have hf_sq_le : f ^ 2 ≤ m ^ 2 + 3 * m := by
      nlinarith [pow_le_pow_left₀ hf_pos.le hf.2 2, hm_ge1]
    have hden_ub : (s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2 ≤ 50 * (N : ℝ) ^ 10 := by
      have hm10 : m ^ 2 = (N : ℝ) ^ 10 := by dsimp [m]; ring
      rw [hmsq, ← hm10]
      nlinarith [pow_le_pow_left₀ hf_pos.le (show f ≤ 2 * m by linarith [hf.2]) 2]
    have h1f_ub : 1 + |f| ≤ 4 * (N : ℝ) ^ 5 := by rw [abs_of_pos hf_pos]; linarith [hf.2, hm_ge1]
    have hpsd_lb : (8 * (N : ℝ) ^ 7 * Real.sqrt (N : ℝ))⁻¹ ≤ fastResonancePSD f := by
      rw [fastResonancePSD_apply]; refine inv_anti₀ (by positivity) ?_
      have hsqrt_ub : Real.sqrt (1 + |f|) ≤ 2 * (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) :=
        (Real.sqrt_le_sqrt h1f_ub).trans_eq (by
          rw [show 4 * (N : ℝ) ^ 5 = (2 * (N : ℝ) ^ 2) ^ 2 * (N : ℝ) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      exact (mul_le_mul h1f_ub hsqrt_ub (by positivity) (by positivity)).trans_eq (by ring)
    let w := (freqTransferMatrix τ₀ (multiscaleEPMatrix N) f)ᴴ *ᵥ fun i ↦ ((t • e₀) i : ℂ)
    have hw1_eq := (hcramer f (t • e₀)).2.1
    have hte0 : ((t • e₀) i₀ : ℂ) = (t : ℂ) ∧ ((t • e₀) i₁ : ℂ) = 0 := by simp [e₀, i₀, i₁]
    rw [hte0.1, hte0.2, mul_zero, add_zero] at hw1_eq
    have hw1_sq : ‖w i₁‖ ^ 2 = s₁ ^ 2 * t ^ 2 / ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) := by
      have hnsq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hw1_eq; dsimp only at hnsq
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hdbar_norm_sq f, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hnsq
      exact (eq_div_iff (hdbar_pos f).ne').2 (by linarith)
    have hw_ge : s₁ ^ 2 * t ^ 2 / (50 * (N : ℝ) ^ 10) ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
      have h1 : ‖w i₁‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖w k‖) (Finset.mem_univ i₁)
      rw [hw1_sq] at h1
      exact (div_le_div_of_nonneg_left (by positivity) (hdbar_pos f) hden_ub).trans h1
    have hprod_id : (8 * (N : ℝ) ^ 7 * Real.sqrt (N : ℝ))⁻¹ *
        (s₁ ^ 2 * t ^ 2 / (50 * (N : ℝ) ^ 10)) = Real.sqrt (N : ℝ) / 400 * t ^ 2 := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN_pos).ne'
      dsimp only [s₁]; field_simp [hN_pos.ne', hsN_ne]; rw [Real.sq_sqrt hN_pos.le]; ring
    exact hprod_id ▸ mul_le_mul hpsd_lb hw_ge (by positivity) (fastResonancePSD_pos f).le
  refine ⟨h0_lb, fun j hjN hj1 ↦ ?_⟩
  let kj : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩
  have hj_nn : 0 ≤ hCN.eigenvalues₀ kj := eigenvalues₀_ge_univ hCN kj fun x ↦ by
    rw [zero_mul, inner_fastInputCov_eq_integral hτ₀ hst integrable_fastResonancePSD x]
    exact integral_nonneg fun f ↦ mul_nonneg (fastResonancePSD_pos f).le (sq_nonneg _)
  let W_sub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (Submodule.span ℝ {e₀})ᗮ
  have hW_dim : N - j ≤ Module.finrank ℝ W_sub := by
    have horth_dim := (Submodule.span ℝ {e₀}).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, finrank_span_singleton he₀_ne] at horth_dim
    dsimp only [W_sub]; omega
  refine ⟨hj_nn, eigenvalues₀_le_of_sub_le_finrank hCN kj W_sub (by simpa [kj] using hW_dim)
    fun x hx ↦ ?_⟩
  have hx0 : x i₀ = 0 := by
    have hin0 : ⟪e₀, x⟫_ℝ = 0 := hx e₀ (Submodule.subset_span (Set.mem_singleton e₀))
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [e₀, hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hin0; simpa [e₀] using hin0
  rw [inner_fastInputCov_eq_integral hτ₀ hst integrable_fastResonancePSD x,
    show (8 : ℝ) * ‖x‖ ^ 2 = (∫ f : ℝ, fastResonancePSD f * (2 * ‖x‖ ^ 2)) by
      rw [integral_mul_const, integral_fastResonancePSD]; ring]
  refine integral_mono (integrable_fastInputCov_quad hτ₀ hst integrable_fastResonancePSD x)
    (integrable_fastResonancePSD.mul_const _) fun f ↦
    mul_le_mul_of_nonneg_left ?_ (fastResonancePSD_pos f).le
  let w := (freqTransferMatrix τ₀ (multiscaleEPMatrix N) f)ᴴ *ᵥ fun i ↦ (x i : ℂ)
  obtain ⟨hw0, hw1, hwk⟩ := hcramer f x
  simp only [hx0, Complex.ofReal_zero, mul_zero, zero_sub, zero_add] at hw0 hw1
  have hrbar_sq : ‖(1 : ℂ) + (f : ℂ) * Complex.I‖ ^ 2 = 1 + f ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hw01_le : ‖w i₀‖ ^ 2 + ‖w i₁‖ ^ 2 ≤ 2 * ((x i₀) ^ 2 + (x i₁) ^ 2) := by
    have h0_sq : ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) * ‖w i₀‖ ^ 2 = s₂ ^ 2 * (x i₁) ^ 2 := by
      have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hw0
      rwa [norm_mul, mul_pow, hdbar_norm_sq f, norm_neg, norm_mul, mul_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    have h1_sq : ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) * ‖w i₁‖ ^ 2 =
        (1 + f ^ 2) * (x i₁) ^ 2 := by
      have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hw1
      rwa [norm_mul, mul_pow, hdbar_norm_sq f, norm_mul, mul_pow, hrbar_sq, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at h
    have halg : 1 + f ^ 2 + s₂ ^ 2 ≤ 2 * ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) := by
      have hs_le : s₂ ≤ s₁ := by
        dsimp [s₁, s₂]; simpa using pow_le_pow_right₀
          (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : 1 ≤ 9)
      have hs₂_nn : 0 ≤ s₂ := by dsimp [s₂]; positivity
      have hid : 2 * ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) - (1 + f ^ 2 + s₂ ^ 2) =
          2 * (s₁ * s₂ + 1 / 2 - f ^ 2) ^ 2 + 5 * f ^ 2 + s₂ * (2 * s₁ - s₂) + 1 / 2 := by ring
      have : 0 ≤ s₂ * (2 * s₁ - s₂) := mul_nonneg hs₂_nn (by linarith)
      nlinarith [sq_nonneg (s₁ * s₂ + 1 / 2 - f ^ 2), sq_nonneg f]
    have hle_mul : ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) * (‖w i₀‖ ^ 2 + ‖w i₁‖ ^ 2) ≤
        ((s₁ * s₂ + 1 - f ^ 2) ^ 2 + 4 * f ^ 2) * (2 * ((x i₀) ^ 2 + (x i₁) ^ 2)) := by
      rw [hx0, zero_pow two_ne_zero, zero_add]; nlinarith [sq_nonneg (x i₁)]
    exact le_of_mul_le_mul_left hle_mul (hdbar_pos f)
  have hwk_le : ∀ k : Fin N, k ≠ i₀ → k ≠ i₁ → ‖w k‖ ^ 2 ≤ 2 * (x k) ^ 2 := fun k hk0 hk1 ↦ by
    have hk_sq : (1 + f ^ 2) * ‖w k‖ ^ 2 = (x k) ^ 2 := by
      have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hwk k hk0 hk1); dsimp only at h
      rwa [norm_mul, mul_pow, hrbar_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    nlinarith [sq_nonneg f, sq_nonneg ‖w k‖, sq_nonneg (x k)]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i₁⟩),
    ← Finset.add_sum_erase _ (fun k : Fin N ↦ (x k) ^ 2) (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ (fun k : Fin N ↦ (x k) ^ 2)
      (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i₁⟩),
    ← add_assoc, ← add_assoc, mul_add]
  refine add_le_add hw01_le ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
  rw [Finset.mem_erase, Finset.mem_erase] at hk; exact hwk_le k hk.2.1 hk.1

/-- Complete multiscale rank-two EP broadband resonance counterexample: `multiscaleEPMatrix` is
strongly low-rank of rank `2`, eventually EP with all alignment singular values equal to `1`, and
uniformly Hurwitz stable with margin `1`, while `fastResonancePSD` is positive, even, and
integrable with integral `4`, yet `fastInputCov` satisfies `IsLowDimCovarianceSeq`. -/
theorem multiscale_ep_fastInput_resonance_counterexample :
    (0 < (2 * Real.pi)⁻¹) ∧ Integrable fastResonancePSD volume ∧
      (∀ f : ℝ, 0 < fastResonancePSD f ∧ fastResonancePSD (-f) = fastResonancePSD f) ∧
      (∫ f : ℝ, fastResonancePSD f) = 4 ∧ IsStronglyLowRankSeq 2 multiscaleEPMatrix ∧
      (∀ᶠ N in atTop, (multiscaleEPCompactSVD N).IsCompactSVD (multiscaleEPMatrix N) ∧
        (multiscaleEPMatrix N).IsEP ∧
        (∀ k : Fin 2, ((multiscaleEPCompactSVD N).Vᵀ *
          (multiscaleEPCompactSVD N).U).toEuclideanLin.singularValues k = 1) ∧
        HasSpectralStabilityMargin (multiscaleEPMatrix N) 1) ∧
      IsLowDimCovarianceSeq (fun N ↦
        isHermitian_fastInputCov (2 * Real.pi)⁻¹ (multiscaleEPMatrix N) fastResonancePSD) := by
  have hs_top : ∀ k : Fin 2, Tendsto (fun N ↦ (multiscaleEPCompactSVD N).s k) atTop atTop := by
    intro k; fin_cases k
    · exact ((tendsto_pow_atTop (by norm_num : 9 ≠ 0)).comp tendsto_natCast_atTop_atTop).congr
        fun N ↦ by simp [multiscaleEPCompactSVD]
    · exact tendsto_natCast_atTop_atTop.congr fun N ↦ by simp [multiscaleEPCompactSVD]
  have hstrong : IsStronglyLowRankSeq 2 multiscaleEPMatrix := by
    refine isStronglyLowRankSeq_add_of_compactSVD (hr := by norm_num) multiscaleEPCompactSVD
      (fun _ ↦ 0) ?_ ?_ hs_top ⟨0, Filter.Eventually.of_forall fun N ↦ by simp⟩
    · filter_upwards [eventually_ge_atTop 2] with N hN; rw [add_zero]
      exact ((CompactSVD.isCompactSVD_def _ _).1 (isCompactSVD_multiscaleEPCompactSVD hN)).2.2.2
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have heval :=
        ((CompactSVD.isCompactSVD_def _ _).1 (isCompactSVD_multiscaleEPCompactSVD hN)).2.2.2
      exact heval ▸ isCompactSVD_multiscaleEPCompactSVD hN
  refine ⟨by positivity, integrable_fastResonancePSD,
    fun f ↦ ⟨fastResonancePSD_pos f, fastResonancePSD_neg f⟩, integral_fastResonancePSD,
    hstrong, ?_, isLowDimCovarianceSeq_multiscaleEPMatrix⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsvd := isCompactSVD_multiscaleEPCompactSVD hN
  have hep := isEP_multiscaleEPMatrix hN
  have hs_ne : ∀ k : Fin 2, (multiscaleEPCompactSVD N).s k ≠ 0 := by
    intro k; fin_cases k <;> simp [multiscaleEPCompactSVD] <;> omega
  exact ⟨hsvd, hep, (singularValues_colV_transpose_mul_colU_of_isEP hsvd hs_ne hep).2,
    hasSpectralStabilityMargin_multiscaleEPMatrix N⟩
end MultiscaleEPResonance

end Papers.arxiv_2504_13727
