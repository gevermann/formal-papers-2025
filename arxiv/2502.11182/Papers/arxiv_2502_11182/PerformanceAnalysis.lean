module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11182.DigitalBeamforming
public import Papers.arxiv_2502_11182.HolographicOptimization
public import Papers.arxiv_2502_11182.ChannelCovarianceProof

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Performance Analysis: High-SNR Saturation Limit (Theorem 2) and Remark 1

Formalization of Section IV eq. (30), **Theorem 2** (eq. (31)), **Remark 1**, and an
intended-domain multi-user near-field non-vacuity witness of Qingchao Li, Mohammed El-Hajjar,
Chao Xu, Jiancheng An, Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based
Transceiver Design for Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.posSemidef_hadamard_vecMulVec_self_star`: Schur-product positive
  semidefiniteness of $\mathbf{g}\mathbf{g}^{\mathrm{H}} \odot \mathbf{I}_N$.
* `Papers.arxiv_2502_11182.avgUserSpectralEfficiency`,
  `Papers.arxiv_2502_11182.avgUserSpectralEfficiency_def`,
  `Papers.arxiv_2502_11182.avgUserSpectralEfficiency_eq`,
  `Papers.arxiv_2502_11182.avgUserSpectralEfficiencyLiteral`,
  `Papers.arxiv_2502_11182.avgUserSpectralEfficiencyLiteral_def`: MMSE-optimal average spectral
  efficiency $R_u$ (eq. (30), with the exact $\xi^{2(L+1)}$ factor from substituting eq. (14) into
  eq. (26)), plus the literal expression omitting $\xi^{2(L+1)}$.
* `Papers.arxiv_2502_11182.highSNRSumRateMatrix`,
  `Papers.arxiv_2502_11182.highSNRSumRateMatrix_def`,
  `Papers.arxiv_2502_11182.highSNRSumRate`,
  `Papers.arxiv_2502_11182.highSNRSumRate_def`,
  `Papers.arxiv_2502_11182.theorem2_highSNR_limit`,
  `Papers.arxiv_2502_11182.remark1_highSNR_ceiling`: **Theorem 2** (eq. (31)) and **Remark 1**
  proving convergence as $\rho^{(k)} \to \infty$ (with positive-definite high-SNR residual
  phase-error covariance denominator) and finite spectral-efficiency ceiling under imperfect SIM
  hardware ($\xi^2 < 1$), together with reusable matrix-inverse monotonicity helper
  `re_dotProduct_inv_le_of_le` used in `Papers.arxiv_2502_11182.ZeroSpacingLimit`.
* `Papers.arxiv_2502_11182.exists_sim_nearField_multiUser_witness`: joint intended-domain
  non-vacuity witness on a genuine 3D aligned SIM geometry ($L = 2, N = 2, M = 2, U = 2, K = 1$)
  with i.i.d. uniform phase errors on `(Fin 3 × Fin 2) → ℝ`, positive-definite interference-plus-
  noise covariance, Theorem 1 mean/covariance, MMSE precoder optimality, and unit-modulus
  feasibility verified simultaneously.

## Formalization Notes

* In Section IV eq. (30) (line 576), substituting eq. (14) ($\overline{\mathbf{h}}_u^{(k)} =
  \xi^{L+1}\overline{\mathbf{A}}^{(k)\mathrm{H}}\mathbf{g}_u^{(k)}$) into eq. (26) produces a
  factor $\xi^{2(L+1)}$ in front of $\rho_u^{(k)}$; eq. (30) omits $\xi^{2(L+1)}$, whereas
  eqs. (31) and (32) include it.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2502_11182

/-! ### Shared Matrix Quadratic-Form and Inverse Helpers -/

section MatrixHelpers

lemma continuousAt_matrix_inv_of_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) : ContinuousAt (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X⁻¹) A := by
  have hdet_ne : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit |>.ne_zero
  have hunit : IsUnit A.det := IsUnit.mk0 A.det hdet_ne
  have heq : (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X⁻¹) =
      fun X ↦ (Ring.inverse X.det) • X.adjugate := by
    funext X
    rw [Matrix.inv_def]
  rw [heq]
  have hdet_cont : Continuous (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X.det) :=
    continuous_id.matrix_det
  have hadj_cont : Continuous (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X.adjugate) :=
    continuous_id.matrix_adjugate
  have hinv_det : ContinuousAt (Ring.inverse : ℂ → ℂ) A.det := by
    simpa using NormedRing.inverse_continuousAt hunit.unit
  exact (hinv_det.comp hdet_cont.continuousAt).smul hadj_cont.continuousAt

lemma re_dotProduct_inv_le_of_le {M : ℕ}
    {M1 M2 : Matrix (Fin M) (Fin M) ℂ}
    (hM1 : M1.PosDef) (hM2 : M2.PosDef)
    (hle : ∀ x : Fin M → ℂ, Complex.re (star x ⬝ᵥ (M1 *ᵥ x)) ≤ Complex.re (star x ⬝ᵥ (M2 *ᵥ x)))
    (a : Fin M → ℂ) :
    Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a)) ≤ Complex.re (star a ⬝ᵥ (M1⁻¹ *ᵥ a)) := by
  have hM1_det : IsUnit M1.det := (Matrix.isUnit_iff_isUnit_det _).mp hM1.isUnit
  have hM2_det : IsUnit M2.det := (Matrix.isUnit_iff_isUnit_det _).mp hM2.isUnit
  set x := M2⁻¹ *ᵥ a
  set y := M1⁻¹ *ᵥ a
  have hM1y : M1 *ᵥ y = a := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M1 hM1_det, Matrix.one_mulVec]
  have hM2x : M2 *ᵥ x = a := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M2 hM2_det, Matrix.one_mulVec]
  have hquad : 0 ≤ Complex.re (star (x - y) ⬝ᵥ (M1 *ᵥ (x - y))) :=
    (RCLike.nonneg_iff.mp (hM1.posSemidef.dotProduct_mulVec_nonneg _)).1
  have hre_symm : ∀ (u v : Fin M → ℂ),
      Complex.re (star u ⬝ᵥ (M1 *ᵥ v)) = Complex.re (star v ⬝ᵥ (M1 *ᵥ u)) := by
    intro u v
    have hst : star (star u ⬝ᵥ (M1 *ᵥ v)) = star v ⬝ᵥ (M1 *ᵥ u) := by
      simp only [dotProduct, star_sum, star_mul', Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : (starRingEnd ℂ) (M1 i j) = M1 j i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM1.isHermitian.eq j) i
      change star (star (u i)) * (starRingEnd ℂ (M1 i j) * star (v j)) =
        star (v j) * (M1 j i * u i)
      rw [star_star, hij]
      ring
    rw [← Complex.conj_re, ← Complex.star_def, hst]
  have hexp : Complex.re (star (x - y) ⬝ᵥ (M1 *ᵥ (x - y))) =
      Complex.re (star x ⬝ᵥ (M1 *ᵥ x)) - 2 * Complex.re (star x ⬝ᵥ a) +
        Complex.re (star y ⬝ᵥ a) := by
    rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, hM1y, hre_symm y x, hM1y]
    ring
  have hxx : Complex.re (star x ⬝ᵥ (M1 *ᵥ x)) ≤ Complex.re (star x ⬝ᵥ a) := by
    have h := hle x
    rwa [hM2x] at h
  have hax : Complex.re (star a ⬝ᵥ x) = Complex.re (star x ⬝ᵥ a) := by
    have hst : star (star a ⬝ᵥ x) = star x ⬝ᵥ a := by
      simp only [dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change star (star (a i)) * star (x i) = star (x i) * a i
      rw [star_star, mul_comm]
    rw [← Complex.conj_re, ← Complex.star_def, hst]
  have hay : Complex.re (star a ⬝ᵥ y) = Complex.re (star y ⬝ᵥ a) := by
    have hst : star (star a ⬝ᵥ y) = star y ⬝ᵥ a := by
      simp only [dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change star (star (a i)) * star (y i) = star (y i) * a i
      rw [star_star, mul_comm]
    rw [← Complex.conj_re, ← Complex.star_def, hst]
  rw [hax, hay]
  linarith

lemma posSemidef_hadamard_vecMulVec_self_star {N : ℕ} (g : Fin N → ℂ) :
    ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
  Matrix.PosSemidef.hadamard (Matrix.posSemidef_vecMulVec_self_star g) Matrix.PosSemidef.one

end MatrixHelpers

/-! ### Average User Spectral Efficiency (Section IV Eq. (30)) -/

section Eq30

/-- MMSE-optimal average spectral efficiency $R_u$ of UE-`u` over $K$ subcarriers with SIM
channel `F0`, `F`, deterministic phase shifts `ΘBar`, phase-noise characteristic factor `ξ`,
near-field user channels `g`, RF coupling `S`, power allocations `ρ`, and noise `σwSq`
(Section IV eq. (30), retaining the exact $\xi^{2(L+1)}$ factor from eq. (14) and eq. (26)). -/
noncomputable def avgUserSpectralEfficiency {K U L N M : ℕ} (ξ : ℝ)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ)
    (σwSq : ℝ) (u : Fin U) : ℝ :=
  let hBar := fun k u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u')
  let C := fun k u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u')
  (1 / (K : ℝ)) * ∑ k : Fin K,
    userSubcarrierRate (hBar k u) (S k)
      (interferenceCovMatrix (hBar k) (C k) (S k) (ρ k) u) (ρ k u) σwSq
      (mmsePrecoder (interferenceCovMatrix (hBar k) (C k) (S k) (ρ k) u) σwSq (S k) (hBar k u))

lemma avgUserSpectralEfficiency_def {K U L N M : ℕ} (ξ : ℝ)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ)
    (σwSq : ℝ) (u : Fin U) :
    avgUserSpectralEfficiency ξ F0 F ΘBar g S ρ σwSq u =
      let hBar := fun k u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u')
      let C := fun k u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u')
      (1 / (K : ℝ)) * ∑ k : Fin K,
        userSubcarrierRate (hBar k u) (S k)
          (interferenceCovMatrix (hBar k) (C k) (S k) (ρ k) u) (ρ k u) σwSq
          (mmsePrecoder (interferenceCovMatrix (hBar k) (C k) (S k) (ρ k) u) σwSq (S k)
            (hBar k u)) :=
  rfl

/-- Explicit quadratic-form expansion of `avgUserSpectralEfficiency` matching eq. (30) with the
$\xi^{2(L+1)}$ factor restored. -/
theorem avgUserSpectralEfficiency_eq {K U L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {ρ : Fin K → Fin U → ℝ} (hρ : ∀ k u', 0 ≤ ρ k u')
    {σwSq : ℝ} (hσ : 0 < σwSq) (u : Fin U) :
    avgUserSpectralEfficiency ξ F0 F ΘBar g S ρ σwSq u =
      (1 / (K : ℝ)) * ∑ k : Fin K, Real.logb 2 (1 +
        ξ ^ (2 * (L + 1)) * ρ k u * Complex.re
          ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
            (S k *ᵥ ((interferenceCovMatrix
              (fun u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u'))
              (fun u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u'))
              (S k) (ρ k) u +
                ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ
                ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))))) := by
  rw [avgUserSpectralEfficiency_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hQ : (interferenceCovMatrix
      (fun u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u'))
      (fun u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u'))
      (S k) (ρ k) u).PosSemidef :=
    interferenceCovMatrix_posSemidef _ (S k) (hρ k)
      (fun u' ↦ basebandChannelCov_posSemidef hξ (F0 k) (F k) ΘBar (g k u')) u
  rw [userSubcarrierRate_def, mmsePrecoder_sinr_eq _ (S k) hQ (ρ k u) hσ]
  set MatInv := (interferenceCovMatrix
      (fun u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u'))
      (fun u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u'))
      (S k) (ρ k) u +
    ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹
  have hvec : detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u) =
      ((ξ ^ (L + 1) : ℝ) : ℂ) • ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)) := by
    rw [detBasebandChannelVec_def, basebandChannelVec_def]
  have hstar : star (detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u)) =
      ((ξ ^ (L + 1) : ℝ) : ℂ) •
        (star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) :=
    star_detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u)
  rw [hstar]
  have hright : (S k)ᴴ *ᵥ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u) =
      ((ξ ^ (L + 1) : ℝ) : ℂ) •
        ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))) := by
    rw [hvec, Matrix.mulVec_smul]
  rw [hright, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have hsq : ((ξ ^ (L + 1) : ℝ) : ℂ) * ((ξ ^ (L + 1) : ℝ) : ℂ) =
      ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) := by
    push_cast
    ring
  have hre : Complex.re (((ξ ^ (L + 1) : ℝ) : ℂ) * (((ξ ^ (L + 1) : ℝ) : ℂ) *
      ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
        (S k *ᵥ (MatInv *ᵥ ((S k)ᴴ *ᵥ
          ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))))))) =
      ξ ^ (2 * (L + 1)) * Complex.re
        ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
          (S k *ᵥ (MatInv *ᵥ ((S k)ᴴ *ᵥ
            ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))))) := by
    rw [← mul_assoc, hsq, Complex.re_ofReal_mul]
  rw [hre]
  ring_nf

/-- Literal printed expression of Section IV eq. (30) omitting $\xi^{2(L+1)}$ in front of
$\rho_u^{(k)}$. -/
noncomputable def avgUserSpectralEfficiencyLiteral {K U L N M : ℕ} (ξ : ℝ)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ)
    (σwSq : ℝ) (u : Fin U) : ℝ :=
  let hBar := fun k u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u')
  let C := fun k u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u')
  (1 / (K : ℝ)) * ∑ k : Fin K, Real.logb 2 (1 +
    ρ k u * Complex.re
      ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
        (S k *ᵥ ((interferenceCovMatrix (hBar k) (C k) (S k) (ρ k) u +
            ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
          ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))))))

lemma avgUserSpectralEfficiencyLiteral_def {K U L N M : ℕ} (ξ : ℝ)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ)
    (σwSq : ℝ) (u : Fin U) :
    avgUserSpectralEfficiencyLiteral ξ F0 F ΘBar g S ρ σwSq u =
      let hBar := fun k u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u')
      let C := fun k u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u')
      (1 / (K : ℝ)) * ∑ k : Fin K, Real.logb 2 (1 +
        ρ k u * Complex.re
          ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
            (S k *ᵥ ((interferenceCovMatrix (hBar k) (C k) (S k) (ρ k) u +
                ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))))) :=
  rfl

/-- Concrete discrepancy between eq. (30) and the MMSE rate from substituting eq. (14) into
eq. (26): for `ξ = 1/2`, `L = 0`, `S = 1`, `ρ = 1`, `σwSq = 3/4`, `g = ![1]`, and zero phase
shifts, `avgUserSpectralEfficiency` equals `log₂(7/6) < log₂(5/3) =
avgUserSpectralEfficiencyLiteral`. -/
theorem counterexample_eq30_omits_xi_sq :
    ∃ (F0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (F : Fin 1 → Fin 0 → Matrix (Fin 1) (Fin 1) ℂ)
      (ΘBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (g : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (S : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (ρ : Fin 1 → Fin 1 → ℝ),
      avgUserSpectralEfficiency (1 / 2) F0 F ΘBar g S ρ (3 / 4) 0 <
        avgUserSpectralEfficiencyLiteral (1 / 2) F0 F ΘBar g S ρ (3 / 4) 0 := by
  let F0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let F : Fin 1 → Fin 0 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ Fin.elim0
  let ΘBar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let g : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ ↦ 1
  let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let ρ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨F0, F, ΘBar, g, S, ρ, ?_⟩
  have hbeam : holographicBeamformer (F0 0) (F 0) ΘBar = 1 := by
    simp [holographicBeamformer_def, simCascadePrefix_zero, F0, ΘBar]
  have hdet : detBasebandChannelVec (1 / 2) (F0 0) (F 0) ΘBar (g 0 0) =
      fun _ ↦ ((1 / 2 : ℝ) : ℂ) := by
    ext i
    fin_cases i
    simp [hbeam, g]
  have hcov : basebandChannelCov (1 / 2) (F0 0) (F 0) ΘBar (g 0 0) =
      ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [basebandChannelCov_def, channelNoiseMatrix_last]
    simp only [phaseNoiseStep_def, hdet]
    simp [F0, ΘBar, g, Matrix.vecMulVec_apply]
    norm_num
  have hQ0 : interferenceCovMatrix
      (fun u' ↦ detBasebandChannelVec (1 / 2) (F0 0) (F 0) ΘBar (g 0 u'))
      (fun u' ↦ basebandChannelCov (1 / 2) (F0 0) (F 0) ΘBar (g 0 u'))
      (S 0) (ρ 0) 0 = ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [interferenceCovMatrix_def]
    have her : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
    rw [her, Finset.sum_empty, add_zero, hcov]
    simp [ρ, S]
  have hMatInv : (interferenceCovMatrix
      (fun u' ↦ detBasebandChannelVec (1 / 2) (F0 0) (F 0) ΘBar (g 0 u'))
      (fun u' ↦ basebandChannelCov (1 / 2) (F0 0) (F 0) ΘBar (g 0 u'))
      (S 0) (ρ 0) 0 + ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
      ((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hQ0, ← add_smul]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one]
    have hmul : (((3 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ)) * ((2 / 3 : ℝ) : ℂ) = 1 := by norm_num
    rw [hmul, one_smul]
  rw [avgUserSpectralEfficiency_eq (by norm_num) F0 F ΘBar g S (fun _ _ ↦ zero_le_one)
      (by norm_num) 0,
    avgUserSpectralEfficiencyLiteral_def]
  simp only [Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one, Fin.isValue]
  have hquad : Complex.re ((star (g 0 0) ᵥ* holographicBeamformer (F0 0) (F 0) ΘBar) ⬝ᵥ
      (S 0 *ᵥ ((interferenceCovMatrix
        (fun u' ↦ detBasebandChannelVec (1 / 2) (F0 0) (F 0) ΘBar (g 0 u'))
        (fun u' ↦ basebandChannelCov (1 / 2) (F0 0) (F 0) ΘBar (g 0 u'))
        (S 0) (ρ 0) 0 + ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
        ((S 0)ᴴ *ᵥ ((holographicBeamformer (F0 0) (F 0) ΘBar)ᴴ *ᵥ (g 0 0)))))) = 2 / 3 := by
    rw [hbeam, hMatInv]
    simp only [Matrix.conjTranspose_one, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.smul_mulVec,
      dotProduct, Fin.sum_univ_one, Pi.star_apply, Pi.smul_apply, smul_eq_mul, g, S]
    norm_num [Complex.ofReal_re]
  have h1 : 1 + (1 / 2 : ℝ) ^ (2 * (0 + 1)) * ρ 0 0 * (2 / 3) = 7 / 6 := by
    simp [ρ]
    norm_num
  have h2 : 1 + ρ 0 0 * (2 / 3 : ℝ) = 5 / 3 := by
    simp [ρ]
    norm_num
  have hquad' : Complex.re ((star (g 0 0) ᵥ* holographicBeamformer (F0 0) (F 0) ΘBar) ⬝ᵥ
      (S 0 *ᵥ ((interferenceCovMatrix
        (fun u' ↦ detBasebandChannelVec (2⁻¹ : ℝ) (F0 0) (F 0) ΘBar (g 0 u'))
        (fun u' ↦ basebandChannelCov (2⁻¹ : ℝ) (F0 0) (F 0) ΘBar (g 0 u'))
        (S 0) (ρ 0) 0 + ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
        ((S 0)ᴴ *ᵥ ((holographicBeamformer (F0 0) (F 0) ΘBar)ᴴ *ᵥ (g 0 0)))))) = 2 / 3 := by
    simpa [one_div] using hquad
  have h1' : 1 + (2⁻¹ : ℝ) ^ (2 * (0 + 1)) * ρ 0 0 * (2 / 3) = 7 / 6 := by
    simpa [one_div] using h1
  change Real.logb 2 (1 + (2⁻¹ : ℝ) ^ (2 * (0 + 1)) * ρ 0 0 *
      Complex.re ((star (g 0 0) ᵥ* holographicBeamformer (F0 0) (F 0) ΘBar) ⬝ᵥ
        (S 0 *ᵥ ((interferenceCovMatrix
          (fun u' ↦ detBasebandChannelVec (2⁻¹ : ℝ) (F0 0) (F 0) ΘBar (g 0 u'))
          (fun u' ↦ basebandChannelCov (2⁻¹ : ℝ) (F0 0) (F 0) ΘBar (g 0 u'))
          (S 0) (ρ 0) 0 + ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
          ((S 0)ᴴ *ᵥ ((holographicBeamformer (F0 0) (F 0) ΘBar)ᴴ *ᵥ (g 0 0))))))) <
    Real.logb 2 (1 + ρ 0 0 *
      Complex.re ((star (g 0 0) ᵥ* holographicBeamformer (F0 0) (F 0) ΘBar) ⬝ᵥ
        (S 0 *ᵥ ((interferenceCovMatrix
          (fun u' ↦ detBasebandChannelVec (2⁻¹ : ℝ) (F0 0) (F 0) ΘBar (g 0 u'))
          (fun u' ↦ basebandChannelCov (2⁻¹ : ℝ) (F0 0) (F 0) ΘBar (g 0 u'))
          (S 0) (ρ 0) 0 + ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
          ((S 0)ᴴ *ᵥ ((holographicBeamformer (F0 0) (F 0) ΘBar)ᴴ *ᵥ (g 0 0)))))))
  rw [hquad', h1', h2]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

end Eq30

/-! ### Theorem 2: High-SNR Saturation Limit and Remark 1 -/

section Theorem2

/-- Normalized interference-plus-phase-error covariance matrix inside the inverse of Theorem 2
(eq. (31)):
$$\mathbf{M}_{u,\infty}^{(k)} = \mathbf{S}^{(k)\mathrm{H}}
\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)} \widetilde{\mathbf{h}}_u^{(k)}} \mathbf{S}^{(k)} +
\sum_{u' \neq u} \frac{p_{u'}}{p_u} \mathbf{S}^{(k)\mathrm{H}}
(\overline{\mathbf{h}}_{u'}^{(k)} \overline{\mathbf{h}}_{u'}^{(k)\mathrm{H}} +
\mathbf{C}_{\widetilde{\mathbf{h}}_{u'}^{(k)} \widetilde{\mathbf{h}}_{u'}^{(k)}})
\mathbf{S}^{(k)}.$$ -/
noncomputable def highSNRSumRateMatrix {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (p : Fin U → ℝ) (u : Fin U) : Matrix (Fin M) (Fin M) ℂ :=
  let hBar := fun u' ↦ detBasebandChannelVec ξ F0 F ΘBar (g u')
  let C := fun u' ↦ basebandChannelCov ξ F0 F ΘBar (g u')
  Sᴴ * C u * S +
    ∑ u' ∈ Finset.univ.erase u,
      ((p u' / p u : ℝ) : ℂ) • (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S)

lemma highSNRSumRateMatrix_def {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (p : Fin U → ℝ) (u : Fin U) :
    highSNRSumRateMatrix ξ F0 F ΘBar g S p u =
      let hBar := fun u' ↦ detBasebandChannelVec ξ F0 F ΘBar (g u')
      let C := fun u' ↦ basebandChannelCov ξ F0 F ΘBar (g u')
      Sᴴ * C u * S +
        ∑ u' ∈ Finset.univ.erase u,
          ((p u' / p u : ℝ) : ℂ) •
            (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S) := rfl

/-- High-SNR saturation sum-rate $R^{(p \to \infty)}$ of Theorem 2 (eq. (31)). -/
noncomputable def highSNRSumRate {K U L N M : ℕ} (ξ : ℝ)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p : Fin K → Fin U → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U,
    Real.logb 2 (1 + ξ ^ (2 * (L + 1)) * Complex.re
      ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
        (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ
          ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))))))

lemma highSNRSumRate_def {K U L N M : ℕ} (ξ : ℝ)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p : Fin K → Fin U → ℝ) :
    highSNRSumRate ξ F0 F ΘBar g S p =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U,
        Real.logb 2 (1 + ξ ^ (2 * (L + 1)) * Complex.re
          ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
            (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))))) := rfl

private lemma interferenceCovMatrix_scaled_eq {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (p : Fin U → ℝ) (ρk σwSq : ℝ) {u : Fin U} (hp : p u ≠ 0) (hρk : ρk ≠ 0) :
    interferenceCovMatrix
        (fun u' ↦ detBasebandChannelVec ξ F0 F ΘBar (g u'))
        (fun u' ↦ basebandChannelCov ξ F0 F ΘBar (g u'))
        S (fun u' ↦ p u' * ρk) u +
      ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      ((p u * ρk : ℝ) : ℂ) •
        (highSNRSumRateMatrix ξ F0 F ΘBar g S p u +
          ((σwSq / (p u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  let hBar := fun u' ↦ detBasebandChannelVec ξ F0 F ΘBar (g u')
  let C := fun u' ↦ basebandChannelCov ξ F0 F ΘBar (g u')
  have hpuρ : (p u * ρk : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hp hρk
  rw [interferenceCovMatrix_def, highSNRSumRateMatrix_def, smul_add, smul_add, Finset.smul_sum]
  have h2 : ∑ u' ∈ Finset.univ.erase u,
        ((p u * ρk : ℝ) : ℂ) • (((p u' / p u : ℝ) : ℂ) •
          (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S)) =
      ∑ u' ∈ Finset.univ.erase u,
        ((p u' * ρk : ℝ) : ℂ) •
          (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S) := by
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [show (p u : ℂ) ≠ 0 from by exact_mod_cast hp]
  have h3 : ((p u * ρk : ℝ) : ℂ) • (((σwSq / (p u * ρk) : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ)) =
      ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [hpuρ]
  rw [h2, h3, add_assoc]

private lemma inv_smul_matrix {M : ℕ} {c : ℂ} (hc : c ≠ 0) (A : Matrix (Fin M) (Fin M) ℂ)
    (hA : IsUnit A.det) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A hA]

private lemma tendsto_matrix_inv_add_smul {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) :
    Tendsto (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹) (𝓝 0) (𝓝 A⁻¹) := by
  have hcont_add : ContinuousAt (fun t : ℝ ↦ A + (t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) 0 :=
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousAt
  have h0 : A + ((0 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) = A := by simp
  have hcat : ContinuousAt (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X⁻¹)
      (A + ((0 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [h0]
    exact continuousAt_matrix_inv_of_posDef hA
  have hcomp : ContinuousAt (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹) 0 :=
    ContinuousAt.comp hcat hcont_add
  simpa using hcomp.tendsto

/-- **Theorem 2 (High-SNR Saturation Limit, eq. (31))**:
When total transmit powers satisfy $\rho^{(k)} \to \infty$ ($k = 1, \dots, K$) with strictly
positive power sharing ratios $p_u^{(k)} > 0$ ($\rho_u^{(k)} = p_u^{(k)} \rho^{(k)}$) and
positive-definite high-SNR residual matrices `highSNRSumRateMatrix`, the achievable MMSE sum-rate
$\sum_{u=1}^U R_u$ converges to `highSNRSumRate`. -/
theorem theorem2_highSNR_limit {K U L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {p : Fin K → Fin U → ℝ} (hp : ∀ k u, 0 < p k u)
    {σwSq : ℝ} (hσ : 0 < σwSq)
    (hPos : ∀ k u, (highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u).PosDef) :
    Tendsto (fun ρk : ℝ ↦
        ∑ u : Fin U, avgUserSpectralEfficiency ξ F0 F ΘBar g S
          (fun k u' ↦ p k u' * ρk) σwSq u)
      atTop
      (𝓝 (highSNRSumRate ξ F0 F ΘBar g S p)) := by
  have hev : (fun ρk : ℝ ↦
      ∑ u : Fin U, avgUserSpectralEfficiency ξ F0 F ΘBar g S
        (fun k u' ↦ p k u' * ρk) σwSq u) =ᶠ[atTop]
      (fun ρk : ℝ ↦ (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U, Real.logb 2 (1 +
        ξ ^ (2 * (L + 1)) * Complex.re
          ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
            (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
              ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))))))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρk hρk
    have hρnn : ∀ k u', 0 ≤ p k u' * ρk := fun k u' ↦ mul_nonneg (hp k u').le hρk.le
    have hterm : ∀ u : Fin U,
        avgUserSpectralEfficiency ξ F0 F ΘBar g S (fun k u' ↦ p k u' * ρk) σwSq u =
          (1 / (K : ℝ)) * ∑ k : Fin K, Real.logb 2 (1 +
            ξ ^ (2 * (L + 1)) * Complex.re
              ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
                (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
                  ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
                  ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))))) := by
      intro u
      rw [avgUserSpectralEfficiency_eq hξ F0 F ΘBar g S hρnn hσ u]
      congr 1
      refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin K)) = Finset.univ)
        fun (k : Fin K) _ ↦ ?_
      have hpuρ : 0 < p k u * ρk := mul_pos (hp k u) hρk
      have hscaled := interferenceCovMatrix_scaled_eq ξ (F0 k) (F k) ΘBar (g k)
        (S k) (p k) ρk σwSq (hp k u).ne' hρk.ne'
      have hM_pos : (highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
          ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
        rw [add_comm]
        have hnoise : (((σwSq / (p k u * ρk) : ℝ) : ℂ) •
            (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
          rw [← Complex.coe_algebraMap, algebraMap_smul]
          exact Matrix.PosDef.one.smul (div_pos hσ hpuρ)
        exact hnoise.add_posSemidef (hPos k u).posSemidef
      have hM_det : IsUnit (highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
          ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hM_pos)
      rw [hscaled, inv_smul_matrix (by exact_mod_cast hpuρ.ne') _ hM_det,
        Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        show (((p k u * ρk : ℝ) : ℂ)⁻¹ *
            ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
              (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
                ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
                ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))))) =
          ((((p k u * ρk)⁻¹ : ℝ) : ℂ) *
            ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
              (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
                ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
                ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))))) by
          push_cast; rfl,
        Complex.re_ofReal_mul]
      congr 2
      have hsc : p k u * ρk * (p k u * ρk)⁻¹ = 1 := mul_inv_cancel₀ hpuρ.ne'
      calc ξ ^ (2 * (L + 1)) * (p k u * ρk) * ((p k u * ρk)⁻¹ * Complex.re _)
          = ξ ^ (2 * (L + 1)) * ((p k u * ρk) * (p k u * ρk)⁻¹) * Complex.re _ := by ring
        _ = ξ ^ (2 * (L + 1)) * Complex.re _ := by rw [hsc, mul_one]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [tendsto_congr' hev, highSNRSumRate_def]
  refine (tendsto_finsetSum Finset.univ fun k _ ↦
    tendsto_finsetSum Finset.univ fun u _ ↦ ?_).const_mul _
  have ht_zero : Tendsto (fun ρk : ℝ ↦ σwSq / (p k u * ρk)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun ρk : ℝ ↦ p k u * ρk) atTop atTop :=
      tendsto_id.const_mul_atTop (hp k u)
    simpa using tendsto_const_nhds.div_atTop hmul
  have hinv_tend := (tendsto_matrix_inv_add_smul (hPos k u)).comp ht_zero
  set a := (S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))
  set b := star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar
  have hquad_tend : Tendsto (fun ρk : ℝ ↦ Complex.re (b ⬝ᵥ (S k *ᵥ
      ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
        ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ a))))
      atTop
      (𝓝 (Complex.re (b ⬝ᵥ (S k *ᵥ
        ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a))))) := by
    have hcont : Continuous (fun X : Matrix (Fin M) (Fin M) ℂ ↦
        Complex.re (b ⬝ᵥ (S k *ᵥ (X *ᵥ a)))) :=
      Complex.continuous_re.comp (continuous_const.dotProduct
        (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)))
    exact hcont.continuousAt.tendsto.comp hinv_tend
  have harg_tend : Tendsto (fun ρk : ℝ ↦ 1 + ξ ^ (2 * (L + 1)) *
      Complex.re (b ⬝ᵥ (S k *ᵥ
        ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u +
          ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ a))))
      atTop
      (𝓝 (1 + ξ ^ (2 * (L + 1)) * Complex.re (b ⬝ᵥ (S k *ᵥ
        ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a))))) :=
    tendsto_const_nhds.add (hquad_tend.const_mul _)
  have hinner_nn : 0 ≤ Complex.re (b ⬝ᵥ (S k *ᵥ
      ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a))) := by
    have hba : b ⬝ᵥ (S k *ᵥ
        ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a)) =
        star a ⬝ᵥ
          ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a) := by
      dsimp [a, b]
      rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    rw [hba]
    exact (RCLike.nonneg_iff.mp
      ((hPos k u).inv.posSemidef.dotProduct_mulVec_nonneg a)).1
  have hlim_pos : 0 < 1 + ξ ^ (2 * (L + 1)) * Complex.re (b ⬝ᵥ (S k *ᵥ
      ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a))) := by
    have hpow_nn : 0 ≤ ξ ^ (2 * (L + 1)) := Even.pow_nonneg (even_two_mul _) _
    linarith [mul_nonneg hpow_nn hinner_nn]
  have hlogb_tend : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x)
      (1 + ξ ^ (2 * (L + 1)) * Complex.re (b ⬝ᵥ (S k *ᵥ
        ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ a)))) :=
    Real.continuousAt_logb (b := (2 : ℝ)) hlim_pos.ne'
  exact hlogb_tend.tendsto.comp harg_tend

/-- **Remark 1 (High-SNR Spectral Efficiency Ceiling)**:
For any transmit power allocation $\rho \ge 0$, the achievable sum-rate $\sum_{u=1}^U R_u$ is
uniformly bounded above by a finite ceiling depending only on the hardware-quality factor $\xi$,
power ratios $p$, and channel geometry whenever `highSNRSumRateMatrix` is positive definite
(imperfect SIM hardware $\xi^2 < 1$). -/
theorem remark1_highSNR_ceiling {K U L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F0 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (F : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {p : Fin K → Fin U → ℝ} (hp : ∀ k u, 0 < p k u)
    {σwSq : ℝ} (hσ : 0 < σwSq)
    (hPos : ∀ k u, (highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u).PosDef)
    {ρk : ℝ} (hρk : 0 ≤ ρk) :
    ∑ u : Fin U, avgUserSpectralEfficiency ξ F0 F ΘBar g S (fun k u' ↦ p k u' * ρk) σwSq u ≤
      highSNRSumRate ξ F0 F ΘBar g S p := by
  rcases eq_or_lt_of_le hρk with rfl | hρ_pos
  · have hzero : ∀ u, avgUserSpectralEfficiency ξ F0 F ΘBar g S (fun _ _ ↦ 0) σwSq u = 0 := by
      intro u
      rw [avgUserSpectralEfficiency_def]
      simp [userSubcarrierRate_def, userSubcarrierSinr_def]
    have heq0 : (fun k u' ↦ p k u' * (0 : ℝ)) = fun _ _ ↦ (0 : ℝ) := by ext; ring
    rw [heq0]
    simp_rw [hzero, Finset.sum_const_zero]
    rw [highSNRSumRate_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun u _ ↦ ?_)
    have hinner_nn : 0 ≤ Complex.re ((star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
        (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ
          ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))))) := by
      have hba : (star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ
          (S k *ᵥ ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ
            ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))))) =
          star ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))) ⬝ᵥ
            ((highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u)⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u)))) := by
        rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
      rw [hba]
      exact (RCLike.nonneg_iff.mp ((hPos k u).inv.posSemidef.dotProduct_mulVec_nonneg _)).1
    have hpow_nn : 0 ≤ ξ ^ (2 * (L + 1)) := Even.pow_nonneg (even_two_mul _) _
    exact Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hpow_nn hinner_nn])
  · have hρnn : ∀ k u', 0 ≤ p k u' * ρk := fun k u' ↦ mul_nonneg (hp k u').le hρ_pos.le
    simp_rw [avgUserSpectralEfficiency_eq hξ F0 F ΘBar g S hρnn hσ]
    rw [← Finset.mul_sum, Finset.sum_comm, highSNRSumRate_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    have hpuρ : 0 < p k u * ρk := mul_pos (hp k u) hρ_pos
    have hscaled := interferenceCovMatrix_scaled_eq ξ (F0 k) (F k) ΘBar (g k)
      (S k) (p k) ρk σwSq (hp k u).ne' hρ_pos.ne'
    let M0 := highSNRSumRateMatrix ξ (F0 k) (F k) ΘBar (g k) (S k) (p k) u
    let Mδ := M0 + ((σwSq / (p k u * ρk) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
    have hM0_pos : M0.PosDef := hPos k u
    have hMδ_pos : Mδ.PosDef := by
      dsimp [Mδ]
      rw [add_comm]
      have hnoise : (((σwSq / (p k u * ρk) : ℝ) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
        rw [← Complex.coe_algebraMap, algebraMap_smul]
        exact Matrix.PosDef.one.smul (div_pos hσ hpuρ)
      exact hnoise.add_posSemidef hM0_pos.posSemidef
    have hMδ_det : IsUnit Mδ.det := (Matrix.isUnit_iff_isUnit_det _).mp hMδ_pos.isUnit
    let a := (S k)ᴴ *ᵥ ((holographicBeamformer (F0 k) (F k) ΘBar)ᴴ *ᵥ (g k u))
    have hba : ∀ X : Matrix (Fin M) (Fin M) ℂ,
        (star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ (S k *ᵥ (X *ᵥ a)) =
          star a ⬝ᵥ (X *ᵥ a) := by
      intro X
      dsimp [a]
      rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have hinv_le : Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) ≤ Complex.re (star a ⬝ᵥ (M0⁻¹ *ᵥ a)) := by
      refine re_dotProduct_inv_le_of_le hM0_pos hMδ_pos (fun x ↦ ?_) a
      have hone_nn : 0 ≤ Complex.re (star x ⬝ᵥ x) := by
        simpa using (RCLike.nonneg_iff.mp (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg x)).1
      have hnoise : 0 ≤ (σwSq / (p k u * ρk)) * Complex.re (star x ⬝ᵥ x) :=
        mul_nonneg (div_pos hσ hpuρ).le hone_nn
      have hadd : star x ⬝ᵥ (Mδ *ᵥ x) = star x ⬝ᵥ (M0 *ᵥ x) +
          ((σwSq / (p k u * ρk) : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
        dsimp [Mδ]
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [dotProduct_smul]
      rw [hadd, Complex.add_re, Complex.re_ofReal_mul]
      linarith
    have hLHS :
        (star (g k u) ᵥ* holographicBeamformer (F0 k) (F k) ΘBar) ⬝ᵥ (S k *ᵥ
          ((interferenceCovMatrix
            (fun u' ↦ detBasebandChannelVec ξ (F0 k) (F k) ΘBar (g k u'))
            (fun u' ↦ basebandChannelCov ξ (F0 k) (F k) ΘBar (g k u'))
            (S k) (fun u' ↦ p k u' * ρk) u +
            ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ a)) =
          (((p k u * ρk)⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) := by
      rw [hscaled, inv_smul_matrix (by exact_mod_cast hpuρ.ne') Mδ hMδ_det,
        Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hba Mδ⁻¹]
      push_cast
      rfl
    rw [hLHS, Complex.re_ofReal_mul, hba M0⁻¹]
    have hsc : p k u * ρk * (p k u * ρk)⁻¹ = 1 := mul_inv_cancel₀ hpuρ.ne'
    have hrw : ξ ^ (2 * (L + 1)) * (p k u * ρk) *
        ((p k u * ρk)⁻¹ * Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a))) =
        ξ ^ (2 * (L + 1)) * Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) := by
      calc ξ ^ (2 * (L + 1)) * (p k u * ρk) *
            ((p k u * ρk)⁻¹ * Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)))
          = ξ ^ (2 * (L + 1)) * ((p k u * ρk) * (p k u * ρk)⁻¹) *
              Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) := by ring
        _ = ξ ^ (2 * (L + 1)) * Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) := by rw [hsc, mul_one]
    rw [hrw]
    have hpow_nn : 0 ≤ ξ ^ (2 * (L + 1)) := Even.pow_nonneg (even_two_mul _) _
    have hinnerδ_nn : 0 ≤ Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) :=
      (RCLike.nonneg_iff.mp (hMδ_pos.inv.posSemidef.dotProduct_mulVec_nonneg a)).1
    have hpos1 : 0 < 1 + ξ ^ (2 * (L + 1)) * Complex.re (star a ⬝ᵥ (Mδ⁻¹ *ᵥ a)) := by
      linarith [mul_nonneg hpow_nn hinnerδ_nn]
    exact Real.logb_le_logb_of_le one_lt_two hpos1
      (add_le_add_right (mul_le_mul_of_nonneg_left hinv_le hpow_nn) 1)

end Theorem2

/-! ### Joint Intended-Domain Multi-User Near-Field Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Joint Intended-Domain Non-Vacuity Witness**:
Constructs a genuine 3D aligned multi-layer SIM geometry ($L = 2, N = 2, M = 2, U = 2, K = 1$)
with separated elements, distinct multi-user positions in the near-field half-space ($z = 20$ and
$z = 50$), i.i.d. uniform phase errors $\mathcal{U}(-\pi/4, \pi/4)$ on the canonical product
probability space `(Fin 3 × Fin 2) → ℝ`, positive wavelength, positive-definite MMSE
interference-plus-noise covariance matrices, exact Theorem 1 mean and covariance identities, and
unit-norm MMSE precoder optimality simultaneously. -/
theorem exists_sim_nearField_multiUser_witness :
    ∃ (geom : SimGeometry 2 2 2)
      (θBar : Fin 3 → Fin 2 → ℝ)
      (g : Fin 2 → Fin 2 → ℂ)
      (S : Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : Fin 2 → ℝ)
      (σwSq lam : ℝ),
      geom.IsAligned ∧
      geom.HasSeparatedElements ∧
      0 < lam ∧
      0 < σwSq ∧
      (∀ u, 0 < ρ u) ∧
      (∀ l, isUnitModulusDiag (phaseShiftMatrix (θBar l))) ∧
      let μ := iidPhaseErrorMeasure 2 2 (uniformPhaseErrorMeasure (Real.pi / 4))
      let θTilde : Fin 3 → Fin 2 → ((Fin 3 × Fin 2) → ℝ) → ℝ := fun l n ω ↦ ω (l, n)
      let ξ := Real.sin (Real.pi / 4) / (Real.pi / 4)
      let F0 := inputLayerChannel geom lam
      let F := interLayerChannel geom (interLayerPowerGainHalfSpace geom) lam
      let hBar := fun u ↦ detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) (g u)
      let C := fun u ↦ basebandChannelCov ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) (g u)
      let Q := fun u ↦ interferenceCovMatrix hBar C S ρ u
      (∀ u, (C u).PosSemidef) ∧
      (∀ u, (Q u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef) ∧
      (∀ u m, (∫ ω, basebandChannelVec F0 F
          (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) (g u) m ∂μ) =
        hBar u m) ∧
      (∀ u m₁ m₂, (∫ ω,
          (basebandChannelVec F0 F
              (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) (g u) m₁ - hBar u m₁) *
          star (basebandChannelVec F0 F
              (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) (g u) m₂ - hBar u m₂)
            ∂μ) = C u m₁ m₂) ∧
      (∀ u (v : Fin 2 → ℂ), v ≠ 0 → euclideanNorm v ≤ 1 →
        userSubcarrierSinr (hBar u) S (Q u) (ρ u) σwSq v ≤
          userSubcarrierSinr (hBar u) S (Q u) (ρ u) σwSq
            (mmsePrecoder (Q u) σwSq S (hBar u))) := by
  let feeds : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![(-1 / 2 : ℝ), 0, 0], WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]]
  let xy : Fin 2 → ℝ × ℝ := ![(-1, 0), (1, 0)]
  let d : Fin 2 → ℝ := ![1, 1]
  let hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> exact zero_lt_one
  let geom := SimGeometry.aligned feeds xy d hd 1 1 zero_lt_one zero_lt_one
  let θBar : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
  let rUser : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 0, 20], WithLp.toLp 2 ![0, 0, 50]]
  let lam : ℝ := 1
  let ζ : Fin 2 → Fin 2 → ℝ := fun u n ↦ ueApproxGain geom (rUser u) n
  let g : Fin 2 → Fin 2 → ℂ := fun u ↦ ueChannelVec geom (rUser u) lam (ζ u)
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let σwSq : ℝ := 1 / 10
  have hAlign : geom.IsAligned :=
    SimGeometry.isAligned_aligned feeds xy d hd 1 1 zero_lt_one zero_lt_one
  have hSep : geom.HasSeparatedElements := by
    intro l₁ l₂ n₁ n₂ hne
    left
    have ha1 := (hAlign l₁ n₁).1
    have ha2 := (hAlign l₂ n₂).1
    rw [ha1, ha2]
    change 1 / 2 < |(xy n₂).1 - (xy n₁).1|
    fin_cases n₁ <;> fin_cases n₂
    · exact absurd rfl hne
    · norm_num [xy]
    · norm_num [xy]
    · exact absurd rfl hne
  have hι : (0 : ℝ) < Real.pi / 4 := by positivity
  have instProb : IsProbabilityMeasure (uniformPhaseErrorMeasure (Real.pi / 4)) :=
    isProbabilityMeasure_uniformPhaseErrorMeasure hι
  let μ := iidPhaseErrorMeasure 2 2 (uniformPhaseErrorMeasure (Real.pi / 4))
  let θTilde : Fin 3 → Fin 2 → ((Fin 3 × Fin 2) → ℝ) → ℝ := fun l n ω ↦ ω (l, n)
  let ξ := Real.sin (Real.pi / 4) / (Real.pi / 4)
  have hξ_sq : ξ ^ 2 ≤ 1 := by
    have hsin : |Real.sin (Real.pi / 4)| ≤ Real.pi / 4 :=
      (Real.abs_sin_le_abs).trans (le_of_eq (abs_of_pos hι))
    have hdiv : |ξ| ≤ 1 := by
      dsimp [ξ]
      rw [abs_div, abs_of_pos hι, div_le_one hι]
      exact hsin
    nlinarith [sq_abs ξ, abs_nonneg ξ]
  have hMeas : ∀ l n, Measurable (θTilde l n) := fun l n ↦ measurable_pi_apply (l, n)
  have hIndep : iIndepFun (fun p : Fin 3 × Fin 2 ↦ θTilde p.1 p.2) μ :=
    @iIndepFun_coord_iidPhaseErrorMeasure 2 2 (uniformPhaseErrorMeasure (Real.pi / 4)) instProb
  have hLaw : ∀ l n, HasLaw (θTilde l n) (uniformPhaseErrorMeasure (Real.pi / 4)) μ :=
    fun l n ↦ @hasLaw_coord_iidPhaseErrorMeasure 2 2 (uniformPhaseErrorMeasure (Real.pi / 4))
      instProb l n
  have hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ) := by
    intro l n
    exact ((hLaw l n).integral_comp (f := fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (by fun_prop)).trans (integral_exp_I_mul_uniformPhaseError hι)
  have hρ_pos : ∀ u : Fin 2, 0 < ρ u := by
    intro u
    fin_cases u <;> norm_num [ρ]
  have hρ_nn : ∀ u : Fin 2, 0 ≤ ρ u := fun u ↦ (hρ_pos u).le
  let F0 := inputLayerChannel geom lam
  let F := interLayerChannel geom (interLayerPowerGainHalfSpace geom) lam
  let hBar := fun u ↦ detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) (g u)
  let C := fun u ↦ basebandChannelCov ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) (g u)
  let Q := fun u ↦ interferenceCovMatrix hBar C S ρ u
  have hC_pos : ∀ u, (C u).PosSemidef :=
    fun u ↦ basebandChannelCov_posSemidef hξ_sq F0 F _ (g u)
  have hQ_pos : ∀ u, (Q u).PosSemidef :=
    fun u ↦ interferenceCovMatrix_posSemidef hBar S hρ_nn hC_pos u
  refine ⟨geom, θBar, g, S, ρ, σwSq, lam, hAlign, hSep, zero_lt_one, by norm_num, hρ_pos,
    fun l ↦ isUnitModulusDiag_phaseShiftMatrix (θBar l), hC_pos,
    fun u ↦ interferenceCovPlusNoise_posDef (hQ_pos u) (by norm_num),
    fun u m ↦ @theorem1_mean _ _ μ (@isProbabilityMeasure_iidPhaseErrorMeasure 2 2 _ instProb)
      2 2 2 F0 F θBar θTilde hMeas hIndep ξ hChar (g u) m,
    fun u m₁ m₂ ↦ @theorem1_covariance _ _ μ
      (@isProbabilityMeasure_iidPhaseErrorMeasure 2 2 _ instProb)
      2 2 2 F0 F θBar θTilde hMeas hIndep ξ hChar (g u) m₁ m₂,
    fun u v hv hvNorm ↦ mmsePrecoder_optimal (hBar u) S (hQ_pos u) (hρ_nn u)
      (by norm_num) hv hvNorm⟩

end NonVacuityWitness

end Papers.arxiv_2502_11182
